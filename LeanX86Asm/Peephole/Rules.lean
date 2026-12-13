/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Peephole.Plan

/-!
# Peephole: the rules and their proofs

Each rule rewrites a window of `Kind`s (`rewrite`), under an exact side condition on the flags
live after the window (`out`) and, for the jump rules, on the directive after it (`next`):

| rule | window | becomes | side condition |
|------|--------|---------|----------------|
| `movZero` | `mov $0, %r` (32 or 64 bits) | `xorl %r32, %r32` | every flag dead |
| `cmpZero` | `cmp $0, %r` | `test %r, %r` | AF dead |
| `incDec` (size only) | `add $1`/`sub $1` | `inc`/`dec` | CF dead |
| `incDec` (size only) | `add $-1`/`sub $-1` | `dec`/`inc` | CF and AF dead |
| `leaAdd` | `mov %a, %d; add %b, %d` (64 bits, `d ≠ b`) | `lea (%a,%b), %d` | every flag dead |
| `leaImm` | `mov %a, %d; add $k, %d` (64 bits) | `lea k(%a), %d` | every flag dead |
| `leaScaled` | `shl $k, %d; add %b, %d` (64 bits, `k ∈ 1..3`, `d ≠ b`) | `lea (%b,%d,2^k), %d` | every flag dead |
| `leaAdd32`, `leaImm32`, `leaScaled32` | the same three in 32 bits (`movl`, `addl`, `shll`) | `leal` with the 64-bit registers as base and index (the 64-bit address's low 32 bits are the 32-bit sum) | every flag dead |
| `movSelf` | `movq %r, %r` | nothing | none |
| `movZext` | a 32-bit write of `%r32`; `movl %r32, %r32` | the write | none |
| `jmpNext` | `jmp l` followed by `l:` | nothing | none |
| `jccJmp` | `jcc l₁; jmp l₂` followed by `l₁:` | `j¬cc l₂` | none |

`add $-1`/`sub $-1` need AF dead as well as CF: `dec` sets AF on a borrow out of bit 4 and
`add $-1` on a carry out of bit 3 (SDM Vol. 1, 3.4.3.1), so they differ on AF (for instance on
`0x10`: `dec` sets AF, `add $-1` clears it). `PLAN.md` asks only for CF dead; the exact side
condition is the one here. `lea` writes no flag, and the replaced `add` (and `shl`) writes all
six, so "the flags the `add` would have written" are all of them.

`rewrite_sound` proves every rule: whenever the original window runs from a state, and the
rewritten one from a state that agrees with it on the flags live before the window, every exit of
the rewritten window is an exit of the original one, at the same place, in a state that agrees on
the flags live there (`WinSound`).
-/

@[expose] public section

namespace LeanX86Asm.Peephole

/-- The inverted condition (SDM Vol. 1, Appendix B: the conditions come in complementary pairs). -/
def invert : CondCode → CondCode
  | .o => .no | .no => .o | .c => .nc | .nc => .c | .z => .nz | .nz => .z
  | .be => .a | .a => .be | .s => .ns | .ns => .s | .p => .np | .np => .p
  | .l => .ge | .ge => .l | .le => .g | .g => .le

theorem invert_interp (cc : CondCode) (f : StatusFlags) :
    (invert cc).interp f = !cc.interp f := by
  cases cc <;> simp [invert, CondCode.interp] <;> cases f.sf <;> cases f.of <;> simp

theorem ofCond_invert (cc : CondCode) : Flags.ofCond (invert cc) = Flags.ofCond cc := by
  cases cc <;> rfl

/-! ## The rules -/

/-- A register-to-register `movq %r, %r`. -/
def isMovSelf : RInstr → Bool
  | .mov .W64 (.low r .W64) (.reg (.low r' .W64)) => decide (r = r')
  | _ => false

/-- An instruction that writes `%r32` (zero-extending into `%r`): its destination register. -/
def write32 : RInstr → Option Reg64
  | .mov .W32 (.low r .W32) _ | .alu .add .W32 (.low r .W32) _ | .alu .sub .W32 (.low r .W32) _
  | .alu .and .W32 (.low r .W32) _ | .alu .or .W32 (.low r .W32) _
  | .alu .xor .W32 (.low r .W32) _ | .inc .W32 (.low r .W32) | .dec .W32 (.low r .W32)
  | .lea .W32 (.low r .W32) .. | .shl .W32 (.low r .W32) _ => some r
  | _ => none

/-- `movl %r32, %r32`. -/
def isMovl (r : Reg64) : RInstr → Bool
  | .mov .W32 (.low a .W32) (.reg (.low b .W32)) => decide (a = r) && decide (b = r)
  | _ => false

/-- The scale of a shift by `k ∈ 1..3`. -/
def shiftScale (k : Int64) : Option Width :=
  if k == 1 then some .W16 else if k == 2 then some .W32 else if k == 3 then some .W64 else none

/-- A `lea` displacement must fit the encoding's signed 32 bits. -/
def fitsDisp (k : Int64) : Bool := -2147483648 ≤ k.toInt && k.toInt < 2147483648

/-- One-instruction windows. -/
def rewrite1 (cfg : Config) (i : RInstr) (out : Flags) : Option (List Kind) :=
  match i with
  | .mov .W32 (.low r .W32) (.imm n) | .mov .W64 (.low r .W64) (.imm n) =>
    if n == 0 && out == .none then
      some [.run (.alu .xor .W32 (.low r .W32) (.reg (.low r .W32)))]
    else none
  | .alu .cmp w d (.imm n) =>
    if n == 0 && !out.af then some [.run (.alu .test w d (.reg d))] else none
  | .alu .add w d (.imm n) =>
    if !cfg.size || out.cf then none
    else if n == 1 then some [.run (.inc w d)]
    else if n == -1 && !out.af then some [.run (.dec w d)]
    else none
  | .alu .sub w d (.imm n) =>
    if !cfg.size || out.cf then none
    else if n == 1 then some [.run (.dec w d)]
    else if n == -1 && !out.af then some [.run (.inc w d)]
    else none
  | i => if isMovSelf i then some [] else none

/-- Two-instruction windows. -/
def rewrite2 (i j : RInstr) (out : Flags) : Option (List Kind) :=
  match i, j with
  | .mov .W64 (.low d .W64) (.reg (.low a .W64)), .alu .add .W64 (.low d' .W64) (.reg (.low b .W64)) =>
    if decide (d = d') && !decide (d = b) && out == .none then
      if !decide (b = .rsp) then some [.run (.lea .W64 (.low d .W64) a (some (b, .W8)) 0)]
      else if !decide (a = .rsp) then some [.run (.lea .W64 (.low d .W64) b (some (a, .W8)) 0)]
      else none
    else none
  | .mov .W64 (.low d .W64) (.reg (.low a .W64)), .alu .add .W64 (.low d' .W64) (.imm k) =>
    if decide (d = d') && out == .none && fitsDisp k then
      some [.run (.lea .W64 (.low d .W64) a none k)]
    else none
  | .shl .W64 (.low d .W64) k, .alu .add .W64 (.low d' .W64) (.reg (.low b .W64)) =>
    match shiftScale k with
    | some sc =>
      if decide (d = d') && !decide (d = b) && !decide (d = .rsp) && out == .none then
        some [.run (.lea .W64 (.low d .W64) b (some (d, sc)) 0)]
      else none
    | none => none
  | .mov .W32 (.low d .W32) (.reg (.low a .W32)), .alu .add .W32 (.low d' .W32) (.reg (.low b .W32)) =>
    if decide (d = d') && !decide (d = b) && out == .none then
      if !decide (b = .rsp) then some [.run (.lea .W32 (.low d .W32) a (some (b, .W8)) 0)]
      else if !decide (a = .rsp) then some [.run (.lea .W32 (.low d .W32) b (some (a, .W8)) 0)]
      else none
    else none
  | .mov .W32 (.low d .W32) (.reg (.low a .W32)), .alu .add .W32 (.low d' .W32) (.imm k) =>
    if decide (d = d') && out == .none && fitsDisp k then
      some [.run (.lea .W32 (.low d .W32) a none k)]
    else none
  | .shl .W32 (.low d .W32) k, .alu .add .W32 (.low d' .W32) (.reg (.low b .W32)) =>
    match shiftScale k with
    | some sc =>
      if decide (d = d') && !decide (d = b) && !decide (d = .rsp) && out == .none then
        some [.run (.lea .W32 (.low d .W32) b (some (d, sc)) 0)]
      else none
    | none => none
  | i, j =>
    match write32 i with
    | some r => if isMovl r j then some [.run i] else none
    | none => none

/-- **The rewrite rules** (see the module documentation): the replacement of the window `old`,
given the flags live after it and the directive after it, if a rule applies. -/
def rewrite (cfg : Config) (old : List Kind) (out : Flags) (next : Option Directive) :
    Option (List Kind) :=
  match old with
  | [.run i] => rewrite1 cfg i out
  | [.run i, .run j] => rewrite2 i j out
  | [.jmp l] => if decide (next = some (.label l)) then some [] else none
  | [.jcc cc l₁, .jmp l₂] =>
    if decide (next = some (.label l₁)) then some [.jcc (invert cc) l₂] else none
  | _ => none

/-! ## What a rule must prove -/

/-- Where an exit leaves a window that starts at index `o` and has `n` directives, with `idx l`
the index of the label `l`. -/
def exitPos (o n : Nat) (idx : Label → Nat) : Exit → Nat
  | .fall => o + n
  | .jump l => idx l

/-- **A sound rewrite** of the window `old` (at index `o`) into `new`, for the live flags `L` at
every index: from states that agree on the flags live at the window, every run of the new window
is matched by a run of the old one that leaves at the same place, in a state that agrees on the
flags live there. -/
def WinSound (old new : List Kind) (o : Nat) (L : Nat → Flags) (idx : Label → Nat) : Prop :=
  ∀ s u, Agree (L o) s u → ∀ e' t', Win new u e' t' →
    ∃ e t, Win old s e t ∧ exitPos o old.length idx e = exitPos o old.length idx e' ∧
      Agree (L (exitPos o old.length idx e)) t t'

/-! ## Windows -/

theorem win_nil {s : MachineData} {e : Exit} {t : MachineData} :
    Win [] s e t ↔ e = .fall ∧ t = s := by
  constructor
  · rintro ⟨⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .nil _

theorem win_one {i : RInstr} {s : MachineData} {e : Exit} {t : MachineData} :
    Win [.run i] s e t ↔ e = .fall ∧ ∃ x, t = i.run s x := by
  constructor
  · rintro (_ | ⟨x, h⟩)
    obtain ⟨rfl, rfl⟩ := win_nil.mp h
    exact ⟨rfl, x, rfl⟩
  · rintro ⟨rfl, x, rfl⟩; exact .run x (.nil _)

theorem win_two {i j : RInstr} {s : MachineData} {e : Exit} {t : MachineData} :
    Win [.run i, .run j] s e t ↔ e = .fall ∧ ∃ x y, t = j.run (i.run s x) y := by
  constructor
  · rintro (_ | ⟨x, h⟩)
    obtain ⟨rfl, y, rfl⟩ := win_one.mp h
    exact ⟨rfl, x, y, rfl⟩
  · rintro ⟨rfl, x, y, rfl⟩; exact .run x (.run y (.nil _))

/-! ## Register and bit-vector facts -/

-- These three are `LeanX86Asm.Regs` lemmas (`LeanX86Asm.Step`), repeated here so that the pass
-- does not import the builtins (and their assembler syntax).
theorem get64_set64_self (r : Reg64s) (x : Reg64) (v : BitVec 64) :
    (r.set64 x v).get64 x = v := by
  cases x <;> rfl

theorem get64_set64_ne (r : Reg64s) {x y : Reg64} (v : BitVec 64) (h : y ≠ x) :
    (r.set64 x v).get64 y = r.get64 y := by
  cases x <;> cases y <;> first | exact absurd rfl h | rfl

theorem get_low (r : Reg64s) (x : Reg64) (w : Width) :
    r.get (.low x w) = (r.get64 x).setWidth w.bits := by
  simp only [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop]
  ext i hi
  simp

theorem set64_set64 (r : Reg64s) (x : Reg64) (v v' : BitVec 64) :
    (r.set64 x v).set64 x v' = r.set64 x v' := by
  cases x <;> rfl

theorem set64_get64 (r : Reg64s) (x : Reg64) : r.set64 x (r.get64 x) = r := by
  cases x <;> rfl

theorem take_self {n : Nat} (x : BitVec n) : x.take n = x := by
  simp [BitVec.take]

theorem ofInt_add_toInt (x y : BitVec 64) : BitVec.ofInt 64 (x.toInt + y.toInt) = x + y := by
  rw [BitVec.ofInt_add]; simp

theorem ofInt_lea (x y : BitVec 64) (m : Nat) :
    BitVec.ofInt 64 (x.toInt + y.toInt * (m : Int) + (0 : Int64).toInt) =
      x + y * BitVec.ofNat 64 m := by
  rw [show (0 : Int64).toInt = 0 from rfl, Int.add_zero, BitVec.ofInt_add, BitVec.ofInt_mul]; simp

theorem trunc_one (w : Width) : (1 : Int64).toBitVec.truncate w.bits = 1#w.bits := by
  cases w <;> rfl
theorem trunc_neg_one (w : Width) : (-1 : Int64).toBitVec.truncate w.bits = -1#w.bits := by
  cases w <;> rfl
theorem take4_one (w : Width) : (BitVec.take (1#w.bits) 4).toNat = 1 := by cases w <;> rfl
theorem signed_one (w : Width) : (1#w.bits).toInt = 1 := by cases w <;> rfl
theorem signed_neg_one (w : Width) : (-1#w.bits).toInt = -1 := by cases w <;> rfl
theorem neg_one_add {n : Nat} (a : BitVec n) : -1#n + a = a - 1#n := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_comm]
theorem sub_neg_one {n : Nat} (a : BitVec n) : a - -1#n = a + 1#n := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]

/-! ## The rules, one by one -/

/-- Two states differing only in flags, which agree on `L`. -/
theorem agree_of_eq {L : Flags} {t t' : MachineData} (h : t' = { t with status := t'.status })
    (hf : FlagsAgree L t.status t'.status) : Agree L t t' := ⟨h, hf⟩

theorem movZero_eq (r : Reg64) (w : Width) (hw : w = .W32 ∨ w = .W64) (s : MachineData)
    (x y : StatusFlags) :
    let t' := (RInstr.alu .xor .W32 (.low r .W32) (.reg (.low r .W32))).run s y
    t' = { (RInstr.mov w (.low r w) (.imm 0)).run s x with status := t'.status } := by
  rcases hw with rfl | rfl <;> simp [RInstr.run, MachineData.setReg, Src.val, Reg64s.set]

theorem cmpZero_eq {w : Width} (d : Reg w) (s : MachineData) (x y : StatusFlags) :
    let t := (RInstr.alu .cmp w d (.imm 0)).run s x
    let t' := (RInstr.alu .test w d (.reg d)).run s y
    t' = { t with status := t'.status } ∧ t.status.cf = t'.status.cf ∧
      t.status.pf = t'.status.pf ∧ t.status.zf = t'.status.zf ∧ t.status.sf = t'.status.sf ∧
      t.status.of = t'.status.of := by
  simp [RInstr.run, subFlags, logicFlags, StatusFlags.from_result, Src.val, BitVec.unsigned,
    BitVec.signed]

theorem addOne_eq {w : Width} (d : Reg w) (s : MachineData) (x y : StatusFlags) :
    let t := (RInstr.alu .add w d (.imm 1)).run s x
    let t' := (RInstr.inc w d).run s y
    t' = { t with status := t'.status } ∧ t.status.af = t'.status.af ∧
      t.status.pf = t'.status.pf ∧ t.status.zf = t'.status.zf ∧ t.status.sf = t'.status.sf ∧
      t.status.of = t'.status.of := by
  simp only [RInstr.run, addFlags, StatusFlags.from_result, Src.val, BitVec.unsigned,
    BitVec.signed, MachineData.setReg, trunc_one, BitVec.add_comm (1#w.bits), take4_one, signed_one,
    Int.add_comm (1 : Int)]
  simp [Int.add_comm]

theorem subOne_eq {w : Width} (d : Reg w) (s : MachineData) (x y : StatusFlags) :
    let t := (RInstr.alu .sub w d (.imm 1)).run s x
    let t' := (RInstr.dec w d).run s y
    t' = { t with status := t'.status } ∧ t.status.af = t'.status.af ∧
      t.status.pf = t'.status.pf ∧ t.status.zf = t'.status.zf ∧ t.status.sf = t'.status.sf ∧
      t.status.of = t'.status.of := by
  simp only [RInstr.run, subFlags, StatusFlags.from_result, Src.val, BitVec.unsigned,
    BitVec.signed, MachineData.setReg, trunc_one, take4_one, signed_one]
  simp

theorem addNegOne_eq {w : Width} (d : Reg w) (s : MachineData) (x y : StatusFlags) :
    let t := (RInstr.alu .add w d (.imm (-1))).run s x
    let t' := (RInstr.dec w d).run s y
    t' = { t with status := t'.status } ∧
      t.status.pf = t'.status.pf ∧ t.status.zf = t'.status.zf ∧ t.status.sf = t'.status.sf ∧
      t.status.of = t'.status.of := by
  simp only [RInstr.run, addFlags, StatusFlags.from_result, Src.val, BitVec.unsigned,
    BitVec.signed, MachineData.setReg, trunc_neg_one, neg_one_add, signed_neg_one]
  simp [Int.add_comm (-1 : Int), Int.sub_eq_add_neg]

theorem subNegOne_eq {w : Width} (d : Reg w) (s : MachineData) (x y : StatusFlags) :
    let t := (RInstr.alu .sub w d (.imm (-1))).run s x
    let t' := (RInstr.inc w d).run s y
    t' = { t with status := t'.status } ∧
      t.status.pf = t'.status.pf ∧ t.status.zf = t'.status.zf ∧ t.status.sf = t'.status.sf ∧
      t.status.of = t'.status.of := by
  simp only [RInstr.run, subFlags, StatusFlags.from_result, Src.val, BitVec.unsigned,
    BitVec.signed, MachineData.setReg, trunc_neg_one, sub_neg_one, signed_neg_one]
  simp [Int.sub_eq_add_neg]

theorem leaAdd_eq (d a b : Reg64) (hdb : d ≠ b) (s : MachineData) (x y z : StatusFlags) :
    let t := (RInstr.alu .add .W64 (.low d .W64) (.reg (.low b .W64))).run
      ((RInstr.mov .W64 (.low d .W64) (.reg (.low a .W64))).run s x) y
    let t' := (RInstr.lea .W64 (.low d .W64) a (some (b, .W8)) 0).run s z
    t' = { t with status := t'.status } := by
  simp only [RInstr.run, MachineData.setReg, Src.val, leaValue, AddrExpr.interp, leaAddr,
    BitVec.toAddressSize, ConstExpr.interp!, get_low, Reg64s.set, get64_set64_self,
    get64_set64_ne _ _ (Ne.symm hdb), set64_set64, take_self, BitVec.signed]
  simp [ofInt_add_toInt]
  rw [BitVec.add_comm]

theorem leaAdd_eq' (d a b : Reg64) (hdb : d ≠ b) (s : MachineData) (x y z : StatusFlags) :
    let t := (RInstr.alu .add .W64 (.low d .W64) (.reg (.low b .W64))).run
      ((RInstr.mov .W64 (.low d .W64) (.reg (.low a .W64))).run s x) y
    let t' := (RInstr.lea .W64 (.low d .W64) b (some (a, .W8)) 0).run s z
    t' = { t with status := t'.status } := by
  simp only [RInstr.run, MachineData.setReg, Src.val, leaValue, AddrExpr.interp, leaAddr,
    BitVec.toAddressSize, ConstExpr.interp!, get_low, Reg64s.set, get64_set64_self,
    get64_set64_ne _ _ (Ne.symm hdb), set64_set64, take_self, BitVec.signed]
  simp [ofInt_add_toInt]

theorem leaImm_eq (d a : Reg64) (k : Int64) (s : MachineData) (x y z : StatusFlags) :
    let t := (RInstr.alu .add .W64 (.low d .W64) (.imm k)).run
      ((RInstr.mov .W64 (.low d .W64) (.reg (.low a .W64))).run s x) y
    let t' := (RInstr.lea .W64 (.low d .W64) a none k).run s z
    t' = { t with status := t'.status } := by
  simp only [RInstr.run, MachineData.setReg, Src.val, leaValue, AddrExpr.interp, leaAddr,
    BitVec.toAddressSize, ConstExpr.interp!, get_low, Reg64s.set, get64_set64_self,
    set64_set64, take_self, BitVec.signed]
  simp only [Option.map_none, Int.add_zero, ← Int64.toInt_toBitVec, ofInt_add_toInt]
  simp [BitVec.add_comm]

theorem mul_two_pow (d : BitVec 64) (n : Nat) : d * BitVec.ofNat 64 (2 ^ n) = d <<< n := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_twoPow, Nat.testBit_two_pow]
  simp [hi, eq_comm]
  omega

theorem shiftScale_spec {k : Int64} {sc : Width} (h : shiftScale k = some sc) :
    ∃ n, shiftCount .W64 k = n ∧ n ≠ 0 ∧ sc.bytes = 2 ^ n := by
  simp only [shiftScale] at h
  split at h
  · cases h; rename_i hk; rw [eq_of_beq hk]; exact ⟨1, rfl, by decide, rfl⟩
  split at h
  · cases h; rename_i hk; rw [eq_of_beq hk]; exact ⟨2, rfl, by decide, rfl⟩
  split at h
  · cases h; rename_i hk; rw [eq_of_beq hk]; exact ⟨3, rfl, by decide, rfl⟩
  cases h

theorem leaScaled_eq (d b : Reg64) (hdb : d ≠ b) {k : Int64} {sc : Width}
    (hk : shiftScale k = some sc) (s : MachineData) (x y z : StatusFlags) :
    let t := (RInstr.alu .add .W64 (.low d .W64) (.reg (.low b .W64))).run
      ((RInstr.shl .W64 (.low d .W64) k).run s x) y
    let t' := (RInstr.lea .W64 (.low d .W64) b (some (d, sc)) 0).run s z
    t' = { t with status := t'.status } := by
  obtain ⟨n, hn, hn0, hsc⟩ := shiftScale_spec hk
  simp only [RInstr.run, hn, MachineData.setReg, Src.val, leaValue, AddrExpr.interp, leaAddr,
    BitVec.toAddressSize, ConstExpr.interp!, get_low, Reg64s.set, get64_set64_self,
    get64_set64_ne _ _ (Ne.symm hdb), set64_set64, take_self, BitVec.signed, hsc]
  simp only [beq_iff_eq, hn0, ite_false, Option.map_some]
  simp only [Width.bits, get64_set64_self, get64_set64_ne _ _ (Ne.symm hdb), set64_set64,
    BitVec.setWidth_eq, ofInt_lea, hsc, mul_two_pow]

theorem setWidth32_add (x y : BitVec 64) :
    (x + y).setWidth 32 = x.setWidth 32 + y.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, Nat.mod_mod_of_dvd, Nat.add_mod]

theorem setWidth32_mul (x y : BitVec 64) :
    (x * y).setWidth 32 = x.setWidth 32 * y.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_mul, Nat.mod_mod_of_dvd, Nat.mul_mod]

theorem leaAdd32_eq (d a b : Reg64) (hdb : d ≠ b) (s : MachineData) (x y z : StatusFlags) :
    let t := (RInstr.alu .add .W32 (.low d .W32) (.reg (.low b .W32))).run
      ((RInstr.mov .W32 (.low d .W32) (.reg (.low a .W32))).run s x) y
    let t' := (RInstr.lea .W32 (.low d .W32) a (some (b, .W8)) 0).run s z
    t' = { t with status := t'.status } := by
  simp only [RInstr.run, MachineData.setReg, Src.val, leaValue, AddrExpr.interp, leaAddr,
    BitVec.toAddressSize, ConstExpr.interp!, get_low, Reg64s.set, get64_set64_self,
    get64_set64_ne _ _ (Ne.symm hdb), set64_set64, take_self, BitVec.signed]
  simp [ofInt_add_toInt, setWidth32_add]
  rw [BitVec.add_comm]

theorem leaAdd32_eq' (d a b : Reg64) (hdb : d ≠ b) (s : MachineData) (x y z : StatusFlags) :
    let t := (RInstr.alu .add .W32 (.low d .W32) (.reg (.low b .W32))).run
      ((RInstr.mov .W32 (.low d .W32) (.reg (.low a .W32))).run s x) y
    let t' := (RInstr.lea .W32 (.low d .W32) b (some (a, .W8)) 0).run s z
    t' = { t with status := t'.status } := by
  simp only [RInstr.run, MachineData.setReg, Src.val, leaValue, AddrExpr.interp, leaAddr,
    BitVec.toAddressSize, ConstExpr.interp!, get_low, Reg64s.set, get64_set64_self,
    get64_set64_ne _ _ (Ne.symm hdb), set64_set64, take_self, BitVec.signed]
  simp [ofInt_add_toInt, setWidth32_add]

theorem leaImm32_eq (d a : Reg64) (k : Int64) (s : MachineData) (x y z : StatusFlags) :
    let t := (RInstr.alu .add .W32 (.low d .W32) (.imm k)).run
      ((RInstr.mov .W32 (.low d .W32) (.reg (.low a .W32))).run s x) y
    let t' := (RInstr.lea .W32 (.low d .W32) a none k).run s z
    t' = { t with status := t'.status } := by
  simp only [RInstr.run, MachineData.setReg, Src.val, leaValue, AddrExpr.interp, leaAddr,
    BitVec.toAddressSize, ConstExpr.interp!, get_low, Reg64s.set, get64_set64_self,
    set64_set64, take_self, BitVec.signed]
  simp only [Option.map_none, Int.add_zero, ← Int64.toInt_toBitVec, ofInt_add_toInt]
  simp [BitVec.add_comm, setWidth32_add]
  done

theorem shiftScale_spec32 {k : Int64} {sc : Width} (h : shiftScale k = some sc) :
    ∃ n, shiftCount .W32 k = n ∧ n ≠ 0 ∧ sc.bytes = 2 ^ n := by
  simp only [shiftScale] at h
  split at h
  · cases h; rename_i hk; rw [eq_of_beq hk]; exact ⟨1, rfl, by decide, rfl⟩
  split at h
  · cases h; rename_i hk; rw [eq_of_beq hk]; exact ⟨2, rfl, by decide, rfl⟩
  split at h
  · cases h; rename_i hk; rw [eq_of_beq hk]; exact ⟨3, rfl, by decide, rfl⟩
  cases h

theorem setWidth32_shl (d : BitVec 64) (n : Nat) :
    (d <<< n).setWidth 32 = (d.setWidth 32) <<< n := by
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getElem_shiftLeft]
  by_cases h : i < n <;> simp [h]
  omega

theorem setWidth32_zext (v : BitVec 32) : (v.zeroExtend 64).setWidth 32 = v := by
  ext i hi
  simp

theorem leaScaled32_eq (d b : Reg64) (hdb : d ≠ b) {k : Int64} {sc : Width}
    (hk : shiftScale k = some sc) (s : MachineData) (x y z : StatusFlags) :
    let t := (RInstr.alu .add .W32 (.low d .W32) (.reg (.low b .W32))).run
      ((RInstr.shl .W32 (.low d .W32) k).run s x) y
    let t' := (RInstr.lea .W32 (.low d .W32) b (some (d, sc)) 0).run s z
    t' = { t with status := t'.status } := by
  obtain ⟨n, hn, hn0, hsc⟩ := shiftScale_spec32 hk
  simp only [RInstr.run, hn, MachineData.setReg, Src.val, leaValue, AddrExpr.interp, leaAddr,
    BitVec.toAddressSize, ConstExpr.interp!, get_low, Reg64s.set, take_self, BitVec.signed]
  simp only [beq_iff_eq, hn0, ite_false, Option.map_some]
  simp only [Width.bits, get64_set64_self, get64_set64_ne _ _ (Ne.symm hdb), set64_set64,
    ofInt_lea, hsc, mul_two_pow]
  simp [setWidth32_add, setWidth32_shl, setWidth32_zext]

theorem movSelf_eq {i : RInstr} (h : isMovSelf i = true) (s : MachineData) (x : StatusFlags) :
    i.run s x = s := by
  unfold isMovSelf at h
  split at h
  · rename_i r r'
    rw [of_decide_eq_true h]
    simp [RInstr.run, MachineData.setReg, Src.val, Reg64s.set, get_low, set64_get64]
  · cases h

theorem movSelf_writes {i : RInstr} (h : isMovSelf i = true) : i.writes = .none := by
  unfold isMovSelf at h
  split at h
  · rfl
  · cases h

theorem write32_eq {i : RInstr} {r : Reg64} (h : write32 i = some r) (s : MachineData)
    (x : StatusFlags) : ∃ (t : MachineData) (v : BitVec 32), i.run s x = t.setReg (.low r .W32) v := by
  unfold write32 at h
  split at h <;> (try cases h) <;>
    first
    | exact ⟨_, _, rfl⟩
    | (simp only [RInstr.run]; split <;> exact ⟨_, _, rfl⟩)

theorem movl_after {r : Reg64} {j : RInstr} (hj : isMovl r j = true) (t : MachineData)
    (v : BitVec 32) (y : StatusFlags) :
    j.run (t.setReg (.low r .W32) v) y = t.setReg (.low r .W32) v := by
  unfold isMovl at hj
  split at hj
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    simp [RInstr.run, MachineData.setReg, Src.val, Reg64s.set, get_low, set64_set64,
      get64_set64_self]
  · cases hj

theorem movl_writes {r : Reg64} {j : RInstr} (hj : isMovl r j = true) : j.writes = .none := by
  unfold isMovl at hj
  split at hj
  · rfl
  · cases hj

/-! ## Soundness -/

section Sound

variable {o : Nat} {L : Nat → Flags} {idx : Label → Nat}

/-- A one-instruction window into a one-instruction window, when the new instruction run from the
old state agrees with the old one on the flags live after the window, and its own footprint is
covered. -/
theorem sound_run_run {i i' : RInstr}
    (hfoot : (L (o + 1) \ i'.writes).sub (L o) = true)
    (heq : ∀ s x, ∃ x', Agree (L (o + 1)) (i.run s x') (i'.run s x)) :
    WinSound [.run i] [.run i'] o L idx := by
  intro s u hsu e' t' hw'
  obtain ⟨rfl, x, rfl⟩ := win_one.mp hw'
  obtain ⟨x', hx⟩ := heq s x
  exact ⟨.fall, _, .run x' (.nil _), rfl, hx.trans (Agree.run hfoot hsu x)⟩

theorem writes_sub_all (i : RInstr) (hw : i.writes = .all) (A B : Flags) :
    (A \ i.writes).sub B = true := by
  rw [hw, Flags.sdiff_all]; exact Flags.none_sub _

private theorem flags_agree_of {L : Flags} {a b : StatusFlags}
    (hc : L.cf → a.cf = b.cf) (hp : L.pf → a.pf = b.pf) (ha : L.af → a.af = b.af)
    (hz : L.zf → a.zf = b.zf) (hs : L.sf → a.sf = b.sf) (ho : L.of → a.of = b.of) :
    FlagsAgree L a b := ⟨hc, hp, ha, hz, hs, ho⟩

theorem rewrite1_sound {cfg : Config} {i : RInstr} {new : List Kind}
    (h : rewrite1 cfg i (L (o + 1)) = some new)
    (hl : (L (o + 1) \ i.writes).sub (L o) = true) :
    WinSound [.run i] new o L idx := by
  unfold rewrite1 at h
  split at h
  · -- movZero, 32 bits
    rename_i r n
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    split at h
    · rename_i hc; obtain ⟨rfl, ho⟩ := hc; cases h
      refine sound_run_run (writes_sub_all _ rfl _ _) fun s x => ⟨x, ?_⟩
      rw [ho]; exact ⟨movZero_eq r .W32 (.inl rfl) s x x, FlagsAgree.none _ _⟩
    · cases h
  · -- movZero, 64 bits
    rename_i r n
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    split at h
    · rename_i hc; obtain ⟨rfl, ho⟩ := hc; cases h
      refine sound_run_run (writes_sub_all _ rfl _ _) fun s x => ⟨x, ?_⟩
      rw [ho]; exact ⟨movZero_eq r .W64 (.inr rfl) s x x, FlagsAgree.none _ _⟩
    · cases h
  · -- cmpZero
    rename_i w d n
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      obtain ⟨rfl, haf⟩ := hc; cases h
      refine sound_run_run (writes_sub_all _ rfl _ _) fun s x => ⟨x, ?_⟩
      obtain ⟨he, h1, h2, h4, h5, h6⟩ := cmpZero_eq d s x x
      exact ⟨he, flags_agree_of (fun _ => h1) (fun _ => h2) (fun h => by simp_all) (fun _ => h4)
        (fun _ => h5) (fun _ => h6)⟩
    · cases h
  · -- add ±1
    rename_i w d n
    split at h
    · cases h
    rename_i hsz
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hsz
    have hcf : (L (o + 1)).cf = false := by simpa using hsz.2
    split at h
    · rename_i hn; rw [eq_of_beq hn]; cases h
      refine sound_run_run ?_ fun s x => ⟨x, ?_⟩
      · simp [Flags.sub_iff, SDiff.sdiff, RInstr.writes, Flags.all, hcf]
      · obtain ⟨he, h1, h2, h4, h5, h6⟩ := addOne_eq d s x x
        exact ⟨he, flags_agree_of (fun h => by simp_all) (fun _ => h2) (fun _ => h1)
          (fun _ => h4) (fun _ => h5) (fun _ => h6)⟩
    split at h
    · rename_i hn
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hn
      obtain ⟨rfl, haf⟩ := hn; cases h
      refine sound_run_run ?_ fun s x => ⟨x, ?_⟩
      · simp [Flags.sub_iff, SDiff.sdiff, RInstr.writes, Flags.all, hcf]
      · obtain ⟨he, h2, h4, h5, h6⟩ := addNegOne_eq d s x x
        exact ⟨he, flags_agree_of (fun h => by simp_all) (fun _ => h2) (fun h => by simp_all)
          (fun _ => h4) (fun _ => h5) (fun _ => h6)⟩
    · cases h
  · -- sub ±1
    rename_i w d n
    split at h
    · cases h
    rename_i hsz
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hsz
    have hcf : (L (o + 1)).cf = false := by simpa using hsz.2
    split at h
    · rename_i hn; rw [eq_of_beq hn]; cases h
      refine sound_run_run ?_ fun s x => ⟨x, ?_⟩
      · simp [Flags.sub_iff, SDiff.sdiff, RInstr.writes, Flags.all, hcf]
      · obtain ⟨he, h1, h2, h4, h5, h6⟩ := subOne_eq d s x x
        exact ⟨he, flags_agree_of (fun h => by simp_all) (fun _ => h2) (fun _ => h1)
          (fun _ => h4) (fun _ => h5) (fun _ => h6)⟩
    split at h
    · rename_i hn
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hn
      obtain ⟨rfl, haf⟩ := hn; cases h
      refine sound_run_run ?_ fun s x => ⟨x, ?_⟩
      · simp [Flags.sub_iff, SDiff.sdiff, RInstr.writes, Flags.all, hcf]
      · obtain ⟨he, h2, h4, h5, h6⟩ := subNegOne_eq d s x x
        exact ⟨he, flags_agree_of (fun h => by simp_all) (fun _ => h2) (fun h => by simp_all)
          (fun _ => h4) (fun _ => h5) (fun _ => h6)⟩
    · cases h
  · -- movSelf
    split at h
    · rename_i hm; cases h
      intro s u hsu e' t' hw'
      obtain ⟨rfl, rfl⟩ := win_nil.mp hw'
      refine ⟨.fall, s, .run ⟨false, false, false, false, false, false⟩ (by
        rw [movSelf_eq hm]; exact .nil _), rfl, hsu.mono ?_⟩
      rw [movSelf_writes hm, Flags.sdiff_none] at hl; exact hl
    · cases h

theorem rewrite2_sound {i j : RInstr} {new : List Kind}
    (h : rewrite2 i j (L (o + 2)) = some new)
    (hl0 : (L (o + 1) \ i.writes).sub (L o) = true)
    (hl1 : (L (o + 2) \ j.writes).sub (L (o + 1)) = true) :
    WinSound [.run i, .run j] new o L idx := by
  -- the windows replaced by a `lea` need every flag dead: then a `lea` from the new state
  -- matches the pair from the old state
  have lea_sound : ∀ {i' : RInstr}, L (o + 2) = .none → i'.writes = .none →
      (∀ s x y z, i'.run s z = { j.run (i.run s x) y with status := (i'.run s z).status }) →
      WinSound [.run i, .run j] [.run i'] o L idx := by
    intro i' hout hw hrun s u hsu e' t' hw'
    obtain ⟨rfl, z, rfl⟩ := win_one.mp hw'
    let x : StatusFlags := ⟨false, false, false, false, false, false⟩
    refine ⟨.fall, _, win_two.mpr ⟨rfl, x, x, rfl⟩, rfl, ?_⟩
    have hfoot : (L (o + 2) \ i'.writes).sub (L o) = true := by
      rw [hout]; exact Flags.none_sub _
    refine (agree_of_eq (hrun s x x z) ?_).trans (Agree.run hfoot hsu z)
    rw [show exitPos o [Kind.run i, Kind.run j].length idx .fall = o + 2 from rfl, hout]
    exact FlagsAgree.none _ _
  unfold rewrite2 at h
  split at h
  · -- leaAdd
    rename_i d a d' b
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hc
      obtain ⟨⟨rfl, hdb⟩, hout⟩ := hc
      split at h
      · cases h; exact lea_sound hout rfl fun s x y z => leaAdd_eq d a b hdb s x y z
      split at h
      · cases h; exact lea_sound hout rfl fun s x y z => leaAdd_eq' d a b hdb s x y z
      · cases h
    · cases h
  · -- leaImm
    rename_i d a d' k
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨rfl, hout⟩, _⟩ := hc
      cases h; exact lea_sound hout rfl fun s x y z => leaImm_eq d a k s x y z
    · cases h
  · -- leaScaled
    rename_i d k d' b
    split at h
    · rename_i sc hsc
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hc
        obtain ⟨⟨⟨rfl, hdb⟩, _⟩, hout⟩ := hc
        cases h; exact lea_sound hout rfl fun s x y z => leaScaled_eq d b hdb hsc s x y z
      · cases h
    · cases h
  · -- leaAdd, 32 bits
    rename_i d a d' b
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hc
      obtain ⟨⟨rfl, hdb⟩, hout⟩ := hc
      split at h
      · cases h; exact lea_sound hout rfl fun s x y z => leaAdd32_eq d a b hdb s x y z
      split at h
      · cases h; exact lea_sound hout rfl fun s x y z => leaAdd32_eq' d a b hdb s x y z
      · cases h
    · cases h
  · -- leaImm, 32 bits
    rename_i d a d' k
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨rfl, hout⟩, _⟩ := hc
      cases h; exact lea_sound hout rfl fun s x y z => leaImm32_eq d a k s x y z
    · cases h
  · -- leaScaled, 32 bits
    rename_i d k d' b
    split at h
    · rename_i sc hsc
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hc
        obtain ⟨⟨⟨rfl, hdb⟩, _⟩, hout⟩ := hc
        cases h; exact lea_sound hout rfl fun s x y z => leaScaled32_eq d b hdb hsc s x y z
      · cases h
    · cases h
  · -- movZext
    split at h
    · rename_i r hr
      split at h
      · rename_i hm; cases h
        intro s u hsu e' t' hw'
        obtain ⟨rfl, x, rfl⟩ := win_one.mp hw'
        refine ⟨.fall, _, win_two.mpr ⟨rfl, x, x, rfl⟩, rfl, ?_⟩
        obtain ⟨t, v, htv⟩ := write32_eq hr s x
        rw [htv, movl_after hm, ← htv]
        rw [movl_writes hm, Flags.sdiff_none] at hl1
        exact (Agree.run hl0 hsu x).mono hl1
      · cases h
    · cases h

theorem jmpNext_sound {l : Label} (hidx : idx l = o + 1)
    (hl : (L (idx l)).sub (L o) = true) : WinSound [.jmp l] [] o L idx := by
  intro s u hsu e' t' hw'
  obtain ⟨rfl, rfl⟩ := win_nil.mp hw'
  exact ⟨.jump l, s, .jmp, hidx, hsu.mono hl⟩

theorem jccJmp_sound {cc : CondCode} {l₁ l₂ : Label} (hidx : idx l₁ = o + 2)
    (hl0 : (Flags.ofCond cc ∪ L (o + 1) ∪ L (idx l₁)).sub (L o) = true)
    (hl1 : (L (idx l₂)).sub (L (o + 1)) = true) :
    WinSound [.jcc cc l₁, .jmp l₂] [.jcc (invert cc) l₂] o L idx := by
  simp only [Flags.union_sub] at hl0
  obtain ⟨⟨hcc, h1⟩, h2⟩ := hl0
  intro s u hsu e' t' hw'
  have hc : cc.interp s.status = cc.interp u.status := (hsu.2.mono hcc).cond
  cases hw' with
  | jccTaken ht =>
    rw [invert_interp, Bool.not_eq_true'] at ht
    exact ⟨.jump l₂, s, .jccFall (hc.trans ht) .jmp, rfl, hsu.mono (Flags.sub_trans hl1 h1)⟩
  | jccFall hf hw =>
    obtain ⟨rfl, rfl⟩ := win_nil.mp hw
    rw [invert_interp, Bool.not_eq_false'] at hf
    exact ⟨.jump l₁, s, .jccTaken (hc.trans hf), hidx, hsu.mono h2⟩

end Sound

/-- The liveness constraints of a window at index `o`. -/
def WindowLive (old : List Kind) (o : Nat) (L : Nat → Flags) (idx : Label → Nat) : Prop :=
  ∀ i (h : i < old.length), KindLive old[i] (L (o + i)) (L (o + i + 1)) (fun l => L (idx l)) = true

/-- **Every rule is sound**: under the liveness constraints of the original window (checked by
`Plan.ok`), and when a label after the window (`next`) is at the index after it, the rewrite is a
`WinSound` refinement. -/
theorem rewrite_sound {cfg : Config} {old new : List Kind} {next : Option Directive} {o : Nat}
    {L : Nat → Flags} {idx : Label → Nat}
    (h : rewrite cfg old (L (o + old.length)) next = some new)
    (hlive : WindowLive old o L idx)
    (hnext : ∀ l, next = some (.label l) → idx l = o + old.length) :
    WinSound old new o L idx := by
  unfold rewrite at h
  split at h
  · have := hlive 0 (by simp)
    simp only [KindLive, List.getElem_cons_zero, Nat.add_zero] at this
    exact rewrite1_sound h this
  · have h0 := hlive 0 (by simp)
    have h1 := hlive 1 (by simp)
    simp only [KindLive, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1
    exact rewrite2_sound h h0 h1
  · rename_i l
    split at h
    · rename_i hn; cases h
      have h0 := hlive 0 (by simp)
      simp only [KindLive, List.getElem_cons_zero, Nat.add_zero] at h0
      exact jmpNext_sound (hnext l (of_decide_eq_true hn)) h0
    · cases h
  · rename_i cc l₁ l₂
    split at h
    · rename_i hn; cases h
      have h0 := hlive 0 (by simp)
      have h1 := hlive 1 (by simp)
      simp only [KindLive, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1
      exact jccJmp_sound (hnext l₁ (of_decide_eq_true hn)) h0 h1
    · cases h
  · cases h

end LeanX86Asm.Peephole
