/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.AArch64.OmniSemantics
public import Kraken.AArch64.Sep
public import AArch64Asm.StepLemmas

/-!
# Stepping AArch64 instructions with symbolic registers and offsets

Kraken's `kstep` unfolds `Reg64s.getXReg`/`setXReg` into a 31-way `match` when the register is a
variable, and cannot branch to a label held in a variable (`docs/KRAKEN.md`, gaps A1 and L2). The
lemmas here step one instruction at index `k` of any program, linked against any resolver `R`,
for any registers (general-purpose, `xzr` or `sp` where the form allows them), any width (W or X)
and any immediate or offset, and describe the next state with Kraken's operand writes, which the
`@[simp]` laws of `AArch64Asm.StepLemmas` turn into `setXReg` of a zero-extended value
(`setRegOrZr_low_reg`). Each is proved once from Kraken's `step_at_withResolver`.

**Two layers.** The semantics of each form is an `Interp.*` lemma: an equation for
`Effects.All` of the directive's `Directive.interp`, at every `Labels`, resolver, address range and
pair of continuations, so it does not mention a program or a step relation and serves every
machine built on Kraken's `step1` (the aligned one of `AArch64Asm.Aligned` too). The `Step.*`
lemma of the same name is that equation at index `k` of a program (`Step.next`, `Step.jump`): it
reduces a run from `addrOf k` to a run from the next state, in continuation style, so lemmas
chain with `refine Step.add_imm hk ?_`.

**The forms** (the integer forms the milestone 19 blocks and the frame proofs use):
* data processing: `add`/`sub` with an immediate (either shift) or an extended or shifted
  register, `orr`/`and` with an immediate or a shifted register, `movz`/`movk`/`movn`, `clz`,
  `rbit`, `rev`, `rev16`, `csel`; `subs` and `cmp` (immediate and shifted register) with the
  flags they set (`subs_c`: the carry is the unsigned `b ≤ a` that `b.hs` tests); `ubfm` and
  its `lsl` alias (`evalUBFM_lsl`);
* loads and stores at 1, 2, 4 and 8 bytes, with an immediate offset, pre- or post-index
  (`ldr`, `str` and the B/H forms) or unscaled (`ldur`, `stur` and the B/H forms), through any
  base, `sp` included; `ldrsw` with a register offset; `ldp`/`stp` with an offset, pre- or
  post-index;
* branches: `b`, `b.cond`, `cbz`, `cbnz` (to any target expression, a label included), `br`,
  and the label a branch lands on (`Step.label`);
  and `brk`, whose effect is Kraken's `.breakpoint`, for which no step exists (`Step.brk_stuck`,
  `Step.eventually_of_brk`).

**Memory.** A load takes the bytes it reads framed off (`s.dmem =⋆ Eq (bs.At a) ⋆ Rest`, the
premise of Kraken's `load_sep`) and gives `BitVec.ofInt` of `Int.ofBytes bs`; a store takes the
bytes it overwrites framed off and gives Kraken's `Mem.storeInt`, whose separation form is
Kraken's `Mem.storeInt_sep` (`Interp.storeInt_sep₂` for a pair). Every access through `sp` takes
`SpAligned s`: Kraken checks `sp`'s alignment first (`checkSPAlignment`, gap A2), and with it
the check passes (`Interp.checkSPAlignment_ok`).

**Addresses.** An immediate-offset access at base `b` and offset `c` reads
`getRegOrSp64 b + c.toBitVec` (Kraken computes `BitVec.ofInt 64 (b.signed + c.toInt)`, the same
64-bit sum: `ofInt_signed_add`); a post-indexed one reads the base itself, and the writeback
sets the base to the sum (`immAddr`, `immWb`).

`Executable.withResolver p.toExecutable R` with `R` the executable's own resolver is Kraken's
plain `step1 p.toExecutable` (`step1_withResolver_resolver`), so the lemmas serve closed
fragments (`Verified`) and linked ones (`Linked`) alike.
-/

open Kraken (WellFormedLayout Labels label!)
open Kraken.AArch64
open Std.ExtHashMap

@[expose] public section

namespace AArch64Asm

/-! ## Values and addresses -/

/-- The value of an `add`/`sub` immediate `c`, shifted by 0 or 12, at width `w` (Kraken's
`ExtOrImmReg.interp` of `.imm`). -/
def immValue (w : RegWidth) (c : Int64) : ImmShift → BitVec w.bits
  | .S0 => BitVec.ofInt w.bits c.toInt
  | .S12 => BitVec.ofInt w.bits (c.toInt <<< 12)

@[simp] theorem immValue_S0 (w : RegWidth) (c : Int64) :
    immValue w c .S0 = BitVec.ofInt w.bits c.toInt := rfl

/-- The address an immediate-offset access reads: the base plus the offset, or (post-indexed)
the base itself. -/
def immAddr (regs : Reg64s) (b : XRegOrSp) (c : Int64) : Option Index → BitVec 64
  | some .Post => regs.getRegOrSp64 b
  | _ => regs.getRegOrSp64 b + c.toBitVec

/-- The registers after an immediate-offset access's writeback: unchanged without an index, the
base set to the base plus the offset with one. -/
def immWb (regs : Reg64s) (b : XRegOrSp) (c : Int64) : Option Index → Reg64s
  | none => regs
  | some _ => regs.setRegOrSp64 b (regs.getRegOrSp64 b + c.toBitVec)

@[simp] theorem immAddr_none (regs : Reg64s) (b : XRegOrSp) (c : Int64) :
    immAddr regs b c none = regs.getRegOrSp64 b + c.toBitVec := rfl

@[simp] theorem immAddr_post (regs : Reg64s) (b : XRegOrSp) (c : Int64) :
    immAddr regs b c (some .Post) = regs.getRegOrSp64 b := rfl

@[simp] theorem immAddr_pre (regs : Reg64s) (b : XRegOrSp) (c : Int64) :
    immAddr regs b c (some .Pre) = regs.getRegOrSp64 b + c.toBitVec := rfl

@[simp] theorem immWb_none (regs : Reg64s) (b : XRegOrSp) (c : Int64) :
    immWb regs b c none = regs := rfl

@[simp] theorem immWb_some (regs : Reg64s) (b : XRegOrSp) (c : Int64) (i : Index) :
    immWb regs b c (some i) = regs.setRegOrSp64 b (regs.getRegOrSp64 b + c.toBitVec) := rfl

/-- Kraken's `rev`: the bytes of the register reversed (at 32 bits, of the low word). -/
def revValue : (w : RegWidth) → BitVec w.bits → BitVec w.bits
  | .W32, v =>
    let step1 := ((v &&& 0x00FF00FF#32) <<< 8) ||| ((v &&& 0xFF00FF00#32) >>> 8)
    ((step1 &&& 0x0000FFFF#32) <<< 16) ||| ((step1 &&& 0xFFFF0000#32) >>> 16)
  | .W64, v =>
    let step1 := ((v &&& 0x00FF00FF00FF00FF#64) <<< 8) ||| ((v &&& 0xFF00FF00FF00FF00#64) >>> 8)
    let step2 := ((step1 &&& 0x0000FFFF0000FFFF#64) <<< 16) |||
      ((step1 &&& 0xFFFF0000FFFF0000#64) >>> 16)
    ((step2 &&& 0x00000000FFFFFFFF#64) <<< 32) ||| ((step2 &&& 0xFFFFFFFF00000000#64) >>> 32)

/-- Kraken's `rev16`: the two bytes of every 16-bit halfword swapped. -/
def rev16Value (w : RegWidth) (v : BitVec w.bits) : BitVec w.bits :=
  ((v &&& 0x00FF00FF00FF00FF#w.bits) <<< 8) ||| ((v &&& 0xFF00FF00FF00FF00#w.bits) >>> 8)

/-- The 64-bit sum Kraken computes for a base and a signed offset. -/
theorem ofInt_signed_add (x : BitVec 64) (n : Int) :
    BitVec.ofInt 64 (x.signed + n) = x + BitVec.ofInt 64 n := by
  rw [BitVec.ofInt_add]; simp [BitVec.signed]

/-- The same, as `simp` leaves `signed`. -/
theorem ofInt_toInt_add (x : BitVec 64) (n : Int) :
    BitVec.ofInt 64 (x.toInt + n) = x + BitVec.ofInt 64 n := by
  rw [BitVec.ofInt_add]; simp

/-- A register's 64 bits read back as a branch target (`br`, `blr`, `ret`). -/
theorem ofInt_signed (x : BitVec 64) : Int64.ofInt x.signed = Int64.ofBitVec x := by
  apply Int64.toBitVec_inj.mp
  simp [BitVec.signed]

/-- A branch to a label goes to its address. -/
@[simp] theorem evalBranchTarget_label {_ : Labels} {_ : SymbolResolver} (l : Kraken.Label)
    (q : Std.Rco Int64) : ConstExpr.evalBranchTarget (.label l) q = label! l := rfl

/-- `lsl #3`/`#2`/`#1`/`#0` of a 64-bit index register (`[Xn, Xm, lsl #s]`) is the index times
`2^s`. -/
@[simp] theorem apply_mem_extend_uxtx (v : BitVec 64) (a : MemExtendAmount) :
    v.apply_mem_extend ⟨.UXTX, a⟩ = (v.toNat : Int) * 2 ^ (match a with
      | .E0 => 0 | .E1 => 1 | .E2 => 2 | .E3 => 3) := by
  cases a <;> simp [BitVec.apply_mem_extend, BitVec.unsigned, Int.shiftLeft_eq]

/-- Kraken's carry after `subs` (`cmp`) is "no borrow": the unsigned `b ≤ a`, the condition
`hs` (`cs`) tests. -/
theorem subs_c {n : Nat} (a b : BitVec n) :
    (StatusFlags.subs (a - b) a b).c = decide (b.toNat ≤ a.toNat) := by
  simp only [StatusFlags.subs, StatusFlags.from_result, BitVec.unsigned, BitVec.toNat_sub]
  have := a.isLt; have := b.isLt
  by_cases hab : b.toNat ≤ a.toNat
  · have : (2 ^ n - b.toNat + a.toNat) % 2 ^ n = a.toNat - b.toNat := by
      rw [show 2 ^ n - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    simp [this, hab]; omega
  · have : (2 ^ n - b.toNat + a.toNat) % 2 ^ n = 2 ^ n - b.toNat + a.toNat :=
      Nat.mod_eq_of_lt (by omega)
    simp [this, hab]; omega

/-- Kraken's zero flag after `subs` (`cmp`): the operands are equal. -/
theorem subs_z {n : Nat} (a b : BitVec n) :
    (StatusFlags.subs (a - b) a b).z = decide (a = b) := by
  simp only [StatusFlags.subs, StatusFlags.from_result]
  by_cases h : a = b
  · simp [h]
  · have : a - b ≠ 0#n := fun h' => h (by
      have := congrArg (· + b) h'
      simpa [BitVec.sub_add_cancel] using this)
    simp [h, this]

/-- `b.hs` after `cmp a, b`: taken exactly when `b ≤ a` unsigned. -/
@[simp] theorem cs_subs {n : Nat} (a b : BitVec n) :
    CondCode.CS.interp (StatusFlags.subs (a - b) a b) = decide (b.toNat ≤ a.toNat) := by
  simp only [CondCode.interp, subs_c]

/-- `b.lo` after `cmp a, b`: taken exactly when `a < b` unsigned. -/
@[simp] theorem cc_subs {n : Nat} (a b : BitVec n) :
    CondCode.CC.interp (StatusFlags.subs (a - b) a b) = decide (a.toNat < b.toNat) := by
  simp only [CondCode.interp, subs_c]; by_cases h : b.toNat ≤ a.toNat <;> simp [h] <;> omega

/-- `(v.take len).zeroExtend m <<< n` is `v <<< n` when `len + n = m`: the bits `take` drops are
shifted out. -/
theorem take_setWidth_shiftLeft {m : Nat} (v : BitVec m) (n len : Nat) (h : len + n = m) :
    (v.take len).zeroExtend m <<< n = v <<< n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.take, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', BitVec.truncate_eq_setWidth]
  by_cases h1 : i < n
  · simp [h1, hi]
  · have h2 : i - n < m := by omega
    have h3 : i - n < len := by omega
    simp [h1, hi, h2, h3]

/-- **`lsl` by an immediate** is Kraken's `UBFM` with the alias's fields (`immr = (w - n) % w`,
`imms = w - 1 - n`, as Kraken's parser writes it): the left shift. -/
theorem evalUBFM_lsl (w : RegWidth) (v : BitVec w.bits) (n : Nat) (h : n < w.bits) :
    evalUBFM (w := w) v ((w.bits - n) % w.bits) (w.bits - 1 - n) = v <<< n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · cases w <;> simp [evalUBFM, BitVec.take]
  · have h1 : (w.bits - n) % w.bits = w.bits - n := Nat.mod_eq_of_lt (by omega)
    have h2 : (w.bits - 1 - n) % w.bits = w.bits - 1 - n := Nat.mod_eq_of_lt (by omega)
    have h3 : ¬ (w.bits - 1 - n ≥ w.bits - n) := by omega
    simp only [evalUBFM, h1, h2, h3, ↓reduceIte]
    rw [show w.bits - (w.bits - n) = n by omega]
    exact take_setWidth_shiftLeft v n _ (by omega)

/-! ## The semantics of each form -/

namespace Interp

variable {L : Labels} {R : SymbolResolver} {q : Std.Rco Int64} {s : MachineData}
  {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
  {P : MachineState → Prop}

/-! ### Memory access -/

/-- **The `sp` alignment check passes** for a non-`sp` base, and for `sp` when it is aligned. -/
theorem checkSPAlignment_ok {mem : AddrExpr} (hsp : mem.base = .low .SP .W64 → SpAligned s)
    (ok : Unit → Effects) : (mem.checkSPAlignment s ok).All P = (ok ()).All P := by
  rcases mem with ⟨⟨b, _⟩, off⟩
  cases b with
  | reg r => rfl
  | SP =>
    have h : s.regs.SP.toBitVec % 16#64 = 0#64 := by
      have h0 : s.regs.SP.toBitVec.toNat % 16 = 0 := hsp rfl
      apply BitVec.eq_of_toNat_eq
      simpa [BitVec.toNat_umod] using h0
    simp [AddrExpr.checkSPAlignment, h]

theorem unscaledCheckSPAlignment_ok {mem : UnscaledAddrExpr}
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (ok : Unit → Effects) :
    (mem.checkSPAlignment s ok).All P = (ok ()).All P := by
  rcases mem with ⟨⟨b, _⟩, off⟩
  cases b with
  | reg r => rfl
  | SP =>
    have h : s.regs.SP.toBitVec % 16#64 = 0#64 := by
      have h0 : s.regs.SP.toBitVec.toNat % 16 = 0 := hsp rfl
      apply BitVec.eq_of_toNat_eq
      simpa [BitVec.toNat_umod] using h0
    simp [UnscaledAddrExpr.checkSPAlignment, h]

/-- A load of framed-off bytes. -/
theorem load_eq {w : MemWidth} (addr : BitVec 64) (ret : w.type → MachineData → Effects)
    (bs : List UInt8) (Rest : DataMem → Prop) (hm : s.dmem =⋆ Eq (bs.At addr) ⋆ Rest)
    (hl : bs.length = w.bytes) :
    (s.load addr w ret).All P = (ret (.ofInt w.bits (Int.ofBytes bs)) s).All P := by
  rw [load_sep s addr w ret bs Rest hm hl, Kraken.Effects.All_require_read_access]

/-- A store over framed-off bytes. -/
theorem store_eq {w : MemWidth} (addr : BitVec 64) (v : w.type) (ret : MachineData → Effects)
    (bs : List UInt8) (Rest : DataMem → Prop) (hm : s.dmem =⋆ Eq (bs.At addr) ⋆ Rest)
    (hl : bs.length = w.bytes) :
    (s.store addr v ret).All P =
      (ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }).All P := by
  rw [store_sep s addr w v ret bs Rest hm hl, Kraken.Effects.All_require_write_access]

/-- The address and writeback of an immediate-offset access. -/
theorem eval_imm (b : XRegOrSp) (c : Int64) (i : Option Index) :
    @AddrExpr.eval L R ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩ s q =
      (immAddr s.regs b c i, { s with regs := immWb s.regs b c i }) := by
  have hb : s.regs.getRegOrSp (.low b .W64) = s.regs.getRegOrSp64 b := by
    simp [Reg64s.getRegOrSp, RegOrSp.base, BitVec.take]
  rcases i with _ | _ | _ <;>
    simp [AddrExpr.eval, ConstExpr.interp!, hb, immAddr, immWb, Reg64s.setRegOrSp,
      BitVec.signed, BitVec.ofInt_toInt, ofInt_toInt_add]

/-- An immediate-offset load, with an offset or pre- or post-index: the bytes at `immAddr`,
returned in the state after the writeback (`immWb`). -/
theorem interpLoad_imm {w : MemWidth} (b : XRegOrSp) (c : Int64) (i : Option Index)
    (ret : w.type → MachineData → Effects) (hsp : b = .SP → SpAligned s) (bs : List UInt8)
    (Rest : DataMem → Prop) (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs b c i)) ⋆ Rest)
    (hl : bs.length = w.bytes) :
    (@AddrExpr.interpLoad L R w ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩ s q ret).All P =
      (ret (.ofInt w.bits (Int.ofBytes bs)) { s with regs := immWb s.regs b c i }).All P := by
  simp only [AddrExpr.interpLoad]
  rw [checkSPAlignment_ok (fun h => hsp (by cases h; rfl)), eval_imm]
  exact load_eq (s := { s with regs := immWb s.regs b c i }) _ ret bs Rest hm hl

/-- An immediate-offset store, with an offset or pre- or post-index: the bytes at `immAddr`,
after the writeback (`immWb`). -/
theorem interpStore_imm {w : MemWidth} (b : XRegOrSp) (c : Int64) (i : Option Index)
    (v : w.type) (ret : MachineData → Effects) (hsp : b = .SP → SpAligned s) (bs : List UInt8)
    (Rest : DataMem → Prop) (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs b c i)) ⋆ Rest)
    (hl : bs.length = w.bytes) :
    (@AddrExpr.interpStore L R w ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩ s q v ret).All P =
      (ret { s with regs := immWb s.regs b c i, dmem := (Mem.storeInt s.dmem
        (immAddr s.regs b c i) w.bytes v.toInt) }).All P := by
  simp only [AddrExpr.interpStore]
  rw [checkSPAlignment_ok (fun h => hsp (by cases h; rfl)), eval_imm]
  exact store_eq (s := { s with regs := immWb s.regs b c i }) _ v ret bs Rest hm hl

/-- An unscaled load (`ldur`). -/
theorem unscaledLoad {w : MemWidth} (b : XRegOrSp) (c : Int64)
    (ret : w.type → MachineData → Effects) (hsp : b = .SP → SpAligned s) (bs : List UInt8)
    (Rest : DataMem → Prop) (hm : s.dmem =⋆ Eq (bs.At (s.regs.getRegOrSp64 b + c.toBitVec)) ⋆ Rest)
    (hl : bs.length = w.bytes) :
    (@UnscaledAddrExpr.interpLoad L R w ⟨.low b .W64, .int64 c⟩ s q ret).All P =
      (ret (.ofInt w.bits (Int.ofBytes bs)) s).All P := by
  simp only [UnscaledAddrExpr.interpLoad]
  rw [unscaledCheckSPAlignment_ok (fun h => hsp (by cases h; rfl))]
  have ha : @UnscaledAddrExpr.eval L R ⟨.low b .W64, .int64 c⟩ s q =
      s.regs.getRegOrSp64 b + c.toBitVec := by
    simp [UnscaledAddrExpr.eval, ConstExpr.interp!, Reg64s.getRegOrSp, RegOrSp.base, BitVec.take,
      ofInt_signed_add]
  rw [ha]
  exact load_eq _ ret bs Rest hm hl

/-- An unscaled store (`stur`). -/
theorem unscaledStore {w : MemWidth} (b : XRegOrSp) (c : Int64) (v : w.type)
    (ret : MachineData → Effects) (hsp : b = .SP → SpAligned s) (bs : List UInt8)
    (Rest : DataMem → Prop) (hm : s.dmem =⋆ Eq (bs.At (s.regs.getRegOrSp64 b + c.toBitVec)) ⋆ Rest)
    (hl : bs.length = w.bytes) :
    (@UnscaledAddrExpr.interpStore L R w ⟨.low b .W64, .int64 c⟩ s q v ret).All P =
      (ret { s with dmem := (Mem.storeInt s.dmem (s.regs.getRegOrSp64 b + c.toBitVec) w.bytes
        v.toInt) }).All P := by
  simp only [UnscaledAddrExpr.interpStore]
  rw [unscaledCheckSPAlignment_ok (fun h => hsp (by cases h; rfl))]
  have ha : @UnscaledAddrExpr.eval L R ⟨.low b .W64, .int64 c⟩ s q =
      s.regs.getRegOrSp64 b + c.toBitVec := by
    simp [UnscaledAddrExpr.eval, ConstExpr.interp!, Reg64s.getRegOrSp, RegOrSp.base, BitVec.take,
      ofInt_signed_add]
  rw [ha]
  exact store_eq _ v ret bs Rest hm hl

/-- Two stores (`stp`) over framed-off bytes, in separation form: the new bytes in place of the
old, the rest as before. -/
theorem storeInt_sep₂ {m : DataMem} {a₁ a₂ : BitVec 64} {n : Nat} {bs₁ bs₂ : List UInt8}
    {Rest : DataMem → Prop} (hm : m =⋆ Eq (bs₁.At a₁) ⋆ Eq (bs₂.At a₂) ⋆ Rest)
    (h₁ : bs₁.length = n) (h₂ : bs₂.length = n) (v₁ v₂ : Int) :
    Mem.storeInt (Mem.storeInt m a₁ n v₁) a₂ n v₂ =⋆
      Eq ((Int.toBytes n v₁).At a₁) ⋆ Eq ((Int.toBytes n v₂).At a₂) ⋆ Rest := by
  rw [sep_assoc] at hm
  have hm1 := Mem.storeInt_sep a₁ n bs₁ _ m ⟨hm, h₁⟩ v₁
  rw [sep_comm_l] at hm1
  have hm2 := Mem.storeInt_sep a₂ n bs₂ _ _ ⟨hm1, h₂⟩ v₂
  rw [sep_comm_l, ← sep_assoc] at hm2
  exact hm2

/-! ### Data processing -/

section
variable {w : RegWidth}

theorem add_imm (dst src : RegOrSp w) (c : Int64) (sh : ImmShift) :
    (@Directive.interp L R (.instr ⟨w, .ADD_e dst src (.imm ⟨.int64 c, sh⟩)⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrSp dst
        (s.regs.getRegOrSp src + immValue w c sh)) }).All P := by
  cases sh <;> rfl

theorem sub_imm (dst src : RegOrSp w) (c : Int64) (sh : ImmShift) :
    (@Directive.interp L R (.instr ⟨w, .SUB_e dst src (.imm ⟨.int64 c, sh⟩)⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrSp dst
        (s.regs.getRegOrSp src - immValue w c sh)) }).All P := by
  cases sh <;> rfl

/-- `add` with an extended register (`add x0, sp, x1, uxtx`). -/
theorem add_ext (dst src : RegOrSp w) (e : ExtRegExpr) :
    (@Directive.interp L R (.instr ⟨w, .ADD_e dst src (.ext e)⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrSp dst (s.regs.getRegOrSp src +
        BitVec.ofInt w.bits ((s.regs.getRegOrZr64 e.reg.reg.base).apply_extend e.ext))) }).All P :=
  rfl

/-- `sub` with an extended register (`sub sp, sp, x16, uxtx`). -/
theorem sub_ext (dst src : RegOrSp w) (e : ExtRegExpr) :
    (@Directive.interp L R (.instr ⟨w, .SUB_e dst src (.ext e)⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrSp dst (s.regs.getRegOrSp src -
        BitVec.ofInt w.bits ((s.regs.getRegOrZr64 e.reg.reg.base).apply_extend e.ext))) }).All P :=
  rfl

/-- `add` with a shifted register (`add x0, x1, x2`, `lsl #0` by the coercion). -/
theorem add_reg (dst src : RegOrZr w) (e : ShiftRegExpr w) :
    (@Directive.interp L R (.instr ⟨w, .ADD_s dst src e⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        (s.regs.getRegOrZr src + e.interp s.regs q)) }).All P := rfl

theorem sub_reg (dst src : RegOrZr w) (e : ShiftRegExpr w) :
    (@Directive.interp L R (.instr ⟨w, .SUB_s dst src e⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        (s.regs.getRegOrZr src - e.interp s.regs q)) }).All P := rfl

theorem and_imm (dst : RegOrSp w) (src : RegOrZr w) (c : Int64) :
    (@Directive.interp L R (.instr ⟨w, .AND_i dst src (.int64 c)⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrSp dst
        (s.regs.getRegOrZr src &&& BitVec.ofInt w.bits c.toInt)) }).All P := rfl

theorem orr_imm (dst : RegOrSp w) (src : RegOrZr w) (c : Int64) :
    (@Directive.interp L R (.instr ⟨w, .ORR_i dst src (.int64 c)⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrSp dst
        (s.regs.getRegOrZr src ||| BitVec.ofInt w.bits c.toInt)) }).All P := rfl

theorem and_reg (dst src : RegOrZr w) (e : ShiftRegExpr w) :
    (@Directive.interp L R (.instr ⟨w, .AND_s dst src e⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        (s.regs.getRegOrZr src &&& e.interp s.regs q)) }).All P := rfl

theorem orr_reg (dst src : RegOrZr w) (e : ShiftRegExpr w) :
    (@Directive.interp L R (.instr ⟨w, .ORR_s dst src e⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        (s.regs.getRegOrZr src ||| e.interp s.regs q)) }).All P := rfl

theorem movz (dst : RegOrZr w) (c : Int64) (sh : MovShift w) :
    (@Directive.interp L R (.instr ⟨w, .MOVZ dst (.int64 c) sh⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        ((BitVec.ofInt w.bits c.toInt &&& 0xFFFF#w.bits) <<< sh.toNat)) }).All P := rfl

theorem movk (dst : RegOrZr w) (c : Int64) (sh : MovShift w) :
    (@Directive.interp L R (.instr ⟨w, .MOVK dst (.int64 c) sh⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        ((s.regs.getRegOrZr dst &&& ~~~(0xFFFF#w.bits <<< sh.toNat)) |||
          ((BitVec.ofInt w.bits c.toInt &&& 0xFFFF#w.bits) <<< sh.toNat))) }).All P := rfl

theorem movn (dst : RegOrZr w) (c : Int64) (sh : MovShift w) :
    (@Directive.interp L R (.instr ⟨w, .MOVN dst (.int64 c) sh⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        (~~~((BitVec.ofInt w.bits c.toInt &&& 0xFFFF#w.bits) <<< sh.toNat))) }).All P := rfl

theorem clz (dst src : RegOrZr w) :
    (@Directive.interp L R (.instr ⟨w, .CLZ dst src⟩) s q next jmp).All P =
      (next { s with regs := s.regs.setRegOrZr dst (s.regs.getRegOrZr src).clz }).All P := rfl

theorem rbit (dst src : RegOrZr w) :
    (@Directive.interp L R (.instr ⟨w, .RBIT dst src⟩) s q next jmp).All P =
      (next { s with regs := s.regs.setRegOrZr dst (s.regs.getRegOrZr src).reverse }).All P :=
  rfl

theorem rev (dst src : RegOrZr w) :
    (@Directive.interp L R (.instr ⟨w, .REV dst src⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        (revValue w (s.regs.getRegOrZr src))) }).All P := by
  cases w <;> rfl

theorem rev16 (dst src : RegOrZr w) :
    (@Directive.interp L R (.instr ⟨w, .REV16 dst src⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        (rev16Value w (s.regs.getRegOrZr src))) }).All P := rfl

/-- `csel`: the first source if the condition holds, else the second. The flags are read, not
written. -/
theorem csel (dst src₁ src₂ : RegOrZr w) (cc : CondCode) :
    (@Directive.interp L R (.instr ⟨w, .CSEL dst src₁ src₂ cc⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst (if cc.interp s.status then
        s.regs.getRegOrZr src₁ else s.regs.getRegOrZr src₂)) }).All P := rfl

/-- `subs` with an immediate: the difference, and the flags from it (`subs_c`, `subs_z`). With
`dst` `xzr` it is `cmp` (`cmp_imm`). -/
theorem subs_imm (dst : RegOrZr w) (src : RegOrSp w) (c : Int64) (sh : ImmShift) :
    (@Directive.interp L R (.instr ⟨w, .SUBS_e dst src (.imm ⟨.int64 c, sh⟩)⟩) s q next jmp).All P =
      (next { s with
        regs := s.regs.setRegOrZr dst (s.regs.getRegOrSp src - immValue w c sh),
        status := (StatusFlags.subs (s.regs.getRegOrSp src - immValue w c sh)
          (s.regs.getRegOrSp src) (immValue w c sh)) }).All P := by
  cases sh <;> rfl

/-- `subs` with a shifted register (`cmp_reg` with `dst` `xzr`). -/
theorem subs_reg (dst src : RegOrZr w) (e : ShiftRegExpr w) :
    (@Directive.interp L R (.instr ⟨w, .SUBS_s dst src e⟩) s q next jmp).All P =
      (next { s with
        regs := s.regs.setRegOrZr dst (s.regs.getRegOrZr src - e.interp s.regs q),
        status := (StatusFlags.subs (s.regs.getRegOrZr src - e.interp s.regs q)
          (s.regs.getRegOrZr src) (e.interp s.regs q)) }).All P := rfl

/-- **`cmp` with an immediate** (`subs` to `xzr`): only the flags change. -/
theorem cmp_imm (src : RegOrSp w) (c : Int64) (sh : ImmShift) :
    (@Directive.interp L R (.instr ⟨w, .SUBS_e (.low .XZR w) src (.imm ⟨.int64 c, sh⟩)⟩)
        s q next jmp).All P =
      (next { s with status := (StatusFlags.subs (s.regs.getRegOrSp src - immValue w c sh)
        (s.regs.getRegOrSp src) (immValue w c sh)) }).All P := by
  rw [subs_imm, setRegOrZr_low_xzr]

/-- **`cmp` with a shifted register** (`subs` to `xzr`). -/
theorem cmp_reg (src : RegOrZr w) (e : ShiftRegExpr w) :
    (@Directive.interp L R (.instr ⟨w, .SUBS_s (.low .XZR w) src e⟩) s q next jmp).All P =
      (next { s with status := (StatusFlags.subs (s.regs.getRegOrZr src - e.interp s.regs q)
        (s.regs.getRegOrZr src) (e.interp s.regs q)) }).All P := by
  rw [subs_reg, setRegOrZr_low_xzr]

/-- `ubfm` (Kraken's `evalUBFM`). -/
theorem ubfm (dst src : RegOrZr w) (immr imms : Nat) :
    (@Directive.interp L R (.instr ⟨w, .UBFM dst src immr imms⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        (evalUBFM (s.regs.getRegOrZr src) immr imms)) }).All P := rfl

/-- **`lsl` by an immediate `n`** (the `ubfm` alias, `evalUBFM_lsl`). -/
theorem lsl_imm (dst src : RegOrZr w) (n : Nat) (h : n < w.bits) :
    (@Directive.interp L R (.instr ⟨w, .UBFM dst src ((w.bits - n) % w.bits) (w.bits - 1 - n)⟩)
        s q next jmp).All P =
      (next { s with regs := s.regs.setRegOrZr dst (s.regs.getRegOrZr src <<< n) }).All P := by
  rw [ubfm, evalUBFM_lsl w _ n h]

end

/-! ### Loads and stores -/

section
variable {w : RegWidth} {b : XRegOrSp} {c : Int64} {bs : List UInt8} {Rest : DataMem → Prop}

/-- `ldr` (4 or 8 bytes, by the width) with an immediate offset, pre- or post-index: the bytes
at `immAddr`, after the writeback (`immWb`). -/
theorem ldr (dst : RegOrZr w) (i : Option Index)
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs b c i)) ⋆ Rest)
    (hl : bs.length = w.bytes) :
    (@Directive.interp L R (.instr ⟨w, .LDR dst (.addr ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩)⟩)
        s q next jmp).All P =
      (next { s with regs := ((immWb s.regs b c i).setRegOrZr dst
        (BitVec.ofInt w.bits (Int.ofBytes bs))) }).All P :=
  interpLoad_imm (w := (w : MemWidth)) b c i _ hsp bs Rest hm hl

/-- `ldrb` (zero-extended to 32 bits, then by the write to 64). -/
theorem ldrb (dst : RegOrZr .W32) (i : Option Index)
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs b c i)) ⋆ Rest)
    (hl : bs.length = 1) :
    (@Directive.interp L R (.instr ⟨.W32, .LDRB dst ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩⟩)
        s q next jmp).All P =
      (next { s with regs := ((immWb s.regs b c i).setRegOrZr dst
        ((BitVec.ofInt 8 (Int.ofBytes bs)).setWidth 32)) }).All P :=
  interpLoad_imm (w := .W8) b c i _ hsp bs Rest hm hl

/-- `ldrh` (zero-extended). -/
theorem ldrh (dst : RegOrZr .W32) (i : Option Index)
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs b c i)) ⋆ Rest)
    (hl : bs.length = 2) :
    (@Directive.interp L R (.instr ⟨.W32, .LDRH dst ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩⟩)
        s q next jmp).All P =
      (next { s with regs := ((immWb s.regs b c i).setRegOrZr dst
        ((BitVec.ofInt 16 (Int.ofBytes bs)).setWidth 32)) }).All P :=
  interpLoad_imm (w := .W16) b c i _ hsp bs Rest hm hl

/-- `str` (4 or 8 bytes) with an immediate offset, pre- or post-index: the bytes at `immAddr`, after
the writeback (`immWb`). -/
theorem str (src : RegOrZr w) (i : Option Index)
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs b c i)) ⋆ Rest)
    (hl : bs.length = w.bytes) :
    (@Directive.interp L R (.instr ⟨w, .STR src ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩⟩)
        s q next jmp).All P =
      (next { s with regs := immWb s.regs b c i, dmem := (Mem.storeInt s.dmem
        (immAddr s.regs b c i) w.bytes
        (s.regs.getRegOrZr src).toInt) }).All P :=
  interpStore_imm (w := (w : MemWidth)) b c i _ _ hsp bs Rest hm hl

/-- `strb`: the low byte. -/
theorem strb (src : RegOrZr .W32) (i : Option Index)
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs b c i)) ⋆ Rest)
    (hl : bs.length = 1) :
    (@Directive.interp L R (.instr ⟨.W32, .STRB src ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩⟩)
        s q next jmp).All P =
      (next { s with regs := immWb s.regs b c i, dmem := (Mem.storeInt s.dmem
        (immAddr s.regs b c i) 1
        ((s.regs.getRegOrZr src).setWidth 8).toInt) }).All P := by
  have := interpStore_imm (L := L) (R := R) (q := q) (P := P) (w := .W8) b c i
    ((s.regs.getRegOrZr src).take 8) next hsp bs Rest hm hl
  simpa [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All, BitVec.take,
    extractLsb'_zero_eq_setWidth] using this

/-- `strh`: the low halfword. -/
theorem strh (src : RegOrZr .W32) (i : Option Index)
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs b c i)) ⋆ Rest)
    (hl : bs.length = 2) :
    (@Directive.interp L R (.instr ⟨.W32, .STRH src ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩⟩)
        s q next jmp).All P =
      (next { s with regs := immWb s.regs b c i, dmem := (Mem.storeInt s.dmem
        (immAddr s.regs b c i) 2
        ((s.regs.getRegOrZr src).setWidth 16).toInt) }).All P := by
  have := interpStore_imm (L := L) (R := R) (q := q) (P := P) (w := .W16) b c i
    ((s.regs.getRegOrZr src).take 16) next hsp bs Rest hm hl
  simpa [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All, BitVec.take,
    extractLsb'_zero_eq_setWidth] using this

/-- `ldur` (4 or 8 bytes). -/
theorem ldur (dst : RegOrZr w) (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (s.regs.getRegOrSp64 b + c.toBitVec)) ⋆ Rest)
    (hl : bs.length = w.bytes) :
    (@Directive.interp L R (.instr ⟨w, .LDUR dst ⟨.low b .W64, .int64 c⟩⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        (BitVec.ofInt w.bits (Int.ofBytes bs))) }).All P :=
  unscaledLoad (w := (w : MemWidth)) b c _ hsp bs Rest hm hl

theorem ldurb (dst : RegOrZr .W32) (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (s.regs.getRegOrSp64 b + c.toBitVec)) ⋆ Rest)
    (hl : bs.length = 1) :
    (@Directive.interp L R (.instr ⟨.W32, .LDURB dst ⟨.low b .W64, .int64 c⟩⟩)
        s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        ((BitVec.ofInt 8 (Int.ofBytes bs)).setWidth 32)) }).All P :=
  unscaledLoad (w := .W8) b c _ hsp bs Rest hm hl

theorem ldurh (dst : RegOrZr .W32) (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (s.regs.getRegOrSp64 b + c.toBitVec)) ⋆ Rest)
    (hl : bs.length = 2) :
    (@Directive.interp L R (.instr ⟨.W32, .LDURH dst ⟨.low b .W64, .int64 c⟩⟩)
        s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        ((BitVec.ofInt 16 (Int.ofBytes bs)).setWidth 32)) }).All P :=
  unscaledLoad (w := .W16) b c _ hsp bs Rest hm hl

theorem stur (src : RegOrZr w) (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (s.regs.getRegOrSp64 b + c.toBitVec)) ⋆ Rest)
    (hl : bs.length = w.bytes) :
    (@Directive.interp L R (.instr ⟨w, .STUR src ⟨.low b .W64, .int64 c⟩⟩) s q next jmp).All P =
      (next { s with dmem := (Mem.storeInt s.dmem (s.regs.getRegOrSp64 b + c.toBitVec) w.bytes
        (s.regs.getRegOrZr src).toInt) }).All P :=
  unscaledStore (w := (w : MemWidth)) b c _ _ hsp bs Rest hm hl

theorem sturb (src : RegOrZr .W32) (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (s.regs.getRegOrSp64 b + c.toBitVec)) ⋆ Rest)
    (hl : bs.length = 1) :
    (@Directive.interp L R (.instr ⟨.W32, .STURB src ⟨.low b .W64, .int64 c⟩⟩)
        s q next jmp).All P =
      (next { s with dmem := (Mem.storeInt s.dmem (s.regs.getRegOrSp64 b + c.toBitVec) 1
        ((s.regs.getRegOrZr src).setWidth 8).toInt) }).All P := by
  have := unscaledStore (L := L) (R := R) (q := q) (P := P) (w := .W8) b c
    ((s.regs.getRegOrZr src).take 8) next hsp bs Rest hm hl
  simpa [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All, BitVec.take,
    extractLsb'_zero_eq_setWidth] using this

theorem sturh (src : RegOrZr .W32) (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (s.regs.getRegOrSp64 b + c.toBitVec)) ⋆ Rest)
    (hl : bs.length = 2) :
    (@Directive.interp L R (.instr ⟨.W32, .STURH src ⟨.low b .W64, .int64 c⟩⟩)
        s q next jmp).All P =
      (next { s with dmem := (Mem.storeInt s.dmem (s.regs.getRegOrSp64 b + c.toBitVec) 2
        ((s.regs.getRegOrZr src).setWidth 16).toInt) }).All P := by
  have := unscaledStore (L := L) (R := R) (q := q) (P := P) (w := .W16) b c
    ((s.regs.getRegOrZr src).take 16) next hsp bs Rest hm hl
  simpa [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All, BitVec.take,
    extractLsb'_zero_eq_setWidth] using this

/-- `ldrsw` with a register offset (`ldrsw x0, [x1, x0, lsl #2]`): the 4 bytes at the base plus
the extended index, sign-extended. -/
theorem ldrsw_reg (dst : RegOrZr .W64) (e : MemExtRegExpr) (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (s.regs.getRegOrSp64 b +
      BitVec.ofInt 64 ((s.regs.getRegOrZr64 e.reg.reg.base).apply_mem_extend e.ext))) ⋆ Rest)
    (hl : bs.length = 4) :
    (@Directive.interp L R (.instr ⟨.W64, .LDRSW dst (.addr ⟨.low b .W64, .reg e⟩)⟩)
        s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        ((BitVec.ofInt 32 (Int.ofBytes bs)).signExtend 64)) }).All P := by
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
    AddrOrLit.interpLoad, AddrExpr.interpLoad]
  rw [checkSPAlignment_ok (fun h => hsp (by cases h; rfl))]
  have ha : @AddrExpr.eval L R ⟨.low b .W64, .reg e⟩ s q = (s.regs.getRegOrSp64 b +
      BitVec.ofInt 64 ((s.regs.getRegOrZr64 e.reg.reg.base).apply_mem_extend e.ext), s) := by
    simp [AddrExpr.eval, MemExtRegExpr.interp, Reg64s.getRegOrSp, RegOrSp.base, BitVec.take,
      ofInt_signed_add]
  rw [ha]
  exact load_eq (w := .W32) _ _ bs Rest hm hl

/-- `ldp` with an immediate offset, pre- or post-index: the two `w`-byte values at the address
(`immAddr`) and after it, into `dst₁` and `dst₂`, after the writeback (`immWb`). -/
theorem ldp (dst₁ dst₂ : RegOrZr w) (i : Option Index) {bs₂ : List UInt8}
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs b c i)) ⋆
      Eq (bs₂.At (immAddr s.regs b c i + BitVec.ofNat 64 w.bytes)) ⋆ Rest)
    (hl : bs.length = w.bytes) (hl₂ : bs₂.length = w.bytes) :
    (@Directive.interp L R (.instr ⟨w, .LDP dst₁ dst₂ ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩⟩)
        s q next jmp).All P =
      (next { s with regs := (((immWb s.regs b c i).setRegOrZr dst₁
        (BitVec.ofInt w.bits (Int.ofBytes bs))).setRegOrZr dst₂
        (BitVec.ofInt w.bits (Int.ofBytes bs₂))) }).All P := by
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All]
  rw [checkSPAlignment_ok (fun h => hsp (by cases h; rfl)), eval_imm]
  dsimp only
  rw [load_eq (s := { s with regs := immWb s.regs b c i }) (w := (w : MemWidth)) _ _ bs _
    (by rw [sep_assoc] at hm; exact hm) hl]
  have hm2 := hm
  rw [sep_assoc, sep_comm_l] at hm2
  rw [load_eq (s := { s with regs := immWb s.regs b c i }) (w := (w : MemWidth)) _ _ bs₂ _
    hm2 hl₂]
  rfl

/-- `stp` with an immediate offset, pre- or post-index: `src₁` and `src₂` (read before the
writeback) stored at the address and after it. -/
theorem stp (src₁ src₂ : RegOrZr w) (i : Option Index) {bs₂ : List UInt8}
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs b c i)) ⋆
      Eq (bs₂.At (immAddr s.regs b c i + BitVec.ofNat 64 w.bytes)) ⋆ Rest)
    (hl : bs.length = w.bytes) (hl₂ : bs₂.length = w.bytes) :
    (@Directive.interp L R (.instr ⟨w, .STP src₁ src₂ ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩⟩)
        s q next jmp).All P =
      (next { s with regs := immWb s.regs b c i, dmem := (Mem.storeInt
        (Mem.storeInt s.dmem (immAddr s.regs b c i) w.bytes (s.regs.getRegOrZr src₁).toInt)
        (immAddr s.regs b c i + BitVec.ofNat 64 w.bytes) w.bytes
        (s.regs.getRegOrZr src₂).toInt) }).All P := by
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All]
  rw [checkSPAlignment_ok (fun h => hsp (by cases h; rfl)), eval_imm]
  dsimp only
  rw [store_eq (s := { s with regs := immWb s.regs b c i }) (w := (w : MemWidth)) _ _ _ bs _
    (by rw [sep_assoc] at hm; exact hm) hl]
  have hm1 := Mem.storeInt_sep _ _ bs _ s.dmem ⟨by rw [sep_assoc] at hm; exact hm, hl⟩
    (s.regs.getRegOrZr src₁).toInt
  rw [sep_comm_l] at hm1
  rw [store_eq (w := (w : MemWidth)) _ _ _ bs₂ _ hm1 hl₂]

end

/-! ### Branches -/

theorem b (target : ConstExpr) :
    (@Directive.interp L R (.instr ⟨.W64, .B target⟩) s q next jmp).All P =
      (jmp (target.evalBranchTarget q) s).All P := rfl

theorem b_cond (cc : CondCode) (target : ConstExpr) :
    (@Directive.interp L R (.instr ⟨.W64, .B_cond cc target⟩) s q next jmp).All P =
      if cc.interp s.status then (jmp (target.evalBranchTarget q) s).All P
      else (next s).All P := by
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All]
  split <;> rfl

theorem cbz {w : RegWidth} (r : RegOrZr w) (target : ConstExpr) :
    (@Directive.interp L R (.instr ⟨w, .CBZ r target⟩) s q next jmp).All P =
      if s.regs.getRegOrZr r = 0 then (jmp (target.evalBranchTarget q) s).All P
      else (next s).All P := by
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All, beq_iff_eq]
  split <;> rfl

theorem cbnz {w : RegWidth} (r : RegOrZr w) (target : ConstExpr) :
    (@Directive.interp L R (.instr ⟨w, .CBNZ r target⟩) s q next jmp).All P =
      if s.regs.getRegOrZr r ≠ 0 then (jmp (target.evalBranchTarget q) s).All P
      else (next s).All P := by
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All, bne_iff_ne,
    ne_eq]
  split <;> rfl

theorem br (r : RegOrZr .W64) :
    (@Directive.interp L R (.instr ⟨.W64, .BR r⟩) s q next jmp).All P =
      (jmp (Int64.ofBitVec (s.regs.getRegOrZr r)) s).All P := by
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All, ofInt_signed]

/-- `brk`: the breakpoint exception, which no state follows. -/
theorem brk (imm : Nat) :
    (@Directive.interp L R (.instr ⟨.W64, .BRK imm⟩) s q next jmp).All P = False := rfl

end Interp

/-! ## Stepping at an index of a program -/

namespace Step

/-- A run of `p` linked against `R` (Kraken's `step1` of `Executable.withResolver`). -/
abbrev Run (R : SymbolResolver) (p : Kraken.AArch64.Program) [Kraken.Layout p] :=
  Eventually (step1 (Executable.withResolver p.toExecutable R))

variable {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p] {k : Nat}
  {post : MachineState → Prop} {s : MachineData}

/-- The address range of directive `k`. -/
abbrev range (p : Kraken.AArch64.Program) [Kraken.Layout p] (k : Nat) : Std.Rco Int64 :=
  ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩

/-- **One step that falls through**: if directive `k` takes `s` to `s'` for every continuation,
a run from `s'` at the next directive is one from `s` at `k`. -/
theorem next {d : Directive} (hk : p[k]? = some d) {s' : MachineData}
    (hd : ∀ (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
      (P : MachineState → Prop),
      (@Directive.interp p.toExecutable.labels R d s (range p k) next jmp).All P =
        (next s').All P)
    (h : Run R p post ⟨s', p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  step_at_withResolver R hk (by rw [hd]; exact h)

/-- **One step that jumps** to `a`. -/
theorem jump {d : Directive} (hk : p[k]? = some d) {a : Int64} {s' : MachineData}
    (hd : ∀ (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
      (P : MachineState → Prop),
      (@Directive.interp p.toExecutable.labels R d s (range p k) next jmp).All P =
        (jmp a s').All P)
    (h : Run R p post ⟨s', a⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  step_at_withResolver R hk (by rw [hd]; exact h)

/-- **A label** (where a branch to it lands): no effect. -/
theorem label {l : Kraken.Label} (hk : p[k]? = some (.label l))
    (h : Run R p post ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => rfl) h

/-- The value of a branch target at directive `k` (`label! l` for a label `l`:
`evalBranchTarget_label`). -/
abbrev target (R : SymbolResolver) (p : Kraken.AArch64.Program) [Kraken.Layout p] (k : Nat)
    (t : ConstExpr) : Int64 :=
  @ConstExpr.evalBranchTarget p.toExecutable.labels R t (range p k)

/-! ### Data processing -/

section
variable {w : RegWidth}

theorem add_imm {dst src : RegOrSp w} {c : Int64} {sh : ImmShift}
    (hk : p[k]? = some (.instr ⟨w, .ADD_e dst src (.imm ⟨.int64 c, sh⟩)⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrSp dst
      (s.regs.getRegOrSp src + immValue w c sh)) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.add_imm ..) h

theorem sub_imm {dst src : RegOrSp w} {c : Int64} {sh : ImmShift}
    (hk : p[k]? = some (.instr ⟨w, .SUB_e dst src (.imm ⟨.int64 c, sh⟩)⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrSp dst
      (s.regs.getRegOrSp src - immValue w c sh)) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.sub_imm ..) h

theorem add_ext {dst src : RegOrSp w} {e : ExtRegExpr}
    (hk : p[k]? = some (.instr ⟨w, .ADD_e dst src (.ext e)⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrSp dst (s.regs.getRegOrSp src +
      BitVec.ofInt w.bits ((s.regs.getRegOrZr64 e.reg.reg.base).apply_extend e.ext))) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.add_ext ..) h

theorem sub_ext {dst src : RegOrSp w} {e : ExtRegExpr}
    (hk : p[k]? = some (.instr ⟨w, .SUB_e dst src (.ext e)⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrSp dst (s.regs.getRegOrSp src -
      BitVec.ofInt w.bits ((s.regs.getRegOrZr64 e.reg.reg.base).apply_extend e.ext))) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.sub_ext ..) h

theorem add_reg {dst src : RegOrZr w} {e : ShiftRegExpr w}
    (hk : p[k]? = some (.instr ⟨w, .ADD_s dst src e⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
      (s.regs.getRegOrZr src + e.interp s.regs (range p k))) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.add_reg ..) h

theorem sub_reg {dst src : RegOrZr w} {e : ShiftRegExpr w}
    (hk : p[k]? = some (.instr ⟨w, .SUB_s dst src e⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
      (s.regs.getRegOrZr src - e.interp s.regs (range p k))) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.sub_reg ..) h

theorem and_imm {dst : RegOrSp w} {src : RegOrZr w} {c : Int64}
    (hk : p[k]? = some (.instr ⟨w, .AND_i dst src (.int64 c)⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrSp dst
      (s.regs.getRegOrZr src &&& BitVec.ofInt w.bits c.toInt)) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.and_imm ..) h

theorem orr_imm {dst : RegOrSp w} {src : RegOrZr w} {c : Int64}
    (hk : p[k]? = some (.instr ⟨w, .ORR_i dst src (.int64 c)⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrSp dst
      (s.regs.getRegOrZr src ||| BitVec.ofInt w.bits c.toInt)) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.orr_imm ..) h

theorem and_reg {dst src : RegOrZr w} {e : ShiftRegExpr w}
    (hk : p[k]? = some (.instr ⟨w, .AND_s dst src e⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
      (s.regs.getRegOrZr src &&& e.interp s.regs (range p k))) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.and_reg ..) h

theorem orr_reg {dst src : RegOrZr w} {e : ShiftRegExpr w}
    (hk : p[k]? = some (.instr ⟨w, .ORR_s dst src e⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
      (s.regs.getRegOrZr src ||| e.interp s.regs (range p k))) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.orr_reg ..) h

theorem movz {dst : RegOrZr w} {c : Int64} {sh : MovShift w}
    (hk : p[k]? = some (.instr ⟨w, .MOVZ dst (.int64 c) sh⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
      ((BitVec.ofInt w.bits c.toInt &&& 0xFFFF#w.bits) <<< sh.toNat)) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.movz ..) h

theorem movk {dst : RegOrZr w} {c : Int64} {sh : MovShift w}
    (hk : p[k]? = some (.instr ⟨w, .MOVK dst (.int64 c) sh⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
      ((s.regs.getRegOrZr dst &&& ~~~(0xFFFF#w.bits <<< sh.toNat)) |||
        ((BitVec.ofInt w.bits c.toInt &&& 0xFFFF#w.bits) <<< sh.toNat))) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.movk ..) h

theorem movn {dst : RegOrZr w} {c : Int64} {sh : MovShift w}
    (hk : p[k]? = some (.instr ⟨w, .MOVN dst (.int64 c) sh⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
      (~~~((BitVec.ofInt w.bits c.toInt &&& 0xFFFF#w.bits) <<< sh.toNat))) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.movn ..) h

theorem clz {dst src : RegOrZr w} (hk : p[k]? = some (.instr ⟨w, .CLZ dst src⟩))
    (h : Run R p post ⟨{ s with regs := s.regs.setRegOrZr dst (s.regs.getRegOrZr src).clz },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.clz ..) h

theorem rbit {dst src : RegOrZr w} (hk : p[k]? = some (.instr ⟨w, .RBIT dst src⟩))
    (h : Run R p post ⟨{ s with regs := s.regs.setRegOrZr dst (s.regs.getRegOrZr src).reverse },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.rbit ..) h

theorem rev {dst src : RegOrZr w} (hk : p[k]? = some (.instr ⟨w, .REV dst src⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
      (revValue w (s.regs.getRegOrZr src))) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.rev ..) h

theorem rev16 {dst src : RegOrZr w} (hk : p[k]? = some (.instr ⟨w, .REV16 dst src⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
      (rev16Value w (s.regs.getRegOrZr src))) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.rev16 ..) h

theorem csel {dst src₁ src₂ : RegOrZr w} {cc : CondCode}
    (hk : p[k]? = some (.instr ⟨w, .CSEL dst src₁ src₂ cc⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst (if cc.interp s.status then
      s.regs.getRegOrZr src₁ else s.regs.getRegOrZr src₂)) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.csel ..) h

theorem subs_imm {dst : RegOrZr w} {src : RegOrSp w} {c : Int64} {sh : ImmShift}
    (hk : p[k]? = some (.instr ⟨w, .SUBS_e dst src (.imm ⟨.int64 c, sh⟩)⟩))
    (h : Run R p post ⟨{ s with
      regs := s.regs.setRegOrZr dst (s.regs.getRegOrSp src - immValue w c sh),
      status := (StatusFlags.subs (s.regs.getRegOrSp src - immValue w c sh)
        (s.regs.getRegOrSp src) (immValue w c sh)) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.subs_imm ..) h

theorem subs_reg {dst src : RegOrZr w} {e : ShiftRegExpr w}
    (hk : p[k]? = some (.instr ⟨w, .SUBS_s dst src e⟩))
    (h : Run R p post ⟨{ s with
      regs := s.regs.setRegOrZr dst (s.regs.getRegOrZr src - e.interp s.regs (range p k)),
      status := (StatusFlags.subs (s.regs.getRegOrZr src - e.interp s.regs (range p k))
        (s.regs.getRegOrZr src) (e.interp s.regs (range p k))) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.subs_reg ..) h

theorem cmp_imm {src : RegOrSp w} {c : Int64} {sh : ImmShift}
    (hk : p[k]? = some (.instr ⟨w, .SUBS_e (.low .XZR w) src (.imm ⟨.int64 c, sh⟩)⟩))
    (h : Run R p post ⟨{ s with status := (StatusFlags.subs
      (s.regs.getRegOrSp src - immValue w c sh) (s.regs.getRegOrSp src) (immValue w c sh)) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.cmp_imm ..) h

theorem cmp_reg {src : RegOrZr w} {e : ShiftRegExpr w}
    (hk : p[k]? = some (.instr ⟨w, .SUBS_s (.low .XZR w) src e⟩))
    (h : Run R p post ⟨{ s with status := (StatusFlags.subs
      (s.regs.getRegOrZr src - e.interp s.regs (range p k)) (s.regs.getRegOrZr src)
      (e.interp s.regs (range p k))) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.cmp_reg ..) h

theorem ubfm {dst src : RegOrZr w} {immr imms : Nat}
    (hk : p[k]? = some (.instr ⟨w, .UBFM dst src immr imms⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
      (evalUBFM (s.regs.getRegOrZr src) immr imms)) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ubfm ..) h

theorem lsl_imm {dst src : RegOrZr w} {n : Nat} (hn : n < w.bits)
    (hk : p[k]? = some (.instr ⟨w, .UBFM dst src ((w.bits - n) % w.bits) (w.bits - 1 - n)⟩))
    (h : Run R p post ⟨{ s with regs := s.regs.setRegOrZr dst (s.regs.getRegOrZr src <<< n) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.lsl_imm _ _ _ hn) h

end

/-! ### Loads and stores -/

section
variable {w : RegWidth} {b : XRegOrSp} {c : Int64} {bs : List UInt8} {Rest : DataMem → Prop}

theorem ldr {dst : RegOrZr w} {i : Option Index}
    (hk : p[k]? = some (.instr ⟨w, .LDR dst (.addr ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩)⟩))
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs b c i)) ⋆ Rest)
    (hl : bs.length = w.bytes)
    (h : Run R p post ⟨{ s with regs := ((immWb s.regs b c i).setRegOrZr dst
      (BitVec.ofInt w.bits (Int.ofBytes bs))) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldr dst i hsp hm hl) h

theorem ldrb {dst : RegOrZr .W32} {i : Option Index}
    (hk : p[k]? = some (.instr ⟨.W32, .LDRB dst ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩⟩))
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs b c i)) ⋆ Rest)
    (hl : bs.length = 1)
    (h : Run R p post ⟨{ s with regs := ((immWb s.regs b c i).setRegOrZr dst
      ((BitVec.ofInt 8 (Int.ofBytes bs)).setWidth 32)) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldrb dst i hsp hm hl) h

theorem ldrh {dst : RegOrZr .W32} {i : Option Index}
    (hk : p[k]? = some (.instr ⟨.W32, .LDRH dst ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩⟩))
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs b c i)) ⋆ Rest)
    (hl : bs.length = 2)
    (h : Run R p post ⟨{ s with regs := ((immWb s.regs b c i).setRegOrZr dst
      ((BitVec.ofInt 16 (Int.ofBytes bs)).setWidth 32)) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldrh dst i hsp hm hl) h

theorem str {src : RegOrZr w} {i : Option Index}
    (hk : p[k]? = some (.instr ⟨w, .STR src ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩⟩))
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs b c i)) ⋆ Rest)
    (hl : bs.length = w.bytes)
    (h : Run R p post ⟨{ s with regs := immWb s.regs b c i, dmem := (Mem.storeInt s.dmem
      (immAddr s.regs b c i) w.bytes (s.regs.getRegOrZr src).toInt) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.str src i hsp hm hl) h

theorem strb {src : RegOrZr .W32} {i : Option Index}
    (hk : p[k]? = some (.instr ⟨.W32, .STRB src ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩⟩))
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs b c i)) ⋆ Rest)
    (hl : bs.length = 1)
    (h : Run R p post ⟨{ s with regs := immWb s.regs b c i, dmem := (Mem.storeInt s.dmem
      (immAddr s.regs b c i) 1 ((s.regs.getRegOrZr src).setWidth 8).toInt) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.strb src i hsp hm hl) h

theorem strh {src : RegOrZr .W32} {i : Option Index}
    (hk : p[k]? = some (.instr ⟨.W32, .STRH src ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩⟩))
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs b c i)) ⋆ Rest)
    (hl : bs.length = 2)
    (h : Run R p post ⟨{ s with regs := immWb s.regs b c i, dmem := (Mem.storeInt s.dmem
      (immAddr s.regs b c i) 2 ((s.regs.getRegOrZr src).setWidth 16).toInt) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.strh src i hsp hm hl) h

theorem ldur {dst : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .LDUR dst ⟨.low b .W64, .int64 c⟩⟩))
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (s.regs.getRegOrSp64 b + c.toBitVec)) ⋆ Rest)
    (hl : bs.length = w.bytes)
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
      (BitVec.ofInt w.bits (Int.ofBytes bs))) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldur dst hsp hm hl) h

theorem ldurb {dst : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .LDURB dst ⟨.low b .W64, .int64 c⟩⟩))
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (s.regs.getRegOrSp64 b + c.toBitVec)) ⋆ Rest)
    (hl : bs.length = 1)
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
      ((BitVec.ofInt 8 (Int.ofBytes bs)).setWidth 32)) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldurb dst hsp hm hl) h

theorem ldurh {dst : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .LDURH dst ⟨.low b .W64, .int64 c⟩⟩))
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (s.regs.getRegOrSp64 b + c.toBitVec)) ⋆ Rest)
    (hl : bs.length = 2)
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
      ((BitVec.ofInt 16 (Int.ofBytes bs)).setWidth 32)) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldurh dst hsp hm hl) h

theorem stur {src : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .STUR src ⟨.low b .W64, .int64 c⟩⟩))
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (s.regs.getRegOrSp64 b + c.toBitVec)) ⋆ Rest)
    (hl : bs.length = w.bytes)
    (h : Run R p post ⟨{ s with dmem := (Mem.storeInt s.dmem (s.regs.getRegOrSp64 b + c.toBitVec)
      w.bytes (s.regs.getRegOrZr src).toInt) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.stur src hsp hm hl) h

theorem sturb {src : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .STURB src ⟨.low b .W64, .int64 c⟩⟩))
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (s.regs.getRegOrSp64 b + c.toBitVec)) ⋆ Rest)
    (hl : bs.length = 1)
    (h : Run R p post ⟨{ s with dmem := (Mem.storeInt s.dmem (s.regs.getRegOrSp64 b + c.toBitVec)
      1 ((s.regs.getRegOrZr src).setWidth 8).toInt) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.sturb src hsp hm hl) h

theorem sturh {src : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .STURH src ⟨.low b .W64, .int64 c⟩⟩))
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (s.regs.getRegOrSp64 b + c.toBitVec)) ⋆ Rest)
    (hl : bs.length = 2)
    (h : Run R p post ⟨{ s with dmem := (Mem.storeInt s.dmem (s.regs.getRegOrSp64 b + c.toBitVec)
      2 ((s.regs.getRegOrZr src).setWidth 16).toInt) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.sturh src hsp hm hl) h

theorem ldrsw_reg {dst : RegOrZr .W64} {e : MemExtRegExpr}
    (hk : p[k]? = some (.instr ⟨.W64, .LDRSW dst (.addr ⟨.low b .W64, .reg e⟩)⟩))
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (s.regs.getRegOrSp64 b +
      BitVec.ofInt 64 ((s.regs.getRegOrZr64 e.reg.reg.base).apply_mem_extend e.ext))) ⋆ Rest)
    (hl : bs.length = 4)
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
      ((BitVec.ofInt 32 (Int.ofBytes bs)).signExtend 64)) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldrsw_reg dst e hsp hm hl) h

theorem ldp {dst₁ dst₂ : RegOrZr w} {i : Option Index} {bs₂ : List UInt8}
    (hk : p[k]? = some (.instr ⟨w, .LDP dst₁ dst₂ ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩⟩))
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs b c i)) ⋆
      Eq (bs₂.At (immAddr s.regs b c i + BitVec.ofNat 64 w.bytes)) ⋆ Rest)
    (hl : bs.length = w.bytes) (hl₂ : bs₂.length = w.bytes)
    (h : Run R p post ⟨{ s with regs := (((immWb s.regs b c i).setRegOrZr dst₁
      (BitVec.ofInt w.bits (Int.ofBytes bs))).setRegOrZr dst₂
      (BitVec.ofInt w.bits (Int.ofBytes bs₂))) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldp dst₁ dst₂ i hsp hm hl hl₂) h

theorem stp {src₁ src₂ : RegOrZr w} {i : Option Index} {bs₂ : List UInt8}
    (hk : p[k]? = some (.instr ⟨w, .STP src₁ src₂ ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩⟩))
    (hsp : b = .SP → SpAligned s)
    (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs b c i)) ⋆
      Eq (bs₂.At (immAddr s.regs b c i + BitVec.ofNat 64 w.bytes)) ⋆ Rest)
    (hl : bs.length = w.bytes) (hl₂ : bs₂.length = w.bytes)
    (h : Run R p post ⟨{ s with regs := immWb s.regs b c i, dmem := (Mem.storeInt
      (Mem.storeInt s.dmem (immAddr s.regs b c i) w.bytes (s.regs.getRegOrZr src₁).toInt)
      (immAddr s.regs b c i + BitVec.ofNat 64 w.bytes) w.bytes (s.regs.getRegOrZr src₂).toInt) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.stp src₁ src₂ i hsp hm hl hl₂) h

end

/-! ### Branches -/

theorem b {t : ConstExpr} (hk : p[k]? = some (.instr ⟨.W64, .B t⟩))
    (h : Run R p post ⟨s, target R p k t⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  jump hk (fun _ _ _ => Interp.b ..) h

theorem b_cond {cc : CondCode} {t : ConstExpr} (hk : p[k]? = some (.instr ⟨.W64, .B_cond cc t⟩))
    (htaken : cc.interp s.status = true → Run R p post ⟨s, target R p k t⟩)
    (hnot : cc.interp s.status = false → Run R p post ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at_withResolver R hk ?_
  rw [Interp.b_cond]
  cases hc : cc.interp s.status
  · exact hnot hc
  · exact htaken hc

theorem cbz {w : RegWidth} {r : RegOrZr w} {t : ConstExpr}
    (hk : p[k]? = some (.instr ⟨w, .CBZ r t⟩))
    (htaken : s.regs.getRegOrZr r = 0 → Run R p post ⟨s, target R p k t⟩)
    (hnot : s.regs.getRegOrZr r ≠ 0 → Run R p post ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at_withResolver R hk ?_
  rw [Interp.cbz]
  by_cases hc : s.regs.getRegOrZr r = 0
  · simp only [hc, ite_true]; exact htaken hc
  · simp only [hc, ite_false]; exact hnot hc

theorem cbnz {w : RegWidth} {r : RegOrZr w} {t : ConstExpr}
    (hk : p[k]? = some (.instr ⟨w, .CBNZ r t⟩))
    (htaken : s.regs.getRegOrZr r ≠ 0 → Run R p post ⟨s, target R p k t⟩)
    (hnot : s.regs.getRegOrZr r = 0 → Run R p post ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at_withResolver R hk ?_
  rw [Interp.cbnz]
  by_cases hc : s.regs.getRegOrZr r = 0
  · simp only [hc, ne_eq, not_true_eq_false, ite_false]; exact hnot hc
  · simp only [ne_eq, hc, not_false_eq_true, ite_true]; exact htaken hc

theorem br {r : RegOrZr .W64} (hk : p[k]? = some (.instr ⟨.W64, .BR r⟩))
    (h : Run R p post ⟨s, Int64.ofBitVec (s.regs.getRegOrZr r)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  jump hk (fun _ _ _ => Interp.br ..) h

/-! ### `brk` -/

/-- **The step at a positive-size directive** is its semantics, with the continuations ending
the step at the next directive or the jump target. -/
theorem step1_at (R : SymbolResolver) {p : Kraken.AArch64.Program} [l : WellFormedLayout p]
    {k : Nat} {i : Instr} (hk : p[k]? = some (.instr i)) (s : MachineData)
    (mid : MachineState → Prop) :
    step1 (Executable.withResolver p.toExecutable R) ⟨s, p.toExecutable.addrOf k⟩ mid =
      (@Directive.interp p.toExecutable.labels R (.instr i) s (range p k)
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All mid := by
  have hz : 0 < l.size k := by
    simp only [Kraken.Layout.size, hk]
    exact l.instrSize_pos k
  have hc : p.toExecutable.program[k]? = some {directive := .instr i, size := l.size k} := by
    simp [Kraken.Layout.apply_getElem?, hk]
  have hsucc := p.toExecutable.addrOf_succ hc
  unfold step1 Executable.step
  dsimp only
  rw [Executable.labels_withResolver, Executable.directivesAtAddress_withResolver,
    Executable.resolver_withResolver]
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
    (Kraken.Program.directivesAtAddress_addrOf p hk hz)]
  simp only [Directives.interp, hsucc, range]

/-- **`brk` stops execution**: at a `brk`, the step relates the state to no successors (its
effect is `.breakpoint`, for which `Effects.All` is `False`). -/
theorem brk_stuck (R : SymbolResolver) {imm : Nat}
    (hk : p[k]? = some (.instr ⟨.W64, .BRK imm⟩)) (s : MachineData) (mid : MachineState → Prop) :
    ¬ step1 (Executable.withResolver p.toExecutable R) ⟨s, p.toExecutable.addrOf k⟩ mid := by
  rw [step1_at R hk, Interp.brk]
  exact id

/-- The effect of the step at a `brk`: the breakpoint exception with its immediate. -/
theorem step_brk {imm : Nat} (hk : p[k]? = some (.instr ⟨.W64, .BRK imm⟩)) (s : MachineData)
    (ret : MachineState → Effects) :
    ∃ span, Executable.step p.toExecutable ⟨s, p.toExecutable.addrOf k⟩ ret =
      .require_exec_access span (fun _ => .breakpoint (.ofNat 16 imm)) := by
  have hz : 0 < (inferInstance : WellFormedLayout p).size k := by
    simp only [Kraken.Layout.size, hk]
    exact (inferInstance : WellFormedLayout p).instrSize_pos k
  unfold Executable.step
  dsimp only
  erw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
    (Kraken.Program.directivesAtAddress_addrOf p hk hz)]
  exact ⟨_, rfl⟩

/-- A run that is at a `brk` has already ended: what it eventually reaches holds there. -/
theorem eventually_of_brk {imm : Nat} (hk : p[k]? = some (.instr ⟨.W64, .BRK imm⟩))
    (h : Run R p post ⟨s, p.toExecutable.addrOf k⟩) : post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases h with
  | done _ hp => exact hp
  | step _ mid hstep _ => exact absurd hstep (brk_stuck R hk s mid)

end Step

end AArch64Asm
