/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.AArch64.OmniSemantics
public import Kraken.AArch64.Sep
public import AArch64Asm.StepLemmas
import all Kraken.Mem
import all Kraken.Separation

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
  `Step.eventually_of_brk`);
* atomics (milestone 20): the acquire loads and release stores (`ldar`, `ldapr`, `stlr` and their
  B/H forms); the LSE read-modify-writes and compare-and-swaps (`atomic`, `cas`, `casp` and the
  B/H forms; a compare-and-swap's two outcomes are one equation, the mismatch storing the bytes
  it read); the load-exclusives (`ldxr`, `ldaxr`, `ldxp`, `ldaxp` and the B/H forms), which mark
  the monitor; the store-exclusives (`stxr`, `stlxr`, `stxp`, `stlxp` and the B/H forms) with a
  matching reservation (`Reserved`), whose labelled choice gives two successors, the pass
  (`passSt`, status 0) and the fail (`failSt`, status 1), and with the monitor open (`*_open`,
  status 1); `clrex`, `dmb`, and the data processing the atomic blocks use (`subs_ext`/`cmp_ext`,
  `eor_reg`, `orn_reg`, `adds_reg`, `adc`, `sbc`, `csinc`, `ccmp_reg`).

**Atomic premises.** An atomic access takes its address untagged (`tagged A = false`), aligned to
its size (`Aligned`), and its bytes framed off; a store-exclusive also takes them not UNKNOWN
(`Known`), since a passing store erases them from `unknownMem`.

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

/-- Kraken's carry after `adds`: the unsigned sum overflows the width (the carry `adc` adds,
as in a 128-bit `adds`/`adc` pair). -/
theorem adds_c {n : Nat} (a b : BitVec n) :
    (StatusFlags.adds (a + b) a b).c = decide (2 ^ n ≤ a.toNat + b.toNat) := by
  simp only [StatusFlags.adds, StatusFlags.from_result, BitVec.unsigned, BitVec.toNat_add]
  have := a.isLt; have := b.isLt
  by_cases hab : 2 ^ n ≤ a.toNat + b.toNat
  · have : (a.toNat + b.toNat) % 2 ^ n = a.toNat + b.toNat - 2 ^ n := by
      rw [show a.toNat + b.toNat = (a.toNat + b.toNat - 2 ^ n) + 2 ^ n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
    simp [this, hab]; omega
  · have : (a.toNat + b.toNat) % 2 ^ n = a.toNat + b.toNat := Nat.mod_eq_of_lt (by omega)
    simp [this, hab]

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

/-! ## Atomic accesses: premises and results

The atomic and exclusive forms (milestone 20) access `[Xn|SP]` (`BaseAddrExpr`, no offset). Kraken
checks `sp`'s alignment, then (exclusives only) that the address is untagged and mapped, then the
access's own alignment (`Aligned`: no FEAT_LSE2), then permissions. A load-exclusive marks the
monitor. A store-exclusive whose monitor matches exactly (`Reserved`) reaches the labelled
`exclusive_pass`: its `true` branch requires write permission, then stores with status 0
(`passSt`); its `false` branch fails with status 1 (`failSt`), checking write permission or not
(an unlabelled `Access` choice). Both open the monitor. A passing store-exclusive writes through
`MachineData.write`, which also erases the bytes from `unknownMem`; `Known` says there is nothing
to erase, so the passing state is a plain store's. -/

/-- `A` is aligned to `n` bytes, as Kraken's `checkAlignment` tests it. -/
abbrev Aligned (A : BitVec 64) (n : Nat) : Prop := A % BitVec.ofNat 64 n = 0#64

/-- None of the `n` bytes from `A` is UNKNOWN (in `unknownMem`). Kraken documents `unknownMem`'s
bytes as not in `dmem`, but no step enforces it; this is that, for one object. -/
def Known (s : MachineData) (A : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, s.unknownMem.contains (A + BitVec.ofNat 64 i) = false

/-- The monitor holds exactly the reservation that a store-exclusive of `bytes` (`pair`) through
`mem` at `s` matches. -/
def Reserved (mem : BaseAddrExpr) (bytes : Nat) (pair : Bool) (s : MachineData) : Prop :=
  s.excl = .exclusiveAccess ⟨mem.eval s, bytes, pair, mem.tagChecked⟩

/-- A store-exclusive's passing result: the store, status 0, the monitor open. -/
abbrev passSt (s : MachineData) (st : RegOrZr .W32) (A : BitVec 64) (bytes : Nat) {n : Nat}
    (v : BitVec n) : MachineData :=
  { s with
    excl := .openAccess
    dmem := Mem.storeInt s.dmem A bytes v.toInt
    regs := s.regs.setRegOrZr st 0#32 }

/-- A store-exclusive's failing result: status 1, the monitor open, memory as it was. -/
abbrev failSt (s : MachineData) (st : RegOrZr .W32) : MachineData :=
  { s with excl := .openAccess, regs := s.regs.setRegOrZr st 1#32 }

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


/-! ### Atomic and exclusive accesses (milestone 20) -/

section Atomic

theorem baseCheckSPAlignment_ok {mem : BaseAddrExpr} (hsp : mem.base = .low .SP .W64 → SpAligned s)
    (ok : Unit → Effects) : mem.checkSPAlignment s ok = ok () :=
  BaseAddrExpr.checkSPAlignment_ok mem s ok fun h => by
    have h0 : s.regs.SP.toBitVec.toNat % 16 = 0 := hsp h
    apply BitVec.eq_of_toNat_eq
    simpa [BitVec.toNat_umod] using h0

theorem checkAlignment_ok {A : BitVec 64} {n : Nat} (hal : Aligned A n) (ok : Unit → Effects) :
    checkAlignment A n ok = ok () := by
  simp [checkAlignment, hal]

theorem mapped_of_sep {A : BitVec 64} {bs : List UInt8} {Rest : DataMem → Prop}
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) : s.mapped A bs.length = true := by
  obtain ⟨a, b, hu, -, ha, -⟩ := hm
  simp only [MachineData.mapped, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  intro i hi
  left
  have : (A + BitVec.ofNat 64 i) ∈ s.dmem := by
    rw [← hu, union_eq, mem_union_iff, ← ha]
    exact .inl ((mem_At_iff _ _ _).mpr ⟨i, hi, rfl⟩)
  simpa [contains_iff_mem] using this

theorem toBytes_ofInt_toInt (n : Nat) (x : Int) :
    Int.toBytes n (BitVec.ofInt (8 * n) x).toInt = Int.toBytes n x := by
  rw [← Int.toBytes_emod n (BitVec.ofInt (8 * n) x).toInt, ← Int.toBytes_emod n x]
  simp only [Int.take, BitVec.toInt_ofInt]
  congr 1
  have := @Int.bmod_emod x (2 ^ (8 * n))
  push_cast at this
  exact this

theorem toBytes_ofBytes_self {bits : Nat} (bs : List UInt8) (hb : bits = 8 * bs.length) :
    Int.toBytes bs.length (BitVec.ofInt bits (Int.ofBytes bs)).toInt = bs := by
  subst hb
  rw [toBytes_ofInt_toInt, Int.toBytes_ofBytes _ _ (Nat.le_refl _), List.take_length]

theorem storeBytes_self {m : DataMem} {A : BitVec 64} {bs : List UInt8} {Rest : DataMem → Prop}
    (hm : m =⋆ Eq (bs.At A) ⋆ Rest) : Mem.storeBytes m A bs = m := by
  obtain ⟨a, b, hu, hd, ha, -⟩ := hm
  subst ha
  apply ext_getElem?
  intro k
  simp only [Mem.storeBytes, union_eq, getElem?_union]
  cases h : (bs.At A)[k]? with
  | none => simp
  | some v =>
    rw [Option.some_or, ← hu, union_eq, getElem?_union]
    have hk : k ∉ b := fun hb => by
      have := eq_empty_iff_forall_not_mem.mp hd k
      apply this
      rw [inter_eq, mem_inter_iff]
      exact ⟨mem_iff_isSome_getElem?.mpr (by simp [h]), hb⟩
    rw [getElem?_eq_none hk, h]
    rfl

theorem storeInt_self {m : DataMem} {A : BitVec 64} {bs : List UInt8} {Rest : DataMem → Prop}
    (hm : m =⋆ Eq (bs.At A) ⋆ Rest) {n bits : Nat} (hl : bs.length = n) (hb : bits = 8 * n) :
    Mem.storeInt m A n (BitVec.ofInt bits (Int.ofBytes bs)).toInt = m := by
  subst hl
  rw [Mem.storeInt, toBytes_ofBytes_self bs hb, storeBytes_self hm]

theorem foldl_erase_of_not_mem (f : Nat → BitVec 64) :
    ∀ (l : List Nat) (M : DataMem), (∀ i ∈ l, M.contains (f i) = false) →
      l.foldl (fun m i => m.erase (f i)) M = M
  | [], _, _ => rfl
  | i :: l, M, h => by
    have he : M.erase (f i) = M := by
      apply ext_getElem?
      intro k
      rw [getElem?_erase]
      split
      · next hk =>
        have := h i (by simp)
        rw [beq_iff_eq] at hk
        subst hk
        exact (getElem?_eq_none (fun hm => by simp [mem_iff_contains, this] at hm)).symm
      · rfl
    rw [List.foldl_cons, he]
    exact foldl_erase_of_not_mem f l M fun j hj => h j (by simp [hj])

theorem write_of_known {A : BitVec 64} {bs : List UInt8} (hkn : Known s A bs.length) :
    s.write A bs = { s with dmem := Mem.storeBytes s.dmem A bs } := by
  simp only [MachineData.write]
  rw [foldl_erase_of_not_mem (fun i => A + BitVec.ofNat 64 i) _ _
    (fun i hi => hkn i (List.mem_range.mp hi))]


theorem _root_.Kraken.AArch64.MemWidth.bits_eq (w : MemWidth) : w.bits = 8 * w.bytes := by
  cases w <;> rfl

theorem spOk {mem : BaseAddrExpr} (hsp : mem.base = .low .SP .W64 → SpAligned s) :
    mem.base = .SP → s.regs.SP.toBitVec % 16#64 = 0#64 := fun h => by
  have h0 : s.regs.SP.toBitVec.toNat % 16 = 0 := hsp h
  apply BitVec.eq_of_toNat_eq
  simpa [BitVec.toNat_umod] using h0


theorem ofBytes_split (bs : List UInt8) (hl : bs.length = 16) :
    BitVec.ofInt 64 (Int.ofBytes (bs.take 8)) =
      (BitVec.ofInt 128 (Int.ofBytes bs)).extractLsb' 0 64 ∧
    BitVec.ofInt 64 (Int.ofBytes (bs.drop 8)) =
      (BitVec.ofInt 128 (Int.ofBytes bs)).extractLsb' 64 64 := by
  have happ := Int.ofBytes_append (bs.take 8) (bs.drop 8)
  rw [List.take_append_drop, List.length_take, hl] at happ
  have hx0 := Int.ofBytes_ge_zero (bs.take 8)
  have hy0 := Int.ofBytes_ge_zero (bs.drop 8)
  have hx1 := Int.ofBytes_lt (bs.take 8)
  have hy1 := Int.ofBytes_lt (bs.drop 8)
  rw [List.length_take, hl] at hx1
  rw [List.length_drop, hl] at hy1
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hx0
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le hy0
  have h256 : (256 : Int) ^ 8 = ((2 ^ 64 : Nat) : Int) := by rfl
  simp only [show min 8 16 = 8 from rfl, show 16 - 8 = 8 from rfl, h256] at hx1 hy1 happ
  rw [ha] at hx1 happ ⊢
  rw [hb] at hy1 happ ⊢
  rw [happ, show ((a : Int) + ((2 ^ 64 : Nat) : Int) * (b : Int)) = ((a + 2 ^ 64 * b : Nat) : Int)
    by rw [Int.natCast_add, Int.natCast_mul]]
  have ha' : a < 2 ^ 64 := by exact_mod_cast hx1
  have hb' : b < 2 ^ 64 := by exact_mod_cast hy1
  simp only [BitVec.ofInt_natCast]
  have hlt : a + 2 ^ 64 * b < 2 ^ 128 := by
    have : 2 ^ 64 * b ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
    rw [h2]
    have : 2 ^ 64 * (2 ^ 64 - 1) + 2 ^ 64 = 2 ^ 64 * 2 ^ 64 := by
      rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 64))]
    omega
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt hlt,
      Nat.shiftRight_eq_div_pow]
  · rw [Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
  · rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt ha', Nat.zero_add]

section Base
variable {mem : BaseAddrExpr} {A : BitVec 64} {bs : List UInt8} {Rest : DataMem → Prop}

theorem interpLoad_base {w : MemWidth} (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A w.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes)
    (ret : w.type → MachineData → Effects) :
    (mem.interpLoad (w := w) s ret).All P = (ret (.ofInt w.bits (Int.ofBytes bs)) s).All P := by
  simp only [BaseAddrExpr.interpLoad, baseCheckSPAlignment_ok hsp, hA, checkAlignment_ok hal]
  exact load_eq A ret bs Rest hm hl

theorem interpStore_base {w : MemWidth} (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A w.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes) (v : w.type)
    (ret : MachineData → Effects) :
    (mem.interpStore (w := w) s v ret).All P =
      (ret { s with dmem := Mem.storeInt s.dmem A w.bytes v.toInt }).All P := by
  simp only [BaseAddrExpr.interpStore, baseCheckSPAlignment_ok hsp, hA, checkAlignment_ok hal]
  exact store_eq A v ret bs Rest hm hl

theorem interpAtomic_base {bytes : Nat} (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A bytes)
    (body : BitVec 64 → Effects) :
    (mem.interpAtomic s bytes body).All P = (body A).All P := by
  simp only [BaseAddrExpr.interpAtomic, baseCheckSPAlignment_ok hsp, hA, checkAlignment_ok hal,
    Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_write_access]

theorem interpAtomicOp_base {w : MemWidth} (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A w.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes) (op : AtomicOp) (v : w.type)
    (ret : w.type → MachineData → Effects) :
    (mem.interpAtomicOp (w := w) s op v ret).All P =
      (ret (.ofInt w.bits (Int.ofBytes bs)) { s with dmem := (Mem.storeInt s.dmem A w.bytes
        (op.apply (.ofInt w.bits (Int.ofBytes bs)) v).toInt) }).All P := by
  simp only [BaseAddrExpr.interpAtomicOp]
  rw [interpAtomic_base hA hsp hal, load_eq A _ bs Rest hm hl, store_eq A _ _ bs Rest hm hl]

theorem interpCAS_base {w : MemWidth} (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A w.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes) (cmp new : w.type)
    (ret : w.type → MachineData → Effects) :
    (mem.interpCAS (w := w) s cmp new ret).All P =
      if (.ofInt w.bits (Int.ofBytes bs) : w.type) = cmp then
        (ret (.ofInt w.bits (Int.ofBytes bs)) { s with dmem := (Mem.storeInt s.dmem A w.bytes
          new.toInt) }).All P
      else (ret (.ofInt w.bits (Int.ofBytes bs)) s).All P := by
  simp only [BaseAddrExpr.interpCAS]
  rw [interpAtomic_base hA hsp hal, load_eq A _ bs Rest hm hl]
  by_cases h : (.ofInt w.bits (Int.ofBytes bs) : w.type) = cmp
  · simp only [h, beq_self_eq_true, ite_true]
    exact store_eq A _ _ bs Rest hm hl
  · simp only [beq_iff_eq, h, ite_false, writeFailedCAS, Kraken.Effects.All, Bool.forall_bool,
      Bool.false_eq_true, ite_true]
    rw [store_eq A _ _ bs Rest hm hl, storeInt_self hm hl (MemWidth.bits_eq w)]
    exact and_self _


theorem interpCASP_base {w : RegWidth} (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A w.pair.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.pair.bytes)
    (cmp1 cmp2 new1 new2 : w.type) (ret : w.type → w.type → MachineData → Effects) :
    (mem.interpCASP (w := w) s cmp1 cmp2 new1 new2 ret).All P =
      if (BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' 0 w.bits = cmp1 ∧
          (BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' w.bits w.bits = cmp2 then
        (ret ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' 0 w.bits)
          ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' w.bits w.bits)
          { s with dmem := (Mem.storeInt s.dmem A w.pair.bytes
            ((new2 ++ new1).setWidth w.pair.bits).toInt) }).All P
      else (ret ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' 0 w.bits)
          ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' w.bits w.bits) s).All P := by
  simp only [BaseAddrExpr.interpCASP]
  rw [interpAtomic_base hA hsp hal, load_eq A _ bs Rest hm hl]
  by_cases h : (BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' 0 w.bits = cmp1 ∧
      (BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' w.bits w.bits = cmp2
  · simp only [h, beq_self_eq_true, Bool.and_self, ite_true, and_self]
    exact store_eq A _ _ bs Rest hm hl
  · have h' : ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' 0 w.bits == cmp1 &&
        (BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' w.bits w.bits == cmp2) = false := by
      simpa [Bool.and_eq_true, beq_iff_eq] using h
    simp only [h', h, Bool.false_eq_true, ite_false, writeFailedCAS, Kraken.Effects.All,
      Bool.forall_bool, ite_true]
    rw [store_eq A _ _ bs Rest hm hl, storeInt_self hm hl (MemWidth.bits_eq w.pair)]
    exact and_self _

theorem interpLoadExclusive_base {bytes : Nat} {pair : Bool} (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = bytes)
    (load : BitVec 64 → MachineData → Effects) :
    (mem.interpLoadExclusive s bytes pair load).All P =
      (load A { s with excl := .exclusiveAccess ⟨A, bytes, pair, mem.tagChecked⟩ }).All P := by
  have hmap := mapped_of_sep hm
  rw [hl] at hmap
  simp only [BaseAddrExpr.interpLoadExclusive, baseCheckSPAlignment_ok hsp, hA, htag, hmap,
    checkAlignment_ok hal, MachineData.reserve, Bool.false_eq_true, ite_false, ite_true]

theorem interpStoreExclusiveOverlaps_reserved {st : RegOrZr .W32} {dataOverlap : Bool}
    {bytes : Nat} {pair : Bool} {n : Nat} {v : BitVec n} (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = bytes)
    (hkn : Known s A bytes) (hres : Reserved mem bytes pair s) (hov : dataOverlap = false)
    (hbase : st.isBase mem.base = false) (next : MachineData → Effects) :
    (mem.interpStoreExclusiveOverlaps s st dataOverlap bytes pair v next).All P =
      ((next (passSt s st A bytes v)).All P ∧ (next (failSt s st)).All P) := by
  subst hA
  have hmap := mapped_of_sep hm
  rw [hl] at hmap
  have hk' : Known { s with excl := .openAccess } (mem.eval s)
      (Int.toBytes bytes v.toInt).length := by
    rw [Int.toBytes_length]; exact hkn
  simp only [BaseAddrExpr.interpStoreExclusiveOverlaps, hov, hbase, Bool.false_eq_true, ite_false]
  rw [propext (BaseAddrExpr.interpStoreExclusive_reserved_All mem s st bytes pair v next P
    (spOk hsp) hres hal htag hmap), write_of_known hk']
  simp only [MachineData.setRegOrZr, Mem.storeInt, passSt, failSt]

theorem interpStoreExclusiveOverlaps_open {st : RegOrZr .W32} {dataOverlap : Bool}
    {bytes : Nat} {pair : Bool} {n : Nat} {v : BitVec n} (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = bytes)
    (hopen : s.excl = .openAccess) (hov : dataOverlap = false)
    (hbase : st.isBase mem.base = false) (next : MachineData → Effects) :
    (mem.interpStoreExclusiveOverlaps s st dataOverlap bytes pair v next).All P =
      (next (failSt s st)).All P := by
  subst hA
  have hmap := mapped_of_sep hm
  rw [hl] at hmap
  have hmap' : ({ s with excl := .openAccess } : MachineData).mapped (mem.eval s) bytes := hmap
  simp only [BaseAddrExpr.interpStoreExclusiveOverlaps, hov, hbase, Bool.false_eq_true, ite_false]
  rw [BaseAddrExpr.interpStoreExclusive, BaseAddrExpr.checkSPAlignment_ok mem s _ (spOk hsp),
    MachineData.storeExclusiveAt]
  simp only [hopen, hal, htag, hmap', Bool.not_true, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, Kraken.Effects.All_require_write_access, Kraken.Effects.All, Access.forall,
    and_self, MachineData.setRegOrZr]


/-! ### Acquire loads, release stores, barriers -/

section
variable {w : RegWidth}

theorem ldar (dst : RegOrZr w) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A w.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes) :
    (@Directive.interp L R (.instr ⟨w, .LDAR dst mem⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        (BitVec.ofInt w.bits (Int.ofBytes bs))) }).All P :=
  interpLoad_base (w := (w : MemWidth)) hA hsp hal hm hl _

theorem ldapr (dst : RegOrZr w) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A w.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes) :
    (@Directive.interp L R (.instr ⟨w, .LDAPR dst mem⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        (BitVec.ofInt w.bits (Int.ofBytes bs))) }).All P :=
  interpLoad_base (w := (w : MemWidth)) hA hsp hal hm hl _

theorem stlr (src : RegOrZr w) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A w.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes) :
    (@Directive.interp L R (.instr ⟨w, .STLR src mem⟩) s q next jmp).All P =
      (next { s with dmem := Mem.storeInt s.dmem A w.bytes (s.regs.getRegOrZr src).toInt }).All P :=
  interpStore_base (w := (w : MemWidth)) hA hsp hal hm hl _ _

end

theorem ldarb (dst : RegOrZr .W32) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A 1)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1) :
    (@Directive.interp L R (.instr ⟨.W32, .LDARB dst mem⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32)) }).All P :=
  interpLoad_base (w := .W8) hA hsp hal hm hl _

theorem stlrb (src : RegOrZr .W32) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A 1)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1) :
    (@Directive.interp L R (.instr ⟨.W32, .STLRB src mem⟩) s q next jmp).All P =
      (next { s with dmem := (Mem.storeInt s.dmem A 1
        ((s.regs.getRegOrZr src).take 8).toInt) }).All P :=
  interpStore_base (w := .W8) hA hsp hal hm hl _ _

theorem clrex :
    (@Directive.interp L R (.instr ⟨.W64, .CLREX⟩) s q next jmp).All P =
      (next { s with excl := .openAccess }).All P := rfl

theorem dmb (opt : BarrierOp) :
    (@Directive.interp L R (.instr ⟨.W64, .DMB opt⟩) s q next jmp).All P = (next s).All P := rfl

/-! ### LSE -/

theorem atomic {w : RegWidth} (op : AtomicOp) (o : AtomicOrder) (src dst : RegOrZr w)
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s)
    (hal : Aligned A w.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes) :
    (@Directive.interp L R (.instr ⟨w, .ATOMIC op o src dst mem⟩) s q next jmp).All P =
      (next { s with
        dmem := (Mem.storeInt s.dmem A w.bytes
          (op.apply (BitVec.ofInt w.bits (Int.ofBytes bs)) (s.regs.getRegOrZr src)).toInt)
        regs := s.regs.setRegOrZr dst (BitVec.ofInt w.bits (Int.ofBytes bs)) }).All P :=
  interpAtomicOp_base (w := (w : MemWidth)) hA hsp hal hm hl _ _ _

theorem atomicb (op : AtomicOp) (o : AtomicOrder) (src dst : RegOrZr .W32)
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s)
    (hal : Aligned A 1) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1) :
    (@Directive.interp L R (.instr ⟨.W32, .ATOMICB op o src dst mem⟩) s q next jmp).All P =
      (next { s with
        dmem := (Mem.storeInt s.dmem A 1
          (op.apply (BitVec.ofInt 8 (Int.ofBytes bs)) ((s.regs.getRegOrZr src).take 8)).toInt)
        regs := s.regs.setRegOrZr dst ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32) }).All P :=
  interpAtomicOp_base (w := .W8) hA hsp hal hm hl _ _ _

theorem cas {w : RegWidth} (o : AtomicOrder) (cmp new : RegOrZr w)
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s)
    (hal : Aligned A w.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes) :
    (@Directive.interp L R (.instr ⟨w, .CAS o cmp new mem⟩) s q next jmp).All P =
      if BitVec.ofInt w.bits (Int.ofBytes bs) = s.regs.getRegOrZr cmp then
        (next { s with
          dmem := Mem.storeInt s.dmem A w.bytes (s.regs.getRegOrZr new).toInt
          regs := s.regs.setRegOrZr cmp (BitVec.ofInt w.bits (Int.ofBytes bs)) }).All P
      else (next { s with
          regs := s.regs.setRegOrZr cmp (BitVec.ofInt w.bits (Int.ofBytes bs)) }).All P :=
  interpCAS_base (w := (w : MemWidth)) hA hsp hal hm hl _ _ _

theorem casb (o : AtomicOrder) (cmp new : RegOrZr .W32)
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s)
    (hal : Aligned A 1) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1) :
    (@Directive.interp L R (.instr ⟨.W32, .CASB o cmp new mem⟩) s q next jmp).All P =
      if BitVec.ofInt 8 (Int.ofBytes bs) = (s.regs.getRegOrZr cmp).take 8 then
        (next { s with
          dmem := Mem.storeInt s.dmem A 1 ((s.regs.getRegOrZr new).take 8).toInt
          regs := s.regs.setRegOrZr cmp ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32) }).All P
      else (next { s with
          regs := (s.regs.setRegOrZr cmp
            ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32)) }).All P :=
  interpCAS_base (w := .W8) hA hsp hal hm hl _ _ _

/-! ### Exclusives -/

theorem ldxr {w : RegWidth} (dst : RegOrZr w) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes) :
    (@Directive.interp L R (.instr ⟨w, .LDXR dst mem⟩) s q next jmp).All P =
      (next { s with
        excl := .exclusiveAccess ⟨A, w.bytes, false, mem.tagChecked⟩
        regs := s.regs.setRegOrZr dst (BitVec.ofInt w.bits (Int.ofBytes bs)) }).All P := by
  show (mem.interpLoadExclusive s w.bytes false (fun addr s' =>
    s'.load addr w (fun val s'' => s''.setRegOrZr dst val next))).All P = _
  rw [interpLoadExclusive_base hA hsp htag hal hm hl]
  exact load_eq (s := { s with excl := _ }) (w := (w : MemWidth)) A _ bs Rest hm hl

theorem ldxrb (dst : RegOrZr .W32) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 1) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1) :
    (@Directive.interp L R (.instr ⟨.W32, .LDXRB dst mem⟩) s q next jmp).All P =
      (next { s with
        excl := .exclusiveAccess ⟨A, 1, false, mem.tagChecked⟩
        regs := (s.regs.setRegOrZr dst
          ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32)) }).All P := by
  show (mem.interpLoadExclusive s 1 false (fun addr s' => s'.load addr .W8 (fun val s'' =>
    s''.setRegOrZr dst (val.zeroExtend RegWidth.W32.bits) next))).All P = _
  rw [interpLoadExclusive_base hA hsp htag hal hm hl]
  exact load_eq (s := { s with excl := _ }) (w := .W8) A _ bs Rest hm hl

theorem stxr {w : RegWidth} (st : RegOrZr .W32) (src : RegOrZr w) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes)
    (hkn : Known s A w.bytes) (hres : Reserved mem w.bytes false s) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false) :
    (@Directive.interp L R (.instr ⟨w, .STXR st src mem⟩) s q next jmp).All P =
      ((next (passSt s st A w.bytes (s.regs.getRegOrZr src))).All P ∧
        (next (failSt s st)).All P) :=
  interpStoreExclusiveOverlaps_reserved hA hsp htag hal hm hl hkn hres hov hbase next

theorem stxrb (st : RegOrZr .W32) (src : RegOrZr .W32) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 1) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1)
    (hkn : Known s A 1) (hres : Reserved mem 1 false s) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false) :
    (@Directive.interp L R (.instr ⟨.W32, .STXRB st src mem⟩) s q next jmp).All P =
      ((next (passSt s st A 1 ((s.regs.getRegOrZr src).take 8))).All P ∧
        (next (failSt s st)).All P) :=
  interpStoreExclusiveOverlaps_reserved hA hsp htag hal hm hl hkn hres hov hbase next

theorem stxr_open {w : RegWidth} (st : RegOrZr .W32) (src : RegOrZr w) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes)
    (hopen : s.excl = .openAccess) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false) :
    (@Directive.interp L R (.instr ⟨w, .STXR st src mem⟩) s q next jmp).All P =
      (next (failSt s st)).All P :=
  interpStoreExclusiveOverlaps_open hA hsp htag hal hm hl hopen hov hbase next

theorem stxp {w : RegWidth} (st : RegOrZr .W32) (src1 src2 : RegOrZr w) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.pair.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = w.pair.bytes) (hkn : Known s A w.pair.bytes)
    (hres : Reserved mem w.pair.bytes true s) (hov : (st.same src1 || st.same src2) = false)
    (hbase : st.isBase mem.base = false) :
    (@Directive.interp L R (.instr ⟨w, .STXP st src1 src2 mem⟩) s q next jmp).All P =
      ((next (passSt s st A w.pair.bytes
        (s.regs.getRegOrZr src2 ++ s.regs.getRegOrZr src1))).All P ∧
        (next (failSt s st)).All P) :=
  interpStoreExclusiveOverlaps_reserved hA hsp htag hal hm hl hkn hres hov hbase next


theorem ldxp {w : RegWidth} (dst1 dst2 : RegOrZr w) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hne : dst1.same dst2 = false) (hal : Aligned A w.pair.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.pair.bytes) :
    (@Directive.interp L R (.instr ⟨w, .LDXP dst1 dst2 mem⟩) s q next jmp).All P =
      (next { s with
        excl := .exclusiveAccess ⟨A, w.pair.bytes, true, mem.tagChecked⟩
        regs := ((s.regs.setRegOrZr dst1
            ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' 0 w.bits)).setRegOrZr dst2
          ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' w.bits w.bits)) }).All P := by
  show Kraken.Effects.All P (if dst1.same dst2 then (_ : Effects) else _) = _
  rw [hne, ite_eq_right_of_eq_false _ _ (Bool.false_eq_true ▸ rfl),
    interpLoadExclusive_base hA hsp htag hal hm hl]
  cases w with
  | W32 =>
    rw [ite_eq_right_of_eq_false _ _ (by simp)]
    exact load_eq (s := { s with excl := _ }) (w := .W64) A _ bs Rest hm hl
  | W64 =>
    rw [ite_eq_left_of_eq_true _ _ (eq_self _)]
    dsimp only
    have hl' : bs.length = 16 := hl
    have hsplit := Mem.At_append_sep (bs.take 8) (bs.drop 8) A (by simp [hl'])
    rw [List.take_append_drop, List.length_take, hl', show min 8 16 = 8 from rfl] at hsplit
    rw [hsplit, sep_assoc] at hm
    have hx : ∀ (a : BitVec 64) (cs : List UInt8) (F : DataMem → Prop),
        (s.dmem =⋆ Eq (cs.At a) ⋆ F) → cs.length = 8 → ∀ ret : BitVec 64 → MachineData → Effects,
        ({ s with excl := .exclusiveAccess ⟨A, 16, true, mem.tagChecked⟩ }.load a .W64 ret).All P =
          (ret (BitVec.ofInt 64 (Int.ofBytes cs))
            { s with excl := .exclusiveAccess ⟨A, 16, true, mem.tagChecked⟩ }).All P :=
      fun a cs F h hc ret => load_eq (w := .W64) a ret cs F h hc
    rw [hx A (bs.take 8) _ hm (by simp [hl'])]
    rw [sep_comm_l] at hm
    rw [hx (A + BitVec.ofNat 64 8) (bs.drop 8) _ hm (by simp [hl'])]
    obtain ⟨h1, h2⟩ := ofBytes_split bs hl'
    rw [h1, h2]
    rfl

theorem casp {w : RegWidth} (o : AtomicOrder) (cmp1 cmp2 new1 new2 : RegOrZr w)
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s)
    (hal : Aligned A w.pair.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = w.pair.bytes) :
    (@Directive.interp L R (.instr ⟨w, .CASP o cmp1 cmp2 new1 new2 mem⟩) s q next jmp).All P =
      if (BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' 0 w.bits = s.regs.getRegOrZr cmp1 ∧
          (BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' w.bits w.bits =
            s.regs.getRegOrZr cmp2 then
        (next { s with
          dmem := (Mem.storeInt s.dmem A w.pair.bytes
            ((s.regs.getRegOrZr new2 ++ s.regs.getRegOrZr new1).setWidth w.pair.bits).toInt)
          regs := ((s.regs.setRegOrZr cmp1
              ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' 0 w.bits)).setRegOrZr cmp2
            ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' w.bits w.bits)) }).All P
      else (next { s with
          regs := ((s.regs.setRegOrZr cmp1
              ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' 0 w.bits)).setRegOrZr cmp2
            ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' w.bits w.bits)) }).All P :=
  by
  show (mem.interpCASP (w := w) s (s.regs.getRegOrZr cmp1) (s.regs.getRegOrZr cmp2)
    (s.regs.getRegOrZr new1) (s.regs.getRegOrZr new2) (fun old1 old2 s' =>
      s'.setRegOrZr cmp1 old1 (fun s'' => s''.setRegOrZr cmp2 old2 next))).All P = _
  rw [interpCASP_base hA hsp hal hm hl]
  rfl


theorem ldarh (dst : RegOrZr .W32) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A 2)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2) :
    (@Directive.interp L R (.instr ⟨.W32, .LDARH dst mem⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32)) }).All P :=
  interpLoad_base (w := .W16) hA hsp hal hm hl _

theorem ldaprb (dst : RegOrZr .W32) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A 1)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1) :
    (@Directive.interp L R (.instr ⟨.W32, .LDAPRB dst mem⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32)) }).All P :=
  interpLoad_base (w := .W8) hA hsp hal hm hl _

theorem ldaprh (dst : RegOrZr .W32) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A 2)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2) :
    (@Directive.interp L R (.instr ⟨.W32, .LDAPRH dst mem⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32)) }).All P :=
  interpLoad_base (w := .W16) hA hsp hal hm hl _

theorem stlrh (src : RegOrZr .W32) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A 2)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2) :
    (@Directive.interp L R (.instr ⟨.W32, .STLRH src mem⟩) s q next jmp).All P =
      (next { s with dmem := (Mem.storeInt s.dmem A 2
        ((s.regs.getRegOrZr src).take 16).toInt) }).All P :=
  interpStore_base (w := .W16) hA hsp hal hm hl _ _

theorem atomich (op : AtomicOp) (o : AtomicOrder) (src dst : RegOrZr .W32)
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s)
    (hal : Aligned A 2) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2) :
    (@Directive.interp L R (.instr ⟨.W32, .ATOMICH op o src dst mem⟩) s q next jmp).All P =
      (next { s with
        dmem := (Mem.storeInt s.dmem A 2
          (op.apply (BitVec.ofInt 16 (Int.ofBytes bs)) ((s.regs.getRegOrZr src).take 16)).toInt)
        regs := s.regs.setRegOrZr dst ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32) }).All P :=
  interpAtomicOp_base (w := .W16) hA hsp hal hm hl _ _ _

theorem cash (o : AtomicOrder) (cmp new : RegOrZr .W32)
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s)
    (hal : Aligned A 2) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2) :
    (@Directive.interp L R (.instr ⟨.W32, .CASH o cmp new mem⟩) s q next jmp).All P =
      if BitVec.ofInt 16 (Int.ofBytes bs) = (s.regs.getRegOrZr cmp).take 16 then
        (next { s with
          dmem := Mem.storeInt s.dmem A 2 ((s.regs.getRegOrZr new).take 16).toInt
          regs := s.regs.setRegOrZr cmp ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32) }).All P
      else (next { s with
          regs := (s.regs.setRegOrZr cmp
            ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32)) }).All P :=
  interpCAS_base (w := .W16) hA hsp hal hm hl _ _ _

theorem ldaxr {w : RegWidth} (dst : RegOrZr w) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes) :
    (@Directive.interp L R (.instr ⟨w, .LDAXR dst mem⟩) s q next jmp).All P =
      (next { s with
        excl := .exclusiveAccess ⟨A, w.bytes, false, mem.tagChecked⟩
        regs := s.regs.setRegOrZr dst (BitVec.ofInt w.bits (Int.ofBytes bs)) }).All P :=
  ldxr (L := L) (R := R) (jmp := jmp) (mem := mem) dst hA hsp htag hal hm hl

theorem ldxrh (dst : RegOrZr .W32) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 2) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2) :
    (@Directive.interp L R (.instr ⟨.W32, .LDXRH dst mem⟩) s q next jmp).All P =
      (next { s with
        excl := .exclusiveAccess ⟨A, 2, false, mem.tagChecked⟩
        regs := (s.regs.setRegOrZr dst
          ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32)) }).All P := by
  show (mem.interpLoadExclusive s 2 false (fun addr s' => s'.load addr .W16 (fun val s'' =>
    s''.setRegOrZr dst (val.zeroExtend RegWidth.W32.bits) next))).All P = _
  rw [interpLoadExclusive_base hA hsp htag hal hm hl]
  exact load_eq (s := { s with excl := _ }) (w := .W16) A _ bs Rest hm hl

theorem ldaxrb (dst : RegOrZr .W32) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 1) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1) :
    (@Directive.interp L R (.instr ⟨.W32, .LDAXRB dst mem⟩) s q next jmp).All P =
      (next { s with
        excl := .exclusiveAccess ⟨A, 1, false, mem.tagChecked⟩
        regs := (s.regs.setRegOrZr dst
          ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32)) }).All P := by
  show (mem.interpLoadExclusive s 1 false (fun addr s' => s'.load addr .W8 (fun val s'' =>
    s''.setRegOrZr dst (val.zeroExtend RegWidth.W32.bits) next))).All P = _
  rw [interpLoadExclusive_base hA hsp htag hal hm hl]
  exact load_eq (s := { s with excl := _ }) (w := .W8) A _ bs Rest hm hl

theorem ldaxrh (dst : RegOrZr .W32) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 2) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2) :
    (@Directive.interp L R (.instr ⟨.W32, .LDAXRH dst mem⟩) s q next jmp).All P =
      (next { s with
        excl := .exclusiveAccess ⟨A, 2, false, mem.tagChecked⟩
        regs := (s.regs.setRegOrZr dst
          ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32)) }).All P := by
  show (mem.interpLoadExclusive s 2 false (fun addr s' => s'.load addr .W16 (fun val s'' =>
    s''.setRegOrZr dst (val.zeroExtend RegWidth.W32.bits) next))).All P = _
  rw [interpLoadExclusive_base hA hsp htag hal hm hl]
  exact load_eq (s := { s with excl := _ }) (w := .W16) A _ bs Rest hm hl

theorem stxrh (st : RegOrZr .W32) (src : RegOrZr .W32) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 2) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2)
    (hkn : Known s A 2) (hres : Reserved mem 2 false s) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false) :
    (@Directive.interp L R (.instr ⟨.W32, .STXRH st src mem⟩) s q next jmp).All P =
      ((next (passSt s st A 2 ((s.regs.getRegOrZr src).take 16))).All P ∧
        (next (failSt s st)).All P) :=
  interpStoreExclusiveOverlaps_reserved hA hsp htag hal hm hl hkn hres hov hbase next

theorem stlxrb (st : RegOrZr .W32) (src : RegOrZr .W32) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 1) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1)
    (hkn : Known s A 1) (hres : Reserved mem 1 false s) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false) :
    (@Directive.interp L R (.instr ⟨.W32, .STLXRB st src mem⟩) s q next jmp).All P =
      ((next (passSt s st A 1 ((s.regs.getRegOrZr src).take 8))).All P ∧
        (next (failSt s st)).All P) :=
  interpStoreExclusiveOverlaps_reserved hA hsp htag hal hm hl hkn hres hov hbase next

theorem stlxrh (st : RegOrZr .W32) (src : RegOrZr .W32) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 2) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2)
    (hkn : Known s A 2) (hres : Reserved mem 2 false s) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false) :
    (@Directive.interp L R (.instr ⟨.W32, .STLXRH st src mem⟩) s q next jmp).All P =
      ((next (passSt s st A 2 ((s.regs.getRegOrZr src).take 16))).All P ∧
        (next (failSt s st)).All P) :=
  interpStoreExclusiveOverlaps_reserved hA hsp htag hal hm hl hkn hres hov hbase next

theorem stxrb_open (st : RegOrZr .W32) (src : RegOrZr .W32) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 1) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1)
    (hopen : s.excl = .openAccess) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false) :
    (@Directive.interp L R (.instr ⟨.W32, .STXRB st src mem⟩) s q next jmp).All P =
      (next (failSt s st)).All P :=
  interpStoreExclusiveOverlaps_open hA hsp htag hal hm hl hopen hov hbase next

theorem stxrh_open (st : RegOrZr .W32) (src : RegOrZr .W32) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 2) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2)
    (hopen : s.excl = .openAccess) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false) :
    (@Directive.interp L R (.instr ⟨.W32, .STXRH st src mem⟩) s q next jmp).All P =
      (next (failSt s st)).All P :=
  interpStoreExclusiveOverlaps_open hA hsp htag hal hm hl hopen hov hbase next

theorem stlxrb_open (st : RegOrZr .W32) (src : RegOrZr .W32) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 1) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1)
    (hopen : s.excl = .openAccess) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false) :
    (@Directive.interp L R (.instr ⟨.W32, .STLXRB st src mem⟩) s q next jmp).All P =
      (next (failSt s st)).All P :=
  interpStoreExclusiveOverlaps_open hA hsp htag hal hm hl hopen hov hbase next

theorem stlxrh_open (st : RegOrZr .W32) (src : RegOrZr .W32) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 2) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2)
    (hopen : s.excl = .openAccess) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false) :
    (@Directive.interp L R (.instr ⟨.W32, .STLXRH st src mem⟩) s q next jmp).All P =
      (next (failSt s st)).All P :=
  interpStoreExclusiveOverlaps_open hA hsp htag hal hm hl hopen hov hbase next

theorem stlxr {w : RegWidth} (st : RegOrZr .W32) (src : RegOrZr w) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes)
    (hkn : Known s A w.bytes) (hres : Reserved mem w.bytes false s) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false) :
    (@Directive.interp L R (.instr ⟨w, .STLXR st src mem⟩) s q next jmp).All P =
      ((next (passSt s st A w.bytes (s.regs.getRegOrZr src))).All P ∧
        (next (failSt s st)).All P) :=
  interpStoreExclusiveOverlaps_reserved hA hsp htag hal hm hl hkn hres hov hbase next

theorem stlxr_open {w : RegWidth} (st : RegOrZr .W32) (src : RegOrZr w) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes)
    (hopen : s.excl = .openAccess) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false) :
    (@Directive.interp L R (.instr ⟨w, .STLXR st src mem⟩) s q next jmp).All P =
      (next (failSt s st)).All P :=
  interpStoreExclusiveOverlaps_open hA hsp htag hal hm hl hopen hov hbase next

theorem stlxp {w : RegWidth} (st : RegOrZr .W32) (src1 src2 : RegOrZr w) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.pair.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = w.pair.bytes) (hkn : Known s A w.pair.bytes)
    (hres : Reserved mem w.pair.bytes true s) (hov : (st.same src1 || st.same src2) = false)
    (hbase : st.isBase mem.base = false) :
    (@Directive.interp L R (.instr ⟨w, .STLXP st src1 src2 mem⟩) s q next jmp).All P =
      ((next (passSt s st A w.pair.bytes
        (s.regs.getRegOrZr src2 ++ s.regs.getRegOrZr src1))).All P ∧
        (next (failSt s st)).All P) :=
  interpStoreExclusiveOverlaps_reserved hA hsp htag hal hm hl hkn hres hov hbase next

theorem stxp_open {w : RegWidth} (st : RegOrZr .W32) (src1 src2 : RegOrZr w)
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s)
    (htag : tagged A = false) (hal : Aligned A w.pair.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = w.pair.bytes) (hopen : s.excl = .openAccess)
    (hov : (st.same src1 || st.same src2) = false) (hbase : st.isBase mem.base = false) :
    (@Directive.interp L R (.instr ⟨w, .STXP st src1 src2 mem⟩) s q next jmp).All P =
      (next (failSt s st)).All P :=
  interpStoreExclusiveOverlaps_open hA hsp htag hal hm hl hopen hov hbase next

theorem stlxp_open {w : RegWidth} (st : RegOrZr .W32) (src1 src2 : RegOrZr w)
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s)
    (htag : tagged A = false) (hal : Aligned A w.pair.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = w.pair.bytes) (hopen : s.excl = .openAccess)
    (hov : (st.same src1 || st.same src2) = false) (hbase : st.isBase mem.base = false) :
    (@Directive.interp L R (.instr ⟨w, .STLXP st src1 src2 mem⟩) s q next jmp).All P =
      (next (failSt s st)).All P :=
  interpStoreExclusiveOverlaps_open hA hsp htag hal hm hl hopen hov hbase next

theorem ldaxp {w : RegWidth} (dst1 dst2 : RegOrZr w) (hA : mem.eval s = A)
    (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hne : dst1.same dst2 = false) (hal : Aligned A w.pair.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.pair.bytes) :
    (@Directive.interp L R (.instr ⟨w, .LDAXP dst1 dst2 mem⟩) s q next jmp).All P =
      (next { s with
        excl := .exclusiveAccess ⟨A, w.pair.bytes, true, mem.tagChecked⟩
        regs := ((s.regs.setRegOrZr dst1
            ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' 0 w.bits)).setRegOrZr dst2
          ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' w.bits w.bits)) }).All P :=
  ldxp (L := L) (R := R) (jmp := jmp) (mem := mem) dst1 dst2 hA hsp htag hne hal hm hl

end Base

/-! ### Data processing used by the atomic blocks -/

section
variable {w : RegWidth}

/-- `subs` with an extended register (`cmp_ext` with `dst` `xzr`: `cmp w1, w2, uxtb`). -/
theorem subs_ext (dst : RegOrZr w) (src : RegOrSp w) (e : ExtRegExpr) :
    (@Directive.interp L R (.instr ⟨w, .SUBS_e dst src (.ext e)⟩) s q next jmp).All P =
      (next { s with
        regs := s.regs.setRegOrZr dst (s.regs.getRegOrSp src -
          BitVec.ofInt w.bits ((s.regs.getRegOrZr64 e.reg.reg.base).apply_extend e.ext))
        status := (StatusFlags.subs (s.regs.getRegOrSp src -
            BitVec.ofInt w.bits ((s.regs.getRegOrZr64 e.reg.reg.base).apply_extend e.ext))
          (s.regs.getRegOrSp src)
          (BitVec.ofInt w.bits
            ((s.regs.getRegOrZr64 e.reg.reg.base).apply_extend e.ext))) }).All P :=
  rfl

/-- **`cmp` with an extended register** (`subs` to `xzr`). -/
theorem cmp_ext (src : RegOrSp w) (e : ExtRegExpr) :
    (@Directive.interp L R (.instr ⟨w, .SUBS_e (.low .XZR w) src (.ext e)⟩) s q next jmp).All P =
      (next { s with
        status := (StatusFlags.subs (s.regs.getRegOrSp src -
            BitVec.ofInt w.bits ((s.regs.getRegOrZr64 e.reg.reg.base).apply_extend e.ext))
          (s.regs.getRegOrSp src)
          (BitVec.ofInt w.bits
            ((s.regs.getRegOrZr64 e.reg.reg.base).apply_extend e.ext))) }).All P := by
  rw [subs_ext, setRegOrZr_low_xzr]

theorem eor_reg (dst src : RegOrZr w) (e : ShiftRegExpr w) :
    (@Directive.interp L R (.instr ⟨w, .EOR_s dst src e⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        (s.regs.getRegOrZr src ^^^ e.interp s.regs q)) }).All P := rfl

/-- `orn` (`mvn` with `src` `xzr`). -/
theorem orn_reg (dst src : RegOrZr w) (e : ShiftRegExpr w) :
    (@Directive.interp L R (.instr ⟨w, .ORN_s dst src e⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst
        (s.regs.getRegOrZr src ||| ~~~(e.interp s.regs q))) }).All P := rfl

theorem adds_reg (dst src : RegOrZr w) (e : ShiftRegExpr w) :
    (@Directive.interp L R (.instr ⟨w, .ADDS_s dst src e⟩) s q next jmp).All P =
      (next { s with
        regs := s.regs.setRegOrZr dst (s.regs.getRegOrZr src + e.interp s.regs q)
        status := (StatusFlags.adds (s.regs.getRegOrZr src + e.interp s.regs q)
          (s.regs.getRegOrZr src) (e.interp s.regs q)) }).All P := rfl

/-- `adc`: the carry in is NZCV's C. -/
theorem adc (dst src₁ src₂ : RegOrZr w) :
    (@Directive.interp L R (.instr ⟨w, .ADC dst src₁ src₂⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst (s.regs.getRegOrZr src₁ +
        s.regs.getRegOrZr src₂ + BitVec.ofNat w.bits s.status.c.toNat)) }).All P := rfl

/-- `sbc`: the borrow is NZCV's C clear. -/
theorem sbc (dst src₁ src₂ : RegOrZr w) :
    (@Directive.interp L R (.instr ⟨w, .SBC dst src₁ src₂⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst (s.regs.getRegOrZr src₁ -
        s.regs.getRegOrZr src₂ - BitVec.ofNat w.bits (!s.status.c).toNat)) }).All P := rfl

/-- `csinc` (`cset` with both sources `xzr` and the inverted condition). -/
theorem csinc (dst src₁ src₂ : RegOrZr w) (cc : CondCode) :
    (@Directive.interp L R (.instr ⟨w, .CSINC dst src₁ src₂ cc⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr dst (if cc.interp s.status then
        s.regs.getRegOrZr src₁ else s.regs.getRegOrZr src₂ + 1#w.bits)) }).All P := rfl

/-- `ccmp` with a register: the flags of `src₁ - src₂` if `cc` holds, else `nzcv`. -/
theorem ccmp_reg (src₁ src₂ : RegOrZr w) (nzcv : Nat) (cc : CondCode) :
    (@Directive.interp L R (.instr ⟨w, .CCMP_reg src₁ src₂ nzcv cc⟩) s q next jmp).All P =
      (next { s with status := (if cc.interp s.status then
        StatusFlags.subs (s.regs.getRegOrZr src₁ - s.regs.getRegOrZr src₂)
          (s.regs.getRegOrZr src₁) (s.regs.getRegOrZr src₂)
        else StatusFlags.ofNat nzcv) }).All P := rfl

end

end Atomic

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


/-! ### Atomic and exclusive accesses (milestone 20) -/

section Atomic
variable {mem : BaseAddrExpr} {A : BitVec 64} {bs : List UInt8} {Rest : DataMem → Prop}
  {w : RegWidth}

theorem ldar {dst : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .LDAR dst mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A w.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes)
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
      (BitVec.ofInt w.bits (Int.ofBytes bs))) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldar dst hA hsp hal hm hl) h

theorem ldapr {dst : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .LDAPR dst mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A w.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes)
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
      (BitVec.ofInt w.bits (Int.ofBytes bs))) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldapr dst hA hsp hal hm hl) h

theorem stlr {src : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .STLR src mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A w.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes)
    (h : Run R p post ⟨{ s with dmem := (Mem.storeInt s.dmem A w.bytes
      (s.regs.getRegOrZr src).toInt) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.stlr src hA hsp hal hm hl) h

theorem ldarb {dst : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .LDARB dst mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A 1)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1)
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
        ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32)) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldarb dst hA hsp hal hm hl) h

theorem stlrb {src : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .STLRB src mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A 1)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1)
    (h : Run R p post ⟨{ s with dmem := (Mem.storeInt s.dmem A 1
      ((s.regs.getRegOrZr src).take 8).toInt) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.stlrb src hA hsp hal hm hl) h

theorem clrex (hk : p[k]? = some (.instr ⟨.W64, .CLREX⟩))
    (h : Run R p post ⟨{ s with excl := .openAccess }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.clrex) h

theorem atomic {w : RegWidth} {op : AtomicOp} {o : AtomicOrder} {src dst : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .ATOMIC op o src dst mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A w.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes)
    (h : Run R p post ⟨{ s with
        dmem := (Mem.storeInt s.dmem A w.bytes
          (op.apply (BitVec.ofInt w.bits (Int.ofBytes bs)) (s.regs.getRegOrZr src)).toInt)
        regs := s.regs.setRegOrZr dst (BitVec.ofInt w.bits (Int.ofBytes bs)) },
          p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.atomic op o src dst hA hsp hal hm hl) h

theorem atomicb {op : AtomicOp} {o : AtomicOrder} {src dst : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .ATOMICB op o src dst mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A 1)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1)
    (h : Run R p post ⟨{ s with
        dmem := (Mem.storeInt s.dmem A 1
          (op.apply (BitVec.ofInt 8 (Int.ofBytes bs)) ((s.regs.getRegOrZr src).take 8)).toInt)
        regs := s.regs.setRegOrZr dst ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32) },
          p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.atomicb op o src dst hA hsp hal hm hl) h

theorem cas {w : RegWidth} {o : AtomicOrder} {cmp new : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .CAS o cmp new mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A w.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes)
    (hok : BitVec.ofInt w.bits (Int.ofBytes bs) = s.regs.getRegOrZr cmp →
      Run R p post ⟨{ s with
          dmem := Mem.storeInt s.dmem A w.bytes (s.regs.getRegOrZr new).toInt
          regs := s.regs.setRegOrZr cmp (BitVec.ofInt w.bits (Int.ofBytes bs)) },
            p.toExecutable.addrOf (k + 1)⟩)
    (hne : ¬ (BitVec.ofInt w.bits (Int.ofBytes bs) = s.regs.getRegOrZr cmp) →
      Run R p post ⟨{ s with
          regs := s.regs.setRegOrZr cmp (BitVec.ofInt w.bits (Int.ofBytes bs)) },
            p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at_withResolver R hk ?_
  rw [Interp.cas o cmp new hA hsp hal hm hl]
  split
  · next hc => exact hok hc
  · next hc => exact hne hc

theorem casb {o : AtomicOrder} {cmp new : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .CASB o cmp new mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A 1)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1)
    (hok : BitVec.ofInt 8 (Int.ofBytes bs) = (s.regs.getRegOrZr cmp).take 8 →
      Run R p post ⟨{ s with
          dmem := Mem.storeInt s.dmem A 1 ((s.regs.getRegOrZr new).take 8).toInt
          regs := s.regs.setRegOrZr cmp ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32) },
            p.toExecutable.addrOf (k + 1)⟩)
    (hne : ¬ (BitVec.ofInt 8 (Int.ofBytes bs) = (s.regs.getRegOrZr cmp).take 8) →
      Run R p post ⟨{ s with
          regs := s.regs.setRegOrZr cmp ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32) },
            p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at_withResolver R hk ?_
  rw [Interp.casb o cmp new hA hsp hal hm hl]
  split
  · next hc => exact hok hc
  · next hc => exact hne hc

theorem ldxr {w : RegWidth} {dst : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .LDXR dst mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes)
    (h : Run R p post ⟨{ s with
        excl := .exclusiveAccess ⟨A, w.bytes, false, mem.tagChecked⟩
        regs := s.regs.setRegOrZr dst (BitVec.ofInt w.bits (Int.ofBytes bs)) },
          p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldxr dst hA hsp htag hal hm hl) h

theorem ldxrb {dst : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .LDXRB dst mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 1) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1)
    (h : Run R p post ⟨{ s with
        excl := .exclusiveAccess ⟨A, 1, false, mem.tagChecked⟩
        regs := s.regs.setRegOrZr dst ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32) },
          p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldxrb dst hA hsp htag hal hm hl) h

/-- The reserved store-exclusive: both its outcomes. -/
theorem stxr {w : RegWidth} {st : RegOrZr .W32} {src : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .STXR st src mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes)
    (hkn : Known s A w.bytes) (hres : Reserved mem w.bytes false s) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false)
    (hpass : Run R p post ⟨passSt s st A w.bytes (s.regs.getRegOrZr src),
      p.toExecutable.addrOf (k + 1)⟩)
    (hfail : Run R p post ⟨failSt s st, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  step_at_withResolver R hk (by
    rw [Interp.stxr st src hA hsp htag hal hm hl hkn hres hov hbase]
    exact ⟨hpass, hfail⟩)

/-- The reserved store-exclusive: both its outcomes. -/
theorem stxrb {st : RegOrZr .W32} {src : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .STXRB st src mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 1) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1)
    (hkn : Known s A 1) (hres : Reserved mem 1 false s) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false)
    (hpass : Run R p post ⟨passSt s st A 1 ((s.regs.getRegOrZr src).take 8),
      p.toExecutable.addrOf (k + 1)⟩)
    (hfail : Run R p post ⟨failSt s st, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  step_at_withResolver R hk (by
    rw [Interp.stxrb st src hA hsp htag hal hm hl hkn hres hov hbase]
    exact ⟨hpass, hfail⟩)

theorem stxr_open {w : RegWidth} {st : RegOrZr .W32} {src : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .STXR st src mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes)
    (hopen : s.excl = .openAccess) (hov : st.same src = false) (hbase : st.isBase mem.base = false)
    (h : Run R p post ⟨(failSt s st), p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.stxr_open st src hA hsp htag hal hm hl hopen hov hbase) h

/-- The reserved store-exclusive: both its outcomes. -/
theorem stxp {w : RegWidth} {st : RegOrZr .W32} {src1 src2 : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .STXP st src1 src2 mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.pair.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = w.pair.bytes) (hkn : Known s A w.pair.bytes)
    (hres : Reserved mem w.pair.bytes true s) (hov : (st.same src1 || st.same src2) = false)
    (hbase : st.isBase mem.base = false)
    (hpass : Run R p post ⟨passSt s st A w.pair.bytes
      (s.regs.getRegOrZr src2 ++ s.regs.getRegOrZr src1),
      p.toExecutable.addrOf (k + 1)⟩)
    (hfail : Run R p post ⟨failSt s st, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  step_at_withResolver R hk (by
    rw [Interp.stxp st src1 src2 hA hsp htag hal hm hl hkn hres hov hbase]
    exact ⟨hpass, hfail⟩)

theorem ldxp {w : RegWidth} {dst1 dst2 : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .LDXP dst1 dst2 mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hne : dst1.same dst2 = false) (hal : Aligned A w.pair.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.pair.bytes)
    (h : Run R p post ⟨{ s with
        excl := .exclusiveAccess ⟨A, w.pair.bytes, true, mem.tagChecked⟩
        regs := ((s.regs.setRegOrZr dst1
            ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' 0 w.bits)).setRegOrZr dst2
          ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' w.bits w.bits)) },
            p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldxp dst1 dst2 hA hsp htag hne hal hm hl) h

theorem casp {w : RegWidth} {o : AtomicOrder} {cmp1 cmp2 new1 new2 : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .CASP o cmp1 cmp2 new1 new2 mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s)
    (hal : Aligned A w.pair.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = w.pair.bytes)
    (hok : (BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' 0 w.bits =
        s.regs.getRegOrZr cmp1 ∧
          (BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' w.bits w.bits =
            s.regs.getRegOrZr cmp2 →
      Run R p post ⟨{ s with
          dmem := (Mem.storeInt s.dmem A w.pair.bytes
            ((s.regs.getRegOrZr new2 ++ s.regs.getRegOrZr new1).setWidth w.pair.bits).toInt)
          regs := ((s.regs.setRegOrZr cmp1
              ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' 0 w.bits)).setRegOrZr cmp2
            ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' w.bits w.bits)) },
              p.toExecutable.addrOf (k + 1)⟩)
    (hne : ¬ ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' 0 w.bits =
        s.regs.getRegOrZr cmp1 ∧
          (BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' w.bits w.bits =
            s.regs.getRegOrZr cmp2) →
      Run R p post ⟨{ s with
          regs := ((s.regs.setRegOrZr cmp1
              ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' 0 w.bits)).setRegOrZr cmp2
            ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' w.bits w.bits)) },
              p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at_withResolver R hk ?_
  rw [Interp.casp o cmp1 cmp2 new1 new2 hA hsp hal hm hl]
  split
  · next hc => exact hok hc
  · next hc => exact hne hc

theorem ldarh {dst : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .LDARH dst mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A 2)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2)
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
        ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32)) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldarh dst hA hsp hal hm hl) h

theorem ldaprb {dst : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .LDAPRB dst mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A 1)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1)
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
        ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32)) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldaprb dst hA hsp hal hm hl) h

theorem ldaprh {dst : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .LDAPRH dst mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A 2)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2)
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
        ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32)) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldaprh dst hA hsp hal hm hl) h

theorem stlrh {src : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .STLRH src mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A 2)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2)
    (h : Run R p post ⟨{ s with dmem := (Mem.storeInt s.dmem A 2
      ((s.regs.getRegOrZr src).take 16).toInt) },
      p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.stlrh src hA hsp hal hm hl) h

theorem atomich {op : AtomicOp} {o : AtomicOrder} {src dst : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .ATOMICH op o src dst mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A 2)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2)
    (h : Run R p post ⟨{ s with
        dmem := (Mem.storeInt s.dmem A 2
          (op.apply (BitVec.ofInt 16 (Int.ofBytes bs)) ((s.regs.getRegOrZr src).take 16)).toInt)
        regs := s.regs.setRegOrZr dst ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32) },
          p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.atomich op o src dst hA hsp hal hm hl) h

theorem cash {o : AtomicOrder} {cmp new : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .CASH o cmp new mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (hal : Aligned A 2)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2)
    (hok : BitVec.ofInt 16 (Int.ofBytes bs) = (s.regs.getRegOrZr cmp).take 16 →
      Run R p post ⟨{ s with
          dmem := Mem.storeInt s.dmem A 2 ((s.regs.getRegOrZr new).take 16).toInt
          regs := s.regs.setRegOrZr cmp ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32) },
            p.toExecutable.addrOf (k + 1)⟩)
    (hne : ¬ (BitVec.ofInt 16 (Int.ofBytes bs) = (s.regs.getRegOrZr cmp).take 16) →
      Run R p post ⟨{ s with
          regs := s.regs.setRegOrZr cmp ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32) },
            p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at_withResolver R hk ?_
  rw [Interp.cash o cmp new hA hsp hal hm hl]
  split
  · next hc => exact hok hc
  · next hc => exact hne hc

theorem ldaxr {w : RegWidth} {dst : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .LDAXR dst mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes)
    (h : Run R p post ⟨{ s with
        excl := .exclusiveAccess ⟨A, w.bytes, false, mem.tagChecked⟩
        regs := s.regs.setRegOrZr dst (BitVec.ofInt w.bits (Int.ofBytes bs)) },
          p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldaxr dst hA hsp htag hal hm hl) h

theorem ldxrh {dst : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .LDXRH dst mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 2) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2)
    (h : Run R p post ⟨{ s with
        excl := .exclusiveAccess ⟨A, 2, false, mem.tagChecked⟩
        regs := s.regs.setRegOrZr dst ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32) },
          p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldxrh dst hA hsp htag hal hm hl) h

theorem ldaxrb {dst : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .LDAXRB dst mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 1) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1)
    (h : Run R p post ⟨{ s with
        excl := .exclusiveAccess ⟨A, 1, false, mem.tagChecked⟩
        regs := s.regs.setRegOrZr dst ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32) },
          p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldaxrb dst hA hsp htag hal hm hl) h

theorem ldaxrh {dst : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .LDAXRH dst mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 2) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2)
    (h : Run R p post ⟨{ s with
        excl := .exclusiveAccess ⟨A, 2, false, mem.tagChecked⟩
        regs := s.regs.setRegOrZr dst ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32) },
          p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldaxrh dst hA hsp htag hal hm hl) h

/-- The reserved store-exclusive: both its outcomes. -/
theorem stxrh {st : RegOrZr .W32} {src : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .STXRH st src mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 2) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2)
    (hkn : Known s A 2) (hres : Reserved mem 2 false s) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false)
    (hpass : Run R p post ⟨passSt s st A 2 ((s.regs.getRegOrZr src).take 16),
      p.toExecutable.addrOf (k + 1)⟩)
    (hfail : Run R p post ⟨failSt s st, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  step_at_withResolver R hk (by
    rw [Interp.stxrh st src hA hsp htag hal hm hl hkn hres hov hbase]
    exact ⟨hpass, hfail⟩)

/-- The reserved store-exclusive: both its outcomes. -/
theorem stlxrb {st : RegOrZr .W32} {src : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .STLXRB st src mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 1) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1)
    (hkn : Known s A 1) (hres : Reserved mem 1 false s) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false)
    (hpass : Run R p post ⟨passSt s st A 1 ((s.regs.getRegOrZr src).take 8),
      p.toExecutable.addrOf (k + 1)⟩)
    (hfail : Run R p post ⟨failSt s st, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  step_at_withResolver R hk (by
    rw [Interp.stlxrb st src hA hsp htag hal hm hl hkn hres hov hbase]
    exact ⟨hpass, hfail⟩)

/-- The reserved store-exclusive: both its outcomes. -/
theorem stlxrh {st : RegOrZr .W32} {src : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .STLXRH st src mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 2) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2)
    (hkn : Known s A 2) (hres : Reserved mem 2 false s) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false)
    (hpass : Run R p post ⟨passSt s st A 2 ((s.regs.getRegOrZr src).take 16),
      p.toExecutable.addrOf (k + 1)⟩)
    (hfail : Run R p post ⟨failSt s st, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  step_at_withResolver R hk (by
    rw [Interp.stlxrh st src hA hsp htag hal hm hl hkn hres hov hbase]
    exact ⟨hpass, hfail⟩)

theorem stxrb_open {st : RegOrZr .W32} {src : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .STXRB st src mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 1) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1)
    (hopen : s.excl = .openAccess) (hov : st.same src = false) (hbase : st.isBase mem.base = false)
    (h : Run R p post ⟨(failSt s st), p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.stxrb_open st src hA hsp htag hal hm hl hopen hov hbase) h

theorem stxrh_open {st : RegOrZr .W32} {src : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .STXRH st src mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 2) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2)
    (hopen : s.excl = .openAccess) (hov : st.same src = false) (hbase : st.isBase mem.base = false)
    (h : Run R p post ⟨(failSt s st), p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.stxrh_open st src hA hsp htag hal hm hl hopen hov hbase) h

theorem stlxrb_open {st : RegOrZr .W32} {src : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .STLXRB st src mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 1) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1)
    (hopen : s.excl = .openAccess) (hov : st.same src = false) (hbase : st.isBase mem.base = false)
    (h : Run R p post ⟨(failSt s st), p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.stlxrb_open st src hA hsp htag hal hm hl hopen hov hbase) h

theorem stlxrh_open {st : RegOrZr .W32} {src : RegOrZr .W32}
    (hk : p[k]? = some (.instr ⟨.W32, .STLXRH st src mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A 2) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2)
    (hopen : s.excl = .openAccess) (hov : st.same src = false) (hbase : st.isBase mem.base = false)
    (h : Run R p post ⟨(failSt s st), p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.stlxrh_open st src hA hsp htag hal hm hl hopen hov hbase) h

/-- The reserved store-exclusive: both its outcomes. -/
theorem stlxr {w : RegWidth} {st : RegOrZr .W32} {src : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .STLXR st src mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes)
    (hkn : Known s A w.bytes) (hres : Reserved mem w.bytes false s) (hov : st.same src = false)
    (hbase : st.isBase mem.base = false)
    (hpass : Run R p post ⟨passSt s st A w.bytes (s.regs.getRegOrZr src),
      p.toExecutable.addrOf (k + 1)⟩)
    (hfail : Run R p post ⟨failSt s st, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  step_at_withResolver R hk (by
    rw [Interp.stlxr st src hA hsp htag hal hm hl hkn hres hov hbase]
    exact ⟨hpass, hfail⟩)

theorem stlxr_open {w : RegWidth} {st : RegOrZr .W32} {src : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .STLXR st src mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.bytes)
    (hopen : s.excl = .openAccess) (hov : st.same src = false) (hbase : st.isBase mem.base = false)
    (h : Run R p post ⟨(failSt s st), p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.stlxr_open st src hA hsp htag hal hm hl hopen hov hbase) h

/-- The reserved store-exclusive: both its outcomes. -/
theorem stlxp {w : RegWidth} {st : RegOrZr .W32} {src1 src2 : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .STLXP st src1 src2 mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.pair.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = w.pair.bytes) (hkn : Known s A w.pair.bytes)
    (hres : Reserved mem w.pair.bytes true s) (hov : (st.same src1 || st.same src2) = false)
    (hbase : st.isBase mem.base = false)
    (hpass : Run R p post ⟨passSt s st A w.pair.bytes
      (s.regs.getRegOrZr src2 ++ s.regs.getRegOrZr src1),
      p.toExecutable.addrOf (k + 1)⟩)
    (hfail : Run R p post ⟨failSt s st, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  step_at_withResolver R hk (by
    rw [Interp.stlxp st src1 src2 hA hsp htag hal hm hl hkn hres hov hbase]
    exact ⟨hpass, hfail⟩)

theorem stxp_open {w : RegWidth} {st : RegOrZr .W32} {src1 src2 : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .STXP st src1 src2 mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.pair.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = w.pair.bytes) (hopen : s.excl = .openAccess)
    (hov : (st.same src1 || st.same src2) = false) (hbase : st.isBase mem.base = false)
    (h : Run R p post ⟨(failSt s st), p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.stxp_open st src1 src2 hA hsp htag hal hm hl hopen hov hbase) h

theorem stlxp_open {w : RegWidth} {st : RegOrZr .W32} {src1 src2 : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .STLXP st src1 src2 mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hal : Aligned A w.pair.bytes) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = w.pair.bytes) (hopen : s.excl = .openAccess)
    (hov : (st.same src1 || st.same src2) = false) (hbase : st.isBase mem.base = false)
    (h : Run R p post ⟨(failSt s st), p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.stlxp_open st src1 src2 hA hsp htag hal hm hl hopen hov hbase) h

theorem ldaxp {w : RegWidth} {dst1 dst2 : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .LDAXP dst1 dst2 mem⟩))
    (hA : mem.eval s = A) (hsp : mem.base = .low .SP .W64 → SpAligned s) (htag : tagged A = false)
    (hne : dst1.same dst2 = false) (hal : Aligned A w.pair.bytes)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = w.pair.bytes)
    (h : Run R p post ⟨{ s with
        excl := .exclusiveAccess ⟨A, w.pair.bytes, true, mem.tagChecked⟩
        regs := ((s.regs.setRegOrZr dst1
            ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' 0 w.bits)).setRegOrZr dst2
          ((BitVec.ofInt w.pair.bits (Int.ofBytes bs)).extractLsb' w.bits w.bits)) },
            p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ldaxp dst1 dst2 hA hsp htag hne hal hm hl) h

theorem subs_ext {dst : RegOrZr w} {src : RegOrSp w} {e : ExtRegExpr}
    (hk : p[k]? = some (.instr ⟨w, .SUBS_e dst src (.ext e)⟩))
    (h : Run R p post ⟨{ s with
        regs := s.regs.setRegOrZr dst (s.regs.getRegOrSp src -
          BitVec.ofInt w.bits ((s.regs.getRegOrZr64 e.reg.reg.base).apply_extend e.ext))
        status := (StatusFlags.subs (s.regs.getRegOrSp src -
            BitVec.ofInt w.bits ((s.regs.getRegOrZr64 e.reg.reg.base).apply_extend e.ext))
          (s.regs.getRegOrSp src)
          (BitVec.ofInt w.bits ((s.regs.getRegOrZr64 e.reg.reg.base).apply_extend e.ext))) },
            p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.subs_ext dst src e) h

theorem cmp_ext {src : RegOrSp w} {e : ExtRegExpr}
    (hk : p[k]? = some (.instr ⟨w, .SUBS_e (.low .XZR w) src (.ext e)⟩))
    (h : Run R p post ⟨{ s with
        status := (StatusFlags.subs (s.regs.getRegOrSp src -
            BitVec.ofInt w.bits ((s.regs.getRegOrZr64 e.reg.reg.base).apply_extend e.ext))
          (s.regs.getRegOrSp src)
          (BitVec.ofInt w.bits ((s.regs.getRegOrZr64 e.reg.reg.base).apply_extend e.ext))) },
            p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.cmp_ext src e) h

theorem eor_reg {dst src : RegOrZr w} {e : ShiftRegExpr w}
    (hk : p[k]? = some (.instr ⟨w, .EOR_s dst src e⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
        (s.regs.getRegOrZr src ^^^ e.interp s.regs (range p k))) },
          p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.eor_reg dst src e) h

theorem orn_reg {dst src : RegOrZr w} {e : ShiftRegExpr w}
    (hk : p[k]? = some (.instr ⟨w, .ORN_s dst src e⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst
        (s.regs.getRegOrZr src ||| ~~~(e.interp s.regs (range p k)))) },
          p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.orn_reg dst src e) h

theorem adds_reg {dst src : RegOrZr w} {e : ShiftRegExpr w}
    (hk : p[k]? = some (.instr ⟨w, .ADDS_s dst src e⟩))
    (h : Run R p post ⟨{ s with
        regs := s.regs.setRegOrZr dst (s.regs.getRegOrZr src + e.interp s.regs (range p k))
        status := (StatusFlags.adds (s.regs.getRegOrZr src + e.interp s.regs (range p k))
          (s.regs.getRegOrZr src) (e.interp s.regs (range p k))) },
            p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.adds_reg dst src e) h

theorem adc {dst src₁ src₂ : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .ADC dst src₁ src₂⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst (s.regs.getRegOrZr src₁ +
        s.regs.getRegOrZr src₂ + BitVec.ofNat w.bits s.status.c.toNat)) },
          p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.adc dst src₁ src₂) h

theorem sbc {dst src₁ src₂ : RegOrZr w}
    (hk : p[k]? = some (.instr ⟨w, .SBC dst src₁ src₂⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst (s.regs.getRegOrZr src₁ -
        s.regs.getRegOrZr src₂ - BitVec.ofNat w.bits (!s.status.c).toNat)) },
          p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.sbc dst src₁ src₂) h

theorem csinc {dst src₁ src₂ : RegOrZr w} {cc : CondCode}
    (hk : p[k]? = some (.instr ⟨w, .CSINC dst src₁ src₂ cc⟩))
    (h : Run R p post ⟨{ s with regs := (s.regs.setRegOrZr dst (if cc.interp s.status then
        s.regs.getRegOrZr src₁ else s.regs.getRegOrZr src₂ + 1#w.bits)) },
          p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.csinc dst src₁ src₂ cc) h

theorem ccmp_reg {src₁ src₂ : RegOrZr w} {nzcv : Nat} {cc : CondCode}
    (hk : p[k]? = some (.instr ⟨w, .CCMP_reg src₁ src₂ nzcv cc⟩))
    (h : Run R p post ⟨{ s with status := (if cc.interp s.status then
        StatusFlags.subs (s.regs.getRegOrZr src₁ - s.regs.getRegOrZr src₂)
          (s.regs.getRegOrZr src₁) (s.regs.getRegOrZr src₂)
        else StatusFlags.ofNat nzcv) }, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.ccmp_reg src₁ src₂ nzcv cc) h

theorem dmb {opt : BarrierOp} (hk : p[k]? = some (.instr ⟨.W64, .DMB opt⟩))
    (h : Run R p post ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  next hk (fun _ _ _ => Interp.dmb opt) h

end Atomic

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

/-! ## Layout facts at an arbitrary layout -/

section Layout

/-- A label takes no space: the directive after it is at its address. -/
theorem addrOf_label_succ {p : Kraken.AArch64.Program} [l : Kraken.Layout p] {k : Nat}
    {lbl : Kraken.Label}
    (hk : p[k]? = some (.label lbl)) : p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k := by
  have hc : p.toExecutable.program[k]? = some { directive := .label lbl, size := l.size k } := by
    simp [Kraken.Layout.apply_getElem?, hk]
  rw [p.toExecutable.addrOf_succ hc]
  simp [Kraken.Layout.size, hk]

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

end AArch64Asm
