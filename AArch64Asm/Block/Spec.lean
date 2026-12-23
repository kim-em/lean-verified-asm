/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Block.Code
public import AArch64Asm.Step
public import Kraken.Stack
import all Kraken.Mem
import all Kraken.Separation

/-!
# AArch64 block copy and block set: the contracts

Proved for every accepted request (`CopyArgs.ok`, `SetArgs.ok`): every size `n < 2 ^ 31`, every
alignment, both move-list policies, every allowed register assignment and every layout, for both
forms (unrolled and loop):

* `CopyArgs.spec`: from `CopyArgs.pre` (the source bytes `bs` readable at `src`, the `n`
  destination bytes owned at `dst`, the rest of memory `R`, all separated; `sp` 16-byte aligned
  if a load or store runs with `sp` as its base, `CopyArgs.spPre`) to `CopyArgs.post` (the
  destination holds `bs`; the
  source unchanged, the frame predicate `R` preserved), changing only `CopyArgs.clobbers`;
* `SetArgs.spec`: likewise from `SetArgs.pre` (the fill pattern available, `Fill.Holds`, for a
  nonempty set) to
  `SetArgs.post` (the destination holds `n` copies of the byte);
* `copyVerified`/`setVerified`, the code as `Verified` fragments; `copy_eq_ok`/`set_eq_ok`:
  what the checked constructors `Block.copy`/`Block.set` return is that fragment.

The separating conjunction makes the source and destination disjoint, so overlapping copies are
outside the contract. Zero length is allowed (the code is then empty).

**Alignment is not part of the theorem.** Kraken has no data-alignment faults (only the `sp`
check), so the contracts say nothing about the addresses' alignment to `align`. With
`misaligned = false` the code relies on the effective addresses being multiples of `align` so
that every access is naturally aligned on hardware (`moves_aligned`, `loopSize_aligned`); that
is the caller's obligation, discharged separately, and not established by `CopyArgs.pre` or
`SetArgs.pre`.

How:

* one access of each form is stepped by hand with the stepping lemmas of `AArch64Asm.Step`
  (`run_loadImm`, `run_storeImm` for the scaled, pair and post-indexed forms, `run_loadU`,
  `run_storeU` for the unscaled ones): a load leaves the bytes in the data registers (`Loaded`,
  `DataHolds`), and a store of registers holding the bytes writes them;
* the unrolled forms follow by induction over the move list (`copyMoves_spec`,
  `setMoves_spec`), sequencing with `FragmentSpec.seq`; the move list tiles the block
  (`moves_tiles`);
* the loops are inductions on the remaining count `j` (`copyLoop_run`, `setLoop_run`): from the
  label with `x_s = A`, `x_d = B`, `x_c = j ≥ 1` and the `j·w` bytes at `A` beside the owned
  `j·w` bytes at `B`, the run reaches the loop's end with the bytes copied and both pointers
  advanced by `j·w`; each iteration moves `w` bytes into the frame, and `cbnz` takes the branch
  back to the label (`loop_target`) exactly while `j - 1 ≠ 0`. The loop forms run it for
  `n / w` iterations, then the tail's moves from the advanced pointers (`loop_count`);
* the operand setup (`setup_spec`: `add`/`sub` of a 12-bit displacement, or `movz`/`movk` and
  an extended `add`), the count (`movInto_spec`) and the fill (`fillCode_spec`: `orr` of a
  logical immediate, or `movz`/`movk`) are straight-line code; `movInto_spec` is a bit-level
  proof of each `movk`.
-/

open Kraken (WellFormedLayout)
open Kraken.AArch64
open Kraken.Stack
open Std.ExtHashMap

@[expose] public section

open VerifiedAsm

namespace AArch64Asm.Block

open Emit (ins)
open Frame (xs xz subImm addImm movInto)

/-- Close `P m` from `h : Q m` when `P` and `Q` are the same separating conjunction up to
associativity and commutativity. -/
macro "sep_ac" h:term : tactic => `(tactic| (refine cast (congrFun ?_ _) $h; ac_rfl))

/-! ## Runs and fragment specifications -/

section

variable [PACFunction]

/-- A fragment specification from runs of the unlinked program (`SymbolResolver.empty`), from
directive 0 to the end. -/
theorem spec_of_run {p : Kraken.AArch64.Program} [lp : WellFormedLayout p]
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : ∀ s, P s → Step.Run SymbolResolver.empty p
      (fun st => st.pc = p.toExecutable.addrOf p.length ∧ Q s st.data)
      ⟨s, p.toExecutable.addrOf 0⟩) :
    Kraken.FragmentSpec machine.step p P Q := by
  intro s hs
  have := h s hs
  rw [Step.Run, Kraken.Executable.addrOf_zero] at this
  exact this

/-- **Sequencing** (`FragmentSpec.seq`), with the first part's precondition weakened. -/
theorem seq' {p₁ p₂ : Kraken.AArch64.Program} [l : WellFormedLayout (p₁ ++ p₂)]
    (hc₁ : machine.Closed p₁) (hc₂ : machine.Closed p₂)
    {P P₁ : MachineData → Prop} {Q R : MachineData → MachineData → Prop}
    (h₁ : @Kraken.FragmentSpec _ _ _ machine.step p₁ (layoutLeft l) P₁ Q) (hP : ∀ s, P s → P₁ s)
    (h₂ : ∀ s, P s → @Kraken.FragmentSpec _ _ _ machine.step p₂ (layoutRight l) (Q s)
      (fun _ s'' => R s s'')) :
    Kraken.FragmentSpec machine.step (p₁ ++ p₂) P R :=
  FragmentSpec.seq machine hc₁ hc₂ (FragmentSpec.weaken machine h₁ hP (fun _ _ _ h => h))
    (fun s hs => h₂ s hs)

/-! ## Registers -/

/-- The 64-bit value of a register or `xzr`. -/
abbrev rz (s : MachineData) (r : XRegOrXzr) : BitVec 64 := s.regs.getRegOrZr64 r

end

theorem getRegOrZr_low (regs : Reg64s) (r : XRegOrXzr) (w : RegWidth) :
    regs.getRegOrZr (.low r w) = (regs.getRegOrZr64 r).setWidth w.bits := by
  cases r <;> simp

theorem getRegOrSp_low (regs : Reg64s) (b : XRegOrSp) :
    regs.getRegOrSp (.low b .W64) = regs.getRegOrSp64 b := by
  cases b <;> simp


/-! ## Bytes held in a register -/

/-- The low `k` bytes of `v` are `cs`: a `k`-byte store of `v` writes `cs` (`toBytes_of_holds`).
A load of `k` bytes leaves the register holding them (`holds_ofInt`). -/
def Holds (k : Nat) (v : BitVec 64) (cs : List UInt8) : Prop :=
  cs.length = k ∧ v.toNat % 2 ^ (8 * k) = (Int.ofBytes cs).toNat

theorem pow8_cast (k : Nat) : (((2 ^ (8 * k) : Nat)) : Int) = 256 ^ k := by
  rw [Nat.pow_mul, Int.natCast_pow]; rfl

theorem toNat_ofBytes_lt (cs : List UInt8) : (Int.ofBytes cs).toNat < 2 ^ (8 * cs.length) := by
  have h1 := Int.ofBytes_lt cs
  have h0 := Int.ofBytes_ge_zero cs
  rw [← pow8_cast] at h1
  omega

theorem toBytes_of_holds {k : Nat} {v : BitVec 64} {cs : List UInt8} (h : Holds k v cs) :
    Int.toBytes k (v.setWidth (8 * k)).toInt = cs := by
  obtain ⟨hl, hv⟩ := h
  have e : v.setWidth (8 * k) = BitVec.ofInt (8 * k) (Int.ofBytes cs) := by
    apply BitVec.eq_of_toNat_eq
    have h0 := Int.ofBytes_ge_zero cs
    have h1 := toNat_ofBytes_lt cs
    rw [hl] at h1
    rw [BitVec.toNat_setWidth, hv, BitVec.toNat_ofInt]
    have e2 : Int.ofBytes cs % ((2 ^ (8 * k) : Nat) : Int) = Int.ofBytes cs :=
      Int.emod_eq_of_lt h0 (by omega)
    rw [e2]
  rw [e, BitVec.toInt_ofInt, show 2 ^ (8 * k) = 256 ^ k by rw [Nat.pow_mul]]
  exact Int.toBytes_bmod_ofBytes k cs hl

theorem holds_ofInt {k m : Nat} {cs : List UInt8} (hl : cs.length = k) (hm : 8 * k ≤ m)
    (hm64 : m ≤ 64) : Holds k ((BitVec.ofInt m (Int.ofBytes cs)).setWidth 64) cs := by
  refine ⟨hl, ?_⟩
  have h0 := Int.ofBytes_ge_zero cs
  have h1 := toNat_ofBytes_lt cs
  rw [hl] at h1
  have h2 : 2 ^ (8 * k) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have h3 : 2 ^ m ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hm64
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have e : Int.ofBytes cs % ((2 ^ m : Nat) : Int) = Int.ofBytes cs :=
    Int.emod_eq_of_lt h0 (by omega)
  rw [e]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The low `k ≤ 8` bytes of `rep8 b` are `k` copies of `b`. -/
theorem holds_rep8 (b : UInt8) {k : Nat} (hk : k ≤ 8) :
    Holds k (rep8 b) (List.replicate k b) := by
  have hb := b.toNat_lt
  refine ⟨List.length_replicate, ?_⟩
  simp only [rep8, BitVec.toNat_ofNat]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals simp only [List.replicate, Int.ofBytes, List.foldr]
  all_goals omega

/-! ## The accesses of a move

Every load and store the blocks emit is one of three shapes: an immediate offset (the scaled
form, or post-indexed in the loop: `loadImm`, `storeImm`), or the unscaled form (`ldur`,
`stur`: `loadU`, `storeU`). The data of a move of size `sz` is one register (`d1`), or two for
a pair (`dataRegs`); what it holds is `DataHolds`. -/

/-- The data registers a move of size `sz` writes. -/
def dataRegs (sz : Size) (d1 d2 : XReg) : List XReg := if sz = .b16 then [d1, d2] else [d1]

/-- The registers `r1` (and `r2`, for a pair) hold the bytes `cs` of a move of size `sz`. -/
def DataHolds (sz : Size) (s : MachineData) (r1 r2 : XRegOrXzr) (cs : List UInt8) : Prop :=
  match sz with
  | .b16 => cs.length = 16 ∧ Holds 8 (rz s r1) (cs.take 8) ∧ Holds 8 (rz s r2) (cs.drop 8)
  | sz => Holds sz.bytes (rz s r1) cs

/-- The immediate-offset address `[b, #c]`, with index `i`. -/
def immMem (b : XRegOrSp) (c : Int64) (i : Option Index) : AddrExpr :=
  { base := .low b .W64, off := .imm { imm := .int64 c, index := i } }

/-- The load of a move of size `sz` with an immediate offset (scaled, or with an index). -/
def loadImm (sz : Size) (b : XRegOrSp) (c : Int64) (i : Option Index) (d1 d2 : XReg) :
    Directive :=
  match sz with
  | .b16 => ins (.LDP (xz d1) (xz d2) (immMem b c i))
  | .b8 => ins (.LDR (xz d1) (.addr (immMem b c i)))
  | .b4 => ins (.LDR (wz (.reg d1)) (.addr (immMem b c i)))
  | .b2 => ins (.LDRH (wz (.reg d1)) (immMem b c i))
  | .b1 => ins (.LDRB (wz (.reg d1)) (immMem b c i))

/-- The unscaled load of a single access. -/
def loadU (sz : Size) (b : XRegOrSp) (c : Int64) (d1 : XReg) : Directive :=
  match sz with
  | .b16 | .b8 => ins (.LDUR (xz d1) ⟨.low b .W64, .int64 c⟩)
  | .b4 => ins (.LDUR (wz (.reg d1)) ⟨.low b .W64, .int64 c⟩)
  | .b2 => ins (.LDURH (wz (.reg d1)) ⟨.low b .W64, .int64 c⟩)
  | .b1 => ins (.LDURB (wz (.reg d1)) ⟨.low b .W64, .int64 c⟩)

/-- The store of a move of size `sz` with an immediate offset. -/
def storeImm (sz : Size) (b : XRegOrSp) (c : Int64) (i : Option Index) (r1 r2 : XRegOrXzr) :
    Directive :=
  match sz with
  | .b16 => ins (.STP (xzr' r1) (xzr' r2) (immMem b c i))
  | .b8 => ins (.STR (xzr' r1) (immMem b c i))
  | .b4 => ins (.STR (wz r1) (immMem b c i))
  | .b2 => ins (.STRH (wz r1) (immMem b c i))
  | .b1 => ins (.STRB (wz r1) (immMem b c i))

/-- The unscaled store of a single access. -/
def storeU (sz : Size) (b : XRegOrSp) (c : Int64) (r1 : XRegOrXzr) : Directive :=
  match sz with
  | .b16 | .b8 => ins (.STUR (xzr' r1) ⟨.low b .W64, .int64 c⟩)
  | .b4 => ins (.STUR (wz r1) ⟨.low b .W64, .int64 c⟩)
  | .b2 => ins (.STURH (wz r1) ⟨.low b .W64, .int64 c⟩)
  | .b1 => ins (.STURB (wz r1) ⟨.low b .W64, .int64 c⟩)

/-- The unrolled form's offset reaches the access through an immediate offset. -/
def immForm (sz : Size) (k : Int) : Bool := sz == .b16 || scaledOk sz k

theorem load_eq (sz : Size) (a : Addr) (o : Nat) (d1 d2 : XReg) :
    load sz a o d1 d2 = if immForm sz (a.disp + o) then
      loadImm sz a.base (.ofInt (a.disp + o)) none d1 d2
    else loadU sz a.base (.ofInt (a.disp + o)) d1 := by
  cases sz <;> simp only [load, immForm, loadImm, loadU, mem, umem, immMem, Addr.baseOp] <;>
    first | rfl | (split <;> simp_all <;> rfl)

theorem store_eq (sz : Size) (a : Addr) (o : Nat) (r1 r2 : XRegOrXzr) :
    store sz a o r1 r2 = if immForm sz (a.disp + o) then
      storeImm sz a.base (.ofInt (a.disp + o)) none r1 r2
    else storeU sz a.base (.ofInt (a.disp + o)) r1 := by
  cases sz <;> simp only [store, immForm, storeImm, storeU, mem, umem, immMem, Addr.baseOp] <;>
    first | rfl | (split <;> simp_all <;> rfl)

theorem postLoad_eq (sz : Size) (t d1 d2 : XReg) :
    postLoad sz t d1 d2 = loadImm sz (.reg t) (.ofNat sz.bytes) (some .Post) d1 d2 := by
  cases sz <;> rfl

theorem postStore_eq (sz : Size) (t : XReg) (r1 r2 : XRegOrXzr) :
    postStore sz t r1 r2 = storeImm sz (.reg t) (.ofNat sz.bytes) (some .Post) r1 r2 := by
  cases sz <;> rfl

/-! ### Bytes in memory -/

theorem eq_nil_At (a : BitVec 64) : Eq (([] : List UInt8).At a) = emp := by
  funext m
  apply propext
  simp only [emp, List.At, List.mapIdx_nil, Std.ExtHashMap.ofList_nil]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- Split the bytes at `a` after `k` of them. -/
theorem At_split (cs : List UInt8) (k : Nat) (a : BitVec 64) (hk : k ≤ cs.length)
    (hl : cs.length ≤ 2 ^ 64) :
    Eq (cs.At a) = Eq ((cs.take k).At a) ⋆ Eq ((cs.drop k).At (a + BitVec.ofNat 64 k)) := by
  have h := Mem.At_append_sep (cs.take k) (cs.drop k) a (by simp; omega)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hk] at h
  exact h

theorem add_ofNat_add (A : BitVec 64) (o k : Nat) :
    A + BitVec.ofNat 64 o + BitVec.ofNat 64 k = A + BitVec.ofNat 64 (o + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ### Running the accesses -/

section Run
variable {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p] {k : Nat}
  {post : MachineState → Prop} {s : MachineData}

section

variable [PACFunction]

/-- **A store with an immediate offset** of the bytes `cs` its data registers hold, over owned
bytes. -/
theorem run_storeImm {sz : Size} {b : XRegOrSp} {c : Int64} {i : Option Index}
    {r1 r2 : XRegOrXzr} {cs : List UInt8} {F : DataMem → Prop}
    (hk : p[k]? = some (storeImm sz b c i r1 r2)) (hsp : b = .SP → SpAligned s)
    (hd : DataHolds sz s r1 r2 cs)
    (hm : s.dmem =⋆ Owned sz.bytes (immAddr s.regs b c i) ⋆ F)
    (h : ∀ D, (D =⋆ Eq (cs.At (immAddr s.regs b c i)) ⋆ F) →
      Step.Run R p post ⟨{ s with regs := immWb s.regs b c i, dmem := D },
        p.toExecutable.addrOf (k + 1)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases sz with
  | b16 =>
    obtain ⟨hl, h1, h2⟩ := hd
    simp only [Size.bytes] at hm
    rw [show (16 : Nat) = 8 + 8 from rfl, Owned.split 8 8 _ (by decide), sep_assoc] at hm
    obtain ⟨bs1, hb1, hm1⟩ := Owned.elim hm
    rw [sep_comm_l] at hm1
    obtain ⟨bs2, hb2, hm2⟩ := Owned.elim hm1
    rw [sep_comm_l, ← sep_assoc] at hm2
    refine Step.stp (w := .W64) hk hsp hm2 hb1 hb2 (h _ ?_)
    have hs := Interp.storeInt_sep₂ hm2 hb1 hb2
      ((rz s r1).setWidth 64).toInt ((rz s r2).setWidth 64).toInt
    rw [toBytes_of_holds (k := 8) h1, toBytes_of_holds (k := 8) h2,
      ← At_split cs 8 _ (by omega) (by omega)] at hs
    simp only [xzr', getRegOrZr_low, RegWidth.bits, MemWidth.bits, RegWidth.bytes,
      MemWidth.bytes]
    exact hs
  | b8 =>
    obtain ⟨bs, hb, hm1⟩ := Owned.elim hm
    refine Step.str (w := .W64) hk hsp hm1 hb (h _ ?_)
    have hs := Mem.storeInt_sep _ 8 bs _ s.dmem ⟨hm1, hb⟩ ((rz s r1).setWidth 64).toInt
    rw [toBytes_of_holds (k := 8) hd] at hs
    simp only [xzr', getRegOrZr_low, RegWidth.bits, MemWidth.bits, RegWidth.bytes,
      MemWidth.bytes]
    exact hs
  | b4 =>
    obtain ⟨bs, hb, hm1⟩ := Owned.elim hm
    refine Step.str (w := .W32) hk hsp hm1 hb (h _ ?_)
    have hs := Mem.storeInt_sep _ 4 bs _ s.dmem ⟨hm1, hb⟩ ((rz s r1).setWidth 32).toInt
    rw [toBytes_of_holds (k := 4) hd] at hs
    simp only [wz, getRegOrZr_low, RegWidth.bits, MemWidth.bits, RegWidth.bytes,
      MemWidth.bytes]
    exact hs
  | b2 =>
    obtain ⟨bs, hb, hm1⟩ := Owned.elim hm
    refine Step.strh hk hsp hm1 hb (h _ ?_)
    have hs := Mem.storeInt_sep _ 2 bs _ s.dmem ⟨hm1, hb⟩ ((rz s r1).setWidth 16).toInt
    rw [toBytes_of_holds (k := 2) hd] at hs
    simp only [wz, getRegOrZr_low, RegWidth.bits, MemWidth.bits,
      BitVec.setWidth_setWidth_of_le _ (show 16 ≤ 32 by decide)]
    exact hs
  | b1 =>
    obtain ⟨bs, hb, hm1⟩ := Owned.elim hm
    refine Step.strb hk hsp hm1 hb (h _ ?_)
    have hs := Mem.storeInt_sep _ 1 bs _ s.dmem ⟨hm1, hb⟩ ((rz s r1).setWidth 8).toInt
    rw [toBytes_of_holds (k := 1) hd] at hs
    simp only [wz, getRegOrZr_low, RegWidth.bits, MemWidth.bits,
      BitVec.setWidth_setWidth_of_le _ (show 8 ≤ 32 by decide)]
    exact hs

/-- **An unscaled store** (a single access) of the bytes `cs` its data register holds. -/
theorem run_storeU {sz : Size} {b : XRegOrSp} {c : Int64} {r1 r2 : XRegOrXzr}
    {cs : List UInt8} {F : DataMem → Prop} (hsz : sz ≠ .b16)
    (hk : p[k]? = some (storeU sz b c r1)) (hsp : b = .SP → SpAligned s)
    (hd : DataHolds sz s r1 r2 cs)
    (hm : s.dmem =⋆ Owned sz.bytes (immAddr s.regs b c none) ⋆ F)
    (h : ∀ D, (D =⋆ Eq (cs.At (immAddr s.regs b c none)) ⋆ F) →
      Step.Run R p post ⟨{ s with dmem := D }, p.toExecutable.addrOf (k + 1)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  simp only [immAddr_none] at hm h
  cases sz with
  | b16 => exact absurd rfl hsz
  | b8 =>
    obtain ⟨bs, hb, hm1⟩ := Owned.elim hm
    refine Step.stur (w := .W64) hk hsp hm1 hb (h _ ?_)
    have hs := Mem.storeInt_sep _ 8 bs _ s.dmem ⟨hm1, hb⟩ ((rz s r1).setWidth 64).toInt
    rw [toBytes_of_holds (k := 8) hd] at hs
    simp only [xzr', getRegOrZr_low, RegWidth.bits, MemWidth.bits, RegWidth.bytes,
      MemWidth.bytes]
    exact hs
  | b4 =>
    obtain ⟨bs, hb, hm1⟩ := Owned.elim hm
    refine Step.stur (w := .W32) hk hsp hm1 hb (h _ ?_)
    have hs := Mem.storeInt_sep _ 4 bs _ s.dmem ⟨hm1, hb⟩ ((rz s r1).setWidth 32).toInt
    rw [toBytes_of_holds (k := 4) hd] at hs
    simp only [wz, getRegOrZr_low, RegWidth.bits, MemWidth.bits, RegWidth.bytes,
      MemWidth.bytes]
    exact hs
  | b2 =>
    obtain ⟨bs, hb, hm1⟩ := Owned.elim hm
    refine Step.sturh hk hsp hm1 hb (h _ ?_)
    have hs := Mem.storeInt_sep _ 2 bs _ s.dmem ⟨hm1, hb⟩ ((rz s r1).setWidth 16).toInt
    rw [toBytes_of_holds (k := 2) hd] at hs
    simp only [wz, getRegOrZr_low, RegWidth.bits, MemWidth.bits,
      BitVec.setWidth_setWidth_of_le _ (show 16 ≤ 32 by decide)]
    exact hs
  | b1 =>
    obtain ⟨bs, hb, hm1⟩ := Owned.elim hm
    refine Step.sturb hk hsp hm1 hb (h _ ?_)
    have hs := Mem.storeInt_sep _ 1 bs _ s.dmem ⟨hm1, hb⟩ ((rz s r1).setWidth 8).toInt
    rw [toBytes_of_holds (k := 1) hd] at hs
    simp only [wz, getRegOrZr_low, RegWidth.bits, MemWidth.bits,
      BitVec.setWidth_setWidth_of_le _ (show 8 ≤ 32 by decide)]
    exact hs

/-- What a load of a move leaves in the registers `regs`, from `regs₀` (the registers after the
access's writeback, if any): the data registers hold the bytes, and every other register and
`sp` are as in `regs₀`. -/
structure Loaded (sz : Size) (d1 d2 : XReg) (cs : List UInt8) (s : MachineData) (regs₀ : Reg64s)
    (regs : Reg64s) : Prop where
  holds : DataHolds sz { s with regs } (.reg d1) (.reg d2) cs
  others : ∀ r, r ∉ dataRegs sz d1 d2 → regs.getXReg r = regs₀.getXReg r
  sp : regs.SP = regs₀.SP

end

theorem loaded_one {sz : Size} {d1 d2 : XReg} {cs : List UInt8} {regs₀ : Reg64s} {m : Nat}
    (hsz : sz ≠ .b16) (hl : cs.length = sz.bytes) (hm : 8 * sz.bytes ≤ m) (hm64 : m ≤ 64) :
    Loaded sz d1 d2 cs s regs₀
      (regs₀.setXReg d1 ((BitVec.ofInt m (Int.ofBytes cs)).setWidth 64)) := by
  refine ⟨?_, fun r hr => getXReg_setXReg_ne _ _ ?_, SP_setXReg ..⟩
  · have := holds_ofInt (k := sz.bytes) hl hm hm64
    cases sz <;> first | exact absurd rfl hsz |
      simpa [DataHolds, rz, getXReg_setXReg_self] using this
  · intro h; subst h; simp [dataRegs, hsz] at hr

section

variable [PACFunction]

/-- **A load with an immediate offset** (scaled, or with an index) of framed-off bytes. -/
theorem run_loadImm {sz : Size} {b : XRegOrSp} {c : Int64} {i : Option Index} {d1 d2 : XReg}
    {cs : List UInt8} {F : DataMem → Prop}
    (hk : p[k]? = some (loadImm sz b c i d1 d2)) (hsp : b = .SP → SpAligned s)
    (hl : cs.length = sz.bytes) (hne : sz = .b16 → d1 ≠ d2)
    (hm : s.dmem =⋆ Eq (cs.At (immAddr s.regs b c i)) ⋆ F)
    (h : ∀ regs, Loaded sz d1 d2 cs s (immWb s.regs b c i) regs →
      Step.Run R p post ⟨{ s with regs }, p.toExecutable.addrOf (k + 1)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases sz with
  | b16 =>
    have hne := hne rfl
    simp only [Size.bytes] at hl
    rw [At_split cs 8 _ (by omega) (by omega)] at hm
    refine Step.ldp (w := .W64) (bs := cs.take 8) (bs₂ := cs.drop 8) hk hsp hm
      (by simp [hl]) (by simp [hl]) (h _ ?_)
    simp only [xz, setRegOrZr_low_reg, BitVec.setWidth_eq]
    refine ⟨?_, fun r hr => ?_, ?_⟩
    · simp only [DataHolds, rz, getRegOrZr64_reg,
        getXReg_setXReg_self, getXReg_setXReg_ne _ _ hne, UInt64.toBitVec_ofBitVec]
      exact ⟨hl, by simpa using holds_ofInt (m := 64) (by simp [hl]) (by decide) (by decide),
        by simpa using holds_ofInt (m := 64) (by simp [hl]) (by decide) (by decide)⟩
    · simp only [dataRegs, ite_true, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [getXReg_setXReg_ne _ _ hr.1, getXReg_setXReg_ne _ _ hr.2]
    · simp only [SP_setXReg]
  | b8 =>
    refine Step.ldr (w := .W64) hk hsp hm hl (h _ ?_)
    simp only [xz, setRegOrZr_low_reg]
    simpa using loaded_one (sz := .b8) (m := 64) (s := s) (d2 := d2) (by decide) hl
      (by decide) (by decide)
  | b4 =>
    refine Step.ldr (w := .W32) hk hsp hm hl (h _ ?_)
    simp only [wz, setRegOrZr_low_reg]
    exact loaded_one (sz := .b4) (m := 32) (s := s) (d2 := d2) (by decide) hl
      (by decide) (by decide)
  | b2 =>
    refine Step.ldrh hk hsp hm hl (h _ ?_)
    simp only [wz, setRegOrZr_low_reg]
    have e : ((BitVec.ofInt 16 (Int.ofBytes cs)).setWidth 32).setWidth 64 =
        (BitVec.ofInt 16 (Int.ofBytes cs)).setWidth 64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
    rw [e]
    exact loaded_one (sz := .b2) (m := 16) (s := s) (d2 := d2) (by decide) hl
      (by decide) (by decide)
  | b1 =>
    refine Step.ldrb hk hsp hm hl (h _ ?_)
    simp only [wz, setRegOrZr_low_reg]
    have e : ((BitVec.ofInt 8 (Int.ofBytes cs)).setWidth 32).setWidth 64 =
        (BitVec.ofInt 8 (Int.ofBytes cs)).setWidth 64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
    rw [e]
    exact loaded_one (sz := .b1) (m := 8) (s := s) (d2 := d2) (by decide) hl
      (by decide) (by decide)

/-- **An unscaled load** (a single access) of framed-off bytes. -/
theorem run_loadU {sz : Size} {b : XRegOrSp} {c : Int64} {d1 d2 : XReg}
    {cs : List UInt8} {F : DataMem → Prop} (hsz : sz ≠ .b16)
    (hk : p[k]? = some (loadU sz b c d1)) (hsp : b = .SP → SpAligned s)
    (hl : cs.length = sz.bytes)
    (hm : s.dmem =⋆ Eq (cs.At (immAddr s.regs b c none)) ⋆ F)
    (h : ∀ regs, Loaded sz d1 d2 cs s s.regs regs →
      Step.Run R p post ⟨{ s with regs }, p.toExecutable.addrOf (k + 1)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  simp only [immAddr_none] at hm
  cases sz with
  | b16 => exact absurd rfl hsz
  | b8 =>
    refine Step.ldur (w := .W64) hk hsp hm hl (h _ ?_)
    simp only [xz, setRegOrZr_low_reg]
    simpa using loaded_one (sz := .b8) (m := 64) (s := s) (d2 := d2) (by decide) hl
      (by decide) (by decide)
  | b4 =>
    refine Step.ldur (w := .W32) hk hsp hm hl (h _ ?_)
    simp only [wz, setRegOrZr_low_reg]
    exact loaded_one (sz := .b4) (m := 32) (s := s) (d2 := d2) (by decide) hl
      (by decide) (by decide)
  | b2 =>
    refine Step.ldurh hk hsp hm hl (h _ ?_)
    simp only [wz, setRegOrZr_low_reg]
    have e : ((BitVec.ofInt 16 (Int.ofBytes cs)).setWidth 32).setWidth 64 =
        (BitVec.ofInt 16 (Int.ofBytes cs)).setWidth 64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
    rw [e]
    exact loaded_one (sz := .b2) (m := 16) (s := s) (d2 := d2) (by decide) hl
      (by decide) (by decide)
  | b1 =>
    refine Step.ldurb hk hsp hm hl (h _ ?_)
    simp only [wz, setRegOrZr_low_reg]
    have e : ((BitVec.ofInt 8 (Int.ofBytes cs)).setWidth 32).setWidth 64 =
        (BitVec.ofInt 8 (Int.ofBytes cs)).setWidth 64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
    rw [e]
    exact loaded_one (sz := .b1) (m := 8) (s := s) (d2 := d2) (by decide) hl
      (by decide) (by decide)

end

/-- The address of a move at offset `o` from `a`: `a`'s value plus `o`. -/
theorem immAddr_at (regs : Reg64s) (a : Addr) (o : Nat) :
    immAddr regs a.base (.ofInt (a.disp + o)) none =
      regs.getRegOrSp64 a.base + BitVec.ofInt 64 a.disp + BitVec.ofNat 64 o := by
  simp only [immAddr_none, Int64.toBitVec_ofInt, BitVec.ofInt_add, BitVec.ofInt_natCast,
    BitVec.add_assoc]

section

variable [PACFunction]

/-- **The load of a move** of the unrolled form, whichever addressing form it takes. -/
theorem run_load {sz : Size} {a : Addr} {o : Nat} {d1 d2 : XReg} {cs : List UInt8}
    {F : DataMem → Prop} (hk : p[k]? = some (load sz a o d1 d2))
    (hsp : a.base = .SP → SpAligned s) (hl : cs.length = sz.bytes) (hne : sz = .b16 → d1 ≠ d2)
    (hm : s.dmem =⋆ Eq (cs.At (a.val s + BitVec.ofNat 64 o)) ⋆ F)
    (h : ∀ regs, Loaded sz d1 d2 cs s s.regs regs →
      Step.Run R p post ⟨{ s with regs }, p.toExecutable.addrOf (k + 1)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  rw [Addr.val, ← immAddr_at] at hm
  rw [load_eq] at hk
  split at hk
  · exact run_loadImm hk hsp hl hne hm h
  · rename_i hf
    exact run_loadU (d2 := d2) (fun h => by subst h; simp [immForm] at hf) hk hsp hl hm h

/-- **The store of a move** of the unrolled form. -/
theorem run_store {sz : Size} {a : Addr} {o : Nat} {r1 r2 : XRegOrXzr} {cs : List UInt8}
    {F : DataMem → Prop} (hk : p[k]? = some (store sz a o r1 r2))
    (hsp : a.base = .SP → SpAligned s) (hd : DataHolds sz s r1 r2 cs)
    (hm : s.dmem =⋆ Owned sz.bytes (a.val s + BitVec.ofNat 64 o) ⋆ F)
    (h : ∀ D, (D =⋆ Eq (cs.At (a.val s + BitVec.ofNat 64 o)) ⋆ F) →
      Step.Run R p post ⟨{ s with dmem := D }, p.toExecutable.addrOf (k + 1)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  rw [Addr.val, ← immAddr_at] at hm h
  rw [store_eq] at hk
  split at hk
  · exact run_storeImm hk hsp hd hm (by simpa using h)
  · rename_i hf
    exact run_storeU (fun h => by subst h; simp [immForm] at hf) hk hsp hd hm h

end

/-- A base that is not one of the data registers keeps its value across a load. -/
theorem Loaded.base {sz : Size} {d1 d2 : XReg} {cs : List UInt8} {regs₀ regs : Reg64s}
    (hL : Loaded sz d1 d2 cs s regs₀ regs) {b : XRegOrSp}
    (hb : ∀ r ∈ dataRegs sz d1 d2, b ≠ .reg r) : regs.getRegOrSp64 b = regs₀.getRegOrSp64 b := by
  cases b with
  | reg r => simp only [getRegOrSp64_reg, hL.others r (fun h => hb r h rfl)]
  | SP => simp only [getRegOrSp64_sp, hL.sp]

end Run

/-! ## Clobbers -/

/-- Agreement outside `xregs := rs`, from the registers one by one. -/
theorem agree_xregs {rs : List XReg} {s s' : MachineData}
    (hr : ∀ r, r ∉ rs → s'.regs.getXReg r = s.regs.getXReg r) (hsp : s'.regs.SP = s.regs.SP)
    (hst : s'.status = s.status) (he : s'.excl = s.excl) (hu : s'.unknownMem = s.unknownMem)
    (hp : s'.pauth = s.pauth) (ht : s'.tpidrEL0 = s.tpidrEL0) :
    ({ xregs := rs } : Clobbers).Agree s s' :=
  ⟨hr, fun _ => hsp, fun _ => hst, fun _ => he, fun _ => hu, hp, ht⟩

/-- Agreement over `xregs := a`, then `b`, is agreement over any `c` containing both. -/
theorem agree_trans_xregs {a b c : List XReg} {s s' s'' : MachineData}
    (h₁ : ({ xregs := a } : Clobbers).Agree s s') (h₂ : ({ xregs := b } : Clobbers).Agree s' s'')
    (h : ∀ r, r ∈ a ∨ r ∈ b → r ∈ c) : ({ xregs := c } : Clobbers).Agree s s'' :=
  Clobbers.Agree.mono ⟨fun r hr => h r (by simpa using hr), fun h => by simp at h,
    fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩ (h₁.trans h₂)

theorem agree_sub_xregs {a c : List XReg} {s s' : MachineData}
    (h₁ : ({ xregs := a } : Clobbers).Agree s s') (h : ∀ r ∈ a, r ∈ c) :
    ({ xregs := c } : Clobbers).Agree s s' :=
  Clobbers.Agree.mono ⟨h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h,
    fun h => by simp at h⟩ h₁

/-- `sp` is 16-byte aligned if `a` is addressed through it. -/
def Addr.SpOk (a : Addr) (s : MachineData) : Prop := a.base = .SP → SpAligned s

instance (a : Addr) (s : MachineData) : Decidable (a.SpOk s) :=
  inferInstanceAs (Decidable (a.base = .SP → SpAligned s))

/-! ## The unrolled copy -/

section

variable [PACFunction]

theorem usedLabels_nil {p : Kraken.AArch64.Program} (h : p.flatMap Directive.usedLabels = []) :
    machine.Closed p := by
  intro x hx
  simp only [h, List.not_mem_nil] at hx

/-- **One move** `(o, sz)` of the unrolled copy: the bytes `cs` at `A + o` are copied to the
owned bytes at `B + o`, through the data registers. -/
theorem copyMove_spec (sz : Size) (src dst : Addr) (o : Nat) (d1 d2 : XReg)
    [l : WellFormedLayout [load sz src o d1 d2, store sz dst o (.reg d1) (.reg d2)]]
    (A B : BitVec 64) (cs : List UInt8) (hcs : cs.length = sz.bytes) (F : DataMem → Prop)
    (hne : sz = .b16 → d1 ≠ d2) (hdst : ∀ r ∈ dataRegs sz d1 d2, dst.base ≠ .reg r) :
    Kraken.FragmentSpec machine.step [load sz src o d1 d2, store sz dst o (.reg d1) (.reg d2)]
      (fun s => src.val s = A ∧ dst.val s = B ∧ src.SpOk s ∧ dst.SpOk s ∧
        (s.dmem =⋆ Eq (cs.At (A + .ofNat 64 o)) ⋆ Owned sz.bytes (B + .ofNat 64 o) ⋆ F))
      (fun s s' => (s'.dmem =⋆ Eq (cs.At (A + .ofNat 64 o)) ⋆ Eq (cs.At (B + .ofNat 64 o)) ⋆ F) ∧
        ({ xregs := dataRegs sz d1 d2 } : Clobbers).Agree s s') := by
  apply spec_of_run
  rintro s ⟨hA, hB, hs1, hs2, hm⟩
  rw [sep_assoc, ← hA] at hm
  refine run_load (k := 0) rfl hs1 hcs hne hm fun regs hL => ?_
  have hB' : dst.val { s with regs } = B := by
    simp only [Addr.val, hL.base hdst]; exact hB
  have hm1 : s.dmem =⋆ Owned sz.bytes (dst.val { s with regs } + .ofNat 64 o) ⋆
      (Eq (cs.At (A + .ofNat 64 o)) ⋆ F) := by
    rw [hB', ← hA]; sep_ac hm
  refine run_store (k := 1) (s := { s with regs }) rfl
    (fun h => by have := hs2 h; simp only [SpAligned, hL.sp] at this ⊢; exact this)
    hL.holds hm1 fun D hD => .done _ ⟨rfl, ?_, ?_⟩
  · rw [hB'] at hD; sep_ac hD
  · exact agree_xregs (fun r hr => hL.others r hr) hL.sp rfl rfl rfl rfl rfl

end

theorem usedLabels_load (sz : Size) (a : Addr) (o : Nat) (d1 d2 : XReg) :
    Directive.usedLabels (load sz a o d1 d2) = [] := by
  rw [load_eq]; split <;> cases sz <;> rfl

theorem usedLabels_store (sz : Size) (a : Addr) (o : Nat) (r1 r2 : XRegOrXzr) :
    Directive.usedLabels (store sz a o r1 r2) = [] := by
  rw [store_eq]; split <;> cases sz <;> rfl

theorem usedLabels_copyMoves (src dst : Addr) (d1 d2 : XReg) :
    ∀ ms, (copyMoves src dst d1 d2 ms).flatMap Directive.usedLabels = []
  | [] => rfl
  | (_, _) :: ms => by
    simp only [copyMoves, List.flatMap_cons, usedLabels_load, usedLabels_store,
      usedLabels_copyMoves src dst d1 d2 ms, List.append_nil]

theorem usedLabels_setMoves (dst : Addr) (f : XRegOrXzr) :
    ∀ ms, (setMoves dst f ms).flatMap Directive.usedLabels = []
  | [] => rfl
  | (_, _) :: ms => by
    simp only [setMoves, List.flatMap_cons, usedLabels_store, usedLabels_setMoves dst f ms,
      List.append_nil]

theorem Tiles.le : ∀ {o e : Nat} {ms : List (Nat × Size)}, Tiles o ms e → o ≤ e
  | _, _, [], h => Nat.le_of_eq h
  | _, _, (_, sz) :: _, ⟨_, h⟩ => Nat.le_trans (Nat.le_add_right _ sz.bytes) (Tiles.le h)

section

variable [PACFunction]

/-- **The unrolled copy**, for any tiling `ms` of `[o, e)`: the bytes `cs` at `A + o` are
copied to the owned `[B + o, B + e)`, by induction over the moves. The data registers the moves
write are among `ds`, which the bases avoid. -/
theorem copyMoves_spec (src dst : Addr) (d1 d2 : XReg) (ds : List XReg)
    (hsrc : ∀ r ∈ ds, src.base ≠ .reg r) (hdst : ∀ r ∈ ds, dst.base ≠ .reg r) :
    ∀ (ms : List (Nat × Size)) (o e : Nat), Tiles o ms e → e ≤ 2 ^ 64 →
    (∀ m ∈ ms, m.2 = .b16 → d1 ≠ d2) → (∀ m ∈ ms, ∀ r ∈ dataRegs m.2 d1 d2, r ∈ ds) →
    ∀ (A B : BitVec 64) (cs : List UInt8), cs.length = e - o → ∀ (F : DataMem → Prop)
      [WellFormedLayout (copyMoves src dst d1 d2 ms)],
    Kraken.FragmentSpec machine.step (copyMoves src dst d1 d2 ms)
      (fun s => src.val s = A ∧ dst.val s = B ∧ src.SpOk s ∧ dst.SpOk s ∧
        (s.dmem =⋆ Eq (cs.At (A + .ofNat 64 o)) ⋆ Owned (e - o) (B + .ofNat 64 o) ⋆ F))
      (fun s s' => (s'.dmem =⋆ Eq (cs.At (A + .ofNat 64 o)) ⋆ Eq (cs.At (B + .ofNat 64 o)) ⋆ F) ∧
        ({ xregs := ds } : Clobbers).Agree s s')
  | [], o, e, ht, _, _, _, A, B, cs, hcs, F, l => by
    simp only [Tiles] at ht
    subst ht
    rw [Nat.sub_self, List.length_eq_zero_iff] at hcs
    subst hcs
    refine FragmentSpec.weaken machine (FragmentSpec.nil machine (l := l) _) (fun _ h => h) ?_
    rintro s s' ⟨-, -, -, -, hm⟩ rfl
    refine ⟨?_, Clobbers.Agree.refl _ _⟩
    rw [Nat.sub_self, Owned.zero] at hm
    simp only [eq_nil_At] at hm ⊢
    exact hm
  | (p, sz) :: ms, o, e, ⟨hp, ht⟩, he, hne, hds, A, B, cs, hcs, F, l => by
    subst hp
    have hle := Tiles.le ht
    have hw : sz.bytes ≤ cs.length := by omega
    let l' : WellFormedLayout ([load sz src p d1 d2, store sz dst p (.reg d1) (.reg d2)] ++
      copyMoves src dst d1 d2 ms) := l
    change @Kraken.FragmentSpec _ _ _ machine.step
      ([load sz src p d1 d2, store sz dst p (.reg d1) (.reg d2)] ++ copyMoves src dst d1 d2 ms)
      l' _ _
    have hsplitA := At_split cs sz.bytes (A + .ofNat 64 p) hw (by omega)
    have hsplitB : Owned (e - p) (B + .ofNat 64 p) =
        Owned sz.bytes (B + .ofNat 64 p) ⋆
          Owned (e - (p + sz.bytes)) (B + .ofNat 64 (p + sz.bytes)) := by
      rw [show e - p = sz.bytes + (e - (p + sz.bytes)) by omega, Owned.split _ _ _ (by omega),
        add_ofNat_add]
    rw [add_ofNat_add] at hsplitA
    have hc1 : (cs.take sz.bytes).length = sz.bytes := by
      rw [List.length_take, Nat.min_eq_left hw]
    have hc2 : (cs.drop sz.bytes).length = e - (p + sz.bytes) := by
      rw [List.length_drop]; omega
    have hm0 := List.mem_cons_self (a := (p, sz)) (l := ms)
    have h1 := copyMove_spec sz src dst p d1 d2 (l := layoutLeft l') A B (cs.take sz.bytes) hc1
        (Eq ((cs.drop sz.bytes).At (A + BitVec.ofNat 64 (p + sz.bytes))) ⋆
          Owned (e - (p + sz.bytes)) (B + BitVec.ofNat 64 (p + sz.bytes)) ⋆ F)
        (hne _ hm0) (fun r hr => hdst r (hds _ hm0 r hr))
    refine seq' (l := l') (usedLabels_nil (by
        simp only [List.flatMap_cons, usedLabels_load, usedLabels_store, List.flatMap_nil,
          List.append_nil]))
      (usedLabels_nil (usedLabels_copyMoves _ _ _ _ _)) h1
      (fun s ⟨hA, hB, hs1, hs2, hm⟩ => ⟨hA, hB, hs1, hs2, by
        rw [hsplitA, hsplitB] at hm; sep_ac hm⟩) ?_
    rintro s ⟨hA, hB, hs1, hs2, hm⟩
    have ih := @copyMoves_spec src dst d1 d2 ds hsrc hdst ms (p + sz.bytes) e ht he
      (fun m hm => hne m (List.mem_cons_of_mem _ hm))
      (fun m hm => hds m (List.mem_cons_of_mem _ hm)) A B (cs.drop sz.bytes) hc2
      (Eq ((cs.take sz.bytes).At (A + .ofNat 64 p)) ⋆
        Eq ((cs.take sz.bytes).At (B + .ofNat 64 p)) ⋆ F) (layoutRight l')
    refine FragmentSpec.weaken machine ih ?_ ?_
    · rintro s' ⟨hm', hag⟩
      have hr : ∀ r ∈ dataRegs sz d1 d2, s'.regs.getXReg r = s'.regs.getXReg r := fun _ _ => rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rcases hsb : src.base with r | _
        · simp only [Addr.val, hsb, getRegOrSp64_reg]
          rw [hag.1 r (fun h => hsrc r (hds _ hm0 r h) hsb)]
          simpa [Addr.val, hsb] using hA
        · simp only [Addr.val, hsb, getRegOrSp64_sp]
          rw [hag.2.1 rfl]; simpa [Addr.val, hsb] using hA
      · rcases hsb : dst.base with r | _
        · simp only [Addr.val, hsb, getRegOrSp64_reg]
          rw [hag.1 r (fun h => hdst r (hds _ hm0 r h) hsb)]
          simpa [Addr.val, hsb] using hB
        · simp only [Addr.val, hsb, getRegOrSp64_sp]
          rw [hag.2.1 rfl]; simpa [Addr.val, hsb] using hB
      · intro h; have := hs1 h; simp only [SpAligned, hag.2.1 rfl] at this ⊢; exact this
      · intro h; have := hs2 h; simp only [SpAligned, hag.2.1 rfl] at this ⊢; exact this
      · sep_ac hm'
    · rintro s' s'' ⟨-, hag⟩ ⟨hm'', hag'⟩
      refine ⟨?_, agree_trans_xregs hag hag' (fun r h => ?_)⟩
      · rw [hsplitA] at hm ⊢
        rw [hsplitB] at hm
        have hsplitB' := At_split cs sz.bytes (B + .ofNat 64 p) hw (by omega)
        rw [add_ofNat_add] at hsplitB'
        rw [hsplitB']
        sep_ac hm''
      · rcases h with h | h
        · exact hds _ hm0 r h
        · exact h

/-! ## The unrolled set -/

end

/-- A register or `xzr` outside the clobbers keeps its value. -/
theorem rz_agree {rs : List XReg} {s s' : MachineData}
    (hag : ({ xregs := rs } : Clobbers).Agree s s') {f : XRegOrXzr}
    (hf : ∀ r, f = .reg r → r ∉ rs) : rz s' f = rz s f := by
  cases f with
  | reg r => simp only [rz, getRegOrZr64_reg, hag.1 r (hf r rfl)]
  | XZR => rfl

/-- A base outside the clobbers keeps its value. -/
theorem val_agree {rs : List XReg} {s s' : MachineData}
    (hag : ({ xregs := rs } : Clobbers).Agree s s') {a : Addr}
    (ha : ∀ r ∈ rs, a.base ≠ .reg r) : a.val s' = a.val s := by
  rcases hb : a.base with r | _
  · simp only [Addr.val, hb, getRegOrSp64_reg, hag.1 r (fun h => ha r h hb)]
  · simp only [Addr.val, hb, getRegOrSp64_sp, hag.2.1 rfl]

theorem spOk_agree {c : Clobbers} {s s' : MachineData} (hag : c.Agree s s') (hc : c.sp = false)
    {a : Addr} (h : a.SpOk s) : a.SpOk s' := by
  intro hb; have := h hb; simp only [SpAligned, hag.2.1 hc] at this ⊢; exact this

/-- A register holding `rep8 b` holds every move's bytes of the fill. -/
theorem dataHolds_rep8 (sz : Size) (s : MachineData) (f : XRegOrXzr) (b : UInt8)
    (hf : rz s f = rep8 b) : DataHolds sz s f f (List.replicate sz.bytes b) := by
  cases sz <;> simp only [DataHolds, hf, Size.bytes]
  · refine ⟨List.length_replicate, ?_, ?_⟩
    · rw [List.take_replicate]; exact holds_rep8 b (by decide)
    · rw [List.drop_replicate]; exact holds_rep8 b (by decide)
  all_goals exact holds_rep8 b (by decide)

section

variable [PACFunction]

/-- **One store** `(o, sz)` of the unrolled set, from `f`, which holds `rep8 b`. -/
theorem setMove_spec (sz : Size) (dst : Addr) (o : Nat) (f : XRegOrXzr)
    [l : WellFormedLayout [store sz dst o f f]] (B : BitVec 64) (b : UInt8) (F : DataMem → Prop) :
    Kraken.FragmentSpec machine.step [store sz dst o f f]
      (fun s => dst.val s = B ∧ dst.SpOk s ∧ rz s f = rep8 b ∧
        (s.dmem =⋆ Owned sz.bytes (B + .ofNat 64 o) ⋆ F))
      (fun s s' => (s'.dmem =⋆ Eq ((List.replicate sz.bytes b).At (B + .ofNat 64 o)) ⋆ F) ∧
        ({} : Clobbers).Agree s s') := by
  apply spec_of_run
  rintro s ⟨hB, hsp, hf, hm⟩
  rw [← hB] at hm
  refine run_store (k := 0) rfl hsp (dataHolds_rep8 sz s f b hf) hm fun D hD => .done _ ⟨rfl, ?_, ?_⟩
  · rw [← hB]; exact hD
  · exact Clobbers.Agree.refl _ _

/-- **The unrolled stores** for any tiling `ms` of `[o, e)`, from `f` holding `rep8 b`, by
induction over the moves. -/
theorem setMoves_spec (dst : Addr) (f : XRegOrXzr) :
    ∀ (ms : List (Nat × Size)) (o e : Nat), Tiles o ms e → e ≤ 2 ^ 64 →
    ∀ (B : BitVec 64) (b : UInt8) (F : DataMem → Prop) [WellFormedLayout (setMoves dst f ms)],
    Kraken.FragmentSpec machine.step (setMoves dst f ms)
      (fun s => dst.val s = B ∧ dst.SpOk s ∧ rz s f = rep8 b ∧
        (s.dmem =⋆ Owned (e - o) (B + .ofNat 64 o) ⋆ F))
      (fun s s' => (s'.dmem =⋆ Eq ((List.replicate (e - o) b).At (B + .ofNat 64 o)) ⋆ F) ∧
        ({} : Clobbers).Agree s s')
  | [], o, e, ht, _, B, b, F, l => by
    simp only [Tiles] at ht
    subst ht
    refine FragmentSpec.weaken machine (FragmentSpec.nil machine (l := l) _) (fun _ h => h) ?_
    rintro s s' ⟨-, -, -, hm⟩ rfl
    refine ⟨?_, Clobbers.Agree.refl _ _⟩
    rw [Nat.sub_self, Owned.zero] at hm
    simp only [Nat.sub_self, List.replicate_zero, eq_nil_At]
    exact hm
  | (p, sz) :: ms, o, e, ⟨hp, ht⟩, he, B, b, F, l => by
    subst hp
    have hle := Tiles.le ht
    let l' : WellFormedLayout ([store sz dst p f f] ++ setMoves dst f ms) := l
    change @Kraken.FragmentSpec _ _ _ machine.step ([store sz dst p f f] ++ setMoves dst f ms) l'
      _ _
    have hsplitB : Owned (e - p) (B + .ofNat 64 p) =
        Owned sz.bytes (B + .ofNat 64 p) ⋆
          Owned (e - (p + sz.bytes)) (B + .ofNat 64 (p + sz.bytes)) := by
      rw [show e - p = sz.bytes + (e - (p + sz.bytes)) by omega, Owned.split _ _ _ (by omega),
        add_ofNat_add]
    have hsplitR : Eq ((List.replicate (e - p) b).At (B + .ofNat 64 p)) =
        Eq ((List.replicate sz.bytes b).At (B + .ofNat 64 p)) ⋆
          Eq ((List.replicate (e - (p + sz.bytes)) b).At (B + .ofNat 64 (p + sz.bytes))) := by
      rw [show e - p = sz.bytes + (e - (p + sz.bytes)) by omega,
        ← List.replicate_append_replicate,
        Mem.At_append_sep _ _ _ (by rw [List.length_replicate, List.length_replicate]; omega),
        List.length_replicate, add_ofNat_add]
    have h1 := setMove_spec sz dst p f (l := layoutLeft l') B b
      (Owned (e - (p + sz.bytes)) (B + BitVec.ofNat 64 (p + sz.bytes)) ⋆ F)
    refine seq' (l := l') (usedLabels_nil (by
        simp only [List.flatMap_cons, usedLabels_store, List.flatMap_nil, List.append_nil]))
      (usedLabels_nil (usedLabels_setMoves _ _ _)) h1
      (fun s ⟨hB, hsp, hf, hm⟩ => ⟨hB, hsp, hf, by rw [hsplitB] at hm; sep_ac hm⟩) ?_
    rintro s ⟨hB, hsp, hf, hm⟩
    have ih := @setMoves_spec dst f ms (p + sz.bytes) e ht he B b
      (Eq ((List.replicate sz.bytes b).At (B + .ofNat 64 p)) ⋆ F) (layoutRight l')
    refine FragmentSpec.weaken machine ih ?_ ?_
    · rintro s' ⟨hm', hag⟩
      refine ⟨(val_agree hag (by simp)).trans hB, spOk_agree hag rfl hsp,
        (rz_agree hag (by simp)).trans hf, ?_⟩
      sep_ac hm'
    · rintro s' s'' ⟨-, hag⟩ ⟨hm'', hag'⟩
      refine ⟨?_, agree_trans_xregs hag hag' (fun r h => by simp at h)⟩
      rw [hsplitR]
      sep_ac hm''

/-! ## `movz`/`movk` (`Frame.movInto`) -/

/-- The `movk` of the halfword of `n` at shift `j`, unless it is zero. -/
def movkPart (r : XReg) (n j : Nat) : Code :=
  (Frame.Adjust.movPart n j).map fun (v, s) => ins (.MOVK (xz r) (.int64 (.ofNat v)) (Frame.movShift s))

end

theorem testBit_of_lt {x i j : Nat} (hx : x < 2 ^ j) (h : j ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h))

theorem testBit_65535 (k : Nat) : Nat.testBit 65535 k = decide (k < 16) :=
  Nat.testBit_two_pow_sub_one 16 k

theorem movk_val (x : BitVec 64) (j v : Nat) (hv : v < 2 ^ 16)
    (hx : x.toNat < 2 ^ j) :
    ((x &&& ~~~(0xFFFF#64 <<< j)) ||| ((BitVec.ofInt 64 (Int64.ofNat v).toInt &&& 0xFFFF#64) <<< j))
      = BitVec.ofNat 64 (x.toNat + v * 2 ^ j) := by
  have hv' : BitVec.ofInt 64 (Int64.ofNat v).toInt = BitVec.ofNat 64 v := by
    rw [show (Int64.ofNat v).toInt = (Int64.ofNat v).toBitVec.toInt from rfl, BitVec.ofInt_toInt]
    simp
  rw [hv', show x.toNat + v * 2 ^ j = v <<< j ||| x.toNat by
    rw [← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq, Nat.add_comm]]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_65535, hi,
    decide_true, Bool.true_and, BitVec.testBit_toNat]
  by_cases h : i < j
  · have h' : ¬ j ≤ i := by omega
    simp only [h, h', decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.false_and, Bool.or_false, Bool.false_or]
  · have h1 : x.getLsbD i = false := by
      rw [← BitVec.testBit_toNat]; exact testBit_of_lt hx (Nat.le_of_not_lt h)
    have hji : j ≤ i := by omega
    by_cases h2 : i - j < 16
    · simp only [h, h1, h2, hji, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.and_false, Bool.and_true, Bool.or_false, Bool.false_or,
        Bool.true_and, show i - j < 64 by omega]
    · have h3 := testBit_of_lt hv (Nat.le_of_not_lt h2)
      simp only [h, h1, h2, h3, hji, decide_true, decide_false, Bool.not_false,
        Bool.and_false, Bool.and_true, Bool.or_false]

theorem movz_val (v : Nat) (hv : v < 2 ^ 16) :
    (BitVec.ofInt 64 (Int64.ofNat v).toInt &&& 0xFFFF#64) <<< (0 : Nat) = BitVec.ofNat 64 v := by
  have := movk_val 0#64 0 v hv (by decide)
  simpa using this

/-- `movInto r n` is the `movz` of halfword 0, then the `movk` of each nonzero halfword above. -/
theorem movInto_eq (r : XReg) (n : Nat) :
    movInto r n = [ins (.MOVZ (xz r) (.int64 (.ofNat (n % 2 ^ 16))) (Frame.movShift 0))] ++
      (movkPart r n 16 ++ movkPart r n 32 ++ movkPart r n 48) := by
  simp [movInto, Frame.Adjust.movParts, movkPart, List.map_append]

theorem mod_pow_add16 (n j : Nat) : n % 2 ^ (j + 16) = n % 2 ^ j + 2 ^ j * (n / 2 ^ j % 2 ^ 16) := by
  rw [Nat.pow_add, Nat.mod_mul]

section

variable [PACFunction]

/-- The `movk` of halfword `j / 16` (if nonzero) extends `n`'s low `j` bits to its low `j + 16`
bits. -/
theorem movkPart_spec (r : XReg) (n j : Nat) (hj : (Frame.movShift j).toNat = j)
    (hj64 : j + 16 ≤ 64) [l : WellFormedLayout (movkPart r n j)] :
    Kraken.FragmentSpec machine.step (movkPart r n j)
      (fun s => (s.regs.getXReg r).toBitVec = BitVec.ofNat 64 (n % 2 ^ j))
      (fun s s' => (s'.regs.getXReg r).toBitVec = BitVec.ofNat 64 (n % 2 ^ (j + 16)) ∧
        memory s' = memory s ∧ ({ xregs := [r] } : Clobbers).Agree s s') := by
  have hsplit := mod_pow_add16 n j
  by_cases h0 : n / 2 ^ j % 2 ^ 16 = 0
  · have e : movkPart r n j = [] := by simp [movkPart, Frame.Adjust.movPart, h0]
    refine FragmentSpec.of_eq machine e ?_
    intro l
    refine FragmentSpec.weaken machine (FragmentSpec.nil machine (l := l) _) (fun _ h => h) ?_
    rintro s s' h rfl
    refine ⟨?_, rfl, Clobbers.Agree.refl _ _⟩
    rw [h, hsplit, h0]; simp
  · have e : movkPart r n j =
        [ins (.MOVK (xz r) (.int64 (.ofNat (n / 2 ^ j % 2 ^ 16))) (Frame.movShift j))] := by
      simp [movkPart, Frame.Adjust.movPart, h0]
    refine FragmentSpec.of_eq machine e ?_
    intro l
    apply spec_of_run
    intro s hr
    refine Step.movk (k := 0) rfl (.done _ ⟨rfl, ?_, rfl, ?_⟩)
    · simp only [xz, getRegOrZr_low_reg, setRegOrZr_low_reg, getXReg_setXReg_self,
        UInt64.toBitVec_ofBitVec, RegWidth.bits, MemWidth.bits, hj, BitVec.setWidth_eq, hr]
      have hlt : n % 2 ^ j < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
          (Nat.pow_le_pow_right (by decide) (by omega))
      have hv : n / 2 ^ j % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
      have hx : (BitVec.ofNat 64 (n % 2 ^ j)).toNat < 2 ^ j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      rw [movk_val _ j _ hv hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hsplit, Nat.mul_comm]
    · exact agree_xregs (fun r' hr' => by
        simp only [xz, setRegOrZr_low_reg]
        exact getXReg_setXReg_ne _ _ (fun h => hr' (h ▸ List.mem_singleton_self _)))
        (by simp [xz, SP_setXReg]) rfl rfl rfl rfl rfl

end

theorem usedLabels_movkPart (r : XReg) (n j : Nat) :
    (movkPart r n j).flatMap Directive.usedLabels = [] := by
  unfold movkPart Frame.Adjust.movPart; split <;> rfl

theorem usedLabels_movInto (r : XReg) (n : Nat) :
    (movInto r n).flatMap Directive.usedLabels = [] := by
  rw [movInto_eq]
  simp only [List.flatMap_append, usedLabels_movkPart, List.append_nil]
  rfl

section

variable [PACFunction]

/-- The `movk`s of `movInto`. -/
theorem movks_spec (r : XReg) (n : Nat)
    [l : WellFormedLayout (movkPart r n 16 ++ movkPart r n 32 ++ movkPart r n 48)] :
    Kraken.FragmentSpec machine.step (movkPart r n 16 ++ movkPart r n 32 ++ movkPart r n 48)
      (fun s => (s.regs.getXReg r).toBitVec = BitVec.ofNat 64 (n % 2 ^ 16))
      (fun s s' => (s'.regs.getXReg r).toBitVec = BitVec.ofNat 64 (n % 2 ^ 64) ∧
        memory s' = memory s ∧ ({ xregs := [r] } : Clobbers).Agree s s') := by
  have hc := fun j => usedLabels_nil (usedLabels_movkPart r n j)
  have h12 : @Kraken.FragmentSpec _ _ _ machine.step (movkPart r n 16 ++ movkPart r n 32)
      (layoutLeft l)
      (fun s => (s.regs.getXReg r).toBitVec = BitVec.ofNat 64 (n % 2 ^ 16))
      (fun s s' => (s'.regs.getXReg r).toBitVec = BitVec.ofNat 64 (n % 2 ^ 48) ∧
        memory s' = memory s ∧ ({ xregs := [r] } : Clobbers).Agree s s') := by
    refine seq' (l := layoutLeft l) (hc 16) (hc 32)
      (movkPart_spec r n 16 rfl (by decide) (l := layoutLeft (layoutLeft l))) (fun _ h => h) ?_
    rintro s -
    refine FragmentSpec.weaken machine
      (movkPart_spec r n 32 rfl (by decide) (l := layoutRight (layoutLeft l)))
      (fun s1 h => h.1) ?_
    rintro s1 s2 ⟨h1, hm1, ag1⟩ ⟨h2, hm2, ag2⟩
    exact ⟨h2, hm2.trans hm1, agree_trans_xregs ag1 ag2 (fun r h => by simpa using h)⟩
  refine seq' (l := l) (Machine.closed_append (hc 16) (hc 32)) (hc 48) h12 (fun _ h => h) ?_
  rintro s -
  refine FragmentSpec.weaken machine
    (movkPart_spec r n 48 rfl (by decide) (l := layoutRight l)) (fun s1 h => h.1) ?_
  rintro s1 s2 ⟨h1, hm1, ag1⟩ ⟨h2, hm2, ag2⟩
  exact ⟨h2, hm2.trans hm1, agree_trans_xregs ag1 ag2 (fun r h => by simpa using h)⟩

/-- **`movz`/`movk r` of `n`**: `r` holds `n` modulo `2 ^ 64`, and nothing else changes. -/
theorem movInto_spec (r : XReg) (n : Nat) [lm : WellFormedLayout (movInto r n)] :
    Kraken.FragmentSpec machine.step (movInto r n) (fun _ => True)
      (fun s s' => (s'.regs.getXReg r).toBitVec = BitVec.ofNat 64 n ∧ memory s' = memory s ∧
        ({ xregs := [r] } : Clobbers).Agree s s') := by
  refine FragmentSpec.of_eq machine (movInto_eq r n) ?_
  intro l
  have hz : ∀ [lz : WellFormedLayout [ins (.MOVZ (xz r) (.int64 (.ofNat (n % 2 ^ 16)))
      (Frame.movShift 0))]], Kraken.FragmentSpec machine.step
      [ins (.MOVZ (xz r) (.int64 (.ofNat (n % 2 ^ 16))) (Frame.movShift 0))] (fun _ => True)
      (fun s s' => (s'.regs.getXReg r).toBitVec = BitVec.ofNat 64 (n % 2 ^ 16) ∧
        memory s' = memory s ∧ ({ xregs := [r] } : Clobbers).Agree s s') := by
    intro _
    apply spec_of_run
    intro s _
    refine Step.movz (k := 0) rfl (.done _ ⟨rfl, ?_, rfl, ?_⟩)
    · simp only [xz, setRegOrZr_low_reg, getXReg_setXReg_self, UInt64.toBitVec_ofBitVec,
        BitVec.setWidth_eq]
      exact movz_val _ (Nat.mod_lt _ (by decide))
    · exact agree_xregs (fun r' hr' => by
        simp only [xz, setRegOrZr_low_reg]
        exact getXReg_setXReg_ne _ _ (fun h => hr' (h ▸ List.mem_singleton_self _)))
        (by simp [xz, SP_setXReg]) rfl rfl rfl rfl rfl
  refine seq' (l := l) (usedLabels_nil rfl)
    (usedLabels_nil (by simp only [List.flatMap_append, usedLabels_movkPart, List.append_nil]))
    (hz (lz := layoutLeft l)) (fun _ _ => trivial) ?_
  rintro s -
  refine FragmentSpec.weaken machine (movks_spec r n (l := layoutRight l)) (fun s1 h => h.1) ?_
  rintro s1 s2 ⟨h1, hm1, ag1⟩ ⟨h2, hm2, ag2⟩
  refine ⟨?_, hm2.trans hm1, agree_trans_xregs ag1 ag2 (fun r h => by simpa using h)⟩
  rw [h2]; apply BitVec.eq_of_toNat_eq; simp

/-! ## The address set-up (`setup`) -/

end

theorem ofInt_int64_ofNat (n : Nat) :
    BitVec.ofInt 64 (Int64.ofNat n).toInt = BitVec.ofNat 64 n := by
  rw [show (Int64.ofNat n).toInt = (Int64.ofNat n).toBitVec.toInt from rfl, BitVec.ofInt_toInt]
  simp

theorem ofNat_dispBits (d : Int) : BitVec.ofNat 64 (dispBits d) = BitVec.ofInt 64 d := by
  apply BitVec.eq_of_toNat_eq
  simp only [dispBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have h1 : (0 : Int) ≤ d % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  have h2 : d % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos _ (by decide)
  rw [Nat.mod_eq_of_lt (by omega)]
  rfl

theorem usedLabels_setup (a : Addr) (t : XReg) :
    (setup a t).flatMap Directive.usedLabels = [] := by
  unfold setup
  split
  · rfl
  split
  · rfl
  · simp only [List.flatMap_append, usedLabels_movInto]; rfl

section

variable [PACFunction]

/-- **`t := base + disp`** (`setup`): `t` holds the operand's address, and nothing else changes. -/
theorem setup_spec (a : Addr) (t : XReg) (hb : a.base ≠ .reg t)
    [l : WellFormedLayout (setup a t)] :
    Kraken.FragmentSpec machine.step (setup a t) (fun _ => True)
      (fun s s' => (s'.regs.getXReg t).toBitVec = a.val s ∧ memory s' = memory s ∧
        ({ xregs := [t] } : Clobbers).Agree s s') := by
  have hag : ∀ (s : MachineData) (v : BitVec 64),
      ({ xregs := [t] } : Clobbers).Agree s { s with regs := s.regs.setXReg t v } :=
    fun s v => agree_xregs (fun r hr => getXReg_setXReg_ne _ _
      (fun h => hr (h ▸ List.mem_singleton_self _))) (SP_setXReg ..) rfl rfl rfl rfl rfl
  by_cases h1 : 0 ≤ a.disp ∧ a.disp < 4096
  · refine FragmentSpec.of_eq machine (show setup a t = _ by unfold setup; rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]) ?_
    intro l
    apply spec_of_run
    intro s _
    refine Step.add_imm (k := 0) rfl (.done _ ⟨rfl, ?_, rfl, ?_⟩)
    · simp only [xs, setRegOrSp_low_reg, getXReg_setXReg_self, UInt64.toBitVec_ofBitVec,
        BitVec.setWidth_eq, Bool.false_eq_true, ite_false, immValue_S0, Addr.baseOp,
        getRegOrSp_low, Addr.val]
      rw [ofInt_int64_ofNat]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
      omega
    · simp only [xs, setRegOrSp_low_reg]; exact hag _ _
  · by_cases h2 : -4096 < a.disp ∧ a.disp < 0
    · refine FragmentSpec.of_eq machine
        (show setup a t = _ by unfold setup; rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]) ?_
      intro l
      apply spec_of_run
      intro s _
      refine Step.sub_imm (k := 0) rfl (.done _ ⟨rfl, ?_, rfl, ?_⟩)
      · simp only [xs, setRegOrSp_low_reg, getXReg_setXReg_self, UInt64.toBitVec_ofBitVec,
          BitVec.setWidth_eq, Bool.false_eq_true, ite_false, immValue_S0, Addr.baseOp,
          getRegOrSp_low, Addr.val]
        rw [ofInt_int64_ofNat]
        have e : BitVec.ofInt 64 a.disp = - BitVec.ofNat 64 (-a.disp).toNat := by
          have hd : a.disp = -(((-a.disp).toNat : Nat) : Int) := by omega
          conv => lhs; rw [hd]
          rw [BitVec.ofInt_neg, BitVec.ofInt_natCast]
        rw [e, BitVec.sub_eq_add_neg]
      · simp only [xs, setRegOrSp_low_reg]; exact hag _ _
    · refine FragmentSpec.of_eq machine
        (show setup a t = _ by unfold setup; rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]) ?_
      intro l
      refine seq' (l := l) (usedLabels_nil (usedLabels_movInto _ _)) (usedLabels_nil rfl)
        (movInto_spec t (dispBits a.disp) (lm := layoutLeft l)) (fun _ _ => trivial) ?_
      rintro s -
      letI := layoutRight l
      apply spec_of_run
      rintro s1 ⟨h1', hm1, ag1⟩
      have hb1 : s1.regs.getRegOrSp64 a.base = s.regs.getRegOrSp64 a.base := by
        rcases hab : a.base with r | _
        · simp only [getRegOrSp64_reg]
          rw [ag1.1 r (fun h => hb (by rw [hab, List.mem_singleton.mp h]))]
        · simp only [getRegOrSp64_sp, ag1.2.1 rfl]
      refine Step.add_ext (k := 0) rfl (.done _ ⟨rfl, ?_, hm1, ?_⟩)
      · simp only [xs, setRegOrSp_low_reg, getXReg_setXReg_self, UInt64.toBitVec_ofBitVec,
          BitVec.setWidth_eq, Addr.baseOp, getRegOrSp_low, Addr.val, hb1, xz]
        have e : (s1.regs.getRegOrZr64 (RegOrZr.low (.reg t) RegWidth.W64).base) =
            BitVec.ofInt 64 a.disp := by
          show s1.regs.getRegOrZr64 (.reg t) = _
          rw [getRegOrZr64_reg, h1', ofNat_dispBits]
        rw [e]
        simp only [BitVec.apply_extend, BitVec.unsigned, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
          BitVec.setWidth_eq]
      · simp only [xs, setRegOrSp_low_reg]
        exact agree_trans_xregs ag1 (hag _ _) (fun r h => by simpa using h)

/-! ## The counted loop -/

end

/-- The loop's label is at its first directive. -/
theorem loop_target {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
    {l : Kraken.Label} {rest : List Directive} (hp : p = .label l :: rest) (k : Nat) :
    Step.target R p k (.label l) = p.toExecutable.addrOf 0 := by
  simp only [Step.target, evalBranchTarget_label]
  exact Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (p := p) (lbl := l)
    (by subst hp; simp [List.findIdx?_cons]))

theorem count_sub (j : Nat) (hj : 0 < j) (hj' : j < 2 ^ 64) :
    BitVec.ofNat 64 j - immValue .W64 (Int64.ofNat 1) (if false = true then .S12 else .S0) =
      BitVec.ofNat 64 (j - 1) := by
  simp only [Bool.false_eq_true, ite_false, immValue_S0]
  rw [ofInt_int64_ofNat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem ofNat_eq_zero_iff (j : Nat) (hj : j < 2 ^ 64) : BitVec.ofNat 64 j = 0 ↔ j = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj] at this
    exact this
  · rintro rfl; rfl

theorem int64_ofNat_toBitVec (n : Nat) :
    (Int64.ofNat n).toBitVec = BitVec.ofNat 64 n := by
  rw [← ofInt_int64_ofNat n]
  show _ = BitVec.ofInt 64 (Int64.ofNat n).toBitVec.toInt
  rw [BitVec.ofInt_toInt]

section Loop
variable {R : SymbolResolver}

section

variable [PACFunction]

/-- **The copy loop, run from its label** with `j ≥ 1` iterations left: by induction on `j`,
from `x_s = A`, `x_d = B`, `x_c = j` and the `j·w` source bytes `cs` at `A` beside the owned
`j·w` bytes at `B`, the run reaches the loop's end with the bytes copied and both pointers
advanced by `j·w`. The continuation form carries the frame `F`, which grows by the bytes each
iteration moved. -/
theorem copyLoop_run (sz : Size) (ts td c d1 d2 : XReg) (lbl : Kraken.Label)
    [WellFormedLayout (copyLoop sz ts td c d1 d2 lbl)]
    (hst : ts ≠ td) (hcs : c ≠ ts) (hcd : c ≠ td) (hds : ∀ r ∈ dataRegs sz d1 d2, r ≠ ts ∧
      r ≠ td ∧ r ≠ c) (hne : sz = .b16 → d1 ≠ d2) (post : MachineState → Prop) :
    ∀ (j : Nat), 0 < j → j * sz.bytes < 2 ^ 63 → ∀ (s : MachineData) (A B : BitVec 64)
      (cs : List UInt8) (F : DataMem → Prop), cs.length = j * sz.bytes →
      (s.regs.getXReg ts).toBitVec = A → (s.regs.getXReg td).toBitVec = B →
      (s.regs.getXReg c).toBitVec = BitVec.ofNat 64 j →
      (s.dmem =⋆ Eq (cs.At A) ⋆ Owned (j * sz.bytes) B ⋆ F) →
      (∀ s', (s'.dmem =⋆ Eq (cs.At A) ⋆ Eq (cs.At B) ⋆ F) →
        (s'.regs.getXReg ts).toBitVec = A + .ofNat 64 (j * sz.bytes) →
        (s'.regs.getXReg td).toBitVec = B + .ofNat 64 (j * sz.bytes) →
        ({ xregs := dataRegs sz d1 d2 ++ [ts, td, c] } : Clobbers).Agree s s' →
        post ⟨s', (copyLoop sz ts td c d1 d2 lbl).toExecutable.addrOf 5⟩) →
      Step.Run R (copyLoop sz ts td c d1 d2 lbl) post
        ⟨s, (copyLoop sz ts td c d1 d2 lbl).toExecutable.addrOf 0⟩
  | 0, h0, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h0 (Nat.lt_irrefl 0)
  | j + 1, _, hjw, s, A, B, cs, F, hl, hA, hB, hC, hm, hpost => by
    have hw := Size.bytes_pos sz
    have hw16 : sz.bytes ≤ 16 := by cases sz <;> decide
    have hjj : j + 1 ≤ (j + 1) * sz.bytes := Nat.le_mul_of_pos_right _ hw
    have hjw' : (j + 1) * sz.bytes = sz.bytes + j * sz.bytes := by
      rw [Nat.succ_mul, Nat.add_comm]
    have hle : sz.bytes ≤ cs.length := by rw [hl, hjw']; omega
    have hsA := At_split cs sz.bytes A hle (by omega)
    have hsB : Owned ((j + 1) * sz.bytes) B =
        Owned sz.bytes B ⋆ Owned (j * sz.bytes) (B + .ofNat 64 sz.bytes) := by
      rw [hjw', Owned.split _ _ _ (by omega)]
    have hc1 : (cs.take sz.bytes).length = sz.bytes := by
      rw [List.length_take, Nat.min_eq_left hle]
    have hc2 : (cs.drop sz.bytes).length = j * sz.bytes := by
      rw [List.length_drop, hl, hjw']; omega
    have hwv : (Int64.ofNat sz.bytes).toBitVec = BitVec.ofNat 64 sz.bytes :=
      int64_ofNat_toBitVec _
    -- the label
    refine Step.label (k := 0) rfl ?_
    -- the load
    have hm1 : s.dmem =⋆ Eq ((cs.take sz.bytes).At (immAddr s.regs (.reg ts)
        (.ofNat sz.bytes) (some .Post))) ⋆ (Eq ((cs.drop sz.bytes).At (A + .ofNat 64 sz.bytes)) ⋆
        Owned sz.bytes B ⋆ Owned (j * sz.bytes) (B + .ofNat 64 sz.bytes) ⋆ F) := by
      rw [hsA, hsB] at hm
      simp only [immAddr_post, getRegOrSp64_reg, hA]
      sep_ac hm
    refine run_loadImm (k := 1) (b := .reg ts) (i := some .Post)
      (by simp only [copyLoop, loopTail, List.cons_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, postLoad_eq]) (fun h => nomatch h) hc1 hne hm1 fun regs hL => ?_
    simp only [immWb_some, getRegOrSp64_reg, setRegOrSp64_reg, hA, hwv] at hL
    have hd1 : ∀ r, r ∉ dataRegs sz d1 d2 → r ≠ ts →
        regs.getXReg r = s.regs.getXReg r := fun r h1 h2 => by
      rw [hL.others r h1, getXReg_setXReg_ne _ _ h2]
    have hts : regs.getXReg ts = UInt64.ofBitVec (A + .ofNat 64 sz.bytes) := by
      rw [hL.others ts (fun h => (hds ts h).1 rfl), getXReg_setXReg_self]
    have htd : (regs.getXReg td).toBitVec = B := by
      rw [hd1 td (fun h => (hds td h).2.1 rfl) (Ne.symm hst), hB]
    have hcc : (regs.getXReg c).toBitVec = BitVec.ofNat 64 (j + 1) := by
      rw [hd1 c (fun h => (hds c h).2.2 rfl) hcs, hC]
    -- the store
    have hm2 : s.dmem =⋆ Owned sz.bytes (immAddr regs (.reg td) (.ofNat sz.bytes) (some .Post)) ⋆
        (Eq ((cs.take sz.bytes).At A) ⋆ Eq ((cs.drop sz.bytes).At (A + .ofNat 64 sz.bytes)) ⋆
          Owned (j * sz.bytes) (B + .ofNat 64 sz.bytes) ⋆ F) := by
      simp only [immAddr_post, getRegOrSp64_reg, htd]
      rw [hsA, hsB] at hm
      sep_ac hm
    refine run_storeImm (k := 2) (s := { s with regs }) (b := .reg td) (i := some .Post)
      (by simp only [copyLoop, loopTail, List.cons_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, postStore_eq]) (fun h => nomatch h) hL.holds hm2 fun D hD => ?_
    simp only [immWb_some, getRegOrSp64_reg, setRegOrSp64_reg, htd, hwv, immAddr_post] at hD ⊢
    -- the count
    refine Step.sub_imm (k := 3) rfl ?_
    simp only [xs, getRegOrSp_low_reg, setRegOrSp_low_reg, BitVec.setWidth_eq, RegWidth.bits,
      MemWidth.bits, getXReg_setXReg_ne _ _ hcd, hcc]
    rw [count_sub (j + 1) (by omega) (by omega), Nat.add_sub_cancel]
    -- the branch
    have hcz : ∀ (regs' : Reg64s), (regs'.getXReg c).toBitVec = BitVec.ofNat 64 j →
        (regs'.getRegOrZr (xz c) = 0 ↔ j = 0) := fun regs' h => by
      simp only [xz, getRegOrZr_low, getRegOrZr64_reg, RegWidth.bits, BitVec.setWidth_eq, h]
      exact ofNat_eq_zero_iff j (by omega)
    have hj1 : (((regs.setXReg td (B + BitVec.ofNat 64 sz.bytes)).setXReg c
        (BitVec.ofNat 64 j)).getXReg c).toBitVec = BitVec.ofNat 64 j := by
      rw [getXReg_setXReg_self]
    -- the first step's agreement
    have hag : ({ xregs := dataRegs sz d1 d2 ++ [ts, td, c] } : Clobbers).Agree s
        { s with regs := ((regs.setXReg td (B + BitVec.ofNat 64 sz.bytes)).setXReg c
          (BitVec.ofNat 64 j)), dmem := D } := by
      refine agree_xregs (fun r hr => ?_) ?_ rfl rfl rfl rfl rfl
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp only
        rw [getXReg_setXReg_ne _ _ hr.2.2.2, getXReg_setXReg_ne _ _ hr.2.2.1,
          hd1 r hr.1 hr.2.1]
      · simp only [SP_setXReg, hL.sp]
    have hsB' := At_split cs sz.bytes B hle (by omega)
    refine Step.cbnz (k := 4) rfl (fun hnz => ?_) (fun hz => ?_)
    · -- another iteration
      have hj0 : j ≠ 0 := fun h => hnz ((hcz _ hj1).2 h)
      rw [loop_target (p := copyLoop sz ts td c d1 d2 lbl) rfl]
      refine copyLoop_run sz ts td c d1 d2 lbl hst hcs hcd hds hne post j (by omega)
        (by omega) _ (A + BitVec.ofNat 64 sz.bytes) (B + BitVec.ofNat 64 sz.bytes)
        (cs.drop sz.bytes) (Eq ((cs.take sz.bytes).At A) ⋆ Eq ((cs.take sz.bytes).At B) ⋆ F)
        hc2 ?_ ?_ hj1 ?_ fun s' hm' hs' hd' hag' => hpost s' ?_ ?_ ?_ ?_
      · simp only
        rw [getXReg_setXReg_ne _ _ (Ne.symm hcs), getXReg_setXReg_ne _ _ hst, hts]
      · simp only
        rw [getXReg_setXReg_ne _ _ (Ne.symm hcd), getXReg_setXReg_self]
      · simp only; sep_ac hD
      · rw [hsA, hsB']; sep_ac hm'
      · rw [hs', add_ofNat_add, hjw']
      · rw [hd', add_ofNat_add, hjw']
      · exact agree_trans_xregs hag hag' (fun r h => by simpa using h)
    · -- the last iteration
      have hj0 : j = 0 := (hcz _ hj1).1 hz
      subst hj0
      have hdn : cs.drop sz.bytes = [] :=
        List.eq_nil_of_length_eq_zero (by rw [hc2, Nat.zero_mul])
      refine .done _ (hpost _ ?_ ?_ ?_ hag)
      · rw [hsA, hsB']
        simp only [hdn, eq_nil_At, sep_emp]
        simp only [Nat.zero_mul, Owned.zero, hdn, eq_nil_At, sep_emp] at hD
        sep_ac hD
      · simp only
        rw [getXReg_setXReg_ne _ _ (Ne.symm hcs), getXReg_setXReg_ne _ _ hst, hts]
        simp
      · simp only
        rw [getXReg_setXReg_ne _ _ (Ne.symm hcd), getXReg_setXReg_self]
        simp

/-- **The set loop, run from its label** with `j ≥ 1` iterations left: by induction on `j`,
from `x_d = B`, `x_c = j`, `f` holding `rep8 b` and the owned `j·w` bytes at `B`, the run
reaches the loop's end with those bytes set to `b` and `x_d` advanced by `j·w`. -/
theorem setLoop_run (sz : Size) (td c : XReg) (f : XRegOrXzr) (lbl : Kraken.Label)
    [WellFormedLayout (setLoop sz td c f lbl)] (hcd : c ≠ td) (hf : ∀ r, f = .reg r → r ≠ td ∧ r ≠ c)
    (b : UInt8) (post : MachineState → Prop) :
    ∀ (j : Nat), 0 < j → j * sz.bytes < 2 ^ 63 → ∀ (s : MachineData) (B : BitVec 64)
      (F : DataMem → Prop), (s.regs.getXReg td).toBitVec = B →
      (s.regs.getXReg c).toBitVec = BitVec.ofNat 64 j → rz s f = rep8 b →
      (s.dmem =⋆ Owned (j * sz.bytes) B ⋆ F) →
      (∀ s', (s'.dmem =⋆ Eq ((List.replicate (j * sz.bytes) b).At B) ⋆ F) →
        (s'.regs.getXReg td).toBitVec = B + .ofNat 64 (j * sz.bytes) →
        ({ xregs := [td, c] } : Clobbers).Agree s s' →
        post ⟨s', (setLoop sz td c f lbl).toExecutable.addrOf 4⟩) →
      Step.Run R (setLoop sz td c f lbl) post ⟨s, (setLoop sz td c f lbl).toExecutable.addrOf 0⟩
  | 0, h0, _, _, _, _, _, _, _, _, _ => absurd h0 (Nat.lt_irrefl 0)
  | j + 1, _, hjw, s, B, F, hB, hC, hfv, hm, hpost => by
    have hw := Size.bytes_pos sz
    have hjj : j + 1 ≤ (j + 1) * sz.bytes := Nat.le_mul_of_pos_right _ hw
    have hjw' : (j + 1) * sz.bytes = sz.bytes + j * sz.bytes := by
      rw [Nat.succ_mul, Nat.add_comm]
    have hsB : Owned ((j + 1) * sz.bytes) B =
        Owned sz.bytes B ⋆ Owned (j * sz.bytes) (B + .ofNat 64 sz.bytes) := by
      rw [hjw', Owned.split _ _ _ (by omega)]
    have hrep : Eq ((List.replicate ((j + 1) * sz.bytes) b).At B) =
        Eq ((List.replicate sz.bytes b).At B) ⋆
          Eq ((List.replicate (j * sz.bytes) b).At (B + .ofNat 64 sz.bytes)) := by
      have h := At_split (List.replicate ((j + 1) * sz.bytes) b) sz.bytes B
        (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)
      rw [List.take_replicate, List.drop_replicate, Nat.min_eq_left (by omega), hjw',
        Nat.add_sub_cancel_left] at h
      rw [hjw']; exact h
    have hwv : (Int64.ofNat sz.bytes).toBitVec = BitVec.ofNat 64 sz.bytes :=
      int64_ofNat_toBitVec _
    refine Step.label (k := 0) rfl ?_
    have hm2 : s.dmem =⋆ Owned sz.bytes (immAddr s.regs (.reg td) (.ofNat sz.bytes) (some .Post)) ⋆
        (Owned (j * sz.bytes) (B + .ofNat 64 sz.bytes) ⋆ F) := by
      simp only [immAddr_post, getRegOrSp64_reg, hB]
      rw [hsB] at hm
      sep_ac hm
    refine run_storeImm (k := 1) (b := .reg td) (i := some .Post)
      (by simp only [setLoop, loopTail, List.cons_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, postStore_eq]) (fun h => nomatch h)
      (dataHolds_rep8 sz s f b hfv) hm2 fun D hD => ?_
    simp only [immWb_some, getRegOrSp64_reg, setRegOrSp64_reg, hB, hwv, immAddr_post] at hD ⊢
    refine Step.sub_imm (k := 2) rfl ?_
    simp only [xs, getRegOrSp_low_reg, setRegOrSp_low_reg, BitVec.setWidth_eq, RegWidth.bits,
      MemWidth.bits, getXReg_setXReg_ne _ _ hcd, hC]
    rw [count_sub (j + 1) (by omega) (by omega), Nat.add_sub_cancel]
    have hj1 : (((s.regs.setXReg td (B + BitVec.ofNat 64 sz.bytes)).setXReg c
        (BitVec.ofNat 64 j)).getXReg c).toBitVec = BitVec.ofNat 64 j := by
      rw [getXReg_setXReg_self]
    have hcz : (((s.regs.setXReg td (B + BitVec.ofNat 64 sz.bytes)).setXReg c
        (BitVec.ofNat 64 j)).getRegOrZr (xz c) = 0 ↔ j = 0) := by
      simp only [xz, getRegOrZr_low, getRegOrZr64_reg, RegWidth.bits, BitVec.setWidth_eq, hj1]
      exact ofNat_eq_zero_iff j (by omega)
    have hag : ({ xregs := [td, c] } : Clobbers).Agree s
        { s with regs := ((s.regs.setXReg td (B + BitVec.ofNat 64 sz.bytes)).setXReg c
          (BitVec.ofNat 64 j)), dmem := D } := by
      refine agree_xregs (fun r hr => ?_) ?_ rfl rfl rfl rfl rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp only
        rw [getXReg_setXReg_ne _ _ hr.2, getXReg_setXReg_ne _ _ hr.1]
      · simp only [SP_setXReg]
    have hf' : rz { s with regs := ((s.regs.setXReg td (B + BitVec.ofNat 64 sz.bytes)).setXReg c
          (BitVec.ofNat 64 j)), dmem := D } f = rep8 b := by
      rw [rz_agree hag (fun r hr => by simp [(hf r hr).1, (hf r hr).2])]; exact hfv
    refine Step.cbnz (k := 3) rfl (fun hnz => ?_) (fun hz => ?_)
    · have hj0 : j ≠ 0 := fun h => hnz (hcz.2 h)
      rw [loop_target (p := setLoop sz td c f lbl) rfl]
      refine setLoop_run sz td c f lbl hcd hf b post j (by omega) (by omega) _
        (B + BitVec.ofNat 64 sz.bytes) (Eq ((List.replicate sz.bytes b).At B) ⋆ F)
        ?_ hj1 hf' ?_ fun s' hm' hd' hag' => hpost s' ?_ ?_ ?_
      · simp only
        rw [getXReg_setXReg_ne _ _ (Ne.symm hcd), getXReg_setXReg_self]
      · simp only; sep_ac hD
      · rw [hrep]; sep_ac hm'
      · rw [hd', add_ofNat_add, hjw']
      · exact agree_trans_xregs hag hag' (fun r h => by simpa using h)
    · have hj0 : j = 0 := hcz.1 hz
      subst hj0
      refine .done _ (hpost _ ?_ ?_ hag)
      · simp only [Nat.zero_mul, Owned.zero, emp_sep] at hD
        rw [Nat.zero_add, Nat.one_mul]; exact hD
      · simp only
        rw [getXReg_setXReg_ne _ _ (Ne.symm hcd), getXReg_setXReg_self]
        simp

end

end Loop

section

variable [PACFunction]

theorem copyLoop_closed (sz : Size) (ts td c d1 d2 : XReg) (lbl : Kraken.Label) :
    machine.Closed (copyLoop sz ts td c d1 d2 lbl) := by
  have h1 : (copyLoop sz ts td c d1 d2 lbl).flatMap Directive.usedLabels = [lbl] := by
    cases sz <;> rfl
  have h2 : Kraken.Program.labels (copyLoop sz ts td c d1 d2 lbl) = [lbl] := by
    cases sz <;> rfl
  intro x hx
  simp only [machine] at hx
  rw [h1] at hx; rw [h2]; exact hx

theorem setLoop_closed (sz : Size) (td c : XReg) (f : XRegOrXzr) (lbl : Kraken.Label) :
    machine.Closed (setLoop sz td c f lbl) := by
  have h1 : (setLoop sz td c f lbl).flatMap Directive.usedLabels = [lbl] := by
    cases sz <;> rfl
  have h2 : Kraken.Program.labels (setLoop sz td c f lbl) = [lbl] := by
    cases sz <;> rfl
  intro x hx
  simp only [machine] at hx
  rw [h1] at hx; rw [h2]; exact hx

/-- **The copy loop** (`copyLoop_run` from the label to the end), for `j ≥ 1` iterations. -/
theorem copyLoop_spec (sz : Size) (ts td c d1 d2 : XReg) (lbl : Kraken.Label)
    (hst : ts ≠ td) (hcs : c ≠ ts) (hcd : c ≠ td) (hds : ∀ r ∈ dataRegs sz d1 d2, r ≠ ts ∧
      r ≠ td ∧ r ≠ c) (hne : sz = .b16 → d1 ≠ d2) (j : Nat) (hj : 0 < j)
    (hjw : j * sz.bytes < 2 ^ 63) (A B : BitVec 64) (cs : List UInt8) (F : DataMem → Prop)
    (hl : cs.length = j * sz.bytes) [l : WellFormedLayout (copyLoop sz ts td c d1 d2 lbl)] :
    Kraken.FragmentSpec machine.step (copyLoop sz ts td c d1 d2 lbl)
      (fun s => (s.regs.getXReg ts).toBitVec = A ∧ (s.regs.getXReg td).toBitVec = B ∧
        (s.regs.getXReg c).toBitVec = BitVec.ofNat 64 j ∧
        (s.dmem =⋆ Eq (cs.At A) ⋆ Owned (j * sz.bytes) B ⋆ F))
      (fun s s' => (s'.dmem =⋆ Eq (cs.At A) ⋆ Eq (cs.At B) ⋆ F) ∧
        (s'.regs.getXReg ts).toBitVec = A + .ofNat 64 (j * sz.bytes) ∧
        (s'.regs.getXReg td).toBitVec = B + .ofNat 64 (j * sz.bytes) ∧
        ({ xregs := dataRegs sz d1 d2 ++ [ts, td, c] } : Clobbers).Agree s s') := by
  apply spec_of_run
  rintro s ⟨hA, hB, hC, hm⟩
  exact copyLoop_run sz ts td c d1 d2 lbl hst hcs hcd hds hne _ j hj hjw s A B cs F hl hA hB hC
    hm fun s' hm' hs hd hag => ⟨rfl, hm', hs, hd, hag⟩

/-- **The set loop** (`setLoop_run` from the label to the end), for `j ≥ 1` iterations. -/
theorem setLoop_spec (sz : Size) (td c : XReg) (f : XRegOrXzr) (lbl : Kraken.Label)
    (hcd : c ≠ td) (hf : ∀ r, f = .reg r → r ≠ td ∧ r ≠ c) (b : UInt8) (j : Nat) (hj : 0 < j)
    (hjw : j * sz.bytes < 2 ^ 63) (B : BitVec 64) (F : DataMem → Prop)
    [l : WellFormedLayout (setLoop sz td c f lbl)] :
    Kraken.FragmentSpec machine.step (setLoop sz td c f lbl)
      (fun s => (s.regs.getXReg td).toBitVec = B ∧
        (s.regs.getXReg c).toBitVec = BitVec.ofNat 64 j ∧ rz s f = rep8 b ∧
        (s.dmem =⋆ Owned (j * sz.bytes) B ⋆ F))
      (fun s s' => (s'.dmem =⋆ Eq ((List.replicate (j * sz.bytes) b).At B) ⋆ F) ∧
        (s'.regs.getXReg td).toBitVec = B + .ofNat 64 (j * sz.bytes) ∧
        ({ xregs := [td, c] } : Clobbers).Agree s s') := by
  apply spec_of_run
  rintro s ⟨hB, hC, hfv, hm⟩
  exact setLoop_run sz td c f lbl hcd hf b _ j hj hjw s B F hB hC hfv hm
    fun s' hm' hd hag => ⟨rfl, hm', hd, hag⟩

/-! ## The loop forms -/

theorem closed_setup (a : Addr) (t : XReg) : machine.Closed (setup a t) :=
  usedLabels_nil (usedLabels_setup a t)

theorem closed_movInto (r : XReg) (n : Nat) : machine.Closed (movInto r n) :=
  usedLabels_nil (usedLabels_movInto r n)

theorem closed_copyMoves (src dst : Addr) (d1 d2 : XReg) (ms : List (Nat × Size)) :
    machine.Closed (copyMoves src dst d1 d2 ms) :=
  usedLabels_nil (usedLabels_copyMoves src dst d1 d2 ms)

theorem closed_setMoves (dst : Addr) (f : XRegOrXzr) (ms : List (Nat × Size)) :
    machine.Closed (setMoves dst f ms) :=
  usedLabels_nil (usedLabels_setMoves dst f ms)

/-- **Two setups**: `t1 := src`, `t2 := dst`. -/
theorem setup2_spec (src dst : Addr) (t1 t2 : XReg) (h1 : src.base ≠ .reg t1)
    (h2 : dst.base ≠ .reg t1) (h3 : dst.base ≠ .reg t2) (h12 : t1 ≠ t2)
    [l : WellFormedLayout (setup src t1 ++ setup dst t2)] :
    Kraken.FragmentSpec machine.step (setup src t1 ++ setup dst t2) (fun _ => True)
      (fun s s' => (s'.regs.getXReg t1).toBitVec = src.val s ∧
        (s'.regs.getXReg t2).toBitVec = dst.val s ∧ memory s' = memory s ∧
        ({ xregs := [t1, t2] } : Clobbers).Agree s s') := by
  refine seq' (closed_setup _ _) (closed_setup _ _)
    (setup_spec src t1 h1 (l := layoutLeft l)) (fun _ h => h) fun s _ => ?_
  refine FragmentSpec.weaken machine (setup_spec dst t2 h3 (l := layoutRight l))
    (fun _ _ => trivial) ?_
  rintro s1 s2 ⟨ht1, hm1, ag1⟩ ⟨ht2, hm2, ag2⟩
  refine ⟨?_, ?_, hm2.trans hm1, agree_trans_xregs ag1 ag2 (fun r h => by simp at h ⊢; grind)⟩
  · rw [ag2.1 t1 (by simpa using h12), ht1]
  · rw [ht2, val_agree ag1 (by simpa using h2)]

/-- **The loop copy's preparation**: both pointers and the count. -/
theorem prepCopy_spec (src dst : Addr) (t1 t2 c : XReg) (j : Nat) (h1 : src.base ≠ .reg t1)
    (h2 : dst.base ≠ .reg t1) (h3 : dst.base ≠ .reg t2) (h12 : t1 ≠ t2) (hc1 : c ≠ t1)
    (hc2 : c ≠ t2) [l : WellFormedLayout (setup src t1 ++ setup dst t2 ++ movInto c j)] :
    Kraken.FragmentSpec machine.step (setup src t1 ++ setup dst t2 ++ movInto c j) (fun _ => True)
      (fun s s' => (s'.regs.getXReg t1).toBitVec = src.val s ∧
        (s'.regs.getXReg t2).toBitVec = dst.val s ∧
        (s'.regs.getXReg c).toBitVec = BitVec.ofNat 64 j ∧ memory s' = memory s ∧
        ({ xregs := [t1, t2, c] } : Clobbers).Agree s s') := by
  refine seq' (Machine.closed_append (closed_setup _ _) (closed_setup _ _)) (closed_movInto _ _)
    (setup2_spec src dst t1 t2 h1 h2 h3 h12 (l := layoutLeft l)) (fun _ h => h) fun s _ => ?_
  refine FragmentSpec.weaken machine (movInto_spec c j (lm := layoutRight l))
    (fun _ _ => trivial) ?_
  rintro s1 s2 ⟨ht1, ht2, hm1, ag1⟩ ⟨hc, hm2, ag2⟩
  refine ⟨?_, ?_, hc, hm2.trans hm1, agree_trans_xregs ag1 ag2 (fun r h => by simp at h ⊢; grind)⟩
  · rw [ag2.1 t1 (by simpa using Ne.symm hc1), ht1]
  · rw [ag2.1 t2 (by simpa using Ne.symm hc2), ht2]

end

theorem tail_not_pair {n : Nat} {sz : Size} {tl : List (Nat × Size)}
    (ht : Tiles 0 tl (n % sz.bytes)) (hs : sz.bytes ≤ 16) : ∀ m ∈ tl, m.2 ≠ .b16 := by
  intro m hm h
  have hb := (Tiles.bound ht m hm).2
  have := Nat.mod_lt n sz.bytes_pos
  rw [h, show Size.b16.bytes = 16 from rfl] at hb
  omega

section

variable [PACFunction]

/-- **The loop copy**: the preparation, `n / w` iterations, then the tail's moves from the
advanced pointers. -/
theorem loopCopy_spec (src dst : Addr) (sz : Size) (t1 t2 c d1 d2 : XReg) (lbl : Kraken.Label)
    (n : Nat) (tl : List (Nat × Size))
    (hnd : (dataRegs sz d1 d2 ++ [t1, t2, c]).Nodup)
    (hb : ∀ r ∈ dataRegs sz d1 d2 ++ [t1, t2, c], src.base ≠ .reg r ∧ dst.base ≠ .reg r)
    (hw : sz.bytes ≤ n) (hn : n < 2 ^ 31) (ht : Tiles 0 tl (n % sz.bytes))
    (bs : List UInt8) (hbs : bs.length = n) (R : DataMem → Prop)
    [l : WellFormedLayout (setup src t1 ++ setup dst t2 ++ movInto c (n / sz.bytes) ++
      copyLoop sz t1 t2 c d1 d2 lbl ++ copyMoves ⟨.reg t1, 0⟩ ⟨.reg t2, 0⟩ d1 d2 tl)] :
    Kraken.FragmentSpec machine.step (setup src t1 ++ setup dst t2 ++ movInto c (n / sz.bytes) ++
      copyLoop sz t1 t2 c d1 d2 lbl ++ copyMoves ⟨.reg t1, 0⟩ ⟨.reg t2, 0⟩ d1 d2 tl)
      (fun s => s.dmem =⋆ Eq (bs.At (src.val s)) ⋆ Owned n (dst.val s) ⋆ R)
      (fun s s' => (s'.dmem =⋆ Eq (bs.At (src.val s)) ⋆ Eq (bs.At (dst.val s)) ⋆ R) ∧
        ({ xregs := dataRegs sz d1 d2 ++ [t1, t2, c] } : Clobbers).Agree s s') := by
  -- the facts about the registers
  have hds : ∀ r ∈ dataRegs sz d1 d2, r ≠ t1 ∧ r ≠ t2 ∧ r ≠ c := by
    intro r hr
    rw [List.nodup_append] at hnd
    exact ⟨hnd.2.2 r hr t1 (by simp), hnd.2.2 r hr t2 (by simp), hnd.2.2 r hr c (by simp)⟩
  have h3 : ([t1, t2, c] : List XReg).Nodup := (List.nodup_append.mp hnd).2.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at h3
  have hne : sz = .b16 → d1 ≠ d2 := by
    rintro rfl
    have := (List.nodup_append.mp hnd).1
    simp only [dataRegs, ↓reduceIte, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false] at this
    exact this.1
  have hb1 := hb t1 (by simp)
  have hb2 := hb t2 (by simp)
  -- the sizes
  have hw0 := Size.bytes_pos sz
  have hw16 : sz.bytes ≤ 16 := by cases sz <;> decide
  have hdm := (loop_count n 1 false sz).1
  have hj : 0 < n / sz.bytes := Nat.div_pos hw hw0
  have hjw : n / sz.bytes * sz.bytes = sz.bytes * (n / sz.bytes) := Nat.mul_comm _ _
  have hjn : n / sz.bytes * sz.bytes ≤ n := Nat.div_mul_le_self n sz.bytes
  have hrest : n - n / sz.bytes * sz.bytes = n % sz.bytes := by omega
  refine seq' (Machine.closed_append (Machine.closed_append (Machine.closed_append
      (closed_setup _ _) (closed_setup _ _)) (closed_movInto _ _)) (copyLoop_closed ..))
    (closed_copyMoves ..) (P₁ := fun s => s.dmem =⋆ Eq (bs.At (src.val s)) ⋆ Owned n (dst.val s) ⋆ R)
    (Q := fun s s' => (s'.regs.getXReg t1).toBitVec = src.val s + .ofNat 64 (n / sz.bytes * sz.bytes) ∧
      (s'.regs.getXReg t2).toBitVec = dst.val s + .ofNat 64 (n / sz.bytes * sz.bytes) ∧
      (s'.dmem =⋆ Eq ((bs.drop (n / sz.bytes * sz.bytes)).At
          (src.val s + .ofNat 64 (n / sz.bytes * sz.bytes))) ⋆
        Owned (n % sz.bytes) (dst.val s + .ofNat 64 (n / sz.bytes * sz.bytes)) ⋆
        (Eq ((bs.take (n / sz.bytes * sz.bytes)).At (src.val s)) ⋆
          Eq ((bs.take (n / sz.bytes * sz.bytes)).At (dst.val s)) ⋆ R)) ∧
      ({ xregs := dataRegs sz d1 d2 ++ [t1, t2, c] } : Clobbers).Agree s s')
    ?_ (fun _ h => h) ?_
  · -- the preparation and the loop
    refine seq' (l := layoutLeft l) (Machine.closed_append (Machine.closed_append
      (closed_setup _ _) (closed_setup _ _)) (closed_movInto _ _)) (copyLoop_closed ..)
      (prepCopy_spec src dst t1 t2 c (n / sz.bytes) hb1.1 hb1.2 hb2.2 h3.1.1 (Ne.symm h3.1.2)
        (Ne.symm h3.2) (l := layoutLeft (layoutLeft l))) (fun _ _ => trivial) fun s hm => ?_
    have hsA := At_split bs (n / sz.bytes * sz.bytes) (src.val s) (by omega) (by omega)
    have hsB : Owned n (dst.val s) = Owned (n / sz.bytes * sz.bytes) (dst.val s) ⋆
        Owned (n % sz.bytes) (dst.val s + .ofNat 64 (n / sz.bytes * sz.bytes)) := by
      rw [← Owned.split _ _ _ (by omega)]; congr 1; omega
    refine FragmentSpec.weaken machine (copyLoop_spec sz t1 t2 c d1 d2 lbl h3.1.1
      (Ne.symm h3.1.2) (Ne.symm h3.2) hds hne (n / sz.bytes) hj (by omega) (src.val s)
      (dst.val s) (bs.take (n / sz.bytes * sz.bytes))
      (Eq ((bs.drop (n / sz.bytes * sz.bytes)).At
          (src.val s + .ofNat 64 (n / sz.bytes * sz.bytes))) ⋆
        Owned (n % sz.bytes) (dst.val s + .ofNat 64 (n / sz.bytes * sz.bytes)) ⋆ R)
      (by rw [List.length_take]; omega) (l := layoutRight (layoutLeft l))) ?_ ?_
    · rintro s1 ⟨ht1, ht2, hc, hm1, -⟩
      refine ⟨ht1, ht2, hc, ?_⟩
      rw [dmem_of_memory hm1]; rw [hsA, hsB] at hm; sep_ac hm
    · rintro s1 s2 ⟨ht1, ht2, hc, hm1, ag1⟩ ⟨hm2, ht1', ht2', ag2⟩
      refine ⟨ht1', ht2', by sep_ac hm2, agree_trans_xregs ag1 ag2
        (fun r h => by simp at h ⊢; grind)⟩
  · -- the tail
    intro s hm
    letI := layoutRight l
    have hsA := At_split bs (n / sz.bytes * sz.bytes) (src.val s) (by omega) (by omega)
    have hsB := At_split bs (n / sz.bytes * sz.bytes) (dst.val s) (by omega) (by omega)
    have hd : (bs.drop (n / sz.bytes * sz.bytes)).length = n % sz.bytes - 0 := by
      rw [List.length_drop]; omega
    refine FragmentSpec.weaken machine (copyMoves_spec ⟨.reg t1, 0⟩ ⟨.reg t2, 0⟩ d1 d2
      (dataRegs sz d1 d2) (fun r hr h => (hds r hr).1 (by cases h; rfl))
      (fun r hr h => (hds r hr).2.1 (by cases h; rfl)) tl 0 (n % sz.bytes) ht
      (by omega) (fun m hm h => absurd h (tail_not_pair ht hw16 m hm)) (fun m hm r hr => ?_)
      (src.val s + .ofNat 64 (n / sz.bytes * sz.bytes))
      (dst.val s + .ofNat 64 (n / sz.bytes * sz.bytes)) (bs.drop (n / sz.bytes * sz.bytes)) hd
      (Eq ((bs.take (n / sz.bytes * sz.bytes)).At (src.val s)) ⋆
        Eq ((bs.take (n / sz.bytes * sz.bytes)).At (dst.val s)) ⋆ R)) ?_ ?_
    · have h1 : m.2 ≠ .b16 := tail_not_pair ht hw16 m hm
      have h2 : dataRegs m.2 d1 d2 = [d1] := by simp [dataRegs, h1]
      rw [h2, List.mem_singleton] at hr
      subst hr
      cases sz <;> simp [dataRegs]
    · rintro s1 ⟨ht1, ht2, hm1, -⟩
      refine ⟨?_, ?_, fun h => by simp at h, fun h => by simp at h, ?_⟩
      · simp [Addr.val, ht1]
      · simp [Addr.val, ht2]
      · simp only [BitVec.add_zero, Nat.sub_zero]
        sep_ac hm1
    · rintro s1 s2 ⟨-, -, -, ag1⟩ ⟨hm2, ag2⟩
      refine ⟨?_, agree_trans_xregs ag1 ag2 (fun r h => by simp at h ⊢; grind)⟩
      rw [hsA, hsB]
      simp only [BitVec.add_zero] at hm2
      sep_ac hm2

/-! ## The unrolled copy -/

/-- The operand an unrolled access goes through: `[t, #0]` when `a` was set up into `t`. -/
def viaAddr (a : Addr) (t : XReg) (v : Bool) : Addr := if v then ⟨.reg t, 0⟩ else a

end

theorem via_eq (a : Addr) (ms : List (Nat × Size)) (t : XReg) :
    a.via ms t = viaAddr a t (!a.fitsAll ms) := by
  unfold Addr.via viaAddr; cases a.fitsAll ms <;> rfl

/-- The scratch register of an optional setup. -/
def optReg (v : Bool) (t : XReg) : List XReg := if v then [t] else []

section

variable [PACFunction]

theorem closed_optSetup (v : Bool) (a : Addr) (t : XReg) :
    machine.Closed (if v then setup a t else []) := by
  cases v
  · exact usedLabels_nil rfl
  · exact closed_setup a t

/-- **An optional setup**: afterwards `viaAddr a t v` addresses what `a` did. -/
theorem optSetup_spec (a : Addr) (t : XReg) (v : Bool) (hb : v = true → a.base ≠ .reg t)
    [l : WellFormedLayout (if v then setup a t else [])] :
    Kraken.FragmentSpec machine.step (if v then setup a t else []) (fun _ => True)
      (fun s s' => (viaAddr a t v).val s' = a.val s ∧ memory s' = memory s ∧
        ({ xregs := optReg v t } : Clobbers).Agree s s') := by
  cases v
  · refine FragmentSpec.weaken machine (FragmentSpec.nil machine (l := l) _) (fun _ h => h) ?_
    rintro s s' - rfl
    exact ⟨rfl, rfl, Clobbers.Agree.refl _ _⟩
  · refine FragmentSpec.weaken machine (setup_spec a t (hb rfl) (l := l)) (fun _ h => h) ?_
    rintro s s' - ⟨ht, hm, ag⟩
    refine ⟨?_, hm, ag⟩
    simp [viaAddr, Addr.val, ht]

end

theorem viaAddr_spOk {a : Addr} {t : XReg} {v : Bool} {rs : List XReg} {s s' : MachineData}
    (h : v = false → a.SpOk s) (ag : ({ xregs := rs } : Clobbers).Agree s s') :
    (viaAddr a t v).SpOk s' := by
  cases v
  · exact spOk_agree ag rfl (h rfl)
  · intro h'; simp [viaAddr] at h'

section

variable [PACFunction]

/-- `copyMoves_spec`, needing `sp` aligned only when a move runs (`ms ≠ []`). -/
theorem copyMoves_spec' (src dst : Addr) (d1 d2 : XReg) (ds : List XReg)
    (hsrc : ∀ r ∈ ds, src.base ≠ .reg r) (hdst : ∀ r ∈ ds, dst.base ≠ .reg r)
    (ms : List (Nat × Size)) (o e : Nat) (ht : Tiles o ms e) (he : e ≤ 2 ^ 64)
    (hne : ∀ m ∈ ms, m.2 = .b16 → d1 ≠ d2) (hds : ∀ m ∈ ms, ∀ r ∈ dataRegs m.2 d1 d2, r ∈ ds)
    (A B : BitVec 64) (cs : List UInt8) (hcs : cs.length = e - o) (F : DataMem → Prop)
    [l : WellFormedLayout (copyMoves src dst d1 d2 ms)] :
    Kraken.FragmentSpec machine.step (copyMoves src dst d1 d2 ms)
      (fun s => src.val s = A ∧ dst.val s = B ∧ (ms ≠ [] → src.SpOk s) ∧
        (ms ≠ [] → dst.SpOk s) ∧
        (s.dmem =⋆ Eq (cs.At (A + .ofNat 64 o)) ⋆ Owned (e - o) (B + .ofNat 64 o) ⋆ F))
      (fun s s' => (s'.dmem =⋆ Eq (cs.At (A + .ofNat 64 o)) ⋆ Eq (cs.At (B + .ofNat 64 o)) ⋆ F) ∧
        ({ xregs := ds } : Clobbers).Agree s s') := by
  cases ms with
  | nil =>
    simp only [Tiles] at ht
    subst ht
    rw [Nat.sub_self, List.length_eq_zero_iff] at hcs
    subst hcs
    refine FragmentSpec.weaken machine (FragmentSpec.nil machine (l := l) _) (fun _ h => h) ?_
    rintro s s' ⟨-, -, -, -, hm⟩ rfl
    refine ⟨?_, Clobbers.Agree.refl _ _⟩
    rw [Nat.sub_self, Owned.zero] at hm
    simp only [eq_nil_At] at hm ⊢
    exact hm
  | cons m ms =>
    exact FragmentSpec.weaken machine (copyMoves_spec src dst d1 d2 ds hsrc hdst (m :: ms) o e ht he
      hne hds A B cs hcs F) (fun _ ⟨hA, hB, h1, h2, hm⟩ =>
        ⟨hA, hB, h1 (List.cons_ne_nil _ _), h2 (List.cons_ne_nil _ _), hm⟩) (fun _ _ _ h => h)

/-- `setMoves_spec`, needing `sp` aligned and the fill in place only when a store runs
(`ms ≠ []`). -/
theorem setMoves_spec' (dst : Addr) (f : XRegOrXzr) (ms : List (Nat × Size)) (o e : Nat)
    (ht : Tiles o ms e) (he : e ≤ 2 ^ 64) (B : BitVec 64) (b : UInt8) (F : DataMem → Prop)
    [l : WellFormedLayout (setMoves dst f ms)] :
    Kraken.FragmentSpec machine.step (setMoves dst f ms)
      (fun s => dst.val s = B ∧ (ms ≠ [] → dst.SpOk s) ∧ (ms ≠ [] → rz s f = rep8 b) ∧
        (s.dmem =⋆ Owned (e - o) (B + .ofNat 64 o) ⋆ F))
      (fun s s' => (s'.dmem =⋆ Eq ((List.replicate (e - o) b).At (B + .ofNat 64 o)) ⋆ F) ∧
        ({} : Clobbers).Agree s s') := by
  cases ms with
  | nil =>
    simp only [Tiles] at ht
    subst ht
    refine FragmentSpec.weaken machine (FragmentSpec.nil machine (l := l) _) (fun _ h => h) ?_
    rintro s s' ⟨-, -, -, hm⟩ rfl
    refine ⟨?_, Clobbers.Agree.refl _ _⟩
    rw [Nat.sub_self, Owned.zero] at hm
    simp only [Nat.sub_self, List.replicate_zero, eq_nil_At]
    exact hm
  | cons m ms =>
    exact FragmentSpec.weaken machine (setMoves_spec dst f (m :: ms) o e ht he B b F)
      (fun _ ⟨hB, h1, hf, hm⟩ => ⟨hB, h1 (List.cons_ne_nil _ _), hf (List.cons_ne_nil _ _), hm⟩)
      (fun _ _ _ h => h)

/-- **The unrolled copy**: the optional setups, then the moves through the operands. -/
theorem unrolledCopy_spec (src dst : Addr) (t1 t2 d1 d2 : XReg) (sv dv : Bool)
    (ms : List (Nat × Size)) (n : Nat) (ht : Tiles 0 ms n) (hn : n ≤ 2 ^ 64) (ds : List XReg)
    (hne : ∀ m ∈ ms, m.2 = .b16 → d1 ≠ d2) (hds : ∀ m ∈ ms, ∀ r ∈ dataRegs m.2 d1 d2, r ∈ ds)
    (hnd : (ds ++ optReg sv t1 ++ optReg dv t2).Nodup)
    (hb : ∀ r ∈ ds ++ optReg sv t1 ++ optReg dv t2, src.base ≠ .reg r ∧ dst.base ≠ .reg r)
    (bs : List UInt8) (hbs : bs.length = n) (R : DataMem → Prop)
    [l : WellFormedLayout ((if sv then setup src t1 else []) ++ (if dv then setup dst t2 else []) ++
      copyMoves (viaAddr src t1 sv) (viaAddr dst t2 dv) d1 d2 ms)] :
    Kraken.FragmentSpec machine.step ((if sv then setup src t1 else []) ++
      (if dv then setup dst t2 else []) ++ copyMoves (viaAddr src t1 sv) (viaAddr dst t2 dv) d1 d2 ms)
      (fun s => (ms ≠ [] → sv = false → src.SpOk s) ∧ (ms ≠ [] → dv = false → dst.SpOk s) ∧
        (s.dmem =⋆ Eq (bs.At (src.val s)) ⋆ Owned n (dst.val s) ⋆ R))
      (fun s s' => (s'.dmem =⋆ Eq (bs.At (src.val s)) ⋆ Eq (bs.At (dst.val s)) ⋆ R) ∧
        ({ xregs := ds ++ optReg sv t1 ++ optReg dv t2 } : Clobbers).Agree s s') := by
  have hmem : ∀ r, r ∈ ds ++ optReg sv t1 ++ optReg dv t2 ↔
      r ∈ ds ∨ (sv = true ∧ r = t1) ∨ (dv = true ∧ r = t2) := by
    intro r; cases sv <;> cases dv <;> simp [optReg]
  have hb' : ∀ r, (r ∈ ds ∨ (sv = true ∧ r = t1) ∨ (dv = true ∧ r = t2)) →
      src.base ≠ .reg r ∧ dst.base ≠ .reg r := fun r h => hb r ((hmem r).2 h)
  have hnd' := hnd
  simp only [List.nodup_append, List.mem_append] at hnd'
  -- the via operands avoid the clobbers
  have hvs : ∀ r ∈ ds, (viaAddr src t1 sv).base ≠ .reg r := by
    intro r hr h
    cases sv
    · exact (hb' r (.inl hr)).1 h
    · have : r = t1 := by simp [viaAddr] at h; exact h.symm
      exact hnd'.1.2.2 r hr t1 (by simp [optReg]) this
  have hvd : ∀ r ∈ ds, (viaAddr dst t2 dv).base ≠ .reg r := by
    intro r hr h
    cases dv
    · exact (hb' r (.inl hr)).2 h
    · have : r = t2 := by simp [viaAddr] at h; exact h.symm
      exact hnd'.2.2 r (.inl hr) t2 (by simp [optReg]) this
  refine seq' (Machine.closed_append (closed_optSetup _ _ _) (closed_optSetup _ _ _))
    (closed_copyMoves ..)
    (Q := fun s s' => (viaAddr src t1 sv).val s' = src.val s ∧
      (viaAddr dst t2 dv).val s' = dst.val s ∧ memory s' = memory s ∧
      ({ xregs := optReg sv t1 ++ optReg dv t2 } : Clobbers).Agree s s') ?_
    (P₁ := fun _ => True) (fun _ _ => trivial) ?_
  · refine seq' (l := layoutLeft l) (closed_optSetup _ _ _) (closed_optSetup _ _ _)
      (optSetup_spec src t1 sv (fun hv => (hb' t1 (.inr (.inl ⟨hv, rfl⟩))).1)
        (l := layoutLeft (layoutLeft l))) (fun _ h => h) fun s _ => ?_
    refine FragmentSpec.weaken machine (optSetup_spec dst t2 dv
      (fun hv => (hb' t2 (.inr (.inr ⟨hv, rfl⟩))).2) (l := layoutRight (layoutLeft l)))
      (fun _ _ => trivial) ?_
    rintro s1 s2 ⟨hv1, hm1, ag1⟩ ⟨hv2, hm2, ag2⟩
    refine ⟨?_, ?_, hm2.trans hm1, agree_trans_xregs ag1 ag2 fun r h => by
      simp only [List.mem_append] at h ⊢; exact h⟩
    · rw [val_agree ag2, hv1]
      intro r hr h
      cases dv
      · simp [optReg] at hr
      · simp only [optReg, ↓reduceIte, List.mem_singleton] at hr
        subst hr
        cases sv
        · exact (hb' _ (.inr (.inr ⟨rfl, rfl⟩))).1 h
        · have : r = t1 := by simp [viaAddr] at h; exact h.symm
          exact hnd'.2.2 t1 (.inr (by simp [optReg])) r (by simp [optReg]) this.symm
    · rw [hv2, val_agree ag1]
      intro r hr h
      cases sv
      · simp [optReg] at hr
      · simp only [optReg, ↓reduceIte, List.mem_singleton] at hr
        subst hr
        exact (hb' _ (.inr (.inl ⟨rfl, rfl⟩))).2 h
  · rintro s ⟨hs1, hs2, hm⟩
    letI := layoutRight l
    refine FragmentSpec.weaken machine (copyMoves_spec' (viaAddr src t1 sv) (viaAddr dst t2 dv)
      d1 d2 ds hvs hvd ms 0 n ht hn hne hds (src.val s) (dst.val s) bs (by rw [hbs]; rfl) R) ?_ ?_
    · rintro s1 ⟨hv1, hv2, hm1, ag1⟩
      refine ⟨hv1, hv2, fun h => viaAddr_spOk (hs1 h) ag1, fun h => viaAddr_spOk (hs2 h) ag1, ?_⟩
      rw [dmem_of_memory hm1]; simpa using hm
    · rintro s1 s2 ⟨-, -, -, ag1⟩ ⟨hm2, ag2⟩
      refine ⟨by simpa using hm2, agree_trans_xregs ag1 ag2 fun r h => ?_⟩
      simp only [List.mem_append] at h ⊢
      grind

/-! ## The fill -/

/-- The fill pattern for byte `b` is available: zero for `b = 0`, the immediate `b` itself, or a
register holding `rep8 b`. -/
def Fill.Holds (f : Fill) (b : UInt8) (s : MachineData) : Prop :=
  match f with
  | .zero => b = 0
  | .imm b' => b = b'
  | .reg r => (s.regs.getXReg r).toBitVec = rep8 b

instance (f : Fill) (b : UInt8) (s : MachineData) : Decidable (f.Holds b s) := by
  cases f <;> unfold Fill.Holds <;> infer_instance

/-- The scratch register the fill code writes. -/
def fillRegs (f : Fill) (t : XReg) : List XReg := if f.needsData then [t] else []

end

theorem rep8_zero : rep8 0 = 0 := by decide

section

variable [PACFunction]

theorem closed_fillCode (f : Fill) (t : XReg) : machine.Closed (fillCode f t) := by
  unfold fillCode
  split
  · split
    · exact usedLabels_nil rfl
    split
    · exact usedLabels_nil rfl
    · exact closed_movInto _ _
  · exact usedLabels_nil rfl

/-- **The fill code**: it always runs, and when the fill pattern for `b` is available the stores'
source `f.src t` holds `rep8 b` afterwards. -/
theorem fillCode_spec (f : Fill) (t : XReg) (b : UInt8) [l : WellFormedLayout (fillCode f t)] :
    Kraken.FragmentSpec machine.step (fillCode f t) (fun _ => True)
      (fun s s' => (f.Holds b s → rz s' (f.src t) = rep8 b) ∧ memory s' = memory s ∧
        ({ xregs := fillRegs f t } : Clobbers).Agree s s') := by
  have hnil : ∀ [l : WellFormedLayout ([] : Kraken.AArch64.Program)] (P : MachineData → Prop)
      (Q : MachineData → MachineData → Prop), (∀ s, P s → Q s s) →
      Kraken.FragmentSpec machine.step ([] : Kraken.AArch64.Program) P Q := fun P Q h =>
    FragmentSpec.weaken machine (FragmentSpec.nil machine _) (fun _ h => h)
      (fun s _ hs he => he ▸ h s hs)
  cases f with
  | zero =>
    exact hnil (l := l) _ _ fun s _ => ⟨fun hb => by
      simp [Fill.Holds] at hb; simp [hb, rep8_zero, Fill.src], rfl, Clobbers.Agree.refl _ _⟩
  | reg r =>
    exact hnil (l := l) _ _ fun s _ => ⟨fun hb => by simpa [Fill.src, Fill.Holds] using hb, rfl,
      Clobbers.Agree.refl _ _⟩
  | imm b' =>
    by_cases h0 : b' = 0
    · refine FragmentSpec.of_eq machine (show fillCode (.imm b') t = [] by simp [fillCode, h0]) ?_
      intro l
      exact hnil (l := l) _ _ fun s _ => ⟨fun hb => by simp [Fill.Holds] at hb; simp [hb, h0,
        rep8_zero, Fill.src], rfl, Clobbers.Agree.refl _ _⟩
    have hfr : fillRegs (.imm b') t = [t] := by simp [fillRegs, Fill.needsData, h0]
    have hsrc : Fill.src (.imm b') t = .reg t := by simp [Fill.src, h0]
    rw [hfr, hsrc]
    have hag : ∀ (s : MachineData) (v : BitVec 64),
        ({ xregs := [t] } : Clobbers).Agree s { s with regs := s.regs.setXReg t v } :=
      fun s v => agree_xregs (fun r hr => getXReg_setXReg_ne _ _
        (fun h => hr (h ▸ List.mem_singleton_self _))) (SP_setXReg ..) rfl rfl rfl rfl rfl
    by_cases ho : orrOk b' = true
    · refine FragmentSpec.of_eq machine (show fillCode (.imm b') t =
        [ins (.ORR_i (xs t) (xzr' .XZR) (.int64 (Int64.ofBitVec (rep8 b'))))] by
          simp [fillCode, h0, ho]) ?_
      intro l
      apply spec_of_run
      intro s _
      refine Step.orr_imm (k := 0) rfl (.done _ ⟨rfl, fun hb => ?_, rfl, ?_⟩)
      · simp only [Fill.Holds] at hb
        subst hb
        simp only [rz, xs, xzr', setRegOrSp_low_reg, getRegOrZr64_reg, getXReg_setXReg_self,
          UInt64.toBitVec_ofBitVec, getRegOrZr_low, getRegOrZr64_xzr, BitVec.setWidth_eq,
          RegWidth.bits]
        show 0 ||| BitVec.ofInt 64 (Int64.ofBitVec (rep8 b)).toBitVec.toInt = rep8 b
        rw [BitVec.ofInt_toInt]; exact BitVec.zero_or
      · simp only [xs, setRegOrSp_low_reg]; exact hag _ _
    · refine FragmentSpec.of_eq machine (show fillCode (.imm b') t = movInto t (rep8 b').toNat by
          simp [fillCode, h0, ho]) ?_
      intro l
      refine FragmentSpec.weaken machine (movInto_spec t (rep8 b').toNat (lm := l))
        (fun _ _ => trivial) ?_
      rintro s s' - ⟨hv, hm, ag⟩
      refine ⟨fun hb => ?_, hm, ag⟩
      simp only [Fill.Holds] at hb
      subst hb
      simp only [rz, getRegOrZr64_reg, hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The set forms -/

/-- **The fill, then an optional setup.** -/
theorem fillSetup_spec (dst : Addr) (f : Fill) (t ta : XReg) (dv : Bool) (b : UInt8)
    (hb : ∀ r ∈ fillRegs f t ++ optReg dv ta, dst.base ≠ .reg r)
    (hf : ∀ r, f.src t = .reg r → r ∉ optReg dv ta)
    [l : WellFormedLayout (fillCode f t ++ (if dv then setup dst ta else []))] :
    Kraken.FragmentSpec machine.step (fillCode f t ++ (if dv then setup dst ta else []))
      (fun _ => True)
      (fun s s' => (f.Holds b s → rz s' (f.src t) = rep8 b) ∧
        (viaAddr dst ta dv).val s' = dst.val s ∧ memory s' = memory s ∧
        ({ xregs := fillRegs f t ++ optReg dv ta } : Clobbers).Agree s s') := by
  refine seq' (closed_fillCode _ _) (closed_optSetup _ _ _)
    (fillCode_spec f t b (l := layoutLeft l)) (fun _ h => h) fun s _ => ?_
  refine FragmentSpec.weaken machine (optSetup_spec dst ta dv
    (fun hv => hb ta (by simp [optReg, hv])) (l := layoutRight l)) (fun _ _ => trivial) ?_
  rintro s1 s2 ⟨hr1, hm1, ag1⟩ ⟨hv2, hm2, ag2⟩
  refine ⟨?_, ?_, hm2.trans hm1, agree_trans_xregs ag1 ag2 fun r h => by
    simp only [List.mem_append] at h ⊢; exact h⟩
  · exact fun h => by rw [rz_agree ag2 hf, hr1 h]
  · rw [hv2, val_agree ag1 fun r hr => hb r (by simp [hr])]

/-- **The unrolled set**: the fill, the optional setup, then the stores. -/
theorem unrolledSet_spec (dst : Addr) (f : Fill) (t ta : XReg) (dv : Bool)
    (ms : List (Nat × Size)) (n : Nat) (ht : Tiles 0 ms n) (hn : n ≤ 2 ^ 64)
    (hb : ∀ r ∈ fillRegs f t ++ optReg dv ta, dst.base ≠ .reg r)
    (hf : ∀ r, f.src t = .reg r → r ∉ optReg dv ta) (b : UInt8) (R : DataMem → Prop)
    [l : WellFormedLayout (fillCode f t ++ (if dv then setup dst ta else []) ++
      setMoves (viaAddr dst ta dv) (f.src t) ms)] :
    Kraken.FragmentSpec machine.step (fillCode f t ++ (if dv then setup dst ta else []) ++
      setMoves (viaAddr dst ta dv) (f.src t) ms)
      (fun s => (ms ≠ [] → f.Holds b s) ∧ (ms ≠ [] → dv = false → dst.SpOk s) ∧
        (s.dmem =⋆ Owned n (dst.val s) ⋆ R))
      (fun s s' => (s'.dmem =⋆ Eq ((List.replicate n b).At (dst.val s)) ⋆ R) ∧
        ({ xregs := fillRegs f t ++ optReg dv ta } : Clobbers).Agree s s') := by
  refine seq' (Machine.closed_append (closed_fillCode _ _) (closed_optSetup _ _ _))
    (closed_setMoves ..) (fillSetup_spec dst f t ta dv b hb hf (l := layoutLeft l))
    (fun _ _ => trivial) ?_
  rintro s ⟨hfs, hsp, hm⟩
  letI := layoutRight l
  refine FragmentSpec.weaken machine (setMoves_spec' (viaAddr dst ta dv) (f.src t) ms 0 n ht hn
    (dst.val s) b R) ?_ ?_
  · rintro s1 ⟨hr1, hv1, hm1, ag1⟩
    refine ⟨hv1, fun h => viaAddr_spOk (hsp h) ag1, fun h => hr1 (hfs h), ?_⟩
    rw [dmem_of_memory hm1]; simpa using hm
  · rintro s1 s2 ⟨-, -, -, ag1⟩ ⟨hm2, ag2⟩
    exact ⟨by simpa using hm2, agree_trans_xregs ag1 ag2 fun r h => by simpa using h⟩

/-- **The loop set's preparation**: the fill, the pointer and the count. -/
theorem prepSet_spec (dst : Addr) (f : Fill) (t ta c : XReg) (j : Nat) (b : UInt8)
    (hb : ∀ r ∈ fillRegs f t ++ [ta, c], dst.base ≠ .reg r)
    (hf : ∀ r, f.src t = .reg r → r ≠ ta ∧ r ≠ c) (hc : c ≠ ta)
    [l : WellFormedLayout (fillCode f t ++ setup dst ta ++ movInto c j)] :
    Kraken.FragmentSpec machine.step (fillCode f t ++ setup dst ta ++ movInto c j) (f.Holds b)
      (fun s s' => rz s' (f.src t) = rep8 b ∧ (s'.regs.getXReg ta).toBitVec = dst.val s ∧
        (s'.regs.getXReg c).toBitVec = BitVec.ofNat 64 j ∧ memory s' = memory s ∧
        ({ xregs := fillRegs f t ++ [ta, c] } : Clobbers).Agree s s') := by
  refine seq' (Machine.closed_append (closed_fillCode _ _) (closed_setup _ _)) (closed_movInto _ _)
    (fillSetup_spec dst f t ta true b (fun r hr => hb r (by simp [optReg] at hr ⊢; grind))
      (fun r hr => by simp [optReg, (hf r hr).1]) (l := layoutLeft l)) (fun _ _ => trivial)
      fun s hs => ?_
  refine FragmentSpec.weaken machine (movInto_spec c j (lm := layoutRight l))
    (fun _ _ => trivial) ?_
  rintro s1 s2 ⟨hr1, hv1, hm1, ag1⟩ ⟨hc2, hm2, ag2⟩
  refine ⟨?_, ?_, hc2, hm2.trans hm1, agree_trans_xregs ag1 ag2 fun r h => by
    simp [optReg] at h ⊢; grind⟩
  · rw [rz_agree ag2 fun r hr => by simp [(hf r hr).2]]; exact hr1 hs
  · rw [ag2.1 ta (by simpa using Ne.symm hc)]
    simpa [viaAddr, Addr.val] using hv1

/-- **The loop set**: the preparation, `n / w` iterations, then the tail's stores from the
advanced pointer. -/
theorem loopSet_spec (dst : Addr) (f : Fill) (sz : Size) (t ta c : XReg) (lbl : Kraken.Label)
    (n : Nat) (tl : List (Nat × Size))
    (hnd : (fillRegs f t ++ [ta, c]).Nodup)
    (hb : ∀ r ∈ fillRegs f t ++ [ta, c], dst.base ≠ .reg r)
    (hf : ∀ r, f.src t = .reg r → r ≠ ta ∧ r ≠ c)
    (hw : sz.bytes ≤ n) (hn : n < 2 ^ 31) (ht : Tiles 0 tl (n % sz.bytes))
    (b : UInt8) (R : DataMem → Prop)
    [l : WellFormedLayout (fillCode f t ++ setup dst ta ++ movInto c (n / sz.bytes) ++
      setLoop sz ta c (f.src t) lbl ++ setMoves ⟨.reg ta, 0⟩ (f.src t) tl)] :
    Kraken.FragmentSpec machine.step (fillCode f t ++ setup dst ta ++ movInto c (n / sz.bytes) ++
      setLoop sz ta c (f.src t) lbl ++ setMoves ⟨.reg ta, 0⟩ (f.src t) tl)
      (fun s => f.Holds b s ∧ (s.dmem =⋆ Owned n (dst.val s) ⋆ R))
      (fun s s' => (s'.dmem =⋆ Eq ((List.replicate n b).At (dst.val s)) ⋆ R) ∧
        ({ xregs := fillRegs f t ++ [ta, c] } : Clobbers).Agree s s') := by
  have hc : c ≠ ta := by
    have := (List.nodup_append.mp hnd).2.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at this
    exact Ne.symm this.1
  have hw0 := Size.bytes_pos sz
  have hj : 0 < n / sz.bytes := Nat.div_pos hw hw0
  have hjn : n / sz.bytes * sz.bytes ≤ n := Nat.div_mul_le_self n sz.bytes
  have hdm := (loop_count n 1 false sz).1
  have hjw : n / sz.bytes * sz.bytes = sz.bytes * (n / sz.bytes) := Nat.mul_comm _ _
  have hrep : ∀ B : BitVec 64, Eq ((List.replicate n b).At B) =
      Eq ((List.replicate (n / sz.bytes * sz.bytes) b).At B) ⋆
        Eq ((List.replicate (n % sz.bytes) b).At (B + .ofNat 64 (n / sz.bytes * sz.bytes))) := by
    intro B
    have h := At_split (List.replicate n b) (n / sz.bytes * sz.bytes) B
      (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)
    rw [List.take_replicate, List.drop_replicate, Nat.min_eq_left hjn,
      show n - n / sz.bytes * sz.bytes = n % sz.bytes by omega] at h
    exact h
  refine seq' (Machine.closed_append (Machine.closed_append (Machine.closed_append
      (closed_fillCode _ _) (closed_setup _ _)) (closed_movInto _ _)) (setLoop_closed ..))
    (closed_setMoves ..) (P₁ := fun s => f.Holds b s ∧ (s.dmem =⋆ Owned n (dst.val s) ⋆ R))
    (Q := fun s s' => rz s' (f.src t) = rep8 b ∧
      (s'.regs.getXReg ta).toBitVec = dst.val s + .ofNat 64 (n / sz.bytes * sz.bytes) ∧
      (s'.dmem =⋆ Owned (n % sz.bytes) (dst.val s + .ofNat 64 (n / sz.bytes * sz.bytes)) ⋆
        (Eq ((List.replicate (n / sz.bytes * sz.bytes) b).At (dst.val s)) ⋆ R)) ∧
      ({ xregs := fillRegs f t ++ [ta, c] } : Clobbers).Agree s s')
    ?_ (fun _ h => h) ?_
  · refine seq' (l := layoutLeft l) (Machine.closed_append (Machine.closed_append
      (closed_fillCode _ _) (closed_setup _ _)) (closed_movInto _ _)) (setLoop_closed ..)
      (prepSet_spec dst f t ta c (n / sz.bytes) b hb hf hc (l := layoutLeft (layoutLeft l)))
      (fun _ h => h.1) fun s ⟨_, hm⟩ => ?_
    have hsB : Owned n (dst.val s) = Owned (n / sz.bytes * sz.bytes) (dst.val s) ⋆
        Owned (n % sz.bytes) (dst.val s + .ofNat 64 (n / sz.bytes * sz.bytes)) := by
      rw [← Owned.split _ _ _ (by omega)]; congr 1; omega
    refine FragmentSpec.weaken machine (setLoop_spec sz ta c (f.src t) lbl hc hf b (n / sz.bytes)
      hj (by omega) (dst.val s)
      (Owned (n % sz.bytes) (dst.val s + .ofNat 64 (n / sz.bytes * sz.bytes)) ⋆ R)
      (l := layoutRight (layoutLeft l))) ?_ ?_
    · rintro s1 ⟨hr1, ht1, hc1, hm1, -⟩
      refine ⟨ht1, hc1, hr1, ?_⟩
      rw [dmem_of_memory hm1]; rw [hsB] at hm; sep_ac hm
    · rintro s1 s2 ⟨hr1, -, -, -, ag1⟩ ⟨hm2, ht2, ag2⟩
      refine ⟨?_, ht2, by sep_ac hm2, agree_trans_xregs ag1 ag2 fun r h => by
        simp at h ⊢; grind⟩
      rw [rz_agree ag2 fun r hr => by simp [(hf r hr).1, (hf r hr).2]]; exact hr1
  · rintro s ⟨-, -⟩
    letI := layoutRight l
    refine FragmentSpec.weaken machine (setMoves_spec ⟨.reg ta, 0⟩ (f.src t) tl 0 (n % sz.bytes)
      ht (by omega) (dst.val s + .ofNat 64 (n / sz.bytes * sz.bytes)) b
      (Eq ((List.replicate (n / sz.bytes * sz.bytes) b).At (dst.val s)) ⋆ R)) ?_ ?_
    · rintro s1 ⟨hr1, ht1, hm1, -⟩
      refine ⟨by simp [Addr.val, ht1], fun h => by simp at h, hr1, ?_⟩
      simp only [BitVec.add_zero, Nat.sub_zero]
      exact hm1
    · rintro s1 s2 ⟨-, -, -, ag1⟩ ⟨hm2, ag2⟩
      refine ⟨?_, agree_trans_xregs ag1 ag2 fun r h => by simpa using h⟩
      rw [hrep]
      simp only [BitVec.add_zero, Nat.sub_zero] at hm2
      sep_ac hm2

/-! ## The contracts -/

/-- The ghost values of a copy: the source bytes and the rest of memory. -/
structure CopyGhost where
  bs : List UInt8
  R : DataMem → Prop

/-- The ghost values of a set: the fill byte and the rest of memory. -/
structure SetGhost where
  b : UInt8
  R : DataMem → Prop

end

namespace CopyArgs
variable (a : CopyArgs)

/-- The loads use the source's base register itself (code is emitted, in the unrolled form,
and the source is not set up into a scratch register): only then does an `sp` base need `sp`
aligned, since Kraken checks the alignment only for a load or store whose base is `sp`, not for
the `add t, sp, …` of a setup. -/
def srcDirect : Bool := a.n != 0 && !a.useLoop && !a.srcVia

/-- The stores use the destination's base register itself (see `srcDirect`). -/
def dstDirect : Bool := a.n != 0 && !a.useLoop && !a.dstVia

/-- `sp` is 16-byte aligned if a load or store has `sp` as its base (`srcDirect`,
`dstDirect`: Kraken checks the alignment only there; an operand set up into a scratch register,
the loop form and `n = 0` need nothing of `sp`). Decidable, so tests evaluate it. -/
def spPre (s : MachineData) : Prop := (a.srcDirect → a.src.SpOk s) ∧ (a.dstDirect → a.dst.SpOk s)

instance (s : MachineData) : Decidable (a.spPre s) := inferInstanceAs (Decidable (_ ∧ _))

/-- The precondition: the `n` source bytes `bs` readable at `src`, the `n` bytes at `dst` owned,
and the rest of memory `R`, all disjoint; and `spPre`. -/
def pre (g : CopyGhost) (s : MachineData) : Prop :=
  g.bs.length = a.n ∧ a.spPre s ∧
    (s.dmem =⋆ Eq (g.bs.At (a.src.val s)) ⋆ Owned a.n (a.dst.val s) ⋆ g.R)

/-- The postcondition: the destination holds `bs`, the source is unchanged and the rest of
known memory again satisfies `R` (the addresses are those of the initial state). `R` is
preserved, not the memory itself: instantiate `R := Eq m` for byte-for-byte preservation. The
UNKNOWN bytes are kept by the clobbers (`clobbers.Agree`, which `spec` adds: no `unknown`). -/
def post (g : CopyGhost) (s s' : MachineData) : Prop :=
  s'.dmem =⋆ Eq (g.bs.At (a.src.val s)) ⋆ Eq (g.bs.At (a.dst.val s)) ⋆ g.R

theorem unrolledProg_eq : a.unrolledProg =
    (if a.srcVia then setup a.src a.addrRegs.1 else []) ++
      (if a.dstVia then setup a.dst a.addrRegs.2 else []) ++
      copyMoves (viaAddr a.src a.addrRegs.1 a.srcVia) (viaAddr a.dst a.addrRegs.2 a.dstVia)
        a.data.1 a.data.2 a.moveList := by
  rcases h : a.addrRegs with ⟨t1, t2⟩
  simp only [unrolledProg, h, via_eq, srcVia, dstVia]
  rfl

theorem loopProg_eq : a.loopProg =
    setup a.src a.addrRegs.1 ++ setup a.dst a.addrRegs.2 ++
      movInto a.countReg (a.n / a.loopSz.bytes) ++
      copyLoop a.loopSz a.addrRegs.1 a.addrRegs.2 a.countReg a.data.1 a.data.2 a.loopLabel ++
      copyMoves ⟨.reg a.addrRegs.1, 0⟩ ⟨.reg a.addrRegs.2, 0⟩ a.data.1 a.data.2 a.tailList := by
  rcases h : a.addrRegs with ⟨t1, t2⟩
  simp only [loopProg, h]

section

variable [PACFunction]

theorem closed_prog : machine.Closed a.prog := by
  unfold prog
  split
  · exact usedLabels_nil rfl
  split
  · rw [loopProg_eq]
    exact Machine.closed_append (Machine.closed_append (Machine.closed_append
      (Machine.closed_append (closed_setup _ _) (closed_setup _ _)) (closed_movInto _ _))
      (copyLoop_closed ..)) (closed_copyMoves ..)
  · rw [unrolledProg_eq]
    exact Machine.closed_append (Machine.closed_append (closed_optSetup _ _ _)
      (closed_optSetup _ _ _)) (closed_copyMoves ..)

/-- **`Block.copy` meets its contract**, for every accepted request (`ok`) and every layout. -/
theorem spec (h : a.ok = true) [l : WellFormedLayout a.prog] (g : CopyGhost) :
    Kraken.FragmentSpec machine.step a.prog (a.pre g)
      (fun s s' => a.post g s s' ∧ a.clobbers.Agree s s') := by
  obtain ⟨-, hn, hloop, hunr, -, -, hnd, hb⟩ := ok_spec h
  by_cases h0 : a.n = 0
  · refine FragmentSpec.of_eq machine (show a.prog = [] by simp [prog, h0]) ?_
    intro l
    refine FragmentSpec.weaken machine (FragmentSpec.nil machine (l := l) _) (fun _ h => h) ?_
    rintro s s' ⟨hl, -, hm⟩ rfl
    rw [h0, List.length_eq_zero_iff] at hl
    refine ⟨?_, Clobbers.Agree.refl _ _⟩
    rw [h0, Owned.zero] at hm
    simp only [post, hl, eq_nil_At] at hm ⊢
    sep_ac hm
  refine if hbs : g.bs.length = a.n then ?_ else fun s hs => absurd hs.1 hbs
  cases hu : a.useLoop
  · -- the unrolled form
    obtain ⟨hmax, hva⟩ := hunr hu
    have hpe : a.prog = a.unrolledProg := by simp [prog, h0, hu]
    have hus : a.usedScratch = ([a.data.1] ++ (if a.hasPair then [a.data.2] else [])) ++
        optReg a.srcVia a.addrRegs.1 ++ optReg a.dstVia a.addrRegs.2 := by
      rcases ha : a.addr with _ | ⟨t1, t2⟩
      · have h1 : a.srcVia = false := by
          cases h' : a.srcVia <;> simp_all
        have h2 : a.dstVia = false := by
          cases h' : a.dstVia <;> simp_all
        simp [usedScratch, h0, hu, h1, h2, optReg]
      · simp [usedScratch, h0, hu, optReg, ha, addrRegs]
    have hpair : a.hasPair = true → a.data.1 ≠ a.data.2 := by
      intro hp
      rw [hus, hp] at hnd
      simp only [↓reduceIte, List.cons_append, List.nodup_cons,
        List.mem_cons, List.mem_append, not_or] at hnd
      exact hnd.1.1.1.2.1
    have hpm : ∀ m ∈ a.moveList, m.2 = .b16 → a.hasPair = true := fun m hm h2 => by
      simp only [hasPair, List.any_eq_true, beq_iff_eq]; exact ⟨m, hm, h2⟩
    refine FragmentSpec.of_eq machine (hpe.trans a.unrolledProg_eq) ?_
    intro l
    refine FragmentSpec.weaken machine (unrolledCopy_spec a.src a.dst a.addrRegs.1 a.addrRegs.2
      a.data.1 a.data.2 a.srcVia a.dstVia a.moveList a.n (moves_tiles _ _ _) (by omega)
      ([a.data.1] ++ (if a.hasPair then [a.data.2] else []))
      (fun m hm h2 => hpair (hpm m hm h2)) (fun m hm r hr => ?_) (hus ▸ hnd)
      (fun r hr => hb r (hus ▸ hr)) g.bs hbs g.R) (fun s ⟨_, ⟨h1, h2⟩, hm⟩ => ⟨fun _ hv => h1 (by simp [srcDirect, h0, hu, hv]),
        fun _ hv => h2 (by simp [dstDirect, h0, hu, hv]), hm⟩) ?_
    · by_cases h2 : m.2 = .b16
      · have := hpm m hm h2
        simp only [dataRegs, h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
        simpa [this] using hr
      · simp only [dataRegs, h2, ↓reduceIte, List.mem_singleton] at hr
        simp [hr]
    · rintro s s' - ⟨hm, ag⟩
      exact ⟨hm, by rw [clobbers, hus]; exact ag⟩
  · -- the loop
    obtain ⟨hw, ha, hc, -, -⟩ := hloop hu
    have hpe : a.prog = a.loopProg := by simp [prog, h0, hu]
    have hus : a.usedScratch = dataRegs a.loopSz a.data.1 a.data.2 ++
        [a.addrRegs.1, a.addrRegs.2, a.countReg] := by
      obtain ⟨⟨t1, t2⟩, ha'⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hc
      simp only [usedScratch, h0, hu, ↓reduceIte, ha', hc', addrRegs, countReg, dataRegs,
        Option.getD_some, Option.toList_some, List.flatMap_cons, List.flatMap_nil]
      split <;> simp
    refine FragmentSpec.of_eq machine (hpe.trans a.loopProg_eq) ?_
    intro l
    refine FragmentSpec.weaken machine (loopCopy_spec a.src a.dst a.loopSz a.addrRegs.1
      a.addrRegs.2 a.countReg a.data.1 a.data.2 a.loopLabel a.n a.tailList (hus ▸ hnd)
      (fun r hr => hb r (hus ▸ hr)) hw hn (moves_tiles _ _ _) g.bs hbs g.R)
      (fun s ⟨_, _, hm⟩ => hm) ?_
    rintro s s' - ⟨hm, ag⟩
    exact ⟨hm, by rw [clobbers, hus]; exact ag⟩

end

end CopyArgs

namespace SetArgs
variable (a : SetArgs)

/-- The stores use the destination's base register itself: code is emitted, in the unrolled
form, and the destination is not set up into a scratch register. -/
def dstDirect : Bool := a.n != 0 && !a.useLoop && !a.dstVia

/-- `sp` is 16-byte aligned if a store has `sp` as its base (`dstDirect`; see
`CopyArgs.spPre`). Decidable, so tests evaluate it. -/
def spPre (s : MachineData) : Prop := a.dstDirect → a.dst.SpOk s

instance (s : MachineData) : Decidable (a.spPre s) := inferInstanceAs (Decidable (_ → _))

/-- The precondition: for a nonempty set, the fill pattern for `b` available (`Fill.Holds`;
an empty set runs no code and needs none); the `n` bytes at `dst` owned, disjoint from the
rest of memory `R`; and `spPre`. -/
def pre (g : SetGhost) (s : MachineData) : Prop :=
  (a.n ≠ 0 → a.fill.Holds g.b s) ∧ a.spPre s ∧ (s.dmem =⋆ Owned a.n (a.dst.val s) ⋆ g.R)

/-- The postcondition: the destination holds `n` copies of `b`, and the rest of known memory
again satisfies `R` (`R` is preserved; `R := Eq m` gives byte-for-byte preservation). The UNKNOWN
bytes are kept by the clobbers (`clobbers.Agree`, which `spec` adds: no `unknown`). -/
def post (g : SetGhost) (s s' : MachineData) : Prop :=
  s'.dmem =⋆ Eq ((List.replicate a.n g.b).At (a.dst.val s)) ⋆ g.R

theorem unrolledProg_eq : a.unrolledProg =
    fillCode a.fill a.data ++ (if a.dstVia then setup a.dst a.addrReg else []) ++
      setMoves (viaAddr a.dst a.addrReg a.dstVia) (a.fill.src a.data) a.moveList := by
  simp only [unrolledProg, via_eq, dstVia, fillSrc]

section

variable [PACFunction]

theorem closed_prog : machine.Closed a.prog := by
  unfold prog
  split
  · exact usedLabels_nil rfl
  split
  · exact Machine.closed_append (Machine.closed_append (Machine.closed_append
      (Machine.closed_append (closed_fillCode _ _) (closed_setup _ _)) (closed_movInto _ _))
      (setLoop_closed ..)) (closed_setMoves ..)
  · rw [unrolledProg_eq]
    exact Machine.closed_append (Machine.closed_append (closed_fillCode _ _)
      (closed_optSetup _ _ _)) (closed_setMoves ..)

end

/-- The fill's source register is none of the other scratch registers. -/
theorem src_not_mem (h : a.ok = true) (rest : List XReg)
    (hus : a.usedScratch = fillRegs a.fill a.data ++ rest) :
    ∀ r, a.fill.src a.data = .reg r → r ∉ rest := by
  obtain ⟨-, -, -, -, -, hnd, -, hfr⟩ := ok_spec h
  intro r hr hm
  cases hf : a.fill with
  | zero => simp [hf, Fill.src] at hr
  | reg r' =>
    simp only [hf, Fill.src, XRegOrXzr.reg.injEq] at hr
    subst hr
    exact hfr _ hf (by rw [hus]; simp [hm])
  | imm b' =>
    by_cases h0 : b' = 0
    · simp [hf, Fill.src, h0] at hr
    · simp only [hf, Fill.src, h0, ↓reduceIte, XRegOrXzr.reg.injEq] at hr
      subst hr
      rw [hus, hf] at hnd
      simp only [fillRegs, Fill.needsData, bne_iff_ne, ne_eq, h0, not_false_eq_true,
        ↓reduceIte, List.cons_append, List.nil_append, List.nodup_cons] at hnd
      exact hnd.1 hm

section

variable [PACFunction]

/-- **`Block.set` meets its contract**, for every accepted request (`ok`) and every layout. -/
theorem spec (h : a.ok = true) [l : WellFormedLayout a.prog] (g : SetGhost) :
    Kraken.FragmentSpec machine.step a.prog (a.pre g)
      (fun s s' => a.post g s s' ∧ a.clobbers.Agree s s') := by
  obtain ⟨-, hn, hloop, hunr, -, hnd, hb, -⟩ := ok_spec h
  by_cases h0 : a.n = 0
  · refine FragmentSpec.of_eq machine (show a.prog = [] by simp [prog, h0]) ?_
    intro l
    refine FragmentSpec.weaken machine (FragmentSpec.nil machine (l := l) _) (fun _ h => h) ?_
    rintro s s' ⟨-, -, hm⟩ rfl
    refine ⟨?_, Clobbers.Agree.refl _ _⟩
    rw [h0, Owned.zero] at hm
    simp only [post, h0, List.replicate_zero, eq_nil_At]
    exact hm
  cases hu : a.useLoop
  · -- the unrolled form
    obtain ⟨hmax, hva⟩ := hunr hu
    have hpe : a.prog = a.unrolledProg := by simp [prog, h0, hu]
    have hus : a.usedScratch = fillRegs a.fill a.data ++ optReg a.dstVia a.addrReg := by
      rcases ha : a.addr with _ | ta
      · have h2 : a.dstVia = false := by
          cases h' : a.dstVia <;> simp_all
        simp [usedScratch, h0, hu, h2, optReg, fillRegs]
      · simp [usedScratch, h0, hu, optReg, ha, addrReg, fillRegs]
    refine FragmentSpec.of_eq machine (hpe.trans a.unrolledProg_eq) ?_
    intro l
    refine FragmentSpec.weaken machine (unrolledSet_spec a.dst a.fill a.data a.addrReg a.dstVia
      a.moveList a.n (moves_tiles _ _ _) (by omega) (fun r hr => hb r (hus ▸ hr))
      (a.src_not_mem h _ hus) g.b g.R)
      (fun s ⟨hf, h2, hm⟩ => ⟨fun _ => hf h0, fun _ hv => h2 (by simp [dstDirect, h0, hu, hv]),
        hm⟩) ?_
    rintro s s' - ⟨hm, ag⟩
    exact ⟨hm, by rw [clobbers, hus]; exact ag⟩
  · -- the loop
    obtain ⟨hw, ha, hc, -, -⟩ := hloop hu
    have hpe : a.prog = a.loopProg := by simp [prog, h0, hu]
    have hus : a.usedScratch = fillRegs a.fill a.data ++ [a.addrReg, a.countReg] := by
      obtain ⟨ta, ha'⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hc
      simp [usedScratch, h0, hu, ha', hc', addrReg, countReg, fillRegs]
    refine FragmentSpec.of_eq machine hpe ?_
    intro l
    refine FragmentSpec.weaken machine (loopSet_spec a.dst a.fill a.loopSz a.data a.addrReg
      a.countReg a.loopLabel a.n a.tailList (hus ▸ hnd) (fun r hr => hb r (hus ▸ hr))
      (fun r hr => by
        have := a.src_not_mem h _ hus r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
        exact this) hw hn (moves_tiles _ _ _) g.b g.R (l := l))
      (fun s ⟨hf, _, hm⟩ => ⟨hf h0, hm⟩) ?_
    rintro s s' - ⟨hm, ag⟩
    exact ⟨hm, by rw [clobbers, hus]; exact ag⟩

end

end SetArgs

/-! ## `Verified` fragments -/

section

variable [PACFunction]

/-- `Block.copy` as a `Verified` fragment: `CopyArgs.spec` for an accepted request. -/
def copyVerified (a : CopyArgs) (h : a.ok = true) : Verified CopyGhost where
  prog := a.prog
  clobbers := a.clobbers
  pre _ := a.pre
  post _ := a.post
  closed := a.closed_prog
  spec l g := @CopyArgs.spec a _ h l g

/-- `Block.set` as a `Verified` fragment: `SetArgs.spec` for an accepted request. -/
def setVerified (a : SetArgs) (h : a.ok = true) : Verified SetGhost where
  prog := a.prog
  clobbers := a.clobbers
  pre _ := a.pre
  post _ := a.post
  closed := a.closed_prog
  spec l g := @SetArgs.spec a _ h l g

/-- What `Block.copy` returns is the verified fragment. -/
theorem copy_eq_ok {a : CopyArgs} {f : Fragment} (h : copy a = .ok f) :
    ∃ h' : a.ok = true, (copyVerified a h').toFragment = f := by
  unfold copy at h
  split at h
  · rename_i h'
    cases h
    exact ⟨h', rfl⟩
  · cases h

/-- What `Block.set` returns is the verified fragment. -/
theorem set_eq_ok {a : SetArgs} {f : Fragment} (h : set a = .ok f) :
    ∃ h' : a.ok = true, (setVerified a h').toFragment = f := by
  unfold set at h
  split at h
  · rename_i h'
    cases h
    exact ⟨h', rfl⟩
  · cases h

end

end AArch64Asm.Block
