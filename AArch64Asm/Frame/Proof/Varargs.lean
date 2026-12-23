/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.Mem
import Kraken.SeparationTactics
import all Kraken.Separation

/-!
# `va_start`: `StartContract` and `FrameStartContract`

Milestone 19, step 19.13: the proofs of the two `va_start` contracts of `AArch64Asm.Frame.Spec`,
for every named-parameter state, every operand set and every frame.

**Arithmetic modulo `2^64`**, factored out once:
* `ofInt_eq_natAbs` and `addSub_natAbs`: `x ± |d|`, adding for `d ≥ 0` and subtracting for
  `d < 0` (what `Varargs.addrInto` emits), is `x + BitVec.ofInt 64 d`;
* `value_regsOf`: an `Addr` evaluating to `x` under `regsOf` has
  `base + BitVec.ofInt 64 disp = BitVec.ofInt 64 x`; `value_regsOf_eq` and
  `getRegOrSp64_setXReg`: a write to a register other than the base keeps both;
* `store_addr`: a store at `[b, #(d + f)]`, with `b + d` the `va_list`'s address `va`, is at
  `va + f`;
* `toBytes_congr`, `toBytes8_ofInt` and `toBytes4_ofInt`: the bytes `str` stores from a register
  holding `x` modulo `2^(8n)` are `Int.toBytes n x`;
* `not_ofNat_pred`: `movn w, #(g − 1)` is `−g` at 32 bits.

**The `va_list`'s 32 bytes** split 8/8/8/4/4 (`owned32_split`, `vaListCell_split`).

**The code**, in continuation style at an index (`CodeAt`, as `AArch64Asm.Frame.Proof.Step`):
* `addrInto_run`: `addrInto r a` puts `a.base + a.disp` (modulo `2^64`) in `r`, in each of the
  four classes of `Adjust.of |disp|` (`add #0`; one `add`/`sub` immediate; a shifted one and a
  second; `movz`/`movk` and an `uxtx` register `add`/`sub`), for an `sp` or register base and a
  displacement of either sign (`Adjust.of_cases`);
* `movNegW_run` (`w := −g`), `strImm_run` (a store at `[b, #off]` of any width, for any
  offset; encodability is `Varargs.direct_offsets`),
  `field64_run` (one pointer field: `addrInto` then `str x`);
* `fields_run`: the five stores from any base `b` and displacement `d` addressing the `va_list`;
* `start_run`: all of `Varargs.start`, on the direct path (`b, d` are `o.va`'s) and on the `T`
  path (`T := va`, then `b, d = T, 0`), changing only `StartOps.clobbers o`. The operands'
  independence from the scratch registers is `StartOps.ok_facts`, from `StartOps.ok`.

**The contracts.** `start_correct : ∀ s o, StartContract s o`, from `start_run` with
`fragmentSpec_of_run`. `frameStart_correct : ∀ cfg v, FrameStartContract cfg v`, from
`start_correct`: the operands are `FrameInvS.vaStart_operands`', the general-purpose save area
is one block at `E − G` (`frameParts_eq`, from 19.10's `gpArea_eq`), and the registers the frame
invariant constrains (`sp`, `x29`, `x30`, the callee-saved registers) are not scratch registers
(`FrameInvS.of_agree`). A `va_list` in the body area is written in place: the body area's bytes
are owned as a whole (`BodyArea`), so the `va_list`'s part, of fixed footprint, is replaced
(`owned_replace`, from `owned_of_dom`: a memory whose addresses are exactly `[a, a + n)` is `n`
owned bytes at `a`).

`StartContract`'s premise on the `va_list`'s address, `va % 8 = 0`, is not used: Kraken does not
check the natural alignment of a data access's address (`docs/KRAKEN.md`, gap L6). It does check
16-byte `sp` alignment on every access through `sp`, so the proofs still require `SpAligned` (in
the precondition) and preserve it (no instruction of `start` writes `sp`).
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open Std.ExtHashMap
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

open Varargs

/-! ## Arithmetic modulo `2^64` -/

/-- A signed displacement as a 64-bit value: its magnitude, negated when it is negative. -/
theorem ofInt_eq_natAbs (d : Int) :
    BitVec.ofInt 64 d =
      if d < 0 then -(BitVec.ofNat 64 d.natAbs) else BitVec.ofNat 64 d.natAbs := by
  split
  · rename_i h
    rw [show d = -((d.natAbs : Nat) : Int) by omega, BitVec.ofInt_neg, BitVec.ofInt_natCast]
    simp
  · rename_i h
    rw [show d = ((d.natAbs : Nat) : Int) by omega, BitVec.ofInt_natCast]
    simp

/-- `x ± |d|`, adding when `d ≥ 0` and subtracting when `d < 0`, is `x + d` modulo `2^64`. -/
theorem addSub_natAbs (x : BitVec 64) (d : Int) (n : Nat) (hn : n = d.natAbs) :
    (if decide (d < 0) = true then x - BitVec.ofNat 64 n else x + BitVec.ofNat 64 n) =
      x + BitVec.ofInt 64 d := by
  subst hn
  rw [ofInt_eq_natAbs]
  by_cases h : d < 0 <;> simp [h, BitVec.sub_eq_add_neg]

/-- Bytes stored from equal residues modulo `2^(8n)` are equal. -/
theorem toBytes_congr {n : Nat} {x y : Int} (h : x % 2 ^ (8 * n) = y % 2 ^ (8 * n)) :
    Int.toBytes n x = Int.toBytes n y := by
  rw [← Int.toBytes_emod n x, ← Int.toBytes_emod n y]
  simp only [Int.take, h]

/-- The bytes of a register holding `x` modulo `2^(8n)` are those of `x`. -/
theorem toBytes_ofInt_toInt (n : Nat) (x : Int) :
    Int.toBytes n (BitVec.ofInt (8 * n) x).toInt = Int.toBytes n x := by
  apply toBytes_congr
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_emod

/-- The value of a base register, as `regsOf` reads it, plus a displacement. -/
theorem value_regsOf {s : MachineData} {a : Addr} {x : Int}
    (h : a.value (regsOf s) = some x) :
    s.regs.getRegOrSp64 a.base + BitVec.ofInt 64 a.disp = BitVec.ofInt 64 x := by
  obtain ⟨base, disp⟩ := a
  cases base <;>
  · simp only [Addr.value, regsOf, Option.map_some, Option.some.injEq] at h
    subst h
    rw [BitVec.ofInt_add, BitVec.ofInt_natCast]
    simp

/-- `regsOf` after a write to `r`, at a base other than `r`. -/
theorem value_regsOf_setXReg {s : MachineData} {a : Addr} {r : XReg} {v : BitVec 64}
    (hb : a.base ≠ .reg r) :
    a.value (regsOf { s with regs := s.regs.setXReg r v }) = a.value (regsOf s) := by
  obtain ⟨base, disp⟩ := a
  cases base with
  | SP => simp [Addr.value, regsOf]
  | reg b =>
    have : b ≠ r := fun h => hb (h ▸ rfl)
    simp [Addr.value, regsOf, getXReg_setXReg_ne _ _ this]

/-- The same, for any state whose registers are `s`'s with `r` written. -/
theorem value_regsOf_eq {s s' : MachineData} {a : Addr} {r : XReg} {v : BitVec 64}
    (hb : a.base ≠ .reg r) (hs : s'.regs = s.regs.setXReg r v) :
    a.value (regsOf s') = a.value (regsOf s) := by
  have : regsOf s' = regsOf { s with regs := s.regs.setXReg r v } := by
    funext b; cases b <;> simp [regsOf, hs]
  rw [this, value_regsOf_setXReg hb]

/-- A store at `b + (d + f)`, for a base and displacement at `va`, is at `va + f`. -/
theorem store_addr {x : BitVec 64} {d va : Int} (h : x + BitVec.ofInt 64 d = BitVec.ofInt 64 va)
    (f : Nat) : x + (Int64.ofInt (d + f)).toBitVec = BitVec.ofInt 64 va + BitVec.ofNat 64 f := by
  rw [Int64.toBitVec_ofInt, BitVec.ofInt_add, BitVec.ofInt_natCast, ← BitVec.add_assoc, h]

theorem toBytes8_ofInt (x : Int) : Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x :=
  toBytes_ofInt_toInt 8 x

theorem toBytes4_ofInt (x : Int) : Int.toBytes 4 (BitVec.ofInt 32 x).toInt = Int.toBytes 4 x :=
  toBytes_ofInt_toInt 4 x

/-- `−g` as a 32-bit value, for `0 < g ≤ 2^16`: the complement of `g − 1` (`movn`). -/
theorem not_ofNat_pred {g : Nat} (h0 : 0 < g) (h : g ≤ 2 ^ 16) :
    ~~~((BitVec.ofInt 32 (Int64.ofNat (g - 1)).toInt &&& 0xFFFF#32) <<< 0) =
      BitVec.ofInt 32 (-(g : Int)) := by
  have ht : (Int64.ofNat (g - 1)).toInt = ((g - 1 : Nat) : Int) :=
    Int64.toInt_ofNat_of_lt (by omega)
  rw [ht, BitVec.ofInt_natCast, BitVec.shiftLeft_zero]
  apply BitVec.eq_of_toNat_eq
  have hm : (BitVec.ofNat 32 (g - 1) &&& 0xFFFF#32).toNat = g - 1 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0xFFFF#32).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [BitVec.toNat_not, hm, BitVec.toNat_ofInt]
  omega

theorem getRegOrSp64_setXReg {regs : Reg64s} {b : XRegOrSp} {r : XReg} {v : BitVec 64}
    (hb : b ≠ .reg r) : (regs.setXReg r v).getRegOrSp64 b = regs.getRegOrSp64 b := by
  cases b with
  | SP => simp
  | reg b =>
    have : b ≠ r := fun h => hb (h ▸ rfl)
    simp [getXReg_setXReg_ne _ _ this]

@[simp] theorem getRegOrSp_low64 (regs : Reg64s) (b : XRegOrSp) :
    regs.getRegOrSp (.low b .W64) = regs.getRegOrSp64 b := by
  cases b <;> simp [BitVec.setWidth_eq]

/-- The cases of `Adjust.of`. -/
theorem Adjust.of_cases (n : Nat) :
    (Adjust.of n = .none ∧ n = 0) ∨ (Adjust.of n = .imm n ∧ n < 2 ^ 12) ∨
      (Adjust.of n = .shifted (n / 2 ^ 12) (n % 2 ^ 12) ∧ n / 2 ^ 12 < 2 ^ 12) ∨
      Adjust.of n = .reg n := by
  unfold Adjust.of
  split
  · exact .inl ⟨rfl, by assumption⟩
  split
  · exact .inr (.inl ⟨rfl, by assumption⟩)
  split
  · exact .inr (.inr (.inl ⟨rfl, by omega⟩))
  · exact .inr (.inr (.inr rfl))

/-! ## The `va_list`'s 32 bytes -/

/-- The 32 owned bytes of a `va_list`, as its five fields' (8, 8, 8, 4 and 4 bytes). -/
theorem owned32_split (a : BitVec 64) :
    Owned 32 a = Owned 8 a ⋆ Owned 8 (a + .ofNat 64 8) ⋆ Owned 8 (a + .ofNat 64 16) ⋆
      Owned 4 (a + .ofNat 64 24) ⋆ Owned 4 (a + .ofNat 64 28) := by
  have h1 : Owned 32 a = Owned 8 a ⋆ Owned 24 (a + .ofNat 64 8) := Owned.split 8 24 a (by decide)
  have h2 : Owned 24 (a + .ofNat 64 8) =
      Owned 8 (a + .ofNat 64 8) ⋆ Owned 16 (a + .ofNat 64 16) := by
    have := Owned.split 8 16 (a + .ofNat 64 8) (by decide)
    rw [BitVec.add_assoc] at this; exact this
  have h3 : Owned 16 (a + .ofNat 64 16) =
      Owned 8 (a + .ofNat 64 16) ⋆ Owned 8 (a + .ofNat 64 24) := by
    have := Owned.split 8 8 (a + .ofNat 64 16) (by decide)
    rw [BitVec.add_assoc] at this; exact this
  have h4 : Owned 8 (a + .ofNat 64 24) =
      Owned 4 (a + .ofNat 64 24) ⋆ Owned 4 (a + .ofNat 64 28) := by
    have := Owned.split 4 4 (a + .ofNat 64 24) (by decide)
    rw [BitVec.add_assoc] at this; exact this
  rw [h1, h2, h3, h4]
  simp only [sep_assoc]

/-- A `va_list`'s bytes, as its five fields'. -/
theorem vaListCell_split (st gt vt go vo : Int) (a : BitVec 64) :
    VaListCell st gt vt go vo a =
      Eq ((Int.toBytes 8 st).At a) ⋆ Eq ((Int.toBytes 8 gt).At (a + .ofNat 64 8)) ⋆
        Eq ((Int.toBytes 8 vt).At (a + .ofNat 64 16)) ⋆
        Eq ((Int.toBytes 4 go).At (a + .ofNat 64 24)) ⋆
        Eq ((Int.toBytes 4 vo).At (a + .ofNat 64 28)) := by
  unfold VaListCell
  rw [Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]),
    Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]),
    Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]),
    Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length])]
  simp only [List.length_append, Int.toBytes_length, Nat.reduceAdd]

/-- A `va_list` is 32 owned bytes. -/
theorem VaListCell.owned {st gt vt go vo : Int} {a : BitVec 64} {m : Mem 64}
    (h : VaListCell st gt vt go vo a m) : Owned 32 a m :=
  ⟨_, by simp [Int.toBytes_length], h⟩

/-- **Owned bytes, by their addresses**: a memory whose addresses are exactly `a + i` for
`i < n ≤ 2^64` is `n` owned bytes at `a`. -/
theorem owned_of_dom {n : Nat} {a : BitVec 64} {m : Mem 64} (hn : n ≤ 2 ^ 64)
    (h : ∀ k, k ∈ m ↔ ∃ i < n, k = a + .ofNat 64 i) : Owned n a m := by
  refine ⟨(List.range n).map fun i => (m[a + .ofNat 64 i]?).getD 0, by simp, ?_⟩
  apply Std.ExtHashMap.ext_getElem?
  intro k
  rw [get?_At _ _ _ (by simpa using hn)]
  have hka : a + BitVec.ofNat 64 (k - a).toNat = k := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  by_cases hk : (k - a).toNat < n
  · have hmem : k ∈ m := (h k).2 ⟨_, hk, hka.symm⟩
    rw [List.getElem?_map, List.getElem?_range hk, Option.map_some, hka,
      getElem?_eq_some_getElem hmem]
    rfl
  · have hmem : k ∉ m := by
      rw [h]
      rintro ⟨i, hi, rfl⟩
      apply hk
      have hi' : i < 2 ^ 64 := by omega
      rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi']
      exact hi
    rw [List.getElem?_eq_none (by simp only [List.length_map, List.length_range]; omega),
      getElem?_eq_none hmem]

/-- **Replacing a part of fixed footprint** keeps `n` owned bytes owned: `x` and `x'` have the
same addresses, and both are disjoint from `y`. -/
theorem owned_replace {n : Nat} {a : BitVec 64} {x x' y : Mem 64} (hn : n ≤ 2 ^ 64)
    (hdom : ∀ k, k ∈ x ↔ k ∈ x') (h : Owned n a (x.union y)) : Owned n a (x'.union y) := by
  refine owned_of_dom hn fun k => ?_
  rw [← Owned.mem h k]
  simp only [union_eq, mem_union_iff, hdom]

/-! ## `addrInto` -/

section

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {k : Nat} {post : MachineState → Prop} {s : MachineData}

/-- `add`/`sub r, b, #n` (`lsl #12` when `hi`), `Varargs.addSubImm`. -/
theorem addSubImm_run {sub hi : Bool} {r : XReg} {b : XRegOrSp} {n : Nat} (hn : n < 2 ^ 12)
    (hk : p[k]? = some (addSubImm sub (.reg r) b n hi)) (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with regs := (s.regs.setXReg r
      (if sub then s.regs.getRegOrSp64 b - BitVec.ofNat 64 (if hi then n * 2 ^ 12 else n)
        else s.regs.getRegOrSp64 b + BitVec.ofNat 64 (if hi then n * 2 ^ 12 else n))) },
      p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases sub
  · exact addImm_run (d := .low (.reg r) .W64) (src := .low b .W64) hn hk ha
      (by simpa [BitVec.setWidth_eq] using h)
  · exact subImm_run (d := .low (.reg r) .W64) (src := .low b .W64) hn hk ha
      (by simpa [BitVec.setWidth_eq] using h)

/-- **`addrInto r a`** puts `a.base + a.disp` (modulo `2^64`) into `r`, in every class of
`Adjust.of |disp|`, and changes nothing else. The base must not be `r` (the register class
overwrites `r` before it reads the base). -/
theorem addrInto_run {r : XReg} {a : Addr} (hb : a.base ≠ .reg r)
    (hc : CodeAt p k (addrInto r a)) (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with regs := (s.regs.setXReg r
        (s.regs.getRegOrSp64 a.base + BitVec.ofInt 64 a.disp)) },
      p.toExecutable.addrOf (k + (addrInto r a).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hS : ∀ v, SpAligned { s with regs := s.regs.setXReg r v } := fun v => by
    simpa [SpAligned, SP_setXReg] using ha
  rcases Adjust.of_cases a.disp.natAbs with ⟨he, h0⟩ | ⟨he, hlt⟩ | ⟨he, hlt⟩ | he <;>
    simp only [addrInto, he] at hc h
  · -- `add r, base, #0`
    refine addSubImm_run (sub := false) (hi := false) (by decide) (CodeAt.head hc) ha ?_
    have : a.disp = 0 := by omega
    simpa [this] using h
  · refine addSubImm_run (hi := false) hlt (CodeAt.head hc) ha ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [addSub_natAbs _ _ _ rfl]
    simpa using h
  · refine addSubImm_run (hi := true) hlt (CodeAt.head hc) ha ?_
    by_cases hz : a.disp.natAbs % 2 ^ 12 = 0
    · simp only [hz, ↓reduceIte, List.length_cons, List.length_nil] at h
      have : a.disp.natAbs / 2 ^ 12 * 2 ^ 12 = a.disp.natAbs := by omega
      simp only [↓reduceIte, this]
      rw [addSub_natAbs _ _ _ rfl]
      exact h
    · simp only [hz, ↓reduceIte, List.length_cons, List.length_nil] at hc h
      refine addSubImm_run (hi := false) (Nat.mod_lt _ (by decide)) (CodeAt.head (CodeAt.tail hc))
        (hS _) ?_
      simp only [Bool.false_eq_true, ↓reduceIte, getRegOrSp64_reg, getXReg_setXReg_self,
        UInt64.toBitVec_ofBitVec, setXReg_overwrite]
      have hsum : ∀ x : BitVec 64,
          (if decide (a.disp < 0) = true then
            x - BitVec.ofNat 64 (a.disp.natAbs / 2 ^ 12 * 2 ^ 12) -
              BitVec.ofNat 64 (a.disp.natAbs % 2 ^ 12)
          else x + BitVec.ofNat 64 (a.disp.natAbs / 2 ^ 12 * 2 ^ 12) +
              BitVec.ofNat 64 (a.disp.natAbs % 2 ^ 12)) = x + BitVec.ofInt 64 a.disp := by
        intro x
        rw [← addSub_natAbs x a.disp a.disp.natAbs rfl]
        have hsplit : BitVec.ofNat 64 a.disp.natAbs =
            BitVec.ofNat 64 (a.disp.natAbs / 2 ^ 12 * 2 ^ 12) +
              BitVec.ofNat 64 (a.disp.natAbs % 2 ^ 12) := by
          rw [← BitVec.ofNat_add]; congr 1; omega
        split <;> rw [hsplit]
        · rw [BitVec.sub_sub]
        · rw [BitVec.add_assoc]
      have := hsum (s.regs.getRegOrSp64 a.base)
      split <;> split at this <;> (try simp_all) <;> (rw [← this]; simpa [Nat.add_assoc] using h)
  · -- `movz`/`movk r`, then `add`/`sub r, base, r, uxtx`
    refine movInto_run (CodeAt.left hc) ha ?_
    have hc' := CodeAt.head (CodeAt.right hc)
    have hb' : ∀ v, (s.regs.setXReg r v).getRegOrSp64 a.base = s.regs.getRegOrSp64 a.base :=
      fun v => getRegOrSp64_setXReg hb
    have hfin := addSub_natAbs (s.regs.getRegOrSp64 a.base) a.disp a.disp.natAbs rfl
    split at hc'
    · rename_i hneg
      refine subUxtx_run (d := .low (.reg r) .W64) (src := .low a.base .W64) (m := r) hc' (hS _) ?_
      rw [ite_eq_left hneg] at hfin
      simp only [setRegOrSp_low_reg, getRegOrSp_low64, hb', getXReg_setXReg_self,
        UInt64.toBitVec_ofBitVec, setXReg_overwrite, BitVec.setWidth_eq, hfin]
      simpa [Nat.add_assoc] using h
    · rename_i hneg
      refine addUxtx_run (d := .low (.reg r) .W64) (src := .low a.base .W64) (m := r) hc' (hS _) ?_
      rw [ite_eq_right hneg] at hfin
      simp only [setRegOrSp_low_reg, getRegOrSp_low64, hb', getXReg_setXReg_self,
        UInt64.toBitVec_ofBitVec, setXReg_overwrite, BitVec.setWidth_eq, hfin]
      simpa [Nat.add_assoc] using h

/-- `movNegW r g` (`movz w_r, #0`, or `movn w_r, #(g − 1)`) puts `−g` in `w_r`, zero-extended. -/
theorem movNegW_run {r : XReg} {g : Nat} (hg : g ≤ 2 ^ 16)
    (hk : p[k]? = some (movNegW r g)) (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with regs := (s.regs.setXReg r
        ((BitVec.ofInt 32 (-(g : Int))).setWidth 64)) }, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  unfold movNegW at hk
  split at hk
  · rename_i h0
    subst h0
    refine alignedStep_at hk ha (fun _ _ _ => Interp.movz ..) ?_
    simpa using h
  · rename_i h0
    refine alignedStep_at hk ha (fun _ _ _ => Interp.movn ..) ?_
    simp only [setRegOrZr_low_reg]
    change ARun R p post ⟨{ s with regs := s.regs.setXReg r (BitVec.setWidth 64
      (~~~((BitVec.ofInt 32 (Int64.ofNat (g - 1)).toInt &&& 0xFFFF#32) <<< 0))) }, _⟩
    rw [not_ofNat_pred (by omega) hg]
    exact h

/-- `str` of any width without writeback at `[b, #off]` (Varargs's `strX` and `strW`), over
owned bytes at `A = b + off`: they then hold the register's low bytes. A semantics lemma: `off`
is any `Int`, taken through `Int64.ofInt` as Kraken's `.STR` does, including offsets the
unsigned-offset encoding cannot hold. That the offsets `va_start` emits are encodable is
`Varargs.direct_offsets`. -/
theorem strImm_run {w : RegWidth} {src : RegOrZr w} {b : XRegOrSp} {off : Int} {A : BitVec 64}
    {Rest : Mem 64 → Prop}
    (hk : p[k]? = some (Emit.ins (.STR src (Varargs.mem b off)))) (ha : SpAligned s)
    (hA : s.regs.getRegOrSp64 b + (Int64.ofInt off).toBitVec = A)
    (hm : s.dmem =⋆ Owned w.bytes A ⋆ Rest)
    (h : ∀ m, (m =⋆ Eq ((Int.toBytes w.bytes (s.regs.getRegOrZr src).toInt).At A) ⋆ Rest) →
      ARun R p post ⟨{ s with dmem := m }, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  subst hA
  exact str_run (c := .ofInt off) (i := none) hk ha hm h

/-- **A pointer field**: `addrInto S a` and `str x_S, [b, #off]` store `a`'s value `x` (modulo
`2^64`) over the 8 owned bytes at `A = b + off`. -/
theorem field64_run {S : XReg} {a : Addr} {b : XRegOrSp} {off : Int} {x : Int} {A : BitVec 64}
    {Rest : Mem 64 → Prop}
    (hab : a.base ≠ .reg S) (hbS : b ≠ .reg S)
    (hc : CodeAt p k (addrInto S a)) (hk : p[k + (addrInto S a).length]? = some (strX S b off))
    (ha : SpAligned s) (hx : a.value (regsOf s) = some x)
    (hA : s.regs.getRegOrSp64 b + (Int64.ofInt off).toBitVec = A)
    (hm : s.dmem =⋆ Owned 8 A ⋆ Rest)
    (h : ∀ m, (m =⋆ Eq ((Int.toBytes 8 x).At A) ⋆ Rest) →
      ARun R p post ⟨{ s with regs := s.regs.setXReg S (BitVec.ofInt 64 x), dmem := m },
        p.toExecutable.addrOf (k + (addrInto S a).length + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine addrInto_run hab hc ha ?_
  rw [value_regsOf hx]
  refine strImm_run (w := .W64) hk (by simpa [SpAligned, SP_setXReg] using ha)
    (by rw [getRegOrSp64_setXReg hbS]; exact hA) hm fun m hm' => h m ?_
  simp only [getRegOrZr_low_reg, getXReg_setXReg_self, UInt64.toBitVec_ofBitVec,
    BitVec.setWidth_eq] at hm'
  exact (toBytes8_ofInt x) ▸ hm'

/-- **The five fields**: from a state where the store base `b` and displacement `d` address the
`va_list` at `va`, the pointer fields' addresses `a₁`, `a₂`, `a₃` evaluate to `x₁`, `x₂`, `x₃` and
the 32 bytes are owned, `va_start`'s stores leave the `va_list` `(x₁, x₂, x₃, −g, 0)` there, with
`w_S = −g` the only register change. -/
theorem fields_run {S : XReg} {b : XRegOrSp} {d va x₁ x₂ x₃ : Int} {a₁ a₂ a₃ : Addr} {g : Nat}
    {Rest : Mem 64 → Prop} (hg : g ≤ 2 ^ 16)
    (h₁ : a₁.base ≠ .reg S) (h₂ : a₂.base ≠ .reg S) (h₃ : a₃.base ≠ .reg S) (hbS : b ≠ .reg S)
    (hc : CodeAt p k (addrInto S a₁ ++ strX S b (d + VaList.stackField) ::
      (addrInto S a₂ ++ strX S b (d + VaList.grTopField) ::
      (addrInto S a₃ ++ strX S b (d + VaList.vrTopField) ::
      [movNegW S g, strW (some S) b (d + VaList.grOffsField),
        strW none b (d + VaList.vrOffsField)]))))
    (ha : SpAligned s) (hx₁ : a₁.value (regsOf s) = some x₁)
    (hx₂ : a₂.value (regsOf s) = some x₂) (hx₃ : a₃.value (regsOf s) = some x₃)
    (hbd : s.regs.getRegOrSp64 b + BitVec.ofInt 64 d = BitVec.ofInt 64 va)
    (hm : s.dmem =⋆ Owned 32 (BitVec.ofInt 64 va) ⋆ Rest)
    (h : ∀ m, (m =⋆ VaListCell x₁ x₂ x₃ (-(g : Int)) 0 (BitVec.ofInt 64 va) ⋆ Rest) →
      ARun R p post ⟨{ s with regs := (s.regs.setXReg S
          ((BitVec.ofInt 32 (-(g : Int))).setWidth 64)), dmem := m },
        p.toExecutable.addrOf (k + (addrInto S a₁).length + 1 + (addrInto S a₂).length + 1 +
          (addrInto S a₃).length + 1 + 3)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hS : ∀ s' : MachineData, s'.regs.SP = s.regs.SP → SpAligned s' := fun s' hs => by
    simpa [SpAligned, hs] using ha
  have hb' : ∀ (rs : Reg64s) v, (rs.setXReg S v).getRegOrSp64 b = rs.getRegOrSp64 b :=
    fun _ _ => getRegOrSp64_setXReg hbS
  have hw : RegWidth.W32.bytes = 4 := rfl
  rw [owned32_split] at hm
  have c1 := CodeAt.right hc
  have c2 := CodeAt.right (CodeAt.tail c1)
  have c3 := CodeAt.right (CodeAt.tail c2)
  have c4 := CodeAt.tail c3
  -- `__stack`
  refine field64_run (A := BitVec.ofInt 64 va) h₁ hbS (CodeAt.left hc) (CodeAt.head c1) ha hx₁
    (by rw [store_addr hbd]; simp [VaList.stackField]) (by ecancel) fun m₁ hm₁ => ?_
  -- `__gr_top`
  refine field64_run (A := BitVec.ofInt 64 va + .ofNat 64 8) h₂ hbS
    (CodeAt.left (CodeAt.tail c1)) (CodeAt.head c2) (hS _ (by simp))
    (by rw [value_regsOf_eq h₂ rfl]; exact hx₂)
    (by rw [hb', store_addr hbd]; rfl) (by ecancel) fun m₂ hm₂ => ?_
  -- `__vr_top`
  refine field64_run (A := BitVec.ofInt 64 va + .ofNat 64 16) h₃ hbS
    (CodeAt.left (CodeAt.tail c2)) (CodeAt.head c3) (hS _ (by simp))
    (by rw [value_regsOf_eq h₃ rfl, value_regsOf_eq h₃ rfl]; exact hx₃)
    (by rw [hb', hb', store_addr hbd]; rfl) (by ecancel) fun m₃ hm₃ => ?_
  -- `__gr_offs` and `__vr_offs`
  simp only [setXReg_overwrite]
  refine movNegW_run hg (CodeAt.head c4) (hS _ (by simp)) ?_
  simp only [setXReg_overwrite]
  refine strImm_run (w := .W32) (A := BitVec.ofInt 64 va + .ofNat 64 24)
    (CodeAt.head (CodeAt.tail c4)) (hS _ (by simp)) (by simp only [hb']; rw [store_addr hbd]; rfl)
    (by rw [hw]; ecancel)
    fun m₄ hm₄ => ?_
  refine strImm_run (w := .W32) (A := BitVec.ofInt 64 va + .ofNat 64 28)
    (CodeAt.head (CodeAt.tail (CodeAt.tail c4)))
    (hS _ (by simp)) (by simp only [hb']; rw [store_addr hbd]; rfl)
    (by rw [hw]; ecancel)
    fun m₅ hm₅ => ?_
  simp only [getRegOrZr_low_reg, getRegOrZr_low_xzr, getXReg_setXReg_self,
    UInt64.toBitVec_ofBitVec] at hm₅
  rw [setWidth_setWidth_low _ (by decide)] at hm₅
  have hm₅' := (toBytes4_ofInt (-(g : Int))) ▸ hm₅
  have e : Int.toBytes RegWidth.W32.bytes (BitVec.toInt (0 : BitVec RegWidth.W32.bits)) =
      Int.toBytes 4 0 := rfl
  rw [e] at hm₅'
  have h := h m₅ (by rw [vaListCell_split]; ecancel)
  simpa [Nat.add_assoc] using h

end

/-! ## `start` -/

theorem mem_scratchRegs {r : XReg} (h : scratchRegs.contains r = true) : r ∈ scratchRegs := by
  cases r <;> first | exact absurd h (by decide) | simp [scratchRegs]

/-- What `StartOps.ok` (`problem = none`) says: two distinct scratch registers of `x9`–`x17`,
neither the base of `va`, `save` or `cfa`. -/
theorem _root_.AArch64Asm.Varargs.StartOps.ok_facts (o : StartOps) :
    o.scratch.val ≠ o.scratch.addr ∧ o.scratch.val ∈ scratchRegs ∧
      o.scratch.addr ∈ scratchRegs ∧
      o.va.base ≠ .reg o.scratch.val ∧ o.va.base ≠ .reg o.scratch.addr ∧
      o.save.base ≠ .reg o.scratch.val ∧ o.save.base ≠ .reg o.scratch.addr ∧
      o.cfa.base ≠ .reg o.scratch.val ∧ o.cfa.base ≠ .reg o.scratch.addr := by
  have h := o.ok
  unfold problem at h
  split at h; · cases h
  rename_i h1
  split at h; · cases h
  rename_i h2
  split at h; · cases h
  rename_i h3
  split at h; · cases h
  rename_i h4
  split at h; · cases h
  rename_i h5
  split at h; · cases h
  rename_i h6
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false, not_or] at h2 h3 h4 h5 h6
  exact ⟨h1, mem_scratchRegs h2, mem_scratchRegs h3, h4.1, h4.2, h5.1, h5.2,
    h6.1, h6.2⟩

section

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {k : Nat} {post : MachineState → Prop} {s : MachineData}

theorem idx_congr {j j' : Nat} {s' : MachineData} (h : j = j')
    (r : ARun R p post ⟨s', p.toExecutable.addrOf j⟩) :
    ARun R p post ⟨s', p.toExecutable.addrOf j'⟩ :=
  h ▸ r

/-- **`va_start`'s code** (`Varargs.start st o`), at index `k`: from a state where `o.va`,
`o.save` and `o.cfa` evaluate to `va`, `sv` and `cv` and the `va_list`'s 32 bytes at `va` are
owned, it stores the `va_list` `(cv + stackOffset, sv + G, sv + G − alignUp G 16, −G, 0)` there
(`G = st.gpSize`), changing only `StartOps.clobbers o`, on the direct path (stores relative to
`o.va`'s base) and on the `T` path (`T := va` first) alike. -/
theorem start_run {st : Start} {o : StartOps} {va sv cv : Int} {Rest : Mem 64 → Prop}
    (hc : CodeAt p k (start st o)) (ha : SpAligned s)
    (hva : o.va.value (regsOf s) = some va) (hsv : o.save.value (regsOf s) = some sv)
    (hcv : o.cfa.value (regsOf s) = some cv)
    (hm : s.dmem =⋆ Owned 32 (BitVec.ofInt 64 va) ⋆ Rest)
    (h : ∀ s', (s'.dmem =⋆ VaListCell (cv + st.stackOffset) (sv + st.gpSize)
        (sv + ((st.gpSize : Int) - (VerifiedAsm.Frame.alignUp st.gpSize 16 : Nat)))
        (-(st.gpSize : Int)) 0 (BitVec.ofInt 64 va) ⋆ Rest) →
      (StartOps.clobbers o).Agree s s' → SpAligned s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (start st o).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  obtain ⟨hST, -, -, hvS, hvT, hsS, hsT, hcS, hcT⟩ := o.ok_facts
  have hg : (StartOps.vaList st o).grOffs.natAbs = st.gpSize := (vaList_offs st o).2.1
  have hG := st.gpSize_le
  have hstack : (StartOps.vaList st o).stack.value (regsOf s) = some (cv + st.stackOffset) := by
    simp [StartOps.vaList, value_offset, hcv]
  have hgr : (StartOps.vaList st o).grTop.value (regsOf s) = some (sv + st.gpSize) := by
    simp [StartOps.vaList, value_offset, hsv]
  have hvr : (StartOps.vaList st o).vrTop.value (regsOf s) =
      some (sv + ((st.gpSize : Int) - (VerifiedAsm.Frame.alignUp st.gpSize 16 : Nat))) := by
    simp [StartOps.vaList, value_offset, hsv]
  have hS : ∀ s' : MachineData, s'.regs.SP = s.regs.SP → SpAligned s' := fun s' hs => by
    simpa [SpAligned, hs] using ha
  by_cases hd : o.va.direct = true
  · -- The direct path: the stores are relative to `o.va`'s base.
    simp only [start, StartOps.storeBase, hd, ↓reduceIte, List.nil_append, List.append_assoc,
      List.cons_append] at hc h
    refine fields_run (S := o.scratch.val) (b := o.va.base) (d := o.va.disp) (va := va)
      (a₁ := (StartOps.vaList st o).stack) (a₂ := (StartOps.vaList st o).grTop)
      (a₃ := (StartOps.vaList st o).vrTop) (g := (StartOps.vaList st o).grOffs.natAbs)
      (by omega) hcS hsS hsS hvS hc ha hstack hgr hvr (value_regsOf hva) hm fun m hm' => ?_
    rw [hg] at hm'
    have := h { s with dmem := m, regs := (s.regs.setXReg o.scratch.val
        ((BitVec.ofInt 32 (-((StartOps.vaList st o).grOffs.natAbs : Int))).setWidth 64)) }
      hm' ⟨fun r hr => ?_, fun _ => by simp, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
      (hS _ (by simp))
    · exact idx_congr (by simp; omega) this
    · have : r ≠ o.scratch.val := by
        rintro rfl; exact hr (by simp [StartOps.clobbers])
      exact getXReg_setXReg_ne _ _ this
  · -- The `T` path: `T := va`, then the stores are relative to `T`.
    simp only [Bool.not_eq_true] at hd
    simp only [start, StartOps.storeBase, hd, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
      List.cons_append, List.nil_append] at hc h
    refine addrInto_run hvT (CodeAt.left hc) ha ?_
    rw [value_regsOf hva]
    have hTS : XRegOrSp.reg o.scratch.addr ≠ .reg o.scratch.val := by
      intro e; exact hST (XRegOrSp.reg.inj e).symm
    refine fields_run (S := o.scratch.val) (b := .reg o.scratch.addr) (d := 0) (va := va)
      (a₁ := (StartOps.vaList st o).stack) (a₂ := (StartOps.vaList st o).grTop)
      (a₃ := (StartOps.vaList st o).vrTop) (g := (StartOps.vaList st o).grOffs.natAbs)
      (by omega) hcS hsS hsS hTS (CodeAt.right hc) (hS _ (by simp))
      (by rw [value_regsOf_eq (a := (StartOps.vaList st o).stack) hcT rfl]; exact hstack)
      (by rw [value_regsOf_eq (a := (StartOps.vaList st o).grTop) hsT rfl]; exact hgr)
      (by rw [value_regsOf_eq (a := (StartOps.vaList st o).vrTop) hsT rfl]; exact hvr) (by simp) hm
      fun m hm' => ?_
    rw [hg] at hm'
    have := h { s with dmem := m, regs := ((s.regs.setXReg o.scratch.addr
        (BitVec.ofInt 64 va)).setXReg o.scratch.val
        ((BitVec.ofInt 32 (-((StartOps.vaList st o).grOffs.natAbs : Int))).setWidth 64)) }
      hm' ⟨fun r hr => ?_, fun _ => by simp, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
      (hS _ (by simp))
    · exact idx_congr (by simp; omega) this
    · have h1 : r ≠ o.scratch.val := by
        rintro rfl; exact hr (by simp [StartOps.clobbers])
      have h2 : r ≠ o.scratch.addr := by
        rintro rfl; exact hr (by simp [StartOps.clobbers, StartOps.usesAddr, hd])
      simp [getXReg_setXReg_ne _ _ h1, getXReg_setXReg_ne _ _ h2]

end

/-! ## `StartContract` -/

/-- **`va_start` meets its contract** (`StartContract`), for every named-parameter state `s` and
every operand set `o`: the stores of `Varargs.start s o` leave the `va_list`
`(E + stackOffset, E, E − alignUp G 16, −G, 0)` at `va`, with the save area and the rest of
memory unchanged, changing only `StartOps.clobbers o`. -/
theorem start_correct [PACFunction] (s : Start) (o : StartOps) : StartContract s o := by
  intro _ E va gs F _
  refine fragmentSpec_of_run fun st hpre => ?_
  obtain ⟨hva, -, hsave, hcfa, hsp, hm⟩ := hpre
  rw [sep_assoc] at hm
  refine start_run (CodeAt.refl _) hsp hva hsave hcfa hm fun s' hm' hag hsa => ?_
  refine .done _ ⟨by simp, ?_, hag, hsa⟩
  rw [show E - (s.gpSize : Int) + s.gpSize = E by omega,
    show E - (s.gpSize : Int) + ((s.gpSize : Int) - (VerifiedAsm.Frame.alignUp s.gpSize 16 : Nat)) =
      E - (VerifiedAsm.Frame.alignUp s.gpSize 16 : Nat) by omega] at hm'
  rw [sep_assoc]
  exact hm'

/-! ## `FrameStartContract` -/

/-- `start` writes only registers of `x9`–`x17`. -/
theorem clobbers_scratch (o : StartOps) {r : XReg} (h : r ∈ (StartOps.clobbers o).xregs) :
    r ∈ scratchRegs := by
  obtain ⟨-, hS, hT, -⟩ := o.ok_facts
  simp only [StartOps.clobbers, List.mem_cons] at h
  rcases h with rfl | h
  · exact hS
  · split at h
    · simp only [List.mem_singleton] at h; subst h; exact hT
    · simp at h

theorem x29_not_scratch : XReg.X29 ∉ scratchRegs := by simp [scratchRegs]
theorem x30_not_scratch : XReg.X30 ∉ scratchRegs := by simp [scratchRegs]
theorem calleeSaved_not_scratch (c : CalleeSaved) : c.xreg ∉ scratchRegs := by
  cases c <;> simp [CalleeSaved.xreg, scratchRegs]

section
variable {A B C D E O Y : Mem 64 → Prop} {m : Mem 64}

theorem sep_rearr₁ (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ E)) m := by ecancel
theorem sep_rearr₂ (h : ((O ⋆ Y) ⋆ (A ⋆ B ⋆ D ⋆ E)) m) : (O ⋆ A ⋆ (Y ⋆ B ⋆ D ⋆ E)) m := by
  ecancel
theorem sep_rearr₃ (h : (O ⋆ A ⋆ (Y ⋆ B ⋆ D ⋆ E)) m) : ((O ⋆ Y) ⋆ (A ⋆ B ⋆ D ⋆ E)) m := by
  ecancel
theorem sep_rearr₄ (h : (C ⋆ (A ⋆ B ⋆ D ⋆ E)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E) m := by ecancel
theorem sep_rearr₅ (h : (A ⋆ B ⋆ C ⋆ D ⋆ (O ⋆ E)) m) : (O ⋆ A ⋆ (B ⋆ C ⋆ D ⋆ E)) m := by
  ecancel
theorem sep_rearr₆ (h : (O ⋆ A ⋆ (B ⋆ C ⋆ D ⋆ E)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ (O ⋆ E)) m := by
  ecancel

end

/-- The frame's parts other than the general-purpose save area: the saved registers, the
record, the padding and the realignment gap. -/
def frameRest (cfg : FrameConfig) (ra : Int64) (t : MachineData) : Mem 64 → Prop :=
  let g := geometry cfg
  let E := t.regs.SP.toBitVec
  g.SaveArea t ⋆ g.RecordCell t.regs.X29 ra E ⋆ Owned g.padSize (below E (g.P - g.recordSize)) ⋆
    Owned (g.gap E.toNat) (g.bodySp E + .ofNat 64 g.A_b)

/-- **The frame's parts, with the save area as one block** at `E − G`, written as `va_start`'s
contract addresses it (`BitVec.ofInt 64 (E − G)`). -/
theorem frameParts_eq (cfg : FrameConfig) (ra : Int64) (t : MachineData) :
    FrameParts cfg ra t =
      Eq ((gpBytes cfg t).At (BitVec.ofInt 64 ((t.regs.SP.toBitVec.toNat : Int) - cfg.G))) ⋆
        frameRest cfg ra t := by
  have : BitVec.ofInt 64 ((t.regs.SP.toBitVec.toNat : Int) - cfg.G) =
      below t.regs.SP.toBitVec cfg.G := by
    rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← BitVec.sub_eq_add_neg]
  rw [this, ← gpArea_eq]
  simp only [FrameParts, frameRest, sep_assoc]

/-- The frame invariant after code that changes only `x9`–`x17`, with new memory of the
invariant's shape: the registers' conditions carry over. -/
theorem FrameInvS.of_agree {cfg : FrameConfig} {e : Nat} {S R S' R' : Mem 64 → Prop}
    {ra : Int64} {t st st' : MachineData} {o : StartOps} (h : FrameInvS cfg e S R ra t st)
    (hag : (StartOps.clobbers o).Agree st st')
    (hm : st'.dmem =⋆ FrameParts cfg ra t ⋆ (geometry cfg).BodyArea t.regs.SP.toBitVec S' ⋆
      Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ R') :
    FrameInvS cfg e S' R' ra t st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  obtain ⟨hx, hsp, -, -, -⟩ := hag
  have keep : ∀ r, r ∉ scratchRegs → st'.regs.getXReg r = st.regs.getXReg r :=
    fun r hr => hx r fun hm => hr (clobbers_scratch o hm)
  have e29 : st'.regs.X29 = st.regs.X29 := keep .X29 x29_not_scratch
  have e30 : st'.regs.X30 = st.regs.X30 := keep .X30 x30_not_scratch
  refine ⟨h1, h2, by rw [hsp rfl]; exact h3, fun f hf => by rw [e29]; exact h4 f hf,
    fun hr => by rw [e29, e30]; exact h5 hr, fun r hr => ?_, hm⟩
  rw [keep _ (calleeSaved_not_scratch r)]
  exact h6 r hr

/-- **`va_start` in a frame meets its contract** (`FrameStartContract`), for every frame and
every `VaStart` of it: from `StartContract` (`start_correct`), with the operands
`FrameInvS.vaStart_operands` gives and the general-purpose save area as one block
(`gpArea_eq`). A `va_list` in the body area is written in place: the body area's footprint is
unchanged (`owned_replace`). -/
theorem frameStart_correct [PACFunction] (cfg : FrameConfig) (v : VaStart (geometry cfg)) :
    FrameStartContract cfg v := by
  intro inst e S R ra t va inBody
  simp only
  have hsc : StartContract v.start v.ops := start_correct _ _
  refine fun st hpre => ?_
  obtain ⟨hva, h8, hinv⟩ := hpre
  obtain ⟨hcfa, hsave⟩ := hinv.vaStart_operands v
  have hs := v.start_eq
  rw [geometry_start] at hs
  have hG : cfg.G = v.start.gpSize := by simp [FrameConfig.G, hs]
  have hgs : (gpBytes cfg t).length = v.start.gpSize := by rw [gpBytes_length, hG]
  have hroom := hinv.2.1
  have hA : (geometry cfg).A_b ≤ 2 ^ 64 := by
    have := t.regs.SP.toBitVec.isLt
    have hNP : cfg.N = cfg.P + cfg.A_b := rfl
    simp only [geometry_N, geometry_A_b] at hroom ⊢
    omega
  have hmem := hinv.2.2.2.2.2.2
  rw [frameParts_eq, hG] at hmem
  cases inBody with
  | true =>
    simp only [↓reduceIte] at hmem ⊢
    -- The body area's bytes: the `va_list`'s `x` and the rest `y`.
    obtain ⟨mb, mo, hu, hd, ⟨hown, x, y, hu2, hd2, hx, hy⟩, hmo⟩ := sep_rearr₁ hmem
    have h1 : st.dmem =⋆ (Owned 32 (BitVec.ofInt 64 va) ⋆ Eq y) ⋆
        (Eq ((gpBytes cfg t).At (BitVec.ofInt 64 ((t.regs.SP.toBitVec.toNat : Int) -
          v.start.gpSize))) ⋆ frameRest cfg ra t ⋆
          Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ R) :=
      ⟨mb, mo, hu, hd, ⟨x, y, hu2, hd2, hx, rfl⟩, hmo⟩
    have hm := sep_rearr₂ h1
    refine eventually_weaken _ _ _ _ ?_ (@hsc inst _ va (gpBytes cfg t) _ hgs st
      ⟨hva, h8, hsave, hcfa, hinv.sp_aligned, hm⟩)
    rintro st' ⟨hpc, hm', hag, hsa⟩
    refine ⟨hpc, hinv.of_agree hag ?_, hag, hsa⟩
    obtain ⟨mb', mo', hu', hd', ⟨x', y', hu3, hd3, hx', rfl⟩, hmo'⟩ := sep_rearr₃ hm'
    have hBA : (geometry cfg).BodyArea t.regs.SP.toBitVec (VaListCell
        ((t.regs.SP.toBitVec.toNat : Int) + v.start.stackOffset) (t.regs.SP.toBitVec.toNat : Int)
        ((t.regs.SP.toBitVec.toNat : Int) - (VerifiedAsm.Frame.alignUp v.start.gpSize 16 : Nat))
        (-(v.start.gpSize : Int)) 0 (BitVec.ofInt 64 va) ⋆ S) mb' := by
      refine ⟨?_, x', y, hu3, hd3, hx', hy⟩
      rw [← hu3]
      rw [← hu2] at hown
      obtain ⟨bs, hl, hbs⟩ := hx
      exact owned_replace hA (fun k => by
        rw [Owned.mem ⟨bs, hl, hbs⟩, Owned.mem (VaListCell.owned hx')]) hown
    have h3 : st'.data.dmem =⋆ (geometry cfg).BodyArea t.regs.SP.toBitVec (VaListCell
        ((t.regs.SP.toBitVec.toNat : Int) + v.start.stackOffset) (t.regs.SP.toBitVec.toNat : Int)
        ((t.regs.SP.toBitVec.toNat : Int) - (VerifiedAsm.Frame.alignUp v.start.gpSize 16 : Nat))
        (-(v.start.gpSize : Int)) 0 (BitVec.ofInt 64 va) ⋆ S) ⋆
        (Eq ((gpBytes cfg t).At (BitVec.ofInt 64 ((t.regs.SP.toBitVec.toNat : Int) -
          v.start.gpSize))) ⋆ frameRest cfg ra t ⋆
          Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ R) :=
      ⟨mb', mo', hu', hd', hBA, hmo'⟩
    rw [frameParts_eq, hG]
    exact sep_rearr₄ h3
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hmem ⊢
    have hm := sep_rearr₅ hmem
    refine eventually_weaken _ _ _ _ ?_ (@hsc inst _ va (gpBytes cfg t) _ hgs st
      ⟨hva, h8, hsave, hcfa, hinv.sp_aligned, hm⟩)
    rintro st' ⟨hpc, hm', hag, hsa⟩
    refine ⟨hpc, hinv.of_agree hag ?_, hag, hsa⟩
    rw [frameParts_eq, hG]
    exact sep_rearr₆ hm'

end AArch64Asm.Frame
