/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

import Kraken.Tactics
import Kraken.SeparationTactics
import Kraken.AArch64.Parser
public import Kraken.AArch64.Sep
public import Kraken.AArch64.OmniSemantics
public import Kraken.AArch64.AAPCS64
public import AArch64Asm.Clobbers

/-!
# An AAPCS64 prologue and epilogue with a frame record, composed with an abstract body

`frameFn N body` is

    stp x29, x30, [sp, #-16]!; mov x29, sp; stp x19, x20, [sp, #-16]!; sub sp, sp, #N
    <body>
    add sp, sp, #N; ldp x19, x20, [sp], #16; ldp x29, x30, [sp], #16; ret

the AArch64 counterpart of `X86Asm.Feasibility.Frame`. The first two instructions build the frame
record (AAPCS64 §6.4.6): the caller's `x29` and the return address `x30` at `x29`, `x29 + 8`. Then
the callee-saved `x19`/`x20` (the counterpart of `%rbx`; saved as a pair, so that `sp` stays
16-byte aligned) and `N` bytes of locals. With `N % 16 = 0`, `sp` is 16-byte aligned at every
instruction of the prologue and the epilogue and at the body's entry and exit (`FrameInv`), as
AArch64 requires of every `sp`-based access. Inside the body it is the body's own business: a body
may move `sp` and restore it before it ends. The procedure needs `N + 32 + e` bytes of stack:
32 for the saved registers, `N` of locals and `e` for the body's callees.

`sub sp, sp, #N`/`add sp, sp, #N` take a 12-bit unsigned immediate, so the theorems assume
`N < 2^12`. Kraken's semantics uses the immediate as written and relies on the assembler rejecting
oversized ones, so this is an encodability condition the encoder will enforce; the proofs do not
need it. Larger frames need a different adjustment (`lsl #12`, or through a scratch register),
left to a later milestone.

* `prologue_spec`: `AAPCS64.Call` to `FrameInv` (and the arguments unchanged);
* `epilogue_spec`: `FrameInv` to `AAPCS64.Ret`, returning to `x30`'s value on entry (and the
  result registers unchanged);
* `frame_correct`: for any label-closed `body` whose `FragmentSpec`, under the layout of `body`
  induced by that of the whole procedure, takes `FrameInv` back to `FrameInv`, the whole
  procedure goes from `AAPCS64.Call` to `AAPCS64.Ret`, at `pc = ra`.

The parts are proved standalone, under arbitrary layouts, and lifted into the whole program with
the core's `Machine.run_left` (at `AArch64Asm.machine`) and Kraken's `Eventually.append_right`.
-/

open Kraken (WellFormedLayout)
open Kraken.AArch64
open Kraken.AArch64.Parser
open Kraken.AArch64.Stack
open Kraken.AArch64.AAPCS64
open Std.ExtHashMap

@[expose] public section

namespace AArch64Asm.Feasibility.Frame

/-- Build the frame record, save `x19`/`x20`, and reserve `N` bytes of locals. -/
def prologue (N : Nat) : Kraken.AArch64.Program := ⸨prog|
  stp x29, x30, [sp, #-16]!
  mov x29, sp
  stp x19, x20, [sp, #-16]!
  sub sp, sp, #❰.ofNat N❱
⸩

/-- Release the locals, restore `x19`/`x20` and the frame record, and return. -/
def epilogue (N : Nat) : Kraken.AArch64.Program := ⸨prog|
  add sp, sp, #❰.ofNat N❱
  ldp x19, x20, [sp], #16
  ldp x29, x30, [sp], #16
  ret
⸩

/-- The 8 bytes at `a` hold `v`. -/
abbrev Slot (v : UInt64) (a : BitVec 64) : Mem 64 → Prop :=
  Eq ((Int.toBytes 8 v.toBitVec.toInt).At a)

/-- The 8 bytes at `a` hold the return address `ra`. -/
abbrev RaSlot (ra : Int64) (a : BitVec 64) : Mem 64 → Prop :=
  Eq ((Int.toBytes 8 ra.toInt).At a)

/-- The frame invariant, between the prologue and the epilogue, of a procedure entered in state
`t` (`AAPCS64.Call (N + 32 + e) R ra t`): `x29` points at the frame record (the caller's `x29`,
then the return address `ra`), below it the saved `x20` and `x19`, then `N` bytes of locals,
which `sp` points to; `sp` is 16-byte aligned; below it the `e` bytes of reservation for the
body's callees. `x21`–`x28` are as on entry. -/
def FrameInv (N e : Nat) (R : Mem 64 → Prop) (ra : Int64) (t s : MachineData) : Prop :=
  s.regs.X29.toBitVec = t.regs.SP.toBitVec - 16 ∧
  s.regs.SP.toBitVec = t.regs.SP.toBitVec - 32 - .ofNat 64 N ∧
  s.regs.SP.toBitVec.toNat % 16 = 0 ∧
  s.regs.X21 = t.regs.X21 ∧ s.regs.X22 = t.regs.X22 ∧ s.regs.X23 = t.regs.X23 ∧
  s.regs.X24 = t.regs.X24 ∧ s.regs.X25 = t.regs.X25 ∧ s.regs.X26 = t.regs.X26 ∧
  s.regs.X27 = t.regs.X27 ∧ s.regs.X28 = t.regs.X28 ∧
  (s.dmem =⋆ RaSlot ra (t.regs.SP.toBitVec - 8) ⋆ Slot t.regs.X29 (t.regs.SP.toBitVec - 16) ⋆
    Slot t.regs.X20 (t.regs.SP.toBitVec - 24) ⋆ Slot t.regs.X19 (t.regs.SP.toBitVec - 32) ⋆
    Owned N (t.regs.SP.toBitVec - 32 - .ofNat 64 N) ⋆
    Reserve e (t.regs.SP.toBitVec - 32 - .ofNat 64 N) ⋆ R)

/-- The argument registers (`x0`–`x7`, and `x8`, the indirect result location) are as on
entry. -/
def SameArgs (t s : MachineData) : Prop :=
  s.regs.X0 = t.regs.X0 ∧ s.regs.X1 = t.regs.X1 ∧ s.regs.X2 = t.regs.X2 ∧
  s.regs.X3 = t.regs.X3 ∧ s.regs.X4 = t.regs.X4 ∧ s.regs.X5 = t.regs.X5 ∧
  s.regs.X6 = t.regs.X6 ∧ s.regs.X7 = t.regs.X7 ∧ s.regs.X8 = t.regs.X8

/-- The caller's reservation splits into the saved-register slots, the locals and the body's
reservation. -/
theorem reserve_split (N e : Nat) (r : BitVec 64) (h : N + 32 + e < 2 ^ 64) :
    Reserve (N + 32 + e) r =
      Reserve e (r - 32 - .ofNat 64 N) ⋆ (Owned N (r - 32 - .ofNat 64 N) ⋆
        (Owned 8 (r - 32) ⋆ (Owned 8 (r - 24) ⋆ (Owned 8 (r - 16) ⋆ Owned 8 (r - 8))))) := by
  rw [Reserve, Reserve, show N + 32 + e = e + (N + (8 + (8 + (8 + 8)))) by omega,
    Owned.split e _ _ (by omega), Owned.split N _ _ (by omega), Owned.split 8 _ _ (by omega),
    Owned.split 8 _ _ (by omega), Owned.split 8 8 _ (by omega)]
  have h6 : r - .ofNat 64 (e + (N + (8 + (8 + (8 + 8))))) + .ofNat 64 e + .ofNat 64 N + .ofNat 64 8 +
      .ofNat 64 8 + .ofNat 64 8 = r - 8 := by bv_omega
  have h5 : r - .ofNat 64 (e + (N + (8 + (8 + (8 + 8))))) + .ofNat 64 e + .ofNat 64 N + .ofNat 64 8 +
      .ofNat 64 8 = r - 16 := by bv_omega
  have h4 : r - .ofNat 64 (e + (N + (8 + (8 + (8 + 8))))) + .ofNat 64 e + .ofNat 64 N + .ofNat 64 8 =
      r - 24 := by bv_omega
  have h3 : r - .ofNat 64 (e + (N + (8 + (8 + (8 + 8))))) + .ofNat 64 e + .ofNat 64 N = r - 32 := by
    bv_omega
  have h2 : r - .ofNat 64 (e + (N + (8 + (8 + (8 + 8))))) + .ofNat 64 e = r - 32 - .ofNat 64 N := by
    bv_omega
  have h1 : r - .ofNat 64 (e + (N + (8 + (8 + (8 + 8))))) = r - 32 - .ofNat 64 N - .ofNat 64 e := by
    bv_omega
  rw [h6, h5, h4, h3, h2, h1]

theorem aligned_add (x : BitVec 64) (N : Nat) (hx : x.toNat % 16 = 0) (hN : N % 16 = 0)
    (hN64 : N < 2 ^ 64) : (x + BitVec.ofNat 64 N) % 16#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_umod, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hN64, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
  omega

theorem aligned_sub (x : BitVec 64) (N : Nat) (hx : x.toNat % 16 = 0) (hN : N % 16 = 0)
    (hN64 : N < 2 ^ 64) : (x - BitVec.ofNat 64 N) % 16#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_umod, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hN64, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
  omega

/-! The proofs run at every PAC algorithm, unlinked: the resolver is the empty one, as at
`AArch64Asm.machine`. -/

variable [PACFunction]
attribute [local instance] SymbolResolver.empty

theorem prologue_spec (N e : Nat) (hN : N % 16 = 0) (_hN12 : N < 2 ^ 12)
    (hsz : N + 32 + e < 2 ^ 64)
    [WellFormedLayout (prologue N)] (R : Mem 64 → Prop) (ra : Int64) :
    FragmentSpec (prologue N) (AAPCS64.Call (N + 32 + e) R ra)
      (fun t s => FrameInv N e R ra t s ∧ SameArgs t s) := by
  rintro t ⟨hal, hlr, hmem⟩
  rw [reserve_split N e _ (by omega)] at hmem
  -- Name the entry `sp`, and take the four slots' contents out of `Owned`.
  have hal' : t.regs.SP.toBitVec.toNat % 16 = 0 := hal
  generalize hsp0 : t.regs.SP.toBitVec = sp at hal' hmem
  have h4 : t.dmem =⋆ Owned 8 (sp - 24) ⋆ (Owned 8 (sp - 16) ⋆ Owned 8 (sp - 8) ⋆
      Owned 8 (sp - 32) ⋆ Owned N (sp - 32 - .ofNat 64 N) ⋆
        Reserve e (sp - 32 - .ofNat 64 N) ⋆ R) := by
    ecancel
  obtain ⟨bs4, hbs4, h4⟩ := Owned.elim h4
  have h3 : t.dmem =⋆ Owned 8 (sp - 32) ⋆ (Owned 8 (sp - 16) ⋆ Owned 8 (sp - 8) ⋆
      Eq (bs4.At (sp - 24)) ⋆ Owned N (sp - 32 - .ofNat 64 N) ⋆
        Reserve e (sp - 32 - .ofNat 64 N) ⋆ R) := by
    ecancel
  obtain ⟨bs3, hbs3, h3⟩ := Owned.elim h3
  have h2 : t.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 8 (sp - 16) ⋆ Eq (bs3.At (sp - 32)) ⋆
      Eq (bs4.At (sp - 24)) ⋆ Owned N (sp - 32 - .ofNat 64 N) ⋆
        Reserve e (sp - 32 - .ofNat 64 N) ⋆ R) := by
    ecancel
  obtain ⟨bs2, hbs2, h2⟩ := Owned.elim h2
  have hm1 : t.dmem =⋆ Owned 8 (sp - 16) ⋆ (Eq (bs2.At (sp - 8)) ⋆ (Eq (bs3.At (sp - 32)) ⋆
      (Eq (bs4.At (sp - 24)) ⋆ (Owned N (sp - 32 - .ofNat 64 N) ⋆
        Reserve e (sp - 32 - .ofNat 64 N) ⋆ R)))) := by
    ecancel
  obtain ⟨bs1, hbs1, hm1⟩ := Owned.elim hm1
  clear h2 h3 h4 hmem
  -- The four stores, in program order.
  have hm2 := Mem.storeInt_sep (sp - 16) 8 bs1 _ _ ⟨hm1, hbs1⟩ t.regs.X29.toBitVec.toInt
  rw [sep_comm_l] at hm2
  have hm3 := Mem.storeInt_sep (sp - 8) 8 bs2 _ _ ⟨hm2, hbs2⟩ t.regs.X30.toBitVec.toInt
  rw [sep_comm_l (p := Eq ((Int.toBytes 8 t.regs.X29.toBitVec.toInt).At (sp - 16))),
    sep_comm_l (q := Eq (bs3.At (sp - 32)))] at hm3
  have hm4 := Mem.storeInt_sep (sp - 32) 8 bs3 _ _ ⟨hm3, hbs3⟩ t.regs.X19.toBitVec.toInt
  rw [sep_comm_l (p := Eq ((Int.toBytes 8 t.regs.X30.toBitVec.toInt).At (sp - 8))),
    sep_comm_l (p := Eq ((Int.toBytes 8 t.regs.X29.toBitVec.toInt).At (sp - 16))),
    sep_comm_l (q := Eq (bs4.At (sp - 24))), sep_comm_l (q := Eq (bs4.At (sp - 24))),
    sep_comm_l (q := Eq (bs4.At (sp - 24)))] at hm4
  have hm5 := Mem.storeInt_sep (sp - 24) 8 bs4 _ _ ⟨hm4, hbs4⟩ t.regs.X20.toBitVec.toInt
  have hal0 : (sp % 16#64 != 0#64) = false := by
    simp only [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_umod, hal']
  have hal1 : ((sp - 16) % 16#64 != 0#64) = false := by
    simp only [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_umod, BitVec.toNat_sub]; omega
  have hm16 : sp + BitVec.ofInt 64 (Int64.toInt (-16)) = sp - 16 := by
    rw [show BitVec.ofInt 64 (Int64.toInt (-16)) = -16#64 from rfl]; bv_omega
  have hm16' : sp - 16 + BitVec.ofInt 64 (Int64.toInt (-16)) = sp - 32 := by
    rw [show BitVec.ofInt 64 (Int64.toInt (-16)) = -16#64 from rfl]; bv_omega
  change Eventually (step1 (prologue N).toExecutable) _ ⟨t, (prologue N).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep 1
  tactic =>
  simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hsp0, hal0,
    Bool.false_eq_true, ↓reduceIte, hm16]
  rw [store_sep _ (sp - 16) .W64 _ _ bs1 _ (by exact hm1) hbs1,
    Kraken.Effects.All_require_write_access]
  dsimp only [MemWidth.bytes]
  rw [show sp - 16 + 8#64 = sp - 8 by bv_omega,
    store_sep _ (sp - 8) .W64 _ _ bs2 _ (by exact hm2) hbs2,
    Kraken.Effects.All_require_write_access]
  dsimp only [MemWidth.bytes]
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  tactic =>
  simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hal1,
    Bool.false_eq_true, ↓reduceIte, hm16']
  rw [store_sep _ (sp - 32) .W64 _ _ bs3 _ (by exact hm3) hbs3,
    Kraken.Effects.All_require_write_access]
  dsimp only [MemWidth.bytes]
  rw [show sp - 32 + 8#64 = sp - 24 by bv_omega,
    store_sep _ (sp - 24) .W64 _ _ bs4 _ (by exact hm4) hbs4,
    Kraken.Effects.All_require_write_access]
  dsimp only [MemWidth.bytes]
  sym =>
  kstep
  tactic =>
  have hra : t.regs.X30.toBitVec.toInt = ra.toInt := by rw [hlr]; rfl
  rw [hra] at hm5
  have hN' : BitVec.ofInt 64 (Int64.toInt (.ofNat N)) = BitVec.ofNat 64 N := by
    rw [show Int64.toInt (.ofNat N) = (Int64.ofNat N).toBitVec.toInt from rfl, BitVec.ofInt_toInt]
    rfl
  refine .done _ ⟨rfl, ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals simp (config := { zetaDelta := true }) only [hsp0, hN',
    show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
    BitVec.extractLsb'_eq_self]
  · bv_omega
  · rw [hra]
    refine cast (congrFun ?_ _) hm5
    ecancel

/-- The registers that carry results (`x0`, `x1`), the indirect result location register `x8`
and memory (where a result returned through `x8` is) are unchanged, so a body postcondition can
say that the buffer at its exit `x8` holds the result. -/
def SameResults (s s' : MachineData) : Prop :=
  s'.regs.X0 = s.regs.X0 ∧ s'.regs.X1 = s.regs.X1 ∧ s'.regs.X8 = s.regs.X8 ∧ memory s' = memory s

theorem epilogue_spec (N e : Nat) (hN : N % 16 = 0) (_hN12 : N < 2 ^ 12)
    (hsz : N + 32 + e < 2 ^ 64)
    [WellFormedLayout (epilogue N)] (R : Mem 64 → Prop) (ra : Int64) (t s : MachineData)
    (hinv : FrameInv N e R ra t s) :
    Eventually (step1 (epilogue N).toExecutable)
      (fun st => st.pc = ra ∧ AAPCS64.Ret (N + 32 + e) R ra t st.data ∧ SameResults s st.data)
      ⟨s, (epilogue N).toExecutable.startAddr⟩ := by
  obtain ⟨hfp, hsp, hal, h21, h22, h23, h24, h25, h26, h27, h28, hmem⟩ := hinv
  have hm19 : s.dmem =⋆ Slot t.regs.X19 (t.regs.SP.toBitVec - 32) ⋆
      (Slot t.regs.X20 (t.regs.SP.toBitVec - 24) ⋆ (RaSlot ra (t.regs.SP.toBitVec - 8) ⋆
        Slot t.regs.X29 (t.regs.SP.toBitVec - 16) ⋆
        Owned N (t.regs.SP.toBitVec - 32 - .ofNat 64 N) ⋆
        Reserve e (t.regs.SP.toBitVec - 32 - .ofNat 64 N) ⋆ R)) := by
    ecancel
  have hm20 : s.dmem =⋆ Slot t.regs.X20 (t.regs.SP.toBitVec - 24) ⋆
      (Slot t.regs.X19 (t.regs.SP.toBitVec - 32) ⋆ (RaSlot ra (t.regs.SP.toBitVec - 8) ⋆
        Slot t.regs.X29 (t.regs.SP.toBitVec - 16) ⋆
        Owned N (t.regs.SP.toBitVec - 32 - .ofNat 64 N) ⋆
        Reserve e (t.regs.SP.toBitVec - 32 - .ofNat 64 N) ⋆ R)) := by
    ecancel
  have hm29 : s.dmem =⋆ Slot t.regs.X29 (t.regs.SP.toBitVec - 16) ⋆
      (RaSlot ra (t.regs.SP.toBitVec - 8) ⋆ (Slot t.regs.X19 (t.regs.SP.toBitVec - 32) ⋆
        Slot t.regs.X20 (t.regs.SP.toBitVec - 24) ⋆
        Owned N (t.regs.SP.toBitVec - 32 - .ofNat 64 N) ⋆
        Reserve e (t.regs.SP.toBitVec - 32 - .ofNat 64 N) ⋆ R)) := by
    ecancel
  have hm30 : s.dmem =⋆ RaSlot ra (t.regs.SP.toBitVec - 8) ⋆
      (Slot t.regs.X29 (t.regs.SP.toBitVec - 16) ⋆ (Slot t.regs.X19 (t.regs.SP.toBitVec - 32) ⋆
        Slot t.regs.X20 (t.regs.SP.toBitVec - 24) ⋆
        Owned N (t.regs.SP.toBitVec - 32 - .ofNat 64 N) ⋆
        Reserve e (t.regs.SP.toBitVec - 32 - .ofNat 64 N) ⋆ R)) := by
    ecancel
  have hN' : BitVec.ofInt 64 (Int64.toInt (.ofNat N)) = BitVec.ofNat 64 N := by
    rw [show Int64.toInt (.ofNat N) = (Int64.ofNat N).toBitVec.toInt from rfl, BitVec.ofInt_toInt]
    rfl
  have hsp1 : s.regs.SP.toBitVec + BitVec.ofNat 64 N = t.regs.SP.toBitVec - 32 := by
    rw [hsp]; bv_omega
  have ht : t.regs.SP.toBitVec.toNat % 16 = 0 := by
    have h := aligned_add _ (N + 32) hal (by omega) (by omega)
    rw [show s.regs.SP.toBitVec + BitVec.ofNat 64 (N + 32) = t.regs.SP.toBitVec by
      rw [hsp]; bv_omega] at h
    have := congrArg BitVec.toNat h
    simpa [BitVec.toNat_umod] using this
  have hal1 : ((t.regs.SP.toBitVec - 32) % 16#64 != 0#64) = false := by
    simp only [bne_eq_false_iff_eq]; exact aligned_sub _ 32 ht rfl (by decide)
  have hal2 : ((t.regs.SP.toBitVec - 16) % 16#64 != 0#64) = false := by
    simp only [bne_eq_false_iff_eq]; exact aligned_sub _ 16 ht rfl (by decide)
  have h16 : t.regs.SP.toBitVec - 32 + BitVec.ofInt 64 (Int64.toInt 16) = t.regs.SP.toBitVec - 16 := by
    rw [show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; bv_omega
  have h8 : t.regs.SP.toBitVec - 16 + 8#64 = t.regs.SP.toBitVec - 8 := by bv_omega
  have h16' : t.regs.SP.toBitVec - 16 + BitVec.ofInt 64 (Int64.toInt 16) = t.regs.SP.toBitVec := by
    rw [show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; bv_omega
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  tactic =>
  simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hN', hsp1, hal1,
    Bool.false_eq_true, ↓reduceIte]
  rw [load_sep _ _ .W64 _ _ _ (by exact hm19) (Int.toBytes_length _ _),
    Kraken.Effects.All_require_read_access,
    show t.regs.SP.toBitVec - 32 + 8#64 = t.regs.SP.toBitVec - 24 by bv_omega,
    load_sep _ _ .W64 _ _ _ (by exact hm20) (Int.toBytes_length _ _),
    Kraken.Effects.All_require_read_access]
  dsimp only [MachineData.setRegOrZr]
  sym =>
  kstep 1
  tactic =>
  simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, h16, hal2,
    Bool.false_eq_true, ↓reduceIte]
  rw [load_sep _ (t.regs.SP.toBitVec - 16) .W64 _ (Int.toBytes 8 t.regs.X29.toBitVec.toInt) _
      (by exact hm29) (Int.toBytes_length _ _),
    Kraken.Effects.All_require_read_access,
    h8,
    load_sep _ (t.regs.SP.toBitVec - 8) .W64 _ (Int.toBytes 8 ra.toInt) _ (by exact hm30)
      (Int.toBytes_length _ _),
    Kraken.Effects.All_require_read_access]
  dsimp only [MachineData.setRegOrZr]
  sym =>
  kstep
  tactic =>
  have hroundtrip (v : UInt64) :
      (⟨BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 v.toBitVec.toInt))⟩ : UInt64) = v := by
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  refine .done _ ⟨?_, ⟨?_, ⟨hroundtrip _, hroundtrip _, h21, h22, h23, h24, h25, h26, h27, h28,
    hroundtrip _⟩, ?_⟩, rfl, rfl, rfl, rfl⟩
  · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self,
      show ra.toInt = ra.toBitVec.toInt from rfl, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
    exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
  · exact h16'
  · have h1 := Owned.intro hm30 (Int.toBytes_length _ _)
    have h2 : s.dmem =⋆ Slot t.regs.X29 (t.regs.SP.toBitVec - 16) ⋆
        (Owned 8 (t.regs.SP.toBitVec - 8) ⋆ Slot t.regs.X19 (t.regs.SP.toBitVec - 32) ⋆
          Slot t.regs.X20 (t.regs.SP.toBitVec - 24) ⋆
          Owned N (t.regs.SP.toBitVec - 32 - .ofNat 64 N) ⋆
          Reserve e (t.regs.SP.toBitVec - 32 - .ofNat 64 N) ⋆ R) := by
      ecancel
    have h3 := Owned.intro h2 (Int.toBytes_length _ _)
    have h4 : s.dmem =⋆ Slot t.regs.X20 (t.regs.SP.toBitVec - 24) ⋆
        (Owned 8 (t.regs.SP.toBitVec - 16) ⋆ Owned 8 (t.regs.SP.toBitVec - 8) ⋆
          Slot t.regs.X19 (t.regs.SP.toBitVec - 32) ⋆
          Owned N (t.regs.SP.toBitVec - 32 - .ofNat 64 N) ⋆
          Reserve e (t.regs.SP.toBitVec - 32 - .ofNat 64 N) ⋆ R) := by
      ecancel
    have h5 := Owned.intro h4 (Int.toBytes_length _ _)
    have h6 : s.dmem =⋆ Slot t.regs.X19 (t.regs.SP.toBitVec - 32) ⋆
        (Owned 8 (t.regs.SP.toBitVec - 24) ⋆ Owned 8 (t.regs.SP.toBitVec - 16) ⋆
          Owned 8 (t.regs.SP.toBitVec - 8) ⋆
          Owned N (t.regs.SP.toBitVec - 32 - .ofNat 64 N) ⋆
          Reserve e (t.regs.SP.toBitVec - 32 - .ofNat 64 N) ⋆ R) := by
      ecancel
    have h7 := Owned.intro h6 (Int.toBytes_length _ _)
    show (Reserve (N + 32 + e) t.regs.SP.toBitVec ⋆ R) s.dmem
    rw [reserve_split N e _ (by omega)]
    ecancel

/-! ## Composition -/

/-- A procedure: prologue, body, epilogue. -/
def frameFn (N : Nat) (body : Kraken.AArch64.Program) : Kraken.AArch64.Program := prologue N ++ (body ++ epilogue N)

/-- Any body that, run from a state satisfying the frame invariant for the caller's state `t` (and
with the arguments as on entry), falls through to its end with the frame invariant re-established (with the rest of
memory now `R'`) and `Q`, makes `frameFn N body` an AAPCS64 procedure: `AAPCS64.Call` to `AAPCS64.Ret`, returning to
`ra`,
with `Q` (a property of the results, in registers or memory) holding on return. The body must be label-closed. `hbody` is
needed only under the layout `(l.drop (prologue N)).take body` that `l` induces on `body`. -/
theorem frame_correct (N e : Nat) (hN : N % 16 = 0) (hN12 : N < 2 ^ 12)
    (hsz : N + 32 + e < 2 ^ 64)
    (body : Kraken.AArch64.Program) (hlbl : body.usedLabels ⊆ Kraken.Program.labels body)
    [l : WellFormedLayout (frameFn N body)]
    (R R' : Mem 64 → Prop) (ra : Int64) (Q : MachineData → MachineData → Prop)
    (hQ : ∀ t s s', Q t s → SameResults s s' → Q t s') (t : MachineData)
    (hbody :
      letI : WellFormedLayout body :=
        (WellFormedLayout.drop (p₂ := body ++ epilogue N) (l := l) (prologue N)).take body
      FragmentSpec body (fun s => FrameInv N e R ra t s ∧ SameArgs t s)
        (fun _ s => FrameInv N e R' ra t s ∧ Q t s))
    (hcall : AAPCS64.Call (N + 32 + e) R ra t) :
    Eventually (step1 (frameFn N body).toExecutable)
      (fun st => st.pc = ra ∧ AAPCS64.Ret (N + 32 + e) R' ra t st.data ∧ Q t st.data)
      ⟨t, (frameFn N body).toExecutable.startAddr⟩ := by
  have hpro := AArch64Asm.machine.run_left (p₁ := prologue N) (p₂ := body ++ epilogue N) (l := l)
    (Q := fun s => FrameInv N e R ra t s ∧ SameArgs t s) (s := t)
    (fun x hx => by
      change x ∈ (prologue N).usedLabels at hx; rw [show (prologue N).usedLabels = [] from rfl] at hx
      cases hx)
    (@prologue_spec _ N e hN hN12 hsz (l.take (prologue N)) R ra t hcall)
  refine eventually_trans _ _ _ _ hpro ?_
  rintro ⟨s, pc⟩ ⟨hpc, hinv, hargs⟩
  dsimp only at hpc hinv hargs
  subst hpc
  -- The labels of `body ++ epilogue N` are those of `body`.
  have hlbl₂ : (body ++ epilogue N).usedLabels ⊆ Kraken.Program.labels (body ++ epilogue N) := by
    intro x hx
    simp only [Kraken.AArch64.Program.usedLabels, List.flatMap_append] at hx
    rw [show (epilogue N).flatMap Directive.usedLabels = [] from rfl, List.append_nil] at hx
    simp only [Kraken.Program.labels, List.filterMap_append, List.mem_append]
    exact .inl (hlbl hx)
  have hlblE : (epilogue N).usedLabels ⊆ Kraken.Program.labels (epilogue N) :=
    fun x hx => by rw [show (epilogue N).usedLabels = [] from rfl] at hx; cases hx
  letI l₂ : WellFormedLayout (body ++ epilogue N) := l.drop (prologue N)
  -- The body, run inside `body ++ epilogue N`, then inside the whole procedure.
  have hb := AArch64Asm.machine.run_left (p₁ := body) (p₂ := epilogue N) (l := l₂) hlbl
    (Q := fun s' => FrameInv N e R' ra t s' ∧ Q t s') (s := s)
    (hbody s ⟨hinv, hargs⟩)
  have hb' := Eventually.append_right (prologue N) (body ++ epilogue N) (layout := l) hlbl₂ _ _ hb
  have hstart := VerifiedAsm.Layout.addrOf_drop (prologue N) (body ++ epilogue N) (l := l.toLayout) 0
  rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at hstart
  refine eventually_trans _ _ _ _ (hstart ▸ hb') ?_
  rintro ⟨s', pc⟩ ⟨hpc, hinv', hq⟩
  dsimp only at hpc hinv' hq
  subst hpc
  -- The epilogue, run inside `body ++ epilogue N`, then inside the whole procedure.
  have he := Eventually.append_right body (epilogue N) (layout := l₂) hlblE _ _
    (@epilogue_spec _ N e hN hN12 hsz (l₂.drop body) R' ra t s' hinv')
  have he' := Eventually.append_right (prologue N) (body ++ epilogue N) (layout := l) hlbl₂ _ _ he
  have hstartE := VerifiedAsm.Layout.addrOf_drop body (epilogue N) (l := l₂.toLayout) 0
  rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at hstartE
  refine eventually_weaken _ _ _ _ ?_ (hstartE ▸ he')
  rintro st ⟨h1, h2, h3⟩
  exact ⟨h1, h2, hQ _ _ _ hq h3⟩

/-! ## A representative body

`incBody` returns its argument plus one, going through `x19` (saved by the prologue) and the
first local slot. -/

def incBody : Kraken.AArch64.Program := ⸨prog|
  mov x19, x0
  str x19, [sp]
  ldr x0, [sp]
  add x0, x0, #1
⸩

theorem incBody_spec (N e : Nat) (hN : N % 16 = 0) (hN0 : 0 < N) (hsz : N + 32 + e < 2 ^ 64)
    (R : Mem 64 → Prop) (ra : Int64) [WellFormedLayout incBody] (t : MachineData) :
    FragmentSpec incBody (fun s => FrameInv N e R ra t s ∧ SameArgs t s)
      (fun _ s => FrameInv N e R ra t s ∧ s.regs.X0.toBitVec = t.regs.X0.toBitVec + 1) := by
  rintro s ⟨⟨hfp, hsp, hal, h21, h22, h23, h24, h25, h26, h27, h28, hmem⟩, hx0, -⟩
  have hsplit : Owned N (t.regs.SP.toBitVec - 32 - .ofNat 64 N) =
      Owned 8 (t.regs.SP.toBitVec - 32 - .ofNat 64 N) ⋆
        Owned (N - 8) (t.regs.SP.toBitVec - 32 - .ofNat 64 N + 8) := by
    have := Owned.split 8 (N - 8) (t.regs.SP.toBitVec - 32 - .ofNat 64 N) (by omega)
    rwa [show 8 + (N - 8) = N by omega] at this
  rw [hsplit] at hmem
  have hmem1 : s.dmem =⋆ Owned 8 (t.regs.SP.toBitVec - 32 - .ofNat 64 N) ⋆
      (RaSlot ra (t.regs.SP.toBitVec - 8) ⋆ Slot t.regs.X29 (t.regs.SP.toBitVec - 16) ⋆
        Slot t.regs.X20 (t.regs.SP.toBitVec - 24) ⋆ Slot t.regs.X19 (t.regs.SP.toBitVec - 32) ⋆
        Owned (N - 8) (t.regs.SP.toBitVec - 32 - .ofNat 64 N + 8) ⋆
        Reserve e (t.regs.SP.toBitVec - 32 - .ofNat 64 N) ⋆ R) := by
    ecancel
  obtain ⟨bs, hbs, hmem1⟩ := Owned.elim hmem1
  rw [← hsp] at hmem1
  have hst := Mem.storeInt_sep _ 8 bs _ _ ⟨hmem1, hbs⟩ s.regs.X0.toBitVec.toInt
  have hal0 : (s.regs.SP.toBitVec % 16#64 != 0#64) = false := by
    simp only [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_umod]
    exact hal
  have h0 : s.regs.SP.toBitVec + BitVec.ofInt 64 (Int64.toInt 0) = s.regs.SP.toBitVec := by
    rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
  change Eventually (step1 incBody.toExecutable) _ ⟨s, incBody.toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  tactic =>
  simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hal0,
    Bool.false_eq_true, ↓reduceIte, h0, show (Int64.toInt 0).toNat = 0 from rfl,
    BitVec.shiftLeft_zero, BitVec.zero_or]
  rw [store_sep _ _ .W64 _ _ bs _ (by exact hmem1) hbs, Kraken.Effects.All_require_write_access]
  dsimp only [MemWidth.bytes]
  sym =>
  kstep 1
  tactic =>
  simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hal0,
    Bool.false_eq_true, ↓reduceIte, h0]
  rw [load_sep _ _ .W64 _ _ _ (by exact hst) (Int.toBytes_length _ _),
    Kraken.Effects.All_require_read_access]
  sym =>
  kstep
  tactic =>
  refine .done _ ⟨rfl, ⟨hfp, hsp, hal, h21, h22, h23, h24, h25, h26, h27, h28, ?_⟩, ?_⟩
  · have hint := Owned.intro hst (Int.toBytes_length _ _)
    simp only [hsp] at hint ⊢
    rw [hsplit]
    refine cast (congrFun ?_ _) hint
    ecancel
  · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self,
      BitVec.ofInt_ofBytes_toBytes 64 8 rfl, hx0, show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl]
    rfl

/-- The whole procedure `frameFn N incBody` returns its argument plus one, as an AAPCS64
procedure needing `N + 32 + e` bytes of stack. -/
theorem incFn_correct (N e : Nat) (hN : N % 16 = 0) (hN0 : 0 < N) (hN12 : N < 2 ^ 12)
    (hsz : N + 32 + e < 2 ^ 64)
    [l : WellFormedLayout (frameFn N incBody)] (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hcall : AAPCS64.Call (N + 32 + e) R ra t) :
    Eventually (step1 (frameFn N incBody).toExecutable)
      (fun st => st.pc = ra ∧ AAPCS64.Ret (N + 32 + e) R ra t st.data ∧
        AAPCS64.RetU64 st.data (t.regs.X0.toBitVec + 1))
      ⟨t, (frameFn N incBody).toExecutable.startAddr⟩ :=
  frame_correct (l := l) N e hN hN12 hsz incBody (fun _ h => by cases h) R R ra
    (fun t s => s.regs.X0.toBitVec = t.regs.X0.toBitVec + 1)
    (fun _ _ _ hq ⟨hx0, _⟩ => by rw [← hq, hx0])
    t (@incBody_spec _ N e hN hN0 hsz R ra
      ((WellFormedLayout.drop (p₂ := incBody ++ epilogue N) (l := l) (prologue N)).take incBody) t)
    hcall

/-- The smallest instance: 16 bytes of locals, a leaf (no reservation for callees). -/
example [WellFormedLayout (frameFn 16 incBody)] (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hcall : AAPCS64.Call 48 R ra t) :
    Eventually (step1 (frameFn 16 incBody).toExecutable)
      (fun st => st.pc = ra ∧ AAPCS64.Ret 48 R ra t st.data ∧
        AAPCS64.RetU64 st.data (t.regs.X0.toBitVec + 1))
      ⟨t, (frameFn 16 incBody).toExecutable.startAddr⟩ :=
  incFn_correct 16 0 rfl (by decide) (by decide) (by decide) R ra t hcall

end AArch64Asm.Feasibility.Frame
