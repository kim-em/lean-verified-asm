/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.Boundary
public import AArch64Asm.Frame.Proof.BtiFunction

/-!
# The signed entry boundary of the BTI-padded function

Milestone 21, steps 21.8b and 21.9. `Frame.functionWith cfg name parts { bti := true }` without
`pacRet` puts `bti c` before the code the frame contracts are about (`fnProg c name parts`,
`functionWith_bti`); with `pacRet` it adds nothing. The boundary theorems of
`AArch64Asm.Frame.Proof.Boundary` take any options (`FnOptions`), and are about `fnProg` linked
at `before`, so for the padded code they hold at `before := pre ++ [bti c]`, from the
instruction after the pad, as `AArch64Asm.Frame.Proof.BtiFunction` counts the function's code.
Its trace-level contracts decompose a run from the pad as the pad's step (`PadSegments`) then a
run from the instruction after it (`FnSegments`); this module lifts the boundary theorems along
the same decomposition, to every raw prefix from the pad:

* `FnStates.boundary_pad`: a state at the entry `sp` is the pad's own state (in the entry state
  `t`, before the prologue, where the row is the CIE's), the return, or a `NestedAt` boundary at
  a CIE-row address;
* `FnStates.staysOut_pad`: the padded activation stays out of its caller's own states, since
  the pad's address is not in the function's code as `OwnState` reads it (`fnCode` counts from
  the instruction after the pad);
* `FnStates.within_pad`: `sp` at most the entry's and the memory frame kept, the pad's state
  being the entry's.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

/-- The pad's address is no address `atIdx` names from the instruction after it. -/
theorem pad_not_atIdx {pre rest : Code} [WellFormedLayout ((pre ++ [btiDir]) ++ rest)]
    (js : List Nat) :
    ¬atIdx ((pre ++ [btiDir]) ++ rest) (pre ++ [btiDir]).length js
      (((pre ++ [btiDir]) ++ rest).toExecutable.addrOf pre.length) := by
  rintro ⟨j, -, hj⟩
  have hk := btiDir_at pre rest
  exact addrOf_ne_of_lt hk (size_pos_at hk) (by rw [length_pad]; omega) hj.symm

/-- **The padded activation's boundary at its entry `sp`**: `FnStates.boundary` along the pad's
step (`PadSegments`). Every state of every raw prefix from the pad at the entry's `sp` is the
pad's own state, the return, or at a CIE-row address and `NestedAt` under its row's signing
state. -/
theorem FnStates.boundary_pad [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart)
    {pre fl after : Code} [WellFormedLayout ((pre ++ [btiDir]) ++ (fl ++ after))]
    {name : String} {Rs : SymbolResolver} {e : Nat} {R R' : Mem 64 → Prop} {ra : Int64}
    {Q : MachineData → MachineData → Prop} {t : MachineData} {I : MachineState → Prop}
    {Jb : MachineData → MachineState → Prop} {items : List Item} {opts : FnOptions}
    (hf : Frame.functionWith c.cfg name parts opts = .ok items) (hN : 0 < (geometry c.cfg).N)
    (hprot : c.cfg.stackProtector = false) (hlink : LinkedAs (fnProg c name parts) fl)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t)
    (hJb : ∀ s u, Jb s u → u.data.regs.SP.toBitVec ≠ t.regs.SP.toBitVec)
    (hpad : PadSegments ((pre ++ [btiDir]) ++ (fl ++ after)) pre.length Rs
      ((pre ++ [btiDir]) ++ (fl ++ after)).toExecutable (Returned ra t.regs.SP.toBitVec) t)
    (h : FnStates c parts ((pre ++ [btiDir]) ++ (fl ++ after)) (pre ++ [btiDir]).length Rs
      ((pre ++ [btiDir]) ++ (fl ++ after)).toExecutable e R R' ra Q t I Jb) :
    ∀ tr u, Reach machine Rs ((pre ++ [btiDir]) ++ (fl ++ after)).toExecutable
        (Returned ra t.regs.SP.toBitVec)
        ⟨t, ((pre ++ [btiDir]) ++ (fl ++ after)).toExecutable.addrOf pre.length⟩ tr u →
      u.data.regs.SP.toBitVec = t.regs.SP.toBitVec →
      u = ⟨t, ((pre ++ [btiDir]) ++ (fl ++ after)).toExecutable.addrOf pre.length⟩ ∨
        Returned ra t.regs.SP.toBitVec u ∨
        (cieCode c parts ((pre ++ [btiDir]) ++ (fl ++ after)) (pre ++ [btiDir]).length u.pc ∧
          NestedAt (signedCode c parts ((pre ++ [btiDir]) ++ (fl ++ after))
            (pre ++ [btiDir]).length u.pc) t ra u) := by
  intro tr u hr hsp
  rcases hpad tr u hr with ⟨-, rfl⟩ | ⟨ls, tr', -, hr'⟩
  · exact .inl rfl
  · rw [← length_pad] at hr'
    exact .inr (FnStates.boundary c parts hf hN hprot hlink hroom hcall hJb h tr' u hr' hsp)

/-- **The padded activation stays out of its caller's own states**: `FnStates.staysOut` along
the pad's step. At the pad's own state `OwnState` does not hold, the pad's address not being
in the function's code (`pad_not_atIdx`). -/
theorem FnStates.staysOut_pad [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart)
    {pre fl after : Code} [WellFormedLayout ((pre ++ [btiDir]) ++ (fl ++ after))]
    {name : String} {Rs : SymbolResolver} {e : Nat} {R R' : Mem 64 → Prop} {ra : Int64}
    {Q : MachineData → MachineData → Prop} {t s : MachineData} {I : MachineState → Prop}
    {Jb : MachineData → MachineState → Prop} {items : List Item} {opts : FnOptions}
    (hf : Frame.functionWith c.cfg name parts opts = .ok items) (hN : 0 < (geometry c.cfg).N)
    (hprot : c.cfg.stackProtector = false) (hlink : LinkedAs (fnProg c name parts) fl)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t)
    (hJb : ∀ s u, Jb s u → u.data.regs.SP.toBitVec ≠ t.regs.SP.toBitVec)
    (hpad : PadSegments ((pre ++ [btiDir]) ++ (fl ++ after)) pre.length Rs
      ((pre ++ [btiDir]) ++ (fl ++ after)).toExecutable (Returned ra t.regs.SP.toBitVec) t)
    (h : FnStates c parts ((pre ++ [btiDir]) ++ (fl ++ after)) (pre ++ [btiDir]).length Rs
      ((pre ++ [btiDir]) ++ (fl ++ after)).toExecutable e R R' ra Q t I Jb)
    (hs : AAPCS64.SavedRegs s t) :
    ∀ tr u, Reach machine Rs ((pre ++ [btiDir]) ++ (fl ++ after)).toExecutable
        (Returned ra t.regs.SP.toBitVec)
        ⟨t, ((pre ++ [btiDir]) ++ (fl ++ after)).toExecutable.addrOf pre.length⟩ tr u →
      StaysOut (OwnState (fnCode c parts ((pre ++ [btiDir]) ++ (fl ++ after))
            (pre ++ [btiDir]).length)
          (cieCode c parts ((pre ++ [btiDir]) ++ (fl ++ after)) (pre ++ [btiDir]).length)
          (signedCode c parts ((pre ++ [btiDir]) ++ (fl ++ after)) (pre ++ [btiDir]).length)
          s ra)
        ra t.regs.SP.toBitVec u := by
  intro tr u hr hsp hown
  rcases hpad tr u hr with ⟨-, rfl⟩ | ⟨ls, tr', -, hr'⟩
  · exact absurd hown.1 (pad_not_atIdx _)
  · rw [← length_pad] at hr'
    exact FnStates.staysOut c parts hf hN hprot hlink hroom hcall hJb h hs tr' u hr' hsp hown

/-- **The padded activation stays at or below its entry `sp` and keeps its memory frame**:
`FnStates.within` along the pad's step, the pad's state being the entry's. -/
theorem FnStates.within_pad [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart)
    {pre rest : Code} [WellFormedLayout ((pre ++ [btiDir]) ++ rest)] {Rs : SymbolResolver}
    {X : Executable} {e : Nat} {R R' : Mem 64 → Prop} {ra : Int64}
    {Q : MachineData → MachineData → Prop} {t : MachineData} {I : MachineState → Prop}
    {Jb : MachineData → MachineState → Prop} {name : String} {items : List Item}
    {opts : FnOptions} (hf : Frame.functionWith c.cfg name parts opts = .ok items)
    (hN : 0 < (geometry c.cfg).N) (hprot : c.cfg.stackProtector = false)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t)
    (hJb : ∀ s u, Jb s u → u.data.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat ∧
      ((u.data.dmem =⋆ (fun _ => True) ⋆ R) ∨ (u.data.dmem =⋆ (fun _ => True) ⋆ R')))
    (hpad : PadSegments ((pre ++ [btiDir]) ++ rest) pre.length Rs X
      (Returned ra t.regs.SP.toBitVec) t)
    (h : FnStates c parts ((pre ++ [btiDir]) ++ rest) (pre ++ [btiDir]).length Rs X e R R' ra Q
      t I Jb) :
    ∀ tr u, Reach machine Rs X (Returned ra t.regs.SP.toBitVec)
        ⟨t, ((pre ++ [btiDir]) ++ rest).toExecutable.addrOf pre.length⟩ tr u →
      u.data.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat ∧
        ((u.data.dmem =⋆ (fun _ => True) ⋆ R) ∨ (u.data.dmem =⋆ (fun _ => True) ⋆ R')) := by
  intro tr u hr
  rcases hpad tr u hr with ⟨-, rfl⟩ | ⟨ls, tr', -, hr'⟩
  · exact ⟨Nat.le_refl _,
      .inl (Std.ExtHashMap.sep_mono (fun _ _ => trivial) (fun _ h => h) hcall.2.2)⟩
  · rw [← length_pad] at hr'
    exact FnStates.within c parts hf hN hprot hroom hcall hJb h tr' u hr'

end AArch64Asm.Frame
