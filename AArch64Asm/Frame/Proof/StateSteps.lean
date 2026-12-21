/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.Step

/-!
# The frame code's instructions as determined steps

Milestone 20, step 20.14d: the one-instruction layer of the per-state frame facts. Each lemma
here says that the frame code's instruction at index `k` of `p`, from `s`, takes exactly one
step, to an explicit state at the next directive (`StepTo`). The prologue and the epilogue are
chains of such steps, so a fact proved at each index holds at every state of every raw prefix
(`AArch64Asm.Frame.Proof.States`).

The existing lemmas of `AArch64Asm.Frame.Proof.Step` (`stp_sp_run`, `subImm_run`, …) are in
continuation style over aligned runs (`ARun`), which composes whole phases but hides the
states between instructions. These are the same `Interp.*` reductions (`step_at`, the core of
`alignedStep_at`), stated as the step itself:
* the stores and loads at `[sp, …]`: `stp_sp_step`, `str_sp_step` (over owned cells, the
  stored cells after), `ldp_sp_step`, `ldr_sp_step` (of cells); the record's `push_step` and
  `pop_step`;
* `add`/`sub` by a 12-bit immediate, either shift (`addImm_step`, `subImm_step`), and by a
  register with `uxtx` (`addUxtx_step`, `subUxtx_step`);
* `movz` and `movk` (`movz_step`, `movk_step`), and every instruction of a `movInto r n`
  sequence, which writes only `r` (`movInto_step`);
* `and sp, x16, #-2^k` (`andSp_step`).

A step from an unaligned state of an `sp`-based access is not a step of this kind (Kraken's
alignment check), so the memory lemmas take `SpAligned s`; the others need nothing.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Std.ExtHashMap
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

/-- **The step at index `k` of `p` from `s` goes exactly to `s'`**, at the next directive. -/
abbrev StepTo (R : SymbolResolver) (p : Kraken.AArch64.Program) [Layout p] (k : Nat)
    (s s' : MachineData) : Prop :=
  step1 (Executable.withResolver p.toExecutable R) ⟨s, p.toExecutable.addrOf k⟩
    (· = ⟨s', p.toExecutable.addrOf (k + 1)⟩)

section

variable {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p] {k : Nat}
  {s : MachineData} {Rest : Mem 64 → Prop}

/-- **A determined step at an instruction**: the instruction at `k` taking `s` to `s'` (for every
continuation, `Interp.*`) steps exactly there. -/
theorem step_at {i : Instr} (hk : p[k]? = some (.instr i)) {s' : MachineData}
    (hd : ∀ (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
      (P : MachineState → Prop),
      (@Directive.interp p.toExecutable.labels R (.instr i) s (Step.range p k) next jmp).All P =
        (next s').All P) :
    StepTo R p k s s' := by
  show step1 _ _ _
  rw [Step.step1_at R hk, hd]
  rfl

/-! ## Stores and loads at `[sp, …]` -/

/-- `stp a, b, [sp, …]` over two owned cells: the cells then hold `a` and `b`. -/
theorem stp_sp_step {a b : XReg} {c : Int64} {i : Option Index}
    (hk : p[k]? = some (.instr ⟨.W64, .STP (xz a) (xz b) ⟨spReg, .imm ⟨.int64 c, i⟩⟩⟩))
    (ha : SpAligned s)
    (hm : s.dmem =⋆ Owned 8 (immAddr s.regs .SP c i) ⋆ Owned 8 (immAddr s.regs .SP c i + 8) ⋆
      Rest) :
    ∃ m, (m =⋆ Cell (s.regs.getXReg a) (immAddr s.regs .SP c i) ⋆
        Cell (s.regs.getXReg b) (immAddr s.regs .SP c i + 8) ⋆ Rest) ∧
      StepTo R p k s { s with regs := immWb s.regs .SP c i, dmem := m } := by
  rw [sep_assoc] at hm
  obtain ⟨bs, hl, hm⟩ := Owned.elim hm
  rw [sep_comm_l] at hm
  obtain ⟨bs₂, hl₂, hm⟩ := Owned.elim hm
  rw [sep_comm_l, ← sep_assoc] at hm
  refine ⟨_, ?_, step_at hk
    (fun _ _ _ => Interp.stp (b := .SP) (w := .W64) (bs := bs) (bs₂ := bs₂) (xz a) (xz b) i
      (fun _ => ha) hm hl hl₂)⟩
  have := Interp.storeInt_sep₂ (n := 8) hm hl hl₂ ((s.regs.getRegOrZr (xz a)).toInt)
    ((s.regs.getRegOrZr (xz b)).toInt)
  simpa [Cell, xz, BitVec.setWidth_eq] using this

/-- `str a, [sp, …]` over an owned cell: the cell then holds `a`. -/
theorem str_sp_step {a : XReg} {c : Int64} {i : Option Index}
    (hk : p[k]? = some (.instr ⟨.W64, .STR (xz a) ⟨spReg, .imm ⟨.int64 c, i⟩⟩⟩))
    (ha : SpAligned s)
    (hm : s.dmem =⋆ Owned 8 (immAddr s.regs .SP c i) ⋆ Rest) :
    ∃ m, (m =⋆ Cell (s.regs.getXReg a) (immAddr s.regs .SP c i) ⋆ Rest) ∧
      StepTo R p k s { s with regs := immWb s.regs .SP c i, dmem := m } := by
  obtain ⟨bs, hl, hm⟩ := Owned.elim hm
  refine ⟨_, ?_, step_at hk
    (fun _ _ _ => Interp.str (b := .SP) (w := .W64) (bs := bs) (xz a) i (fun _ => ha) hm hl)⟩
  have := Mem.storeInt_sep _ 8 bs _ s.dmem ⟨hm, hl⟩ ((s.regs.getRegOrZr (xz a)).toInt)
  simpa [Cell, xz, BitVec.setWidth_eq] using this

/-- `ldp a, b, [sp, …]` of two cells: after the base's writeback, `a` gets the first cell's
value and then `b` the second's; memory is unchanged. -/
theorem ldp_sp_step {a b : XReg} {c : Int64} {i : Option Index} {va vb : UInt64}
    (hk : p[k]? = some (.instr ⟨.W64, .LDP (xz a) (xz b) ⟨spReg, .imm ⟨.int64 c, i⟩⟩⟩))
    (ha : SpAligned s)
    (hm : s.dmem =⋆ Cell va (immAddr s.regs .SP c i) ⋆ Cell vb (immAddr s.regs .SP c i + 8) ⋆
      Rest) :
    StepTo R p k s { s with
      regs := ((immWb s.regs .SP c i).setXReg a va.toBitVec).setXReg b vb.toBitVec } := by
  have h := step_at (R := R) (s := s) hk
    (fun _ _ _ => Interp.ldp (b := .SP) (w := .W64) (xz a) (xz b) i (fun _ => ha) hm
      (Int.toBytes_length _ _) (Int.toBytes_length _ _))
  simpa [xz, load_cell] using h

/-- `ldr a, [sp, …]` of a cell; memory is unchanged. -/
theorem ldr_sp_step {a : XReg} {c : Int64} {i : Option Index} {va : UInt64}
    (hk : p[k]? = some (.instr ⟨.W64, .LDR (xz a) (.addr ⟨spReg, .imm ⟨.int64 c, i⟩⟩)⟩))
    (ha : SpAligned s)
    (hm : s.dmem =⋆ Cell va (immAddr s.regs .SP c i) ⋆ Rest) :
    StepTo R p k s { s with regs := (immWb s.regs .SP c i).setXReg a va.toBitVec } := by
  have h := step_at (R := R) (s := s) hk
    (fun _ _ _ => Interp.ldr (b := .SP) (w := .W64) (xz a) i (fun _ => ha) hm
      (Int.toBytes_length _ _))
  simpa [xz, load_cell] using h

/-! ## Arithmetic -/

/-- `add d, s, #n` (with `lsl #12` when `hi`). -/
theorem addImm_step {d src : RegOrSp .W64} {n : Nat} {hi : Bool} (hn : n < 2 ^ 12)
    (hk : p[k]? = some (addImm d src n hi)) :
    StepTo R p k s { s with regs := s.regs.setRegOrSp d (s.regs.getRegOrSp src +
      BitVec.ofNat 64 (if hi then n * 2 ^ 12 else n)) } := by
  rw [← immValue_imm12 hn]
  exact step_at hk fun _ _ _ => Interp.add_imm ..

/-- `sub d, s, #n` (with `lsl #12` when `hi`). -/
theorem subImm_step {d src : RegOrSp .W64} {n : Nat} {hi : Bool} (hn : n < 2 ^ 12)
    (hk : p[k]? = some (subImm d src n hi)) :
    StepTo R p k s { s with regs := s.regs.setRegOrSp d (s.regs.getRegOrSp src -
      BitVec.ofNat 64 (if hi then n * 2 ^ 12 else n)) } := by
  rw [← immValue_imm12 hn]
  exact step_at hk fun _ _ _ => Interp.sub_imm ..

/-- `add d, s, m, uxtx`. -/
theorem addUxtx_step {d src : RegOrSp .W64} {m : XReg}
    (hk : p[k]? = some (.instr ⟨.W64, .ADD_e d src
      (.ext { reg := ⟨.W64, xz m⟩, ext := { type := .UXTX, amount := .E0 } })⟩)) :
    StepTo R p k s { s with regs := s.regs.setRegOrSp d (s.regs.getRegOrSp src +
      (s.regs.getXReg m).toBitVec) } := by
  have h := step_at (R := R) (s := s) hk fun _ _ _ => Interp.add_ext ..
  simp only [apply_extend_uxtx] at h
  exact h

/-- `sub d, s, m, uxtx`. -/
theorem subUxtx_step {d src : RegOrSp .W64} {m : XReg}
    (hk : p[k]? = some (.instr ⟨.W64, .SUB_e d src
      (.ext { reg := ⟨.W64, xz m⟩, ext := { type := .UXTX, amount := .E0 } })⟩)) :
    StepTo R p k s { s with regs := s.regs.setRegOrSp d (s.regs.getRegOrSp src -
      (s.regs.getXReg m).toBitVec) } := by
  have h := step_at (R := R) (s := s) hk fun _ _ _ => Interp.sub_ext ..
  simp only [apply_extend_uxtx] at h
  exact h

/-- `and sp, x16, #-2^kk`: `sp := x16 &&& -2^kk`. -/
theorem andSp_step {kk : Nat}
    (hk : p[k]? = some (Emit.ins (.AND_i spReg (xz .X16) (.int64 (-(.ofNat (2 ^ kk))))))) :
    StepTo R p k s { s with regs := { s.regs with SP := UInt64.ofBitVec ((s.regs.getXReg .X16).toBitVec &&&
      -(BitVec.ofNat 64 (2 ^ kk))) } } := by
  have h := step_at (R := R) (s := s) hk fun _ _ _ => Interp.and_imm ..
  simp only [spReg, xz, setRegOrSp_low_sp, getRegOrZr_low_reg, BitVec.setWidth_eq,
    ofInt_neg_pow] at h
  exact h

/-! ## `movz`/`movk` -/

/-- `movz r, #v, lsl #sh`: only `r` changes. -/
theorem movz_step {r : XReg} {c : Int64} {sh : MovShift .W64}
    (hk : p[k]? = some (.instr ⟨.W64, .MOVZ (xz r) (.int64 c) sh⟩)) :
    ∃ v, StepTo R p k s { s with regs := s.regs.setXReg r v } := by
  have h := step_at (R := R) (s := s) hk fun _ _ _ => Interp.movz ..
  simp only [xz, setRegOrZr_low_reg] at h
  exact ⟨_, h⟩

/-- `movk r, #v, lsl #sh`: only `r` changes. -/
theorem movk_step {r : XReg} {c : Int64} {sh : MovShift .W64}
    (hk : p[k]? = some (.instr ⟨.W64, .MOVK (xz r) (.int64 c) sh⟩)) :
    ∃ v, StepTo R p k s { s with regs := s.regs.setXReg r v } := by
  have h := step_at (R := R) (s := s) hk fun _ _ _ => Interp.movk ..
  simp only [xz, setRegOrZr_low_reg] at h
  exact ⟨_, h⟩

/-- **Every instruction of `movInto r n`** (its `movz`, then its `movk`s), from any state,
writes only `r`. -/
theorem movInto_step {r : XReg} {n j : Nat} (hc : CodeAt p k (movInto r n))
    (hj : j < (movInto r n).length) :
    ∃ v, StepTo R p (k + j) s { s with regs := s.regs.setXReg r v } := by
  have hd := hc j hj
  simp only [movInto, Adjust.movParts] at hj hd
  · rcases j with _ | j
    · exact movz_step (by simpa [Emit.ins] using hd)
    · simp only [List.length_cons, List.length_map] at hj
      simp only [List.getElem_cons_succ, List.getElem_map] at hd
      exact movk_step (by simpa [Emit.ins] using hd)

/-! ## The record -/

/-- **`stp x29, x30, [sp, #-n]!`** over two owned cells at `sp − n`: the record `(x29, x30)`
there, and `sp := sp − n`. -/
theorem push_step {n : Nat} (hc : CodeAt p k (pushProg n)) (ha : SpAligned s)
    (hm : s.dmem =⋆ Owned 8 (s.regs.SP.toBitVec - .ofNat 64 n) ⋆
      Owned 8 (s.regs.SP.toBitVec - .ofNat 64 n + 8) ⋆ Rest) :
    ∃ m, (m =⋆ Cell s.regs.X29 (s.regs.SP.toBitVec - .ofNat 64 n) ⋆
        Cell s.regs.X30 (s.regs.SP.toBitVec - .ofNat 64 n + 8) ⋆ Rest) ∧
      StepTo R p k s { s with regs := { s.regs with SP := (UInt64.ofBitVec
        (s.regs.SP.toBitVec - .ofNat 64 n)) }, dmem := m } := by
  have hA : immAddr s.regs .SP (.ofInt (-(n : Int))) (some .Pre) =
      s.regs.SP.toBitVec - .ofNat 64 n := by
    simp only [immAddr_pre, getRegOrSp64_sp, toBitVec_ofInt_neg, BitVec.sub_eq_add_neg]
  have hW : immWb s.regs .SP (.ofInt (-(n : Int))) (some .Pre) =
      { s.regs with SP := .ofBitVec (s.regs.SP.toBitVec - .ofNat 64 n) } := by
    rw [← hA]; rfl
  obtain ⟨m, hm', hs⟩ := stp_sp_step (R := R) (CodeAt.head hc) ha (by rw [hA]; exact hm)
  rw [hA] at hm'
  rw [hW] at hs
  exact ⟨m, hm', hs⟩

/-- **`ldp x29, x30, [sp], #n`** of the record's cells at `sp`: into `x29` and `x30`, and
`sp := sp + n`; memory unchanged. -/
theorem pop_step {n : Nat} {v29 v30 : UInt64} (hc : CodeAt p k (popProg n)) (ha : SpAligned s)
    (hm : s.dmem =⋆ Cell v29 s.regs.SP.toBitVec ⋆ Cell v30 (s.regs.SP.toBitVec + 8) ⋆ Rest) :
    StepTo R p k s { s with regs := ((({ s.regs with
      SP := UInt64.ofBitVec (s.regs.SP.toBitVec + .ofNat 64 n) } : Reg64s).setXReg .X29
        v29.toBitVec).setXReg .X30 v30.toBitVec) } := by
  have h := ldp_sp_step (R := R) (CodeAt.head hc) ha (by simpa using hm)
  simpa using h

end

end AArch64Asm.Frame
