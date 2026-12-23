/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.Step
public import AArch64Asm.Frame.Proof.Falls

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
abbrev StepTo [PACFunction] (R : SymbolResolver) (p : Kraken.AArch64.Program) [Layout p] (k : Nat)
    (s s' : MachineData) : Prop :=
  @step1 _ R p.toExecutable ⟨s, p.toExecutable.addrOf k⟩
    (· = ⟨s', p.toExecutable.addrOf (k + 1)⟩)

/-- **The step at index `k` of `p` from `s` goes exactly to `s'` at index `k'`**: the next
directive's (`StepTo`), or a taken branch's target. -/
abbrev StepToAt [PACFunction] (R : SymbolResolver) (p : Kraken.AArch64.Program) [Layout p]
    (k k' : Nat) (s s' : MachineData) : Prop :=
  @step1 _ R p.toExecutable ⟨s, p.toExecutable.addrOf k⟩
    (· = ⟨s', p.toExecutable.addrOf k'⟩)

theorem StepToAt.congr [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [Layout p]
    {k k' k'' : Nat} {s s' : MachineData} (h : StepToAt R p k k' s s')
    (he : p.toExecutable.addrOf k' = p.toExecutable.addrOf k'') : StepToAt R p k k'' s s' := by
  unfold StepToAt at h ⊢
  rw [← he]; exact h

section

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {k : Nat} {s : MachineData} {Rest : Mem 64 → Prop}

/-- **A determined step at an instruction**: the instruction at `k` taking `s` to `s'` (for every
continuation, `Interp.*`) steps exactly there. -/
theorem step_at {i : Instr} (hk : p[k]? = some (.instr i)) {s' : MachineData}
    (hd : ∀ (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
      (P : MachineState → Prop),
      (@Directive.interp p.toExecutable.labels _ R (.instr i) s (Step.range p k) next jmp).All P =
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

/-! ## The probe loop's instructions -/

/-- **A probe** (`ldr xzr, [sp]`) over 8 readable bytes at `sp`: nothing changes. -/
theorem probe_step (hk : p[k]? = some probeInstr) (ha : SpAligned s)
    (hr : Readable s.dmem s.regs.SP.toBitVec) : StepTo R p k s s := by
  obtain ⟨bs, hl, Rest', hm⟩ := hr
  have h := step_at (R := R) (s := s) hk
    (fun _ _ _ => Interp.ldr (b := .SP) (w := .W64) (c := .ofInt 0) (bs := bs) (Rest := Rest')
      (.low .XZR .W64) none (fun _ => ha) (by simpa using hm) hl)
  simpa using h

/-- `cbnz x16, lbl` with `x16 ≠ 0`, `lbl` defined at `j`: to `j`. -/
theorem cbnz_taken_step {lbl : Kraken.Label} {j : Nat} (hj : p[j]? = some (.label lbl))
    (hk : p[k]? = some (Emit.ins (.CBNZ (xz .X16) (.label lbl))))
    (hz : s.regs.getXReg .X16 ≠ 0) : StepToAt R p k j s s := by
  have hv : s.regs.getRegOrZr (xz .X16) = (s.regs.getXReg .X16).toBitVec := by simp [xz]
  show step1 _ _ _
  rw [Step.step1_at R hk, Interp.cbnz, hv, label_target hj]
  have : (s.regs.getXReg .X16).toBitVec ≠ 0 := fun h => hz (UInt64.toBitVec_inj.mp h)
  simp only [ne_eq, this, not_false_eq_true, ↓reduceIte]
  rfl

/-- `cbnz x16, lbl` with `x16 = 0`: on. -/
theorem cbnz_not_step {lbl : Kraken.Label}
    (hk : p[k]? = some (Emit.ins (.CBNZ (xz .X16) (.label lbl))))
    (hz : s.regs.getXReg .X16 = 0) : StepTo R p k s s := by
  have hv : s.regs.getRegOrZr (xz .X16) = (s.regs.getXReg .X16).toBitVec := by simp [xz]
  refine step_at hk fun _ _ _ => ?_
  rw [Interp.cbnz, hv, hz]; rfl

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

/-! ## `movInto`, with its values -/

theorem mod_two_pow_add (n s : Nat) :
    n % 2 ^ s + n / 2 ^ s % 2 ^ 16 * 2 ^ s = n % 2 ^ (s + 16) := by
  rw [Nat.pow_add, Nat.mod_mul, Nat.mul_comm (n / 2 ^ s % 2 ^ 16)]

/-- The `movk`s of the halfwords at shifts `ss` (`base`, `base + 16`, …), after `acc`, the low
`base` bits: the `j`-th puts the halfword at its shift `sh`, after the low `sh` bits. -/
theorem movTail_getElem (n : Nat) : ∀ (ss : List Nat) (base acc : Nat), acc = n % 2 ^ base →
    (∀ i (h : i < ss.length), ss[i] = base + 16 * i) →
    ∀ j (hj : j < (ss.flatMap (Adjust.movPart n)).length), ∃ sh ∈ ss,
      (ss.flatMap (Adjust.movPart n))[j] = (n / 2 ^ sh % 2 ^ 16, sh) ∧
      acc + Adjust.movValue ((ss.flatMap (Adjust.movPart n)).take j) = n % 2 ^ sh
  | [], _, _, _, _, j, hj => absurd hj (by simp)
  | s :: rest, base, acc, hacc, hss, j, hj => by
    have hs : s = base := by
      have := hss 0 (by simp)
      simpa only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero] using this
    subst hs
    have hrest : ∀ i (h : i < rest.length), rest[i] = (s + 16) + 16 * i := fun i h => by
      have := hss (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [this]; omega
    simp only [List.flatMap_cons] at hj ⊢
    by_cases hz : n / 2 ^ s % 2 ^ 16 = 0
    · have hm : Adjust.movPart n s = [] := by simp [Adjust.movPart, hz]
      simp only [hm, List.nil_append] at hj ⊢
      obtain ⟨sh, hsh, h1, h2⟩ := movTail_getElem n rest (s + 16) acc
        (by rw [hacc, ← mod_two_pow_add, hz]; simp) hrest j hj
      exact ⟨sh, List.mem_cons_of_mem _ hsh, h1, h2⟩
    · have hm : Adjust.movPart n s = [(n / 2 ^ s % 2 ^ 16, s)] := by simp [Adjust.movPart, hz]
      simp only [hm, List.singleton_append] at hj ⊢
      rcases j with _ | j
      · exact ⟨s, by simp, rfl, by simp [Adjust.movValue, hacc]⟩
      · simp only [List.length_cons] at hj
        obtain ⟨sh, hsh, h1, h2⟩ := movTail_getElem n rest (s + 16)
          (acc + n / 2 ^ s % 2 ^ 16 * 2 ^ s) (by rw [hacc, mod_two_pow_add]) hrest j (by omega)
        refine ⟨sh, List.mem_cons_of_mem _ hsh, by simpa using h1, ?_⟩
        simp only [List.take_succ_cons, Adjust.movValue, List.foldr_cons] at h2 ⊢
        rw [← h2]; omega

/-- **The instructions of `movInto`**: the `j`-th puts the halfword of `n` at its shift `sh`,
after the halfwords below `sh` (the skipped ones are zero). -/
theorem movParts_getElem (n j : Nat) (hj : j < (Adjust.movParts n).length) :
    ∃ sh, (sh = 0 ∨ sh = 16 ∨ sh = 32 ∨ sh = 48) ∧ (j = 0 ↔ sh = 0) ∧
      (Adjust.movParts n)[j] = (n / 2 ^ sh % 2 ^ 16, sh) ∧
      Adjust.movValue ((Adjust.movParts n).take j) = n % 2 ^ sh := by
  have he : Adjust.movParts n = (n % 2 ^ 16, 0) :: [16, 32, 48].flatMap (Adjust.movPart n) := by
    simp [Adjust.movParts, List.append_assoc]
  simp only [he] at hj ⊢
  rcases j with _ | j
  · exact ⟨0, by simp, by simp, by simp, by simp [Adjust.movValue, Nat.mod_one]⟩
  · simp only [List.length_cons] at hj
    obtain ⟨sh, hsh, h1, h2⟩ := movTail_getElem n [16, 32, 48] 16 (n % 2 ^ 16) rfl
      (fun i h => by
        simp only [List.length_cons, List.length_nil] at h
        rcases i with _ | _ | _ | i <;> first | rfl | omega) j (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
    refine ⟨sh, by omega, by omega, by simpa using h1, ?_⟩
    simp only [List.take_succ_cons, Adjust.movValue, List.foldr_cons] at h2 ⊢
    rw [← h2]; simp

theorem movValue_append (l₁ l₂ : List (Nat × Nat)) :
    Adjust.movValue (l₁ ++ l₂) = Adjust.movValue l₁ + Adjust.movValue l₂ := by
  induction l₁ with
  | nil => simp [Adjust.movValue]
  | cons x l ih => simp only [Adjust.movValue, List.cons_append, List.foldr_cons] at ih ⊢; omega

theorem movInto_length (r : XReg) (n : Nat) :
    (movInto r n).length = (Adjust.movParts n).length := by
  unfold movInto
  split
  · rename_i h; rw [h]; rfl
  · rename_i h; rw [h]; simp

/-- The value after the first `j + 1` instructions of `movInto r n`. -/
theorem movValue_take_succ {n j : Nat} (hj : j < (Adjust.movParts n).length) {sh : Nat}
    (hel : (Adjust.movParts n)[j] = (n / 2 ^ sh % 2 ^ 16, sh))
    (hval : Adjust.movValue ((Adjust.movParts n).take j) = n % 2 ^ sh) :
    Adjust.movValue ((Adjust.movParts n).take (j + 1)) = n % 2 ^ (sh + 16) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, movValue_append, hval, hel]
  simp only [Adjust.movValue, List.foldr_cons, List.foldr_nil, Nat.add_zero]
  exact mod_two_pow_add n sh

theorem ofInt_ofNat_halfword (v : Nat) :
    BitVec.ofInt 64 (Int64.ofNat v).toInt = BitVec.ofNat 64 v := by
  rw [ofInt_int64_toInt, Int64.toBitVec_ofNat']

section

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {k : Nat} {s : MachineData} {Rest : Mem 64 → Prop}

/-- **The `j`-th instruction of `movInto r n`**, after the first `j` left their value in `r`:
`r` then holds the first `j + 1`'s (`Adjust.movValue` of a prefix of `Adjust.movParts n`, which
for the whole is `n`). -/
theorem movInto_value_step {r : XReg} {n j : Nat} (hc : CodeAt p k (movInto r n))
    (hj : j < (movInto r n).length)
    (hv : 0 < j → (s.regs.getXReg r).toBitVec =
      .ofNat 64 (Adjust.movValue ((Adjust.movParts n).take j))) :
    StepTo R p (k + j) s { s with regs := (s.regs.setXReg r
      (.ofNat 64 (Adjust.movValue ((Adjust.movParts n).take (j + 1))))) } := by
  have hd := hc j hj
  have hj' : j < (Adjust.movParts n).length := by rwa [movInto_length] at hj
  obtain ⟨sh, hsh, hj0, hel, hval⟩ := movParts_getElem n j hj'
  rw [movValue_take_succ hj' hel hval]
  have he : Adjust.movParts n = (n % 2 ^ 16, 0) :: (Adjust.movParts n).tail := rfl
  rcases j with _ | j
  · obtain rfl : sh = 0 := hj0.mp rfl
    have hd' : p[k + 0]? = some (.instr ⟨.W64, .MOVZ (xz r) (.int64 (.ofNat (n % 2 ^ 16)))
        (movShift 0)⟩) := by
      simpa [movInto, Adjust.movParts, Emit.ins] using hd
    have h := step_at (R := R) (s := s) hd' fun _ _ _ => Interp.movz ..
    have hz : (BitVec.ofNat 64 (n % 2 ^ 16) &&& 0xFFFF#64) <<< 0 =
        BitVec.ofNat 64 (n % 2 ^ (0 + 16)) := by
      have := movk_value n 0
      simp only [Nat.pow_zero, Nat.mod_one, Nat.div_one] at this
      simpa using this
    simp only [xz, setRegOrZr_low_reg, ofInt_ofNat_halfword, movShift_toNat (Or.inl rfl : 0 = 0 ∨ _),
      BitVec.setWidth_eq] at h
    rw [hz] at h
    exact h
  · have hsh0 : sh ≠ 0 := fun h => absurd (hj0.mpr h) (by omega)
    have hv' := hv (by omega)
    rw [hval] at hv'
    have hd' : p[k + (j + 1)]? = some (.instr ⟨.W64, .MOVK (xz r)
        (.int64 (.ofNat (n / 2 ^ sh % 2 ^ 16))) (movShift sh)⟩) := by
      have h1 : (movInto r n)[j + 1] = Emit.ins (.MOVK (xz r)
          (.int64 (.ofNat ((Adjust.movParts n)[j + 1].1))) (movShift (Adjust.movParts n)[j + 1].2)) := by
        simp only [movInto, Adjust.movParts, List.getElem_cons_succ, List.getElem_map]
      rw [h1, hel] at hd
      simpa [Emit.ins] using hd
    have h := step_at (R := R) (s := s) hd' fun _ _ _ => Interp.movk ..
    have hsh' : sh = 16 ∨ sh = 32 ∨ sh = 48 := by omega
    simp only [xz, getRegOrZr_low_reg, setRegOrZr_low_reg, ofInt_ofNat_halfword,
      movShift_toNat (.inr hsh'), BitVec.setWidth_eq, hv'] at h
    rw [movk_value] at h
    exact h

end

/-! ## Chains of determined steps -/

/-- **`n` determined steps of straight-line code at index `i` of `W`, through `P`**: from a
state in `P k` at index `i + k`, for `k < n`, the instruction steps exactly to a state in
`P (k + 1)` at the next index. -/
def Steps [PACFunction] (R : SymbolResolver) (W : Code) [Layout W] (i n : Nat)
    (P : Nat → MachineData → Prop) : Prop :=
  ∀ k < n, ∀ s, P k s → ∃ s', StepTo R W (i + k) s s' ∧ P (k + 1) s'

section

variable [PACFunction] {R : SymbolResolver} {W : Code} [WellFormedLayout W] {i : Nat}

theorem Steps.congr {n : Nat} {P Q : Nat → MachineData → Prop} (hPQ : ∀ k ≤ n, P k = Q k)
    (h : Steps R W i n P) : Steps R W i n Q := fun k hk s hs => by
  rw [← hPQ k (by omega)] at hs
  obtain ⟨s', hst, hP⟩ := h k hk s hs
  exact ⟨s', hst, by rwa [← hPQ (k + 1) (by omega)]⟩

theorem Steps.append {n₁ n₂ : Nat} {P : Nat → MachineData → Prop} (h₁ : Steps R W i n₁ P)
    (h₂ : Steps R W (i + n₁) n₂ fun k => P (n₁ + k)) : Steps R W i (n₁ + n₂) P := by
  intro k hk s hs
  by_cases hlt : k < n₁
  · exact h₁ k hlt s hs
  · obtain ⟨s', hst, hP⟩ := h₂ (k - n₁) (by omega) s
      (by show P (n₁ + (k - n₁)) s; rwa [Nat.add_sub_cancel' (by omega)])
    refine ⟨s', ?_, ?_⟩
    · rwa [show i + n₁ + (k - n₁) = i + k by omega] at hst
    · rwa [show n₁ + (k - n₁ + 1) = k + 1 by omega] at hP

/-- **A raw prefix through a chain**, from a state in `P 0` at index `i`, of at most `n`
transitions, is at the index of its length, in `P` of it. -/
theorem Steps.reach_le {n : Nat} {P : Nat → MachineData → Prop} (h : Steps R W i n P)
    {x : MachineData} (h0 : P 0 x) {S : MachineState → Prop} :
    ∀ {tr u}, VerifiedAsm.Reach machine R W.toExecutable S
      ⟨x, W.toExecutable.addrOf i⟩ tr u → tr.length ≤ n →
      u.pc = W.toExecutable.addrOf (i + tr.length) ∧ P tr.length u.data := by
  intro tr u hr
  induction hr with
  | refl => exact fun _ => ⟨rfl, h0⟩
  | @step tr st st' ls _ _ hres ih =>
    intro hlen
    simp only [List.length_append, List.length_singleton] at hlen ⊢
    obtain ⟨hpc, hP⟩ := ih (by omega)
    obtain ⟨s', hst, hP'⟩ := h tr.length (by omega) st.data hP
    have he : st = ⟨st.data, W.toExecutable.addrOf (i + tr.length)⟩ := by rw [← hpc]
    rw [he] at hres
    have := step_next (M := machine) (P := (· = ⟨s', W.toExecutable.addrOf (i + tr.length + 1)⟩))
      hst hres
    subst this
    exact ⟨rfl, hP'⟩

/-- **A raw prefix through a chain to its end**: when every state at the end's address is a
stop, a raw prefix from a state in `P 0` at index `i` takes at most `n` transitions, and is at
the index of its length, in `P` of it. -/
theorem Steps.reach {n : Nat} {P : Nat → MachineData → Prop} (h : Steps R W i n P)
    {x : MachineData} (h0 : P 0 x) {S : MachineState → Prop}
    (hS : ∀ st : MachineState, st.pc = W.toExecutable.addrOf (i + n) → S st) :
    ∀ {tr u}, VerifiedAsm.Reach machine R W.toExecutable S
      ⟨x, W.toExecutable.addrOf i⟩ tr u →
      tr.length ≤ n ∧ u.pc = W.toExecutable.addrOf (i + tr.length) ∧ P tr.length u.data := by
  intro tr u hr
  have hle : tr.length ≤ n := by
    induction hr with
    | refl => exact Nat.zero_le _
    | @step tr st st' ls hr' hns _ ih =>
      simp only [List.length_append, List.length_singleton]
      rcases Nat.lt_or_eq_of_le ih with hlt | heq
      · exact hlt
      · exact absurd (hS st (by rw [(h.reach_le h0 hr' ih).1, heq])) hns
  exact ⟨hle, h.reach_le h0 hr hle⟩

end

/-! ## Chains through a ghost -/

/-- **A chain through a ghost**: `Steps` over the ops `os`, at each index `k` in `Inv` of the
ghost after the first `k` ops from `g₀` (`ap` an op's effect). -/
def GSteps [PACFunction] {γ ω : Type} (R : SymbolResolver) (W : Code) [Layout W] (i : Nat)
    (Inv : γ → MachineData → Prop) (ap : ω → γ → γ) (os : List ω) (g₀ : γ) : Prop :=
  Steps R W i os.length fun k => Inv ((os.take k).foldl (fun a o => ap o a) g₀)

section

variable [PACFunction] {γ ω : Type} {R : SymbolResolver} {W : Code} [WellFormedLayout W] {i : Nat}
  {Inv : γ → MachineData → Prop} {ap : ω → γ → γ}

theorem GSteps.nil (g₀ : γ) : GSteps R W i Inv ap [] g₀ := fun _ hk => absurd hk (by simp)

theorem GSteps.single {o : ω} {g₀ : γ}
    (h : ∀ s, Inv g₀ s → ∃ s', StepTo R W i s s' ∧ Inv (ap o g₀) s') :
    GSteps R W i Inv ap [o] g₀ := fun k hk s hs => by
  simp only [List.length_singleton, Nat.lt_one_iff] at hk
  subst hk
  simpa using h s (by simpa using hs)

theorem GSteps.append {os₁ os₂ : List ω} {g₀ : γ} (h₁ : GSteps R W i Inv ap os₁ g₀)
    (h₂ : GSteps R W (i + os₁.length) Inv ap os₂ (os₁.foldl (fun a o => ap o a) g₀)) :
    GSteps R W i Inv ap (os₁ ++ os₂) g₀ := by
  unfold GSteps at h₁ h₂ ⊢
  rw [List.length_append]
  refine Steps.append (h₁.congr fun k hk => ?_) (h₂.congr fun k _ => ?_)
  · rw [List.take_append_of_le_length hk]
  · rw [List.take_length_add_append, List.foldl_append]

theorem GSteps.cons {o : ω} {os : List ω} {g₀ : γ}
    (h : ∀ s, Inv g₀ s → ∃ s', StepTo R W i s s' ∧ Inv (ap o g₀) s')
    (h' : GSteps R W (i + 1) Inv ap os (ap o g₀)) : GSteps R W i Inv ap (o :: os) g₀ :=
  GSteps.append (os₁ := [o]) (GSteps.single h) h'

/-- **A chain through a ghost, op by op**: each op's step from the ghost before it. -/
theorem GSteps.of_getElem {os : List ω} {g₀ : γ}
    (h : ∀ j (hj : j < os.length), ∀ s, Inv ((os.take j).foldl (fun a o => ap o a) g₀) s →
      ∃ s', StepTo R W (i + j) s s' ∧ Inv (ap os[j] ((os.take j).foldl (fun a o => ap o a) g₀)) s') :
    GSteps R W i Inv ap os g₀ := fun j hj s hs => by
  obtain ⟨s', hst, hP⟩ := h j hj s hs
  refine ⟨s', hst, ?_⟩
  show Inv ((os.take (j + 1)).foldl (fun a o => ap o a) g₀) s'
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append]
  simpa using hP

theorem GSteps.congr {os os' : List ω} {g₀ : γ} (he : os = os') (h : GSteps R W i Inv ap os g₀) :
    GSteps R W i Inv ap os' g₀ := he ▸ h

end


/-! ## Chains along executed indices

The probe loop runs its four instructions after its head once per iteration, so the prologue's
chain is along the indices its run executes, not its directives'. `PGSteps` is `GSteps` with
each op's index given (`pcs`, relative to `i`, and `E` past the last): straight-line code is the
case `pcs = range n`, `E = n` (`GSteps.toPGSteps`). -/

/-- **A chain through a ghost along executed indices**: from a state in `Inv` of the ghost after
the first `k` ops, at index `i + pcs[k]`, the op's instruction steps exactly to a state in `Inv`
of the ghost after `k + 1`, at the next op's index (`i + E` after the last). -/
def PGSteps [PACFunction] {γ ω : Type} (R : SymbolResolver) (W : Code) [Layout W] (i : Nat)
    (Inv : γ → MachineData → Prop) (ap : ω → γ → γ) (os : List ω) (pcs : List Nat) (E : Nat)
    (g₀ : γ) : Prop :=
  pcs.length = os.length ∧ ∀ k < os.length, ∀ s,
    Inv ((os.take k).foldl (fun a o => ap o a) g₀) s → ∃ s',
      StepToAt R W (i + pcs.getD k E) (i + pcs.getD (k + 1) E) s s' ∧
        Inv ((os.take (k + 1)).foldl (fun a o => ap o a) g₀) s'

theorem getD_append_left {l₁ l₂ : List Nat} {k : Nat} (d d' : Nat) (h : k < l₁.length) :
    (l₁ ++ l₂).getD k d = l₁.getD k d' := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h, List.getElem?_eq_getElem h]

theorem getD_append_right (l₁ l₂ : List Nat) (k d : Nat) :
    (l₁ ++ l₂).getD (l₁.length + k) d = l₂.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem getD_past {l : List Nat} {k : Nat} (d : Nat) (h : l.length ≤ k) : l.getD k d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_range {n k : Nat} (h : k ≤ n) : (List.range n).getD k n = k := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · simp [List.getD_eq_getElem?_getD, List.getElem?_range h]
  · exact getD_past _ (by simp)

theorem getD_map_add (l : List Nat) (n k E : Nat) :
    (l.map (n + ·)).getD k (n + E) = n + l.getD k E := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> rfl

section

variable [PACFunction] {γ ω : Type} {R : SymbolResolver} {W : Code} [WellFormedLayout W] {i : Nat}
  {Inv : γ → MachineData → Prop} {ap : ω → γ → γ}

theorem PGSteps.nil (E : Nat) (g₀ : γ) : PGSteps R W i Inv ap [] [] E g₀ :=
  ⟨rfl, fun _ hk => absurd hk (by simp)⟩

/-- **One op**, at index `q`, its step to `E`. -/
theorem PGSteps.single {o : ω} {q E : Nat} {g₀ : γ}
    (h : ∀ s, Inv g₀ s → ∃ s', StepToAt R W (i + q) (i + E) s s' ∧ Inv (ap o g₀) s') :
    PGSteps R W i Inv ap [o] [q] E g₀ := by
  refine ⟨rfl, fun k hk s hs => ?_⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hk
  subst hk
  simpa using h s (by simpa using hs)

/-- **Straight-line code**: each op at the next index. -/
theorem GSteps.toPGSteps {os : List ω} {g₀ : γ} (h : GSteps R W i Inv ap os g₀) :
    PGSteps R W i Inv ap os (List.range os.length) os.length g₀ := by
  refine ⟨by simp, fun k hk s hs => ?_⟩
  obtain ⟨s', hst, hP⟩ := h k hk s hs
  refine ⟨s', ?_, hP⟩
  rw [getD_range (Nat.le_of_lt hk), getD_range hk]
  exact hst

/-- **One chain, then another at the same base**, starting where the first exits. -/
theorem PGSteps.app {os₁ os₂ : List ω} {p₁ p₂ : List Nat} {E₁ E : Nat} {g₀ : γ}
    (h₁ : PGSteps R W i Inv ap os₁ p₁ E₁ g₀)
    (h₂ : PGSteps R W i Inv ap os₂ p₂ E (os₁.foldl (fun a o => ap o a) g₀))
    (hj : p₂.getD 0 E = E₁) : PGSteps R W i Inv ap (os₁ ++ os₂) (p₁ ++ p₂) E g₀ := by
  obtain ⟨hl₁, h₁⟩ := h₁
  obtain ⟨hl₂, h₂⟩ := h₂
  refine ⟨by simp [hl₁, hl₂], fun k hk s hs => ?_⟩
  simp only [List.length_append] at hk
  by_cases hlt : k < os₁.length
  · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hs
    obtain ⟨s', hst, hP⟩ := h₁ k hlt s hs
    refine ⟨s', ?_, by rwa [List.take_append_of_le_length hlt]⟩
    rw [getD_append_left E E₁ (by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with h' | h'
    · rwa [getD_append_left E E₁ (by omega)]
    · have h'' : k + 1 = p₁.length := by omega
      rw [h'', getD_past (k := p₁.length) E₁ (Nat.le_refl _)] at hst
      rw [h'', ← Nat.add_zero p₁.length, getD_append_right, hj]
      exact hst
  · obtain ⟨k', rfl⟩ : ∃ k', k = os₁.length + k' := ⟨k - os₁.length, by omega⟩
    have hs' : Inv ((os₂.take k').foldl (fun a o => ap o a)
        (os₁.foldl (fun a o => ap o a) g₀)) s := by
      rwa [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
        List.foldl_append] at hs
    obtain ⟨s', hst, hP⟩ := h₂ k' (by omega) s hs'
    refine ⟨s', ?_, ?_⟩
    · rw [← hl₁, getD_append_right, show p₁.length + k' + 1 = p₁.length + (k' + 1) by omega,
        getD_append_right]
      exact hst
    · rwa [show os₁.length + k' + 1 = os₁.length + (k' + 1) by omega, List.take_append,
        List.take_of_length_le (by omega), Nat.add_sub_cancel_left, List.foldl_append]

/-- A chain at `i + n` is one at `i`, its indices `n` further. -/
theorem PGSteps.shift {os : List ω} {p : List Nat} {n E : Nat} {g₀ : γ}
    (h : PGSteps R W (i + n) Inv ap os p E g₀) :
    PGSteps R W i Inv ap os (p.map (n + ·)) (n + E) g₀ := by
  obtain ⟨hl, h⟩ := h
  refine ⟨by simp [hl], fun k hk s hs => ?_⟩
  obtain ⟨s', hst, hP⟩ := h k hk s hs
  refine ⟨s', ?_, hP⟩
  rw [getD_map_add, getD_map_add, ← Nat.add_assoc, ← Nat.add_assoc]
  exact hst

/-- **Consecutive code**: a chain over `n₁` directives, then one over the next `n₂`. -/
theorem PGSteps.seq {os₁ os₂ : List ω} {p₁ p₂ : List Nat} {n₁ n₂ : Nat} {g₀ : γ}
    (h₁ : PGSteps R W i Inv ap os₁ p₁ n₁ g₀)
    (h₂ : PGSteps R W (i + n₁) Inv ap os₂ p₂ n₂ (os₁.foldl (fun a o => ap o a) g₀))
    (h0 : p₂.getD 0 n₂ = 0) :
    PGSteps R W i Inv ap (os₁ ++ os₂) (p₁ ++ p₂.map (n₁ + ·)) (n₁ + n₂) g₀ :=
  h₁.app h₂.shift (by rw [getD_map_add, h0, Nat.add_zero])

/-- The exit at another index with the same address. -/
theorem PGSteps.exit_congr {os : List ω} {p : List Nat} {E E' : Nat} {g₀ : γ}
    (h : PGSteps R W i Inv ap os p E g₀)
    (he : W.toExecutable.addrOf (i + E) = W.toExecutable.addrOf (i + E')) :
    PGSteps R W i Inv ap os p E' g₀ := by
  obtain ⟨hl, h⟩ := h
  refine ⟨hl, fun k hk s hs => ?_⟩
  obtain ⟨s', hst, hP⟩ := h k hk s hs
  refine ⟨s', ?_, hP⟩
  have h1 : p.getD k E' = p.getD k E := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < p.length by omega)]
  rw [h1]
  by_cases hk' : k + 1 < p.length
  · have h2 : p.getD (k + 1) E' = p.getD (k + 1) E := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
    rwa [h2]
  · rw [getD_past (k := k + 1) E (by omega)] at hst
    rw [getD_past (k := k + 1) E' (by omega)]
    exact hst.congr he

theorem PGSteps.congr {os os' : List ω} {p : List Nat} {E : Nat} {g₀ : γ} (he : os = os')
    (h : PGSteps R W i Inv ap os p E g₀) : PGSteps R W i Inv ap os' p E g₀ := he ▸ h

/-- **A raw prefix through a chain**, from a state in `Inv g₀` at its first index, when every
state at its exit is a stop: at most `os.length` transitions, at the index of the op after its
length (its exit after all), in `Inv` of the ghost after that many ops. -/
theorem PGSteps.reach {os : List ω} {p : List Nat} {E : Nat} {g₀ : γ}
    (h : PGSteps R W i Inv ap os p E g₀) {x : MachineData} (h0 : Inv g₀ x)
    {S : MachineState → Prop}
    (hS : ∀ st : MachineState, st.pc = W.toExecutable.addrOf (i + E) → S st) :
    ∀ {tr u}, VerifiedAsm.Reach machine R W.toExecutable S
      ⟨x, W.toExecutable.addrOf (i + p.getD 0 E)⟩ tr u →
      tr.length ≤ os.length ∧ u.pc = W.toExecutable.addrOf (i + p.getD tr.length E) ∧
        Inv ((os.take tr.length).foldl (fun a o => ap o a) g₀) u.data := by
  obtain ⟨hl, h⟩ := h
  intro tr u hr
  induction hr with
  | refl => exact ⟨Nat.zero_le _, rfl, by simpa using h0⟩
  | @step tr st st' ls _ hns hres ih =>
    obtain ⟨hle, hpc, hP⟩ := ih
    simp only [List.length_append, List.length_singleton]
    have hlt : tr.length < os.length := by
      rcases Nat.lt_or_eq_of_le hle with h' | h'
      · exact h'
      · exact absurd (hS st (by rw [hpc, h', getD_past (k := os.length) E (by omega)])) hns
    obtain ⟨s', hst, hP'⟩ := h tr.length hlt st.data hP
    have he : st = ⟨st.data, W.toExecutable.addrOf (i + p.getD tr.length E)⟩ := by rw [← hpc]
    rw [he] at hres
    have := step_next (M := machine)
      (P := (· = ⟨s', W.toExecutable.addrOf (i + p.getD (tr.length + 1) E)⟩)) hst hres
    subst this
    exact ⟨hlt, rfl, hP'⟩

end

end AArch64Asm.Frame
