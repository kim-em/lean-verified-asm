/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Aligned
public import AArch64Asm.Step

/-!
# Stepping the frame code under `alignedStep`

Milestone 19, step 19.10: the stepping layer of the proofs of the frame contracts of
`AArch64Asm.Frame.Spec` (`EnterContract`, `LeaveContract`, `FunctionContract`, `CallRule`,
`FrameStartContract`). Every lemma here is about the code of `AArch64Asm.Frame.Code`, run by
`alignedStep` (Kraken's `step1` from states whose `sp` is 16-byte aligned).

**Runs at an index.** `ARun R p` is an aligned run of the program `p` linked against the resolver
`R`; with `R` empty (unlinked) it is the run a `FragmentSpec (alignedStep SymbolResolver.empty)`
speaks of (`fragmentSpec_of_run`). `CodeAt p k c` says the code `c` is
at index `k` of `p`, so a lemma about `c` serves a prologue on its own, the same prologue inside
a function, and an epilogue in the middle of a linked unit alike. Every lemma is in continuation
style: it reduces a run from `addrOf k` to a run from the state the code leaves at
`addrOf (k + c.length)`, so lemmas chain.

**One instruction** (`alignedStep_at`, from 19.1's `Step.step1_at` and the `Interp.*`
equations): its step from an aligned state is an aligned step. Then, for the frame's builders:
* the record: `stp x29, x30, [sp, #-n]!` (`push_run`) and `ldp x29, x30, [sp], #n` (`pop_run`);
* the saves: `stp`/`str` and `ldp`/`ldr` at `[sp, …]`, any offset and index (`stp_sp_run`,
  `str_sp_run`, `ldp_sp_run`, `ldr_sp_run`), with the owned bytes framed off (`Owned`) before a
  store and the stored cell (`Cell`) after it; `str_run`, a store of any width from any base
  (`str w`, as `va_start` uses);
* `add`/`sub` by a 12-bit immediate, either shift (`addImm_run`, `subImm_run`), and by
  any register with `uxtx` (`addUxtx_run`, `subUxtx_run`; at `x16`, `addX16_run`, `subX16_run`);
* `movInto_run`: the `movz`/`movk` sequence of `Frame.movInto r n` puts `n` modulo `2^64` in
  `r`, for any `n` (each `movk` inserts the next halfword, `movk_value`);
* `sub sp`/`add sp` by an `Adjust` in each class (`subSp_run`, `addSp_run`, `allocProg_run`,
  `deallocProg_run`), stated with `RegsOut`, which determines the state: `sp` moved by the
  amount, `x16` the amount in the register class (`Adjust.xregs`), nothing else changed;
* `add x29, sp, #0` (`setFp_run`) and `add sp, x29, #0` (`fromFp_run`);
* `and sp, x16, #-2^k` (`andSp_run`), with the align-down lemma `and_neg_pow`, and the whole
  realignment `x16 := sp − A_b; and sp, x16, #-2^k` (`realignProg_run`).

**Program structure.** `concat_prog` (and `concat_clobbers`, in `AArch64Asm.Frame.Code`): `Frame.concat` is `++`.
`enterProg_eq`, `leaveProg_eq_nil`/`leaveProg_eq_snoc`, `epilogueFrag_prog`: the prologue is the
first step's code, the saves, the general-purpose save area and the other steps' code; the
epilogue the steps' code with the reloads before the last, then `ret`. `storesProg_cons₂`,
`reloadsProg_cons₂` (and `_nil`, `_one`): the stores and the reloads by `pairs`. `frameSafe`:
every directive of the frame code (`enter`, `leave`, `epilogue`) uses no label, has no
relocation modifier and is not a call, so the frame code is label-closed (`enter_closed`, …),
resolver-free (`enter_resolverFree`, …) and call-free (`enter_noCalls`, …).
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Std.ExtHashMap
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

/-! ## Aligned runs at an index -/

section

variable [PACFunction]

/-- An aligned run of `p` linked against `R`. -/
abbrev ARun (R : SymbolResolver) (p : Kraken.AArch64.Program) [Layout p] :=
  Eventually (alignedStep R p.toExecutable)

/-- **A `FragmentSpec` from runs**: the aligned runs of the unlinked `p` (`SymbolResolver.empty`),
from the start to the end. -/
theorem fragmentSpec_of_run {p : Kraken.AArch64.Program} [WellFormedLayout p]
    {pre : MachineData → Prop} {post : MachineData → MachineData → Prop}
    (h : ∀ s, pre s → ARun SymbolResolver.empty p
      (fun st => st.pc = p.toExecutable.addrOf p.length ∧ post s st.data)
      ⟨s, p.toExecutable.addrOf 0⟩) :
    Kraken.FragmentSpec (alignedStep SymbolResolver.empty) p pre post := by
  intro s hs
  have := h s hs
  simp only [ARun, Kraken.Executable.addrOf_zero] at this
  exact this

end

/-- The code `c` is at index `k` of `p`. -/
def CodeAt (p : Kraken.AArch64.Program) (k : Nat) (c : Code) : Prop :=
  ∀ i (h : i < c.length), p[k + i]? = some c[i]

namespace CodeAt

variable {p : Kraken.AArch64.Program} {k : Nat}

theorem refl (c : Code) : CodeAt c 0 c := fun i h => by simp [h]

theorem nil : CodeAt p k [] := fun _ h => absurd h (Nat.not_lt_zero _)

theorem append {c₁ c₂ : Code} : CodeAt p k (c₁ ++ c₂) ↔
    CodeAt p k c₁ ∧ CodeAt p (k + c₁.length) c₂ := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at this
    · have := h (c₁.length + i) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      simpa [Nat.add_assoc] using this
  · rintro ⟨h₁, h₂⟩ i hi
    by_cases hlt : i < c₁.length
    · rw [List.getElem_append_left hlt]; exact h₁ i hlt
    · rw [List.getElem_append_right (by omega)]
      have := h₂ (i - c₁.length) (by simp at hi; omega)
      rwa [show k + c₁.length + (i - c₁.length) = k + i by omega] at this

theorem left {c₁ c₂ : Code} (h : CodeAt p k (c₁ ++ c₂)) : CodeAt p k c₁ := (append.1 h).1

theorem right {c₁ c₂ : Code} (h : CodeAt p k (c₁ ++ c₂)) : CodeAt p (k + c₁.length) c₂ :=
  (append.1 h).2

theorem cons {d : Directive} {c : Code} : CodeAt p k (d :: c) ↔
    p[k]? = some d ∧ CodeAt p (k + 1) c := by
  rw [show d :: c = [d] ++ c from rfl, append]
  refine and_congr ⟨fun h => h 0 (by simp), fun h i hi => ?_⟩ Iff.rfl
  simp only [List.length_singleton, Nat.lt_one_iff] at hi
  subst hi
  simpa using h

theorem head {d : Directive} {c : Code} (h : CodeAt p k (d :: c)) : p[k]? = some d :=
  (cons.1 h).1

theorem tail {d : Directive} {c : Code} (h : CodeAt p k (d :: c)) : CodeAt p (k + 1) c :=
  (cons.1 h).2

/-- `c` in the middle of `pre ++ (c ++ post)`. -/
theorem mid (pre c post : Code) : CodeAt (pre ++ (c ++ post)) pre.length c := fun i h => by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left h]
  simp [h]

end CodeAt

/-! ## One instruction -/

section

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {k : Nat}
  {post : MachineState → Prop} {s : MachineData}

/-- **An aligned step at an instruction**: from an aligned state, the instruction at `k` taking
`s` to `s'` (for every continuation, `Interp.*`) is an aligned step to the next directive. -/
theorem alignedStep_at {i : Instr} (hk : p[k]? = some (.instr i)) (ha : SpAligned s)
    {s' : MachineData}
    (hd : ∀ (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
      (P : MachineState → Prop),
      (@Directive.interp p.toExecutable.labels _ R (.instr i) s (Step.range p k) next jmp).All P =
        (next s').All P)
    (h : ARun R p post ⟨s', p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  .step _ (· = ⟨s', p.toExecutable.addrOf (k + 1)⟩)
    ⟨ha, by rw [Step.step1_at R hk, hd]; rfl⟩ (fun _ h' => h' ▸ h)

end

/-! ## Values and addresses -/

theorem toBitVec_ofInt_nat (n : Nat) : (Int64.ofInt (n : Int)).toBitVec = BitVec.ofNat 64 n := by
  simp

theorem toBitVec_ofInt_neg (n : Nat) :
    (Int64.ofInt (-(n : Int))).toBitVec = -BitVec.ofNat 64 n := by
  rw [Int64.toBitVec_ofInt, BitVec.ofInt_neg, BitVec.ofInt_natCast]

/-- The 8 bytes of a cell, loaded. -/
theorem load_cell (v : UInt64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 v.toBitVec.toInt)) = v.toBitVec :=
  BitVec.ofInt_ofBytes_toBytes 64 8 rfl v.toBitVec

@[simp] theorem setRegOrSp64_sp (regs : Reg64s) (v : BitVec 64) :
    regs.setRegOrSp64 .SP v = { regs with SP := UInt64.ofBitVec v } := rfl

@[simp] theorem getXReg_withSp (rs : Reg64s) (v : UInt64) (r : XReg) :
    ({ rs with SP := v } : Reg64s).getXReg r = rs.getXReg r := by
  cases r <;> rfl

@[simp] theorem getXReg_setXReg (rs : Reg64s) (r r' : XReg) (v : BitVec 64) :
    (rs.setXReg r v).getXReg r' = if r' = r then UInt64.ofBitVec v else rs.getXReg r' := by
  split
  · subst_vars; exact getXReg_setXReg_self rs _ v
  · exact getXReg_setXReg_ne rs v ‹_›

@[simp] theorem SP_setXReg' (rs : Reg64s) (r : XReg) (v : BitVec 64) :
    (rs.setXReg r v).SP = rs.SP := SP_setXReg rs r v

/-- A 12-bit immediate, shifted by 12 or not, as the value `add`/`sub` adds. -/
theorem immValue_imm12 {n : Nat} (hn : n < 2 ^ 12) (hi : Bool) :
    immValue .W64 (Int64.ofNat n) (if hi then .S12 else .S0) =
      BitVec.ofNat 64 (if hi then n * 2 ^ 12 else n) := by
  have ht : (Int64.ofNat n).toInt = n := Int64.toInt_ofNat_of_lt (by omega)
  cases hi
  · simp only [Bool.false_eq_true, ↓reduceIte, immValue, ht, BitVec.ofInt_natCast]
  · simp only [↓reduceIte, immValue, ht]
    rw [Int.shiftLeft_eq, show ((n : Int) * 2 ^ 12) = ((n * 2 ^ 12 : Nat) : Int) by simp,
      BitVec.ofInt_natCast]

/-! ## One instruction of the frame code -/

section

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {k : Nat}
  {post : MachineState → Prop} {s : MachineData} {Rest : Mem 64 → Prop}

/-- `stp a, b, [sp, …]` (offset, pre- or post-index) over two owned cells: the cells then hold
`a` and `b`. -/
theorem stp_sp_run {a b : XReg} {c : Int64} {i : Option Index}
    (hk : p[k]? = some (.instr ⟨.W64, .STP (xz a) (xz b) ⟨spReg, .imm ⟨.int64 c, i⟩⟩⟩))
    (ha : SpAligned s)
    (hm : s.dmem =⋆ Owned 8 (immAddr s.regs .SP c i) ⋆ Owned 8 (immAddr s.regs .SP c i + 8) ⋆
      Rest)
    (h : ∀ m, (m =⋆ Cell (s.regs.getXReg a) (immAddr s.regs .SP c i) ⋆
        Cell (s.regs.getXReg b) (immAddr s.regs .SP c i + 8) ⋆ Rest) →
      ARun R p post ⟨{ s with regs := immWb s.regs .SP c i, dmem := m },
        p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  rw [sep_assoc] at hm
  obtain ⟨bs, hl, hm⟩ := Owned.elim hm
  rw [sep_comm_l] at hm
  obtain ⟨bs₂, hl₂, hm⟩ := Owned.elim hm
  rw [sep_comm_l, ← sep_assoc] at hm
  refine alignedStep_at hk ha
    (fun _ _ _ => Interp.stp (b := .SP) (w := .W64) (bs := bs) (bs₂ := bs₂) (xz a) (xz b) i
      (fun _ => ha) hm hl hl₂) (h _ ?_)
  have := Interp.storeInt_sep₂ (n := 8) hm hl hl₂ ((s.regs.getRegOrZr (xz a)).toInt)
    ((s.regs.getRegOrZr (xz b)).toInt)
  simpa [Cell, xz, BitVec.setWidth_eq] using this

/-- `ldp a, b, [sp, …]` (offset, pre- or post-index) of two cells: after the base's writeback,
`a` gets the first cell's value and then `b` the second's (so for `a = b` the second value
wins), memory is unchanged. -/
theorem ldp_sp_run {a b : XReg} {c : Int64} {i : Option Index} {va vb : UInt64}
    (hk : p[k]? = some (.instr ⟨.W64, .LDP (xz a) (xz b) ⟨spReg, .imm ⟨.int64 c, i⟩⟩⟩))
    (ha : SpAligned s)
    (hm : s.dmem =⋆ Cell va (immAddr s.regs .SP c i) ⋆ Cell vb (immAddr s.regs .SP c i + 8) ⋆
      Rest)
    (h : ARun R p post ⟨{ s with
        regs := ((immWb s.regs .SP c i).setXReg a va.toBitVec).setXReg b vb.toBitVec },
        p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine alignedStep_at hk ha
    (fun _ _ _ => Interp.ldp (b := .SP) (w := .W64) (xz a) (xz b) i (fun _ => ha) hm
      (Int.toBytes_length _ _) (Int.toBytes_length _ _)) ?_
  simpa [xz, load_cell] using h

/-- `str a, [sp, #off]` over an owned cell. -/
theorem str_sp_run {a : XReg} {c : Int64} {i : Option Index}
    (hk : p[k]? = some (.instr ⟨.W64, .STR (xz a) ⟨spReg, .imm ⟨.int64 c, i⟩⟩⟩))
    (ha : SpAligned s)
    (hm : s.dmem =⋆ Owned 8 (immAddr s.regs .SP c i) ⋆ Rest)
    (h : ∀ m, (m =⋆ Cell (s.regs.getXReg a) (immAddr s.regs .SP c i) ⋆ Rest) →
      ARun R p post ⟨{ s with regs := immWb s.regs .SP c i, dmem := m },
        p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  obtain ⟨bs, hl, hm⟩ := Owned.elim hm
  refine alignedStep_at hk ha
    (fun _ _ _ => Interp.str (b := .SP) (w := .W64) (bs := bs) (xz a) i (fun _ => ha) hm hl)
    (h _ ?_)
  have := Mem.storeInt_sep _ 8 bs _ s.dmem ⟨hm, hl⟩ ((s.regs.getRegOrZr (xz a)).toInt)
  simpa [Cell, xz, BitVec.setWidth_eq] using this

/-- `ldr a, [sp, #off]` of a cell. -/
theorem ldr_sp_run {a : XReg} {c : Int64} {i : Option Index} {va : UInt64}
    (hk : p[k]? = some (.instr ⟨.W64, .LDR (xz a) (.addr ⟨spReg, .imm ⟨.int64 c, i⟩⟩)⟩))
    (ha : SpAligned s)
    (hm : s.dmem =⋆ Cell va (immAddr s.regs .SP c i) ⋆ Rest)
    (h : ARun R p post ⟨{ s with regs := (immWb s.regs .SP c i).setXReg a va.toBitVec },
      p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine alignedStep_at hk ha
    (fun _ _ _ => Interp.ldr (b := .SP) (w := .W64) (xz a) i (fun _ => ha) hm
      (Int.toBytes_length _ _)) ?_
  simpa [xz, load_cell] using h

/-- `str` of any width (`str x`, `str w`, `wzr` included) at `[b, #off]` (offset, pre- or
post-index) for any base `b`, over owned bytes: they then hold the register's low bytes. The
`va_list` stores of `va_start` are of this form. -/
theorem str_run {w : RegWidth} {src : RegOrZr w} {b : XRegOrSp} {c : Int64} {i : Option Index}
    (hk : p[k]? = some (.instr ⟨w, .STR src ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩⟩))
    (ha : SpAligned s)
    (hm : s.dmem =⋆ Owned w.bytes (immAddr s.regs b c i) ⋆ Rest)
    (h : ∀ m, (m =⋆ Eq ((Int.toBytes w.bytes (s.regs.getRegOrZr src).toInt).At
        (immAddr s.regs b c i)) ⋆ Rest) →
      ARun R p post ⟨{ s with regs := immWb s.regs b c i, dmem := m },
        p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  obtain ⟨bs, hl, hm⟩ := Owned.elim hm
  exact alignedStep_at hk ha
    (fun _ _ _ => Interp.str (b := b) (w := w) (bs := bs) src i (fun _ => ha) hm hl)
    (h _ (Mem.storeInt_sep _ _ bs _ s.dmem ⟨hm, hl⟩ _))

/-- `add d, s, #n` (with `lsl #12` when `hi`) on `sp` or a register. -/
theorem addImm_run {d src : RegOrSp .W64} {n : Nat} {hi : Bool} (hn : n < 2 ^ 12)
    (hk : p[k]? = some (addImm d src n hi)) (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with regs := s.regs.setRegOrSp d (s.regs.getRegOrSp src +
      BitVec.ofNat 64 (if hi then n * 2 ^ 12 else n)) }, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  alignedStep_at hk ha (fun _ _ _ => Interp.add_imm ..) (by rw [immValue_imm12 hn]; exact h)

/-- `sub d, s, #n` (with `lsl #12` when `hi`). -/
theorem subImm_run {d src : RegOrSp .W64} {n : Nat} {hi : Bool} (hn : n < 2 ^ 12)
    (hk : p[k]? = some (subImm d src n hi)) (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with regs := s.regs.setRegOrSp d (s.regs.getRegOrSp src -
      BitVec.ofNat 64 (if hi then n * 2 ^ 12 else n)) }, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  alignedStep_at hk ha (fun _ _ _ => Interp.sub_imm ..) (by rw [immValue_imm12 hn]; exact h)

omit [PACFunction] in
theorem apply_extend_uxtx (v : BitVec 64) :
    BitVec.ofInt 64 (v.apply_extend ⟨.UXTX, .E0⟩) = v := by
  simp [BitVec.apply_extend, BitVec.unsigned]

/-- `add d, s, m, uxtx`, for any register `m` (`Varargs.addrInto`'s `add r, base, r, uxtx`). -/
theorem addUxtx_run {d src : RegOrSp .W64} {m : XReg}
    (hk : p[k]? = some (.instr ⟨.W64, .ADD_e d src
      (.ext { reg := ⟨.W64, xz m⟩, ext := { type := .UXTX, amount := .E0 } })⟩))
    (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with regs := s.regs.setRegOrSp d (s.regs.getRegOrSp src +
      (s.regs.getXReg m).toBitVec) }, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  alignedStep_at hk ha (fun _ _ _ => Interp.add_ext ..)
    (by simp only [apply_extend_uxtx]; exact h)

/-- `sub d, s, m, uxtx`, for any register `m`. -/
theorem subUxtx_run {d src : RegOrSp .W64} {m : XReg}
    (hk : p[k]? = some (.instr ⟨.W64, .SUB_e d src
      (.ext { reg := ⟨.W64, xz m⟩, ext := { type := .UXTX, amount := .E0 } })⟩))
    (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with regs := s.regs.setRegOrSp d (s.regs.getRegOrSp src -
      (s.regs.getXReg m).toBitVec) }, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  alignedStep_at hk ha (fun _ _ _ => Interp.sub_ext ..)
    (by simp only [apply_extend_uxtx]; exact h)

/-- `add d, s, x16, uxtx` (`addUxtx_run` at `x16`). -/
theorem addX16_run {d src : RegOrSp .W64}
    (hk : p[k]? = some (.instr ⟨.W64, .ADD_e d src x16uxtx⟩)) (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with regs := s.regs.setRegOrSp d (s.regs.getRegOrSp src +
      (s.regs.getXReg .X16).toBitVec) }, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  addUxtx_run (m := .X16) hk ha h

/-- `sub d, s, x16, uxtx` (`subUxtx_run` at `x16`). -/
theorem subX16_run {d src : RegOrSp .W64}
    (hk : p[k]? = some (.instr ⟨.W64, .SUB_e d src x16uxtx⟩)) (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with regs := s.regs.setRegOrSp d (s.regs.getRegOrSp src -
      (s.regs.getXReg .X16).toBitVec) }, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  subUxtx_run (m := .X16) hk ha h

end

/-! ## Bit lemmas: `movk` and the realignment mask -/

/-- **`movk` of a halfword**: inserting the halfword of `n` at bit `s` into the low `s` bits of
`n` gives its low `s + 16` bits. -/
theorem movk_value (n s : Nat) :
    (BitVec.ofNat 64 (n % 2 ^ s) &&& ~~~(0xFFFF#64 <<< s)) |||
      ((BitVec.ofNat 64 (n / 2 ^ s % 2 ^ 16) &&& 0xFFFF#64) <<< s) =
      BitVec.ofNat 64 (n % 2 ^ (s + 16)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : (0xFFFF#64) = BitVec.ofNat 64 (2 ^ 16 - 1) := rfl
  simp only [h1, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one, hi]
  by_cases h2 : i < s
  · simp [h2]; omega
  · by_cases h3 : i < s + 16
    · simp [h2, h3, show i - s < 16 by omega, show i - s + s = i by omega,
        show i - s < 64 by omega]
    · simp [h2, h3, show ¬ i - s < 16 by omega]

/-- **The align-down mask**: `x &&& -2^k` is `x` rounded down to a multiple of `2^k`. -/
theorem and_neg_pow (x : BitVec 64) {k : Nat} (hk : k < 64) :
    (x &&& -(BitVec.ofNat 64 (2 ^ k))).toNat = alignDown x.toNat (2 ^ k) := by
  unfold alignDown
  have hn : -(BitVec.ofNat 64 (2 ^ k)) = ~~~(BitVec.ofNat 64 (2 ^ k - 1)) := by
    apply BitVec.eq_of_toNat_eq
    have : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    simp [BitVec.toNat_neg, BitVec.toNat_not]
    omega
  have hsplit : x = (x &&& BitVec.ofNat 64 (2 ^ k - 1)) +
      (x &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1))) := by
    rw [BitVec.add_eq_or_of_and_eq_zero, ← BitVec.and_or_distrib_left, BitVec.or_not_self,
      BitVec.and_allOnes]
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
    cases (BitVec.ofNat 64 (2 ^ k - 1))[i] <;> simp
  have hm : (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt, Nat.and_two_pow_sub_one_eq_mod]
    have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [hn]
  have := congrArg BitVec.toNat hsplit
  rw [BitVec.toNat_add, hm] at this
  have hlt := x.isLt
  have h2 := Nat.mod_le x.toNat (2 ^ k)
  have h3 := (x &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1))).isLt
  omega

/-- The mask operand of `and sp, x16, #-2^k`, as Kraken reads it. -/
theorem ofInt_neg_pow (k : Nat) :
    BitVec.ofInt 64 (-(Int64.ofNat (2 ^ k))).toInt = -(BitVec.ofNat 64 (2 ^ k)) := by
  rw [ofInt_int64_toInt, Int64.toBitVec_neg, Int64.toBitVec_ofNat']

theorem movShift_toNat {s : Nat} (h : s = 0 ∨ s = 16 ∨ s = 32 ∨ s = 48) :
    (movShift s).toNat = s := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- Subtracting a multiple of 16 keeps a 16-byte aligned value aligned. -/
theorem aligned_sub {x : BitVec 64} {n : Nat} (hx : x.toNat % 16 = 0) (hn : n % 16 = 0) :
    (x - BitVec.ofNat 64 n).toNat % 16 = 0 := by
  have := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- Adding a multiple of 16 keeps a 16-byte aligned value aligned. -/
theorem aligned_add {x : BitVec 64} {n : Nat} (hx : x.toNat % 16 = 0) (hn : n % 16 = 0) :
    (x + BitVec.ofNat 64 n).toNat % 16 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-! ## `movz`/`movk`: `movInto` -/

section

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {k : Nat}
  {post : MachineState → Prop} {s : MachineData}

/-- The `movk` of the halfword of `n` at `sh` (16, 32 or 48), if it is not zero, after the low
`sh` bits of `n` are in `r`: then its low `sh + 16` bits are. -/
theorem movPart_run {r : XReg} {n sh : Nat} (hsh : sh = 16 ∨ sh = 32 ∨ sh = 48)
    (hc : CodeAt p k ((Adjust.movPart n sh).map fun (v, s) =>
      Emit.ins (.MOVK (xz r) (.int64 (.ofNat v)) (movShift s))))
    (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with regs := s.regs.setXReg r (.ofNat 64 (n % 2 ^ (sh + 16))) },
      p.toExecutable.addrOf (k + (Adjust.movPart n sh).length)⟩) :
    ARun R p post ⟨{ s with regs := s.regs.setXReg r (.ofNat 64 (n % 2 ^ sh)) },
      p.toExecutable.addrOf k⟩ := by
  have ha' : SpAligned { s with regs := s.regs.setXReg r (.ofNat 64 (n % 2 ^ sh)) } := by
    simpa [SpAligned, SP_setXReg] using ha
  by_cases hz : n / 2 ^ sh % 2 ^ 16 = 0
  · simp only [Adjust.movPart, hz, ↓reduceIte, List.length_nil, Nat.add_zero] at h
    have : n % 2 ^ (sh + 16) = n % 2 ^ sh := by
      rcases hsh with rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceAdd] at hz ⊢ <;> omega
    rw [this] at h
    exact h
  · simp only [Adjust.movPart, hz, ↓reduceIte, List.map_cons, List.map_nil,
      List.length_singleton] at hc h
    refine alignedStep_at (CodeAt.head hc) ha' (fun _ _ _ => Interp.movk ..) ?_
    have hv : BitVec.ofInt 64 (Int64.ofNat (n / 2 ^ sh % 2 ^ 16)).toInt =
        BitVec.ofNat 64 (n / 2 ^ sh % 2 ^ 16) := by
      rw [ofInt_int64_toInt, Int64.toBitVec_ofNat']
    simp only [xz, getRegOrZr_low_reg, setRegOrZr_low_reg, getXReg_setXReg_self,
      setXReg_overwrite, hv, movShift_toNat (.inr hsh), UInt64.toBitVec_ofBitVec,
      BitVec.setWidth_eq]
    show ARun R p post ⟨{ s with regs := (s.regs.setXReg r
      ((BitVec.ofNat 64 (n % 2 ^ sh) &&& ~~~(0xFFFF#64 <<< sh)) |||
        ((BitVec.ofNat 64 (n / 2 ^ sh % 2 ^ 16) &&& 0xFFFF#64) <<< sh))) }, _⟩
    rw [movk_value]
    exact h

/-- **`movInto r n`** (`movz` and the `movk`s of `Adjust.movParts n`) puts `n` modulo `2^64`
into `r` (`movInto` emits `n`'s low four halfwords), and changes nothing else. -/
theorem movInto_run {r : XReg} {n : Nat} (hc : CodeAt p k (movInto r n))
    (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with regs := s.regs.setXReg r (.ofNat 64 n) },
      p.toExecutable.addrOf (k + (movInto r n).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  unfold movInto Adjust.movParts at hc h
  simp only [List.map_append, List.length_cons, List.length_append, List.length_map] at hc h
  have hc1 := CodeAt.tail hc
  refine alignedStep_at (CodeAt.head hc) ha (fun _ _ _ => Interp.movz ..) ?_
  have hv : BitVec.ofInt 64 (Int64.ofNat (n % 2 ^ 16)).toInt = BitVec.ofNat 64 (n % 2 ^ 16) := by
    rw [ofInt_int64_toInt, Int64.toBitVec_ofNat']
  have hz : (BitVec.ofNat 64 (n % 2 ^ 16) &&& 0xFFFF#64) <<< 0 = BitVec.ofNat 64 (n % 2 ^ (0 + 16)) := by
    have := movk_value n 0
    simp only [Nat.pow_zero, Nat.mod_one, Nat.div_one] at this
    simpa using this
  simp only [xz, setRegOrZr_low_reg, hv, movShift_toNat (Or.inl rfl : 0 = 0 ∨ _),
    BitVec.setWidth_eq]
  show ARun R p post ⟨{ s with regs := (s.regs.setXReg r
    ((BitVec.ofNat 64 (n % 2 ^ 16) &&& 0xFFFF#64) <<< 0)) }, _⟩
  rw [hz]
  refine movPart_run (.inl rfl) (CodeAt.left (CodeAt.left hc1)) ha ?_
  have hc2 := CodeAt.right (CodeAt.left hc1)
  simp only [List.length_map] at hc2
  refine movPart_run (.inr (.inl rfl)) hc2 ha ?_
  have hc3 := CodeAt.right hc1
  simp only [List.length_append, List.length_map] at hc3
  refine movPart_run (.inr (.inr rfl)) (by simpa [Nat.add_assoc] using hc3) ha ?_
  rw [show BitVec.ofNat 64 (n % 2 ^ (48 + 16)) = BitVec.ofNat 64 n from
    BitVec.eq_of_toNat_eq (by simp)]
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

end

/-! ## The frame's steps -/

/-- **The state after code that writes only registers**: `s'` has the memory, the flags, the system
registers and the exclusive monitor of `s`, `sp = sp'`, and every general-purpose register `r` the
value `x r`. This determines `s'`: the steps of the prologue and the epilogue other than the
record's are stated with it, so the contracts read each register off directly. -/
def RegsOut (s : MachineData) (sp' : BitVec 64) (x : XReg → UInt64) (s' : MachineData) : Prop :=
  memory s' = memory s ∧ s'.status = s.status ∧ s'.pauth = s.pauth ∧ s'.tpidrEL0 = s.tpidrEL0 ∧
    s'.excl = s.excl ∧ s'.regs.SP.toBitVec = sp' ∧ ∀ r, s'.regs.getXReg r = x r

theorem RegsOut.of_regs {s : MachineData} {rs : Reg64s} {sp' : BitVec 64} {x : XReg → UInt64}
    (hsp : rs.SP.toBitVec = sp') (hx : ∀ r, rs.getXReg r = x r) :
    RegsOut s sp' x { s with regs := rs } :=
  ⟨rfl, rfl, rfl, rfl, rfl, hsp, hx⟩

theorem RegsOut.aligned {s s' : MachineData} {sp' : BitVec 64} {x : XReg → UInt64}
    (h : RegsOut s sp' x s') (ha : sp'.toNat % 16 = 0) : SpAligned s' := by
  show s'.regs.SP.toBitVec.toNat % 16 = 0
  rw [h.2.2.2.2.2.1]; exact ha

/-- The general-purpose registers after an adjustment's code from `rs`: `x16` holds the amount in
the register class, every other register is unchanged. -/
def Adjust.xregs (a : Adjust) (rs : Reg64s) (r : XReg) : UInt64 :=
  match a with
  | .reg n => if r = .X16 then .ofBitVec (.ofNat 64 n) else rs.getXReg r
  | _ => rs.getXReg r

theorem Adjust.xregs_ne {a : Adjust} {rs : Reg64s} {r : XReg} (h : r ≠ .X16) :
    a.xregs rs r = rs.getXReg r := by
  cases a <;> simp [xregs, h]

section

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {k : Nat}
  {post : MachineState → Prop} {s : MachineData}

/-- **`sub sp, sp, …`** by an encodable adjustment `a` (`subSp a`: nothing, one 12-bit
immediate, a shifted immediate and a second one, or `movz`/`movk x16` and `sub sp, sp, x16,
uxtx`): `sp` down by `a`'s amount, `x16` the amount in the register class. Only the first state
need be aligned: a shifted immediate moves `sp` by a multiple of `2^12` first. -/
theorem subSp_run {a : Adjust} (henc : a.Encodable)
    (hc : CodeAt p k (subSp a)) (ha : SpAligned s)
    (h : ∀ s', RegsOut s (s.regs.SP.toBitVec - .ofNat 64 a.pieces.sum) (a.xregs s.regs) s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (subSp a).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases a with
  | none =>
    have := h s ⟨rfl, rfl, rfl, rfl, rfl, by simp [Adjust.pieces], fun _ => rfl⟩
    simpa [subSp] using this
  | imm n =>
    refine subImm_run (d := spReg) (src := spReg) (hi := false) henc (CodeAt.head hc) ha ?_
    exact h _ (RegsOut.of_regs (by simp [spReg, Adjust.pieces]) (fun r => by simp [Adjust.xregs, spReg]))
  | shifted hi lo =>
    obtain ⟨-, hhi, hlo⟩ := henc
    refine subImm_run (d := spReg) (src := spReg) (hi := true) hhi (CodeAt.head hc) ha ?_
    by_cases hz : lo = 0
    · subst hz
      exact h _ (RegsOut.of_regs (by simp [spReg, Adjust.pieces]) (fun r => by simp [Adjust.xregs, spReg]))
    · have hc' := CodeAt.tail hc
      simp only [hz, ↓reduceIte] at hc'
      refine subImm_run (d := spReg) (src := spReg) (hi := false) hlo (CodeAt.head hc') ?_ ?_
      · show (_ : BitVec 64).toNat % 16 = 0
        simp only [spReg, setRegOrSp_low_sp, getRegOrSp_low_sp, BitVec.setWidth_eq,
          UInt64.toBitVec_ofBitVec, ↓reduceIte]
        exact aligned_sub ha (by omega)
      · have := h _ (RegsOut.of_regs (rs := { s.regs with SP := (UInt64.ofBitVec
          (s.regs.SP.toBitVec - .ofNat 64 (hi * 2 ^ 12) - .ofNat 64 lo)) })
          (by simp only [Adjust.pieces, hz, ↓reduceIte,
              List.sum_cons, List.sum_nil, Nat.add_zero, BitVec.sub_sub, BitVec.ofNat_add])
          (fun r => by simp [Adjust.xregs]))
        simpa [spReg, subSp, hz] using this
  | reg n =>
    unfold subSp at hc h
    refine movInto_run (CodeAt.left hc) ha ?_
    refine subX16_run (d := spReg) (src := spReg) (CodeAt.head (CodeAt.right hc))
      (by simpa [SpAligned, SP_setXReg] using ha) ?_
    have := h _ (RegsOut.of_regs (rs := { s.regs.setXReg .X16 (.ofNat 64 n) with SP := (UInt64.ofBitVec
        (s.regs.SP.toBitVec - .ofNat 64 n)) })
      (by simp [Adjust.pieces]) (fun r => by
        by_cases hr : r = .X16 <;> simp [Adjust.xregs, hr]))
    simpa [spReg, SP_setXReg, getXReg_setXReg_self, Nat.add_assoc] using this

/-- **`add sp, sp, …`** by an encodable adjustment (`addSp a`, the low part first): `sp` up by
the amount. Every intermediate state is aligned when the pieces are multiples of 16. -/
theorem addSp_run {a : Adjust} (henc : a.Encodable)
    (h16 : ∀ d ∈ a.pieces, d % 16 = 0)
    (hc : CodeAt p k (addSp a)) (ha : SpAligned s)
    (h : ∀ s', RegsOut s (s.regs.SP.toBitVec + .ofNat 64 a.pieces.sum) (a.xregs s.regs) s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (addSp a).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases a with
  | none =>
    have := h s ⟨rfl, rfl, rfl, rfl, rfl, by simp [Adjust.pieces], fun _ => rfl⟩
    simpa [addSp] using this
  | imm n =>
    refine addImm_run (d := spReg) (src := spReg) (hi := false) henc (CodeAt.head hc) ha ?_
    exact h _ (RegsOut.of_regs (by simp [spReg, Adjust.pieces]) (fun r => by simp [Adjust.xregs, spReg]))
  | shifted hi lo =>
    obtain ⟨-, hhi, hlo⟩ := henc
    by_cases hz : lo = 0
    · subst hz
      simp only [addSp, ↓reduceIte, List.nil_append] at hc h
      refine addImm_run (d := spReg) (src := spReg) (hi := true) hhi (CodeAt.head hc) ha ?_
      exact h _ (RegsOut.of_regs (by simp [spReg, Adjust.pieces]) (fun r => by simp [Adjust.xregs, spReg]))
    · simp only [addSp, hz, ↓reduceIte, List.singleton_append] at hc h
      have hlo16 : lo % 16 = 0 := h16 lo (by simp [Adjust.pieces, hz])
      refine addImm_run (d := spReg) (src := spReg) (hi := false) hlo (CodeAt.head hc) ha ?_
      refine addImm_run (d := spReg) (src := spReg) (hi := true) hhi (CodeAt.head (CodeAt.tail hc))
        ?_ ?_
      · show (_ : BitVec 64).toNat % 16 = 0
        simp only [spReg, setRegOrSp_low_sp, getRegOrSp_low_sp, BitVec.setWidth_eq,
          UInt64.toBitVec_ofBitVec, Bool.false_eq_true, ↓reduceIte]
        exact aligned_add ha hlo16
      · have := h _ (RegsOut.of_regs (rs := { s.regs with SP := (UInt64.ofBitVec
          (s.regs.SP.toBitVec + .ofNat 64 lo + .ofNat 64 (hi * 2 ^ 12))) })
          (by simp only [Adjust.pieces, hz, ↓reduceIte,
              List.sum_cons, List.sum_nil, Nat.add_zero, BitVec.add_assoc, BitVec.ofNat_add,
              BitVec.add_comm (BitVec.ofNat 64 lo)])
          (fun r => by simp [Adjust.xregs]))
        simpa [spReg] using this
  | reg n =>
    unfold addSp at hc h
    refine movInto_run (CodeAt.left hc) ha ?_
    refine addX16_run (d := spReg) (src := spReg) (CodeAt.head (CodeAt.right hc))
      (by simpa [SpAligned, SP_setXReg] using ha) ?_
    have := h _ (RegsOut.of_regs (rs := { s.regs.setXReg .X16 (.ofNat 64 n) with SP := (UInt64.ofBitVec
        (s.regs.SP.toBitVec + .ofNat 64 n)) })
      (by simp [Adjust.pieces]) (fun r => by
        by_cases hr : r = .X16 <;> simp [Adjust.xregs, hr]))
    simpa [spReg, SP_setXReg, getXReg_setXReg_self, Nat.add_assoc] using this

end

section

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {k : Nat}
  {post : MachineState → Prop} {s : MachineData} {Rest : Mem 64 → Prop}

/-- **`Step.down d`** (`allocProg d`, for `d < 2^64`): `sp` down by `d`, `x16 = d` in the
register class. -/
theorem allocProg_run {d : Nat} (hd : d < 2 ^ 64) (hc : CodeAt p k (allocProg d))
    (ha : SpAligned s)
    (h : ∀ s', RegsOut s (s.regs.SP.toBitVec - .ofNat 64 d) ((Adjust.of d).xregs s.regs) s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (allocProg d).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  subSp_run (Adjust.alloc_encodable hd) hc ha
    (by rw [Adjust.pieces_sum]; exact h)

/-- **`Step.up d`** (`deallocProg d`, for `d < 2^64` a multiple of 16): `sp` up by `d`. -/
theorem deallocProg_run {d : Nat} (hd : d < 2 ^ 64) (h16 : d % 16 = 0)
    (hc : CodeAt p k (deallocProg d)) (ha : SpAligned s)
    (h : ∀ s', RegsOut s (s.regs.SP.toBitVec + .ofNat 64 d) ((Adjust.of d).xregs s.regs) s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (deallocProg d).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  addSp_run (Adjust.alloc_encodable hd) (Adjust.pieces_mod16 h16) hc ha (by rw [Adjust.pieces_sum]; exact h)

/-- **`Step.setFp`** (`add x29, sp, #0`): `x29 := sp`. -/
theorem setFp_run {lbl : Kraken.Label} (hc : CodeAt p k (stepProg lbl .setFp)) (ha : SpAligned s)
    (h : ∀ s', RegsOut s s.regs.SP.toBitVec
        (fun r => if r = .X29 then s.regs.SP else s.regs.getXReg r) s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  addImm_run (hi := false) (by decide) (CodeAt.head hc) ha
    (h _ (RegsOut.of_regs (by simp [xs, spReg]) (fun r => by
      by_cases hr : r = .X29 <;> simp [xs, spReg, hr])))

/-- **`Step.fromFp`** (`add sp, x29, #0`): `sp := x29`. -/
theorem fromFp_run {lbl : Kraken.Label} (hc : CodeAt p k (stepProg lbl .fromFp)) (ha : SpAligned s)
    (h : ∀ s', RegsOut s s.regs.X29.toBitVec s.regs.getXReg s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  addImm_run (hi := false) (by decide) (CodeAt.head hc) ha
    (h _ (RegsOut.of_regs (by simp [xs, spReg]; rfl) (fun r => by simp [xs, spReg])))

/-- `and sp, x16, #-2^kk`: `sp := x16 &&& -2^kk`. -/
theorem andSp_run {kk : Nat}
    (hk : p[k]? = some (Emit.ins (.AND_i spReg (xz .X16) (.int64 (-(.ofNat (2 ^ kk)))))))
    (ha : SpAligned s)
    (h : ∀ s', RegsOut s ((s.regs.getXReg .X16).toBitVec &&& -(BitVec.ofNat 64 (2 ^ kk)))
        s.regs.getXReg s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  alignedStep_at hk ha (fun _ _ _ => Interp.and_imm ..)
    (h _ (RegsOut.of_regs (by
      simp only [spReg, xz, setRegOrSp_low_sp, getRegOrZr_low_reg, BitVec.setWidth_eq,
        UInt64.toBitVec_ofBitVec]
      exact congrArg (_ &&& ·) (ofInt_neg_pow kk)) (fun r => by simp [spReg])))

omit [PACFunction] in
theorem RegsOut.of_with {s s' : MachineData} {rs : Reg64s} {sp' : BitVec 64}
    {x : XReg → UInt64} (h : RegsOut { s with regs := rs } sp' x s') : RegsOut s sp' x s' := h

omit [PACFunction] in
theorem RegsOut.congr {s s' : MachineData} {sp₁ sp₂ : BitVec 64} {x₁ x₂ : XReg → UInt64}
    (h : RegsOut s sp₁ x₁ s') (hsp : sp₁ = sp₂) (hx : ∀ r, x₁ r = x₂ r) : RegsOut s sp₂ x₂ s' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hsp ▸ h.2.2.2.2.2.1,
    fun r => (h.2.2.2.2.2.2 r).trans (hx r)⟩

/-- **`Step.realign a kk`** (`realignProg a kk`, `a` encodable with amount `n`): `x16 :=
sp − n`, then `sp := x16 &&& -2^kk`, which is `x16` rounded down to a multiple of `2^kk`
(`and_neg_pow`). -/
theorem realignProg_run {a : Adjust} {kk : Nat} (henc : a.Encodable)
    (hc : CodeAt p k (realignProg a kk)) (ha : SpAligned s)
    (h : ∀ s', RegsOut s ((s.regs.SP.toBitVec - .ofNat 64 a.pieces.sum) &&&
        -(BitVec.ofNat 64 (2 ^ kk)))
        (fun r => if r = .X16 then .ofBitVec (s.regs.SP.toBitVec - .ofNat 64 a.pieces.sum)
          else s.regs.getXReg r) s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (realignProg a kk).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  -- The last instruction, from the state the computation of `x16` leaves.
  have fin : ∀ (j : Nat) (rs : Reg64s), j + 1 = (realignProg a kk).length →
      rs.SP = s.regs.SP →
      (∀ r, rs.getXReg r = if r = .X16 then .ofBitVec (s.regs.SP.toBitVec -
        .ofNat 64 a.pieces.sum) else s.regs.getXReg r) →
      p[k + j]? = some (Emit.ins (.AND_i spReg (xz .X16) (.int64 (-(.ofNat (2 ^ kk)))))) →
      ARun R p post ⟨{ s with regs := rs }, p.toExecutable.addrOf (k + j)⟩ := by
    intro j rs hj hsp hx hk
    refine andSp_run hk (by simpa [SpAligned, hsp] using ha) fun s' hs' => ?_
    have := h s' (RegsOut.congr hs'.of_with (by rw [hx]; simp) hx)
    rwa [← hj, ← Nat.add_assoc] at this
  cases a with
  | none =>
    simp only [realignProg, List.cons_append, List.nil_append] at hc fin
    refine subImm_run (hi := false) (by decide) (CodeAt.head hc) ha ?_
    exact fin 1 _ rfl (by simp [xs, spReg])
      (fun r => by by_cases hr : r = .X16 <;> simp [xs, spReg, hr, Adjust.pieces])
      (CodeAt.head (CodeAt.tail hc))
  | imm n =>
    simp only [realignProg, List.cons_append, List.nil_append] at hc fin
    refine subImm_run (hi := false) henc (CodeAt.head hc) ha ?_
    exact fin 1 _ rfl (by simp [xs, spReg])
      (fun r => by by_cases hr : r = .X16 <;> simp [xs, spReg, hr, Adjust.pieces])
      (CodeAt.head (CodeAt.tail hc))
  | shifted hi lo =>
    obtain ⟨-, hhi, hlo⟩ := henc
    by_cases hz : lo = 0
    · subst hz
      simp only [realignProg, ↓reduceIte, List.cons_append, List.nil_append] at hc fin
      refine subImm_run (hi := true) hhi (CodeAt.head hc) ha ?_
      exact fin 1 _ rfl (by simp [xs, spReg])
        (fun r => by by_cases hr : r = .X16 <;> simp [xs, spReg, hr, Adjust.pieces])
        (CodeAt.head (CodeAt.tail hc))
    · simp only [realignProg, hz, ↓reduceIte, List.cons_append, List.nil_append] at hc fin
      refine subImm_run (hi := true) hhi (CodeAt.head hc) ha ?_
      refine subImm_run (hi := false) hlo (CodeAt.head (CodeAt.tail hc))
        (by simpa [SpAligned, xs, spReg, SP_setXReg] using ha) ?_
      rw [show k + 1 + 1 = k + 2 from rfl]
      exact fin 2 _ rfl (by simp [xs, spReg])
        (fun r => by
          by_cases hr : r = .X16 <;>
            simp [xs, spReg, hr, Adjust.pieces, hz, BitVec.sub_sub, BitVec.ofNat_add])
        (CodeAt.head (CodeAt.tail (CodeAt.tail hc)))
  | reg n =>
    simp only [realignProg, List.append_assoc, List.singleton_append] at hc fin
    refine movInto_run (CodeAt.left hc) ha ?_
    have hc' := CodeAt.right hc
    refine subX16_run (d := xs .X16) (src := spReg) (CodeAt.head hc')
      (by simpa [SpAligned, SP_setXReg] using ha) ?_
    rw [Nat.add_assoc]
    refine fin ((movInto .X16 n).length + 1) _ (by simp) (by simp [xs, spReg])
      (fun r => by by_cases hr : r = .X16 <;> simp [xs, spReg, hr, Adjust.pieces])
      (by simpa [Nat.add_assoc] using CodeAt.head (CodeAt.tail hc'))

/-! ### Stack probes and the probe loop -/

/-- **The 8 bytes at `a` can be read** in `m`: `m` holds some 8 bytes there, and the rest. -/
def Readable (m : Mem 64) (a : BitVec 64) : Prop :=
  ∃ bs : List UInt8, bs.length = 8 ∧ ∃ Rest : Mem 64 → Prop, m =⋆ Eq (bs.At a) ⋆ Rest

omit [PACFunction] in
theorem Readable.of_owned {m : Mem 64} {a : BitVec 64} {Rest : Mem 64 → Prop}
    (h : m =⋆ Owned 8 a ⋆ Rest) : Readable m a :=
  let ⟨bs, hl, h⟩ := Owned.elim h
  ⟨bs, hl, Rest, h⟩

/-- **A probe** (`ldr xzr, [sp]`): over 8 readable bytes at `sp`, nothing changes. -/
theorem probe_run (hk : p[k]? = some probeInstr) (ha : SpAligned s)
    (hr : Readable s.dmem s.regs.SP.toBitVec)
    (h : ARun R p post ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  obtain ⟨bs, hl, Rest', hm⟩ := hr
  refine alignedStep_at hk ha
    (fun _ _ _ => Interp.ldr (b := .SP) (w := .W64) (c := .ofInt 0) (bs := bs) (Rest := Rest')
      (.low .XZR .W64) none (fun _ => ha) (by simpa using hm) hl) ?_
  simpa using h

/-- `sub x16, x16, #1`. -/
theorem decX16_run (hk : p[k]? = some (subImm (xs .X16) (xs .X16) 1)) (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with
        regs := s.regs.setXReg .X16 ((s.regs.getXReg .X16).toBitVec - 1) },
      p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  subImm_run (hi := false) (by decide) hk ha (by simpa [xs] using h)

/-- `cbnz x16, lbl`, with `lbl` defined at `j`: to `j` if `x16 ≠ 0`, on otherwise. -/
theorem cbnzX16_run {lbl : Kraken.Label} {j : Nat} (hj : p[j]? = some (.label lbl))
    (hk : p[k]? = some (Emit.ins (.CBNZ (xz .X16) (.label lbl)))) (ha : SpAligned s)
    (htaken : s.regs.getXReg .X16 ≠ 0 → ARun R p post ⟨s, p.toExecutable.addrOf j⟩)
    (hnot : s.regs.getXReg .X16 = 0 → ARun R p post ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hv : s.regs.getRegOrZr (xz .X16) = (s.regs.getXReg .X16).toBitVec := by simp [xz]
  by_cases hz : s.regs.getXReg .X16 = 0
  · refine alignedStep_at hk ha (fun _ _ _ => ?_) (hnot hz)
    rw [Interp.cbnz, hv, hz]; rfl
  · refine .step _ (· = ⟨s, p.toExecutable.addrOf j⟩) ⟨ha, ?_⟩ (fun _ h' => h' ▸ htaken hz)
    rw [Step.step1_at R hk, Interp.cbnz, hv, label_target hj]
    have : (s.regs.getXReg .X16).toBitVec ≠ 0 := fun h => hz (UInt64.toBitVec_inj.mp h)
    simp only [ne_eq, this, not_false_eq_true, ↓reduceIte]
    rfl

omit [PACFunction] in
/-- The probe loop: `movz`/`movk x16, #q`, its head (the label), and its four instructions. -/
theorem loopProg_eq (lbl : Kraken.Label) (q : Nat) :
    loopProg lbl q = movInto .X16 q ++ [.label lbl, subImm spReg spReg 1 true, probeInstr,
      subImm (xs .X16) (xs .X16) 1, Emit.ins (.CBNZ (xz .X16) (.label lbl))] := rfl

omit [PACFunction] in
theorem loopProg_length (lbl : Kraken.Label) (q : Nat) :
    (loopProg lbl q).length = (movInto .X16 q).length + 5 := by
  simp [loopProg_eq]

/-- The probe loop's head and body, from the head. -/
abbrev loopBody (lbl : Kraken.Label) : Code :=
  [.label lbl, subImm spReg spReg 1 true, probeInstr, subImm (xs .X16) (xs .X16) 1,
    Emit.ins (.CBNZ (xz .X16) (.label lbl))]

/-- **One iteration of the probe loop**, from its head (the label, at `h`): `sp` down a page, a
probe there (readable), `x16` down by one; then back to the head if `x16 ≠ 0`, out otherwise. -/
theorem loopBody_run {lbl : Kraken.Label} {h : Nat} (hc : CodeAt p h (loopBody lbl))
    (ha : SpAligned s) (hr : Readable s.dmem (s.regs.SP.toBitVec - .ofNat 64 4096))
    (hnext : ∀ s₂, RegsOut s (s.regs.SP.toBitVec - .ofNat 64 4096)
        (fun r => if r = .X16 then .ofBitVec ((s.regs.getXReg .X16).toBitVec - 1)
          else s.regs.getXReg r) s₂ → SpAligned s₂ →
      (s₂.regs.getXReg .X16 ≠ 0 → ARun R p post ⟨s₂, p.toExecutable.addrOf h⟩) ∧
      (s₂.regs.getXReg .X16 = 0 → ARun R p post ⟨s₂, p.toExecutable.addrOf (h + 5)⟩)) :
    ARun R p post ⟨s, p.toExecutable.addrOf h⟩ := by
  have h0 := CodeAt.head hc
  have h1 := CodeAt.head (CodeAt.tail hc)
  have h2 := CodeAt.head (CodeAt.tail (CodeAt.tail hc))
  have h3 := CodeAt.head (CodeAt.tail (CodeAt.tail (CodeAt.tail hc)))
  have h4 := CodeAt.head (CodeAt.tail (CodeAt.tail (CodeAt.tail (CodeAt.tail hc))))
  have ha₁ : (s.regs.SP.toBitVec - BitVec.ofNat 64 4096).toNat % 16 = 0 :=
    aligned_sub ha (by decide)
  rw [← addrOf_label_succ h0]
  refine subImm_run (hi := true) (by decide) h1 ha ?_
  refine probe_run h2 ?_ ?_ ?_
  · simpa [SpAligned, spReg] using ha₁
  · simpa [spReg] using hr
  refine decX16_run h3 ?_ ?_
  · simpa [SpAligned, spReg] using ha₁
  refine cbnzX16_run h0 h4 ?_ (fun hne => ?_) (fun hz => ?_)
  · simpa [SpAligned, spReg] using ha₁
  · refine (hnext _ (RegsOut.of_regs ?_ ?_) ?_).1 hne
    · simp [spReg]
    · intro r; by_cases hr : r = .X16 <;> simp [spReg, hr]
    · simpa [SpAligned, spReg] using ha₁
  · have := (hnext _ (RegsOut.of_regs ?_ ?_) ?_).2 hz
    · simpa [Nat.add_assoc] using this
    · simp [spReg]
    · intro r; by_cases hr : r = .X16 <;> simp [spReg, hr]
    · simpa [SpAligned, spReg] using ha₁

/-- **The probe loop's iterations**, from its head (at `h`) with `x16 = j`, `1 ≤ j`: `j` times
`sp` down a page and a probe there (each readable), then out with `x16 = 0`. -/
theorem loopIter_run {lbl : Kraken.Label} {h : Nat} (hc : CodeAt p h (loopBody lbl)) :
    ∀ (j : Nat) (s : MachineData), 0 < j → j < 2 ^ 64 → SpAligned s →
      s.regs.getXReg .X16 = .ofNat j →
      (∀ i, 1 ≤ i → i ≤ j → Readable s.dmem (s.regs.SP.toBitVec - .ofNat 64 (4096 * i))) →
      (∀ s', RegsOut s (s.regs.SP.toBitVec - .ofNat 64 (4096 * j))
          (fun r => if r = .X16 then 0 else s.regs.getXReg r) s' →
        ARun R p post ⟨s', p.toExecutable.addrOf (h + 5)⟩) →
      ARun R p post ⟨s, p.toExecutable.addrOf h⟩
  | 0, _, h0, _, _, _, _, _ => absurd h0 (Nat.lt_irrefl 0)
  | j + 1, s, _, hlt, ha, hx, hr, hout => by
    refine loopBody_run hc ha (by simpa using hr 1 (by omega) (by omega)) fun s₂ hs₂ ha₂ => ?_
    obtain ⟨hd, hst, hpa, htp, hex, hsp, hxr⟩ := hs₂
    have hx₂ : s₂.regs.getXReg .X16 = .ofNat j := by
      rw [hxr]
      simp only [↓reduceIte, hx]
      apply UInt64.toBitVec_inj.mp
      simp only [UInt64.toBitVec_ofNat']
      bv_omega
    have hdm : s₂.dmem = s.dmem := dmem_of_memory hd
    refine ⟨fun hne => ?_, fun hz => ?_⟩
    · have hj : 0 < j := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · exact absurd (by simpa using hx₂) hne
        · exact hj
      refine loopIter_run hc j s₂ hj (by omega) ha₂ hx₂ (fun i hi1 hi2 => ?_) fun s' hs' => ?_
      · rw [hsp, hdm, BitVec.sub_sub, ← BitVec.ofNat_add]
        have := hr (i + 1) (by omega) (by omega)
        rwa [show 4096 * (i + 1) = 4096 + 4096 * i by omega] at this
      · obtain ⟨hd', hst', hpa', htp', hex', hsp', hxr'⟩ := hs'
        refine hout s' ⟨hd'.trans hd, hst'.trans hst, hpa'.trans hpa, htp'.trans htp,
          hex'.trans hex, ?_, fun r => ?_⟩
        · rw [hsp', hsp, BitVec.sub_sub, ← BitVec.ofNat_add]
          congr 2; omega
        · rw [hxr' r]
          by_cases hr : r = .X16
          · simp [hr]
          · simp only [hr, ↓reduceIte]; rw [hxr r]; simp [hr]
    · have hj : j = 0 := by
        rw [hx₂] at hz
        have h1 := congrArg UInt64.toBitVec hz
        simp only [UInt64.toBitVec_ofNat'] at h1
        have h2 := congrArg BitVec.toNat h1
        simp only [BitVec.toNat_ofNat] at h2
        have h3 := Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)
        simp at h2; omega
      subst hj
      refine hout s₂ ⟨hd, hst, hpa, htp, hex, by rw [hsp], fun r => ?_⟩
      by_cases hr : r = .X16
      · subst hr; rw [hx₂]; rfl
      · rw [hxr r]; simp [hr]

/-- **The probe loop** `loopProg lbl q` (`0 < q`, `q < 2^64`): from `sp = X`, with the 8 bytes at
each page below `X` down to `X − 4096 q` readable, it ends with `sp = X − 4096 q`, `x16 = 0`,
and nothing else changed. -/
theorem loopProg_run {lbl : Kraken.Label} {q : Nat} (hq : 0 < q) (hq' : q < 2 ^ 64)
    (hc : CodeAt p k (loopProg lbl q)) (ha : SpAligned s)
    (hr : ∀ i, 1 ≤ i → i ≤ q → Readable s.dmem (s.regs.SP.toBitVec - .ofNat 64 (4096 * i)))
    (h : ∀ s', RegsOut s (s.regs.SP.toBitVec - .ofNat 64 (4096 * q))
        (fun r => if r = .X16 then 0 else s.regs.getXReg r) s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (loopProg lbl q).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  rw [loopProg_eq] at hc
  refine movInto_run (CodeAt.left hc) ha ?_
  have hx : ({ s with regs := s.regs.setXReg .X16 (.ofNat 64 q) } : MachineData).regs.getXReg
      .X16 = .ofNat q := by
    simp only [getXReg_setXReg, ↓reduceIte]; rfl
  refine loopIter_run (CodeAt.right hc) q _ hq hq' (by simpa [SpAligned] using ha) hx
    (fun i h1 h2 => by simpa using hr i h1 h2) fun s' hs' => ?_
  have := h s' ⟨hs'.1, hs'.2.1, hs'.2.2.1, hs'.2.2.2.1, hs'.2.2.2.2.1,
    by simpa using hs'.2.2.2.2.2.1, fun r => by
      rw [hs'.2.2.2.2.2.2 r]
      by_cases hr : r = .X16 <;> simp [hr]⟩
  rwa [loopProg_length, ← Nat.add_assoc] at this

/-- **`Step.pushRecord n`** (`stp x29, x30, [sp, #-n]!`): over two owned cells at `sp − n`, the
record `(x29, x30)` there, and `sp := sp − n`. -/
theorem push_run {n : Nat} (hc : CodeAt p k (pushProg n)) (ha : SpAligned s)
    (hm : s.dmem =⋆ Owned 8 (s.regs.SP.toBitVec - .ofNat 64 n) ⋆
      Owned 8 (s.regs.SP.toBitVec - .ofNat 64 n + 8) ⋆ Rest)
    (h : ∀ m, (m =⋆ Cell s.regs.X29 (s.regs.SP.toBitVec - .ofNat 64 n) ⋆
        Cell s.regs.X30 (s.regs.SP.toBitVec - .ofNat 64 n + 8) ⋆ Rest) →
      ARun R p post ⟨{ s with regs := { s.regs with SP := (UInt64.ofBitVec
        (s.regs.SP.toBitVec - .ofNat 64 n)) }, dmem := m }, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hA : immAddr s.regs .SP (.ofInt (-(n : Int))) (some .Pre) =
      s.regs.SP.toBitVec - .ofNat 64 n := by
    simp only [immAddr_pre, getRegOrSp64_sp, toBitVec_ofInt_neg, BitVec.sub_eq_add_neg]
  have hW : immWb s.regs .SP (.ofInt (-(n : Int))) (some .Pre) =
      { s.regs with SP := .ofBitVec (s.regs.SP.toBitVec - .ofNat 64 n) } := by
    rw [← hA]; rfl
  refine stp_sp_run (CodeAt.head hc) ha (by rw [hA]; exact hm) fun m hm' => ?_
  rw [hA] at hm'
  rw [hW]
  exact h m hm'

/-- **`Step.popRecord n`** (`ldp x29, x30, [sp], #n`): the record's cells at `sp` into `x29` and
`x30`, and `sp := sp + n`; memory unchanged. -/
theorem pop_run {n : Nat} {v29 v30 : UInt64} (hc : CodeAt p k (popProg n)) (ha : SpAligned s)
    (hm : s.dmem =⋆ Cell v29 s.regs.SP.toBitVec ⋆ Cell v30 (s.regs.SP.toBitVec + 8) ⋆ Rest)
    (h : ∀ s', RegsOut s (s.regs.SP.toBitVec + .ofNat 64 n)
        (fun r => if r = .X29 then v29 else if r = .X30 then v30 else s.regs.getXReg r) s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  ldp_sp_run (CodeAt.head hc) ha (by simpa using hm)
    (h _ (RegsOut.of_regs (by simp) (fun r => by
      by_cases h29 : r = .X29 <;> by_cases h30 : r = .X30 <;> simp_all)))

end

/-! ## Program structure -/

theorem flatMap_zipIdx {lbl : Kraken.Label} (f : Nat → Step → Fragment)
    (h : ∀ k s, (f k s).prog = stepProg lbl s) (l : List Step) (n : Nat) :
    ((l.zipIdx n).map fun x => f x.2 x.1).flatMap (·.prog) = l.flatMap (stepProg lbl) := by
  induction l generalizing n with
  | nil => rfl
  | cons s l ih => simp [List.zipIdx_cons, h, ih]

/-- A step's code's length does not depend on the label. -/
theorem stepProg_length (lbl lbl' : Kraken.Label) (st : Step) :
    (stepProg lbl st).length = (stepProg lbl' st).length := by
  cases st <;> first | rfl | simp [stepProg, loopProg]

namespace Geometry

variable (g : Geometry)

@[simp] theorem enterStep_prog (lbl : Kraken.Label) (k : Nat) (s : Step) :
    (g.enterStep lbl k s).prog = stepProg lbl s := rfl
@[simp] theorem leaveStep_prog (k : Nat) (s : Step) :
    (g.leaveStep k s).prog = stepProg defaultProbeLabel s := rfl

/-- **The prologue's code**: the first step's code, the saves, the general-purpose save area, and
the other steps' code (only the saves and the save area without steps). -/
theorem enterProg_eq (lbl : Kraken.Label) : g.enterProg lbl = match g.prologue with
    | [] => g.saveProg.prog ++ g.gpSaveProg.prog
    | s :: rest => stepProg lbl s ++ (g.saveProg.prog ++ (g.gpSaveProg.prog ++
        rest.flatMap (stepProg lbl))) := by
  unfold enterProg enterFrag
  cases g.prologue with
  | nil => rfl
  | cons s rest =>
    simp only [List.zipIdx_cons, List.map_cons]
    rw [concat_prog]
    simp only [List.flatMap_cons, enterStep_prog, Nat.zero_add]
    rw [flatMap_zipIdx _ (enterStep_prog g lbl)]

theorem flatMap_stepProg_length (lbl lbl' : Kraken.Label) (l : List Step) :
    (l.flatMap (stepProg lbl)).length = (l.flatMap (stepProg lbl')).length := by
  induction l with
  | nil => rfl
  | cons st l ih =>
    simp only [List.flatMap_cons, List.length_append, ih]
    cases st <;> simp [stepProg, loopProg]

/-- **The prologue's length does not depend on its loop's label.** -/
theorem enterProg_length (lbl lbl' : Kraken.Label) :
    (g.enterProg lbl).length = (g.enterProg lbl').length := by
  rw [enterProg_eq, enterProg_eq]
  split
  · rfl
  next st rest _ =>
    have := flatMap_stepProg_length lbl lbl' (st :: rest)
    simp only [List.flatMap_cons, List.length_append] at this ⊢
    omega

/-- **The prologue's CFI does not depend on its loop's label.** -/
theorem enterCfi_label (lbl lbl' : Kraken.Label) : g.enterCfi lbl = g.enterCfi lbl' := by
  unfold enterCfi enterFrag
  cases g.prologue with
  | nil => rfl
  | cons s rest =>
    simp only [List.zipIdx_cons, List.map_cons]
    refine (concat_shape ?_).2
    have hst : ∀ k s, ((g.enterStep lbl k s).prog.length, (g.enterStep lbl k s).cfi) =
        ((g.enterStep lbl' k s).prog.length, (g.enterStep lbl' k s).cfi) := by
      intro k s
      simp only [enterStep, piece, stepProg_length lbl lbl' s]
    simp only [List.map_cons, List.map_map, hst]
    congr 3
    exact List.map_congr_left fun x _ => hst x.2 x.1

/-- **The epilogue's code without steps** (the `empty` shape): the reloads. -/
theorem leaveProg_eq_nil (h : g.epilogue = []) : g.leaveProg = g.reloadProg.prog := by
  unfold leaveProg leaveFrag
  simp [h]

/-- **The epilogue's code**: the steps' code, with the reloads before the last step's. -/
theorem leaveProg_eq_snoc {init : List Step} {last : Step} (h : g.epilogue = init ++ [last]) :
    g.leaveProg = init.flatMap (stepProg defaultProbeLabel) ++
      (g.reloadProg.prog ++ stepProg defaultProbeLabel last) := by
  unfold leaveProg leaveFrag
  simp only [h, List.zipIdx_append, List.map_append, List.reverse_append]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.reverse_reverse, List.singleton_append]
  rw [concat_prog, List.flatMap_append, flatMap_zipIdx _ (leaveStep_prog g)]
  simp

/-- The epilogue and its return, whether or not it is the last. -/
theorem epilogueFrag_prog (last : Bool) :
    (g.epilogueFrag last).prog = g.leaveProg ++ retProg g.pacRet := by
  unfold epilogueFrag
  split <;> rfl

end Geometry

theorem storesProg_nil (depth : Nat) : (storesProg depth []).prog = [] := rfl

theorem storesProg_one (depth : Nat) (x : XReg × Nat × List CfiDirective) :
    (storesProg depth [x]).prog = [strSp x.1 (depth - x.2.1)] := by
  simp [storesProg, concat_prog, pairs, piece]

theorem storesProg_cons₂ (depth : Nat) (x y : XReg × Nat × List CfiDirective)
    (rest : List (XReg × Nat × List CfiDirective)) :
    (storesProg depth (x :: y :: rest)).prog =
      stpSp x.1 y.1 (depth - x.2.1 : Nat) :: (storesProg depth rest).prog := by
  simp [storesProg, concat_prog, pairs, piece]

theorem reloadsProg_nil (depth : Nat) : (reloadsProg depth []).prog = [] := rfl

theorem reloadsProg_one (depth : Nat) (x : XReg × Nat × List CfiDirective) :
    (reloadsProg depth [x]).prog = [ldrSp x.1 (depth - x.2.1)] := by
  simp [reloadsProg, concat_prog, pairs, piece]

theorem reloadsProg_cons₂ (depth : Nat) (x y : XReg × Nat × List CfiDirective)
    (rest : List (XReg × Nat × List CfiDirective)) :
    (reloadsProg depth (x :: y :: rest)).prog =
      (reloadsProg depth rest).prog ++ [ldpSp x.1 y.1 (depth - x.2.1 : Nat)] := by
  simp [reloadsProg, concat_prog, pairs, piece]

/-! ## The frame code uses no label, no relocation and no call -/

/-- A directive that uses no label, has no relocation modifier and is not a call. -/
def frameSafe (d : Directive) : Bool :=
  d.usedLabels.isEmpty && Directive.symFree d && !isCall d

section
variable {a b : XReg} {n off : Nat} {i : Int} {hi : Bool} {idx : Option Index}
  {d src : RegOrSp .W64}

@[simp] theorem frameSafe_stpSp : frameSafe (stpSp a b i idx) = true := rfl
@[simp] theorem frameSafe_ldpSp : frameSafe (ldpSp a b i idx) = true := rfl
@[simp] theorem frameSafe_strSp : frameSafe (strSp a off) = true := rfl
@[simp] theorem frameSafe_ldrSp : frameSafe (ldrSp a off) = true := rfl
@[simp] theorem frameSafe_subImm : frameSafe (subImm d src n hi) = true := rfl
@[simp] theorem frameSafe_addImm : frameSafe (addImm d src n hi) = true := rfl
@[simp] theorem frameSafe_retInstr : frameSafe retInstr = true := rfl
@[simp] theorem frameSafe_paciaspInstr : frameSafe paciaspInstr = true := rfl
@[simp] theorem frameSafe_autiaspInstr : frameSafe autiaspInstr = true := rfl
@[simp] theorem frameSafe_retaaInstr : frameSafe retaaInstr = true := rfl
end

/-- The return is frame-safe, with or without signing. -/
theorem retProg_safe (p : Option PacRet) : (retProg p).all frameSafe = true := by
  rcases p with _ | _ | _ <;> rfl

/-- The signing is frame-safe. -/
theorem signProg_safe (p : Option PacRet) : (signProg p).all frameSafe = true := by
  rcases p with _ | _ | _ <;> rfl

theorem movInto_safe (r : XReg) (n : Nat) : (movInto r n).all frameSafe = true := by
  unfold movInto
  split
  · rfl
  · simp only [List.all_cons, List.all_map, Bool.and_eq_true]
    exact ⟨rfl, List.all_eq_true.mpr fun _ _ => rfl⟩

theorem subSp_safe (a : Adjust) : (subSp a).all frameSafe = true := by
  cases a <;> simp only [subSp, List.all_cons, List.all_nil, List.all_append, movInto_safe,
    frameSafe_subImm, Bool.true_and, Bool.and_true]
  · split <;> rfl
  · rfl

theorem addSp_safe (a : Adjust) : (addSp a).all frameSafe = true := by
  cases a <;> simp only [addSp, List.all_cons, List.all_nil, List.all_append, movInto_safe,
    frameSafe_addImm, Bool.true_and, Bool.and_true]
  · split <;> rfl
  · rfl

/-- A directive that uses no label but `lbl`, has no relocation modifier and is not a call: the
prologue's directives, `lbl` the label of its probe loop. -/
def frameSafeIn (lbl : Kraken.Label) (d : Directive) : Bool :=
  d.usedLabels.all (· == lbl) && Directive.symFree d && !isCall d

theorem frameSafeIn_of_safe {lbl : Kraken.Label} {d : Directive} (h : frameSafe d = true) :
    frameSafeIn lbl d = true := by
  simp only [frameSafe, Bool.and_eq_true, List.isEmpty_iff] at h
  simp [frameSafeIn, h.1.1, h.1.2, h.2]

theorem all_safeIn_of_safe {lbl : Kraken.Label} {p : Kraken.AArch64.Program}
    (h : p.all frameSafe = true) : p.all (frameSafeIn lbl) = true :=
  List.all_eq_true.mpr fun x hx => frameSafeIn_of_safe (List.all_eq_true.mp h x hx)

theorem stepProg_safe (lbl : Kraken.Label) {st : Step} (hl : st.isLoop = false) :
    (stepProg lbl st).all frameSafe = true := by
  cases st with
  | pushRecord n => rfl
  | popRecord n => rfl
  | down n => exact subSp_safe _
  | up n => exact addSp_safe _
  | setFp => rfl
  | fromFp => rfl
  | probe => rfl
  | probeLoop q => cases hl
  | realign a k =>
    simp only [stepProg, realignProg, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true]
    refine Bool.and_eq_true_iff.mpr ⟨?_, rfl⟩
    cases a <;> simp only [List.all_cons, List.all_nil, List.all_append, movInto_safe,
      frameSafe_subImm, Bool.true_and, Bool.and_true]
    · split <;> rfl
    · rfl

theorem loopProg_safeIn (lbl : Kraken.Label) (q : Nat) :
    (loopProg lbl q).all (frameSafeIn lbl) = true := by
  have hb : frameSafeIn lbl (Emit.ins (.CBNZ (xz .X16) (.label lbl))) = true := by
    simp [frameSafeIn, Emit.ins, Directive.usedLabels, Directive.symFree, isCall,
      Instr.usedLabels, Operation.usedLabels, ConstExpr.usedLabels, Directive.usedSymbols,
      Operation.usedSymbols, ConstExpr.usedSymbols]
  rw [loopProg_eq, List.all_append, all_safeIn_of_safe (movInto_safe _ _)]
  simp only [List.all_cons, List.all_nil, frameSafeIn_of_safe frameSafe_subImm, hb,
    frameSafeIn_of_safe (show frameSafe probeInstr = true from rfl),
    frameSafeIn_of_safe (show frameSafe (.label lbl) = true from rfl), Bool.and_self]

theorem stepProg_safeIn (lbl : Kraken.Label) (st : Step) :
    (stepProg lbl st).all (frameSafeIn lbl) = true := by
  cases hl : st.isLoop
  · exact all_safeIn_of_safe (stepProg_safe lbl hl)
  · cases st <;> simp only [Step.isLoop, reduceCtorEq] at hl
    exact loopProg_safeIn lbl _

theorem storesProg_safe (depth : Nat) :
    ∀ (regs : List (XReg × Nat × List CfiDirective)), (storesProg depth regs).prog.all frameSafe
  | [] => rfl
  | [y] => by simp [storesProg_one]
  | y :: z :: rest => by
    rw [storesProg_cons₂, List.all_cons, storesProg_safe depth rest]
    rfl

theorem reloadsProg_safe (depth : Nat) :
    ∀ (regs : List (XReg × Nat × List CfiDirective)), (reloadsProg depth regs).prog.all frameSafe
  | [] => rfl
  | [y] => by simp [reloadsProg_one]
  | y :: z :: rest => by
    rw [reloadsProg_cons₂, List.all_append, reloadsProg_safe depth rest]
    rfl

theorem flatMap_stepProg_safe (lbl : Kraken.Label) {l : List Step}
    (hl : ∀ st ∈ l, st.isLoop = false) : (l.flatMap (stepProg lbl)).all frameSafe = true := by
  simp only [List.all_flatMap, List.all_eq_true]
  exact fun st h => List.all_eq_true.mp (stepProg_safe lbl (hl st h))

theorem flatMap_stepProg_safeIn (lbl : Kraken.Label) (l : List Step) :
    (l.flatMap (stepProg lbl)).all (frameSafeIn lbl) = true := by
  simp only [List.all_flatMap, List.all_eq_true]
  exact fun st _ => List.all_eq_true.mp (stepProg_safeIn lbl st)

namespace Geometry

variable (g : Geometry)

theorem enterProg_safeIn (lbl : Kraken.Label) : (g.enterProg lbl).all (frameSafeIn lbl) = true := by
  rw [enterProg_eq]
  split <;> simp only [List.all_append, stepProg_safeIn, flatMap_stepProg_safeIn,
    saveProg, gpSaveProg] <;>
    rw [all_safeIn_of_safe (storesProg_safe _ _), all_safeIn_of_safe (storesProg_safe _ _)] <;>
    rfl

theorem leaveProg_safe (hl : ∀ st ∈ g.epilogue, st.isLoop = false) :
    g.leaveProg.all frameSafe = true := by
  rcases List.eq_nil_or_concat g.epilogue with h | ⟨init, last, h⟩
  · rw [leaveProg_eq_nil g h]; exact reloadsProg_safe _ _
  · rw [List.concat_eq_append] at h
    rw [h] at hl
    rw [leaveProg_eq_snoc g h]
    simp only [List.all_append, stepProg_safe _ (hl last (by simp)),
      flatMap_stepProg_safe _ (fun st hs => hl st (List.mem_append_left _ hs)), reloadProg]
    rw [reloadsProg_safe]; rfl

theorem epilogueFrag_safe (hl : ∀ st ∈ g.epilogue, st.isLoop = false) (last : Bool) :
    (g.epilogueFrag last).prog.all frameSafe = true := by
  rw [epilogueFrag_prog, List.all_append, leaveProg_safe g hl, retProg_safe]
  rfl

end Geometry

/-- Code of safe directives is label-closed, resolver-free and call-free. -/
theorem closed_of_safe {p : Kraken.AArch64.Program} (h : p.all frameSafe = true) :
    p.flatMap Directive.usedLabels ⊆ Kraken.Program.labels p := by
  intro l hl
  obtain ⟨x, hx, hl⟩ := List.mem_flatMap.mp hl
  have := List.all_eq_true.mp h x hx
  simp only [frameSafe, Bool.and_eq_true, List.isEmpty_iff] at this
  rw [this.1.1] at hl
  cases hl

/-- Label-closed code: every label it uses, it defines. -/
abbrev LabelClosed (p : Kraken.AArch64.Program) : Prop :=
  p.flatMap Directive.usedLabels ⊆ Kraken.Program.labels p

theorem LabelClosed.append {p q : Kraken.AArch64.Program} (hp : LabelClosed p)
    (hq : LabelClosed q) : LabelClosed (p ++ q) := by
  intro l hl
  simp only [Kraken.Program.labels, List.flatMap_append, List.filterMap_append,
    List.mem_append] at hl ⊢
  rcases hl with hl | hl
  · exact .inl (hp hl)
  · exact .inr (hq hl)

theorem loopProg_closed (lbl : Kraken.Label) (q : Nat) : LabelClosed (loopProg lbl q) := by
  intro l hl
  obtain ⟨x, hx, hl⟩ := List.mem_flatMap.mp hl
  have h := List.all_eq_true.mp (loopProg_safeIn lbl q) x hx
  simp only [frameSafeIn, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  rw [h.1.1 l hl, loopProg_eq]
  simp [Kraken.Program.labels, List.filterMap_append]

theorem stepProg_closed (lbl : Kraken.Label) (st : Step) : LabelClosed (stepProg lbl st) := by
  cases hl : st.isLoop
  · exact closed_of_safe (stepProg_safe lbl hl)
  · cases st <;> simp only [Step.isLoop, reduceCtorEq] at hl
    exact loopProg_closed lbl _

theorem flatMap_stepProg_closed (lbl : Kraken.Label) :
    ∀ l : List Step, LabelClosed (l.flatMap (stepProg lbl))
  | [] => fun _ h => by simp at h
  | st :: l => by
    rw [List.flatMap_cons]
    exact (stepProg_closed lbl st).append (flatMap_stepProg_closed lbl l)

theorem Geometry.enterProg_closed (g : Geometry) (lbl : Kraken.Label) :
    LabelClosed (g.enterProg lbl) := by
  have hs : LabelClosed (g.saveProg.prog ++ g.gpSaveProg.prog) :=
    closed_of_safe (by
      rw [List.all_append, Geometry.saveProg, Geometry.gpSaveProg, storesProg_safe,
        storesProg_safe]; rfl)
  rw [Geometry.enterProg_eq]
  split
  · exact hs
  next st rest _ =>
    have := ((stepProg_closed lbl st).append hs).append (flatMap_stepProg_closed lbl rest)
    simpa only [List.append_assoc] using this

theorem resolverFreeB_of_safeIn {lbl : Kraken.Label} {p : Kraken.AArch64.Program}
    (h : p.all (frameSafeIn lbl) = true) : resolverFreeB p = true :=
  List.all_eq_true.mpr fun x hx => by
    have := List.all_eq_true.mp h x hx
    simp only [frameSafeIn, Bool.and_eq_true] at this
    exact this.1.2

theorem noCalls_of_safeIn [PACFunction] {R : SymbolResolver} {lbl : Kraken.Label}
    {p : Kraken.AArch64.Program} (h : p.all (frameSafeIn lbl) = true) :
    noCalls (alignedMachine R) p = true :=
  List.all_eq_true.mpr fun x hx => by
    have := List.all_eq_true.mp h x hx
    simp only [frameSafeIn, Bool.and_eq_true, Bool.not_eq_true'] at this
    simp [GuardedMachine.isCall, this.2]

theorem resolverFreeB_of_safe {p : Kraken.AArch64.Program} (h : p.all frameSafe = true) :
    resolverFreeB p = true :=
  List.all_eq_true.mpr fun x hx => by
    have := List.all_eq_true.mp h x hx
    simp only [frameSafe, Bool.and_eq_true] at this
    exact this.1.2

theorem noCalls_of_safe [PACFunction] {p : Kraken.AArch64.Program} (h : p.all frameSafe = true) :
    noCalls machine p = true :=
  List.all_eq_true.mpr fun x hx => by
    have := List.all_eq_true.mp h x hx
    simp only [frameSafe, Bool.and_eq_true, Bool.not_eq_true'] at this
    simp [GuardedMachine.isCall, this.2]

section

variable {R : SymbolResolver}

theorem alignedNoCalls_of_safe [PACFunction] {p : Kraken.AArch64.Program}
    (h : p.all frameSafe = true) :
    noCalls (alignedMachine R) p = true :=
  noCalls_of_safe h

/-- **The prologue is label-closed, resolver-free and call-free**, whatever its loop's label. -/
theorem enter_closed [PACFunction] (c : CheckedFrameConfig)
    (lbl : Kraken.Label := defaultProbeLabel) :
    (alignedMachine R).Closed (enter c lbl).prog :=
  (geometry c.cfg).enterProg_closed lbl
theorem enter_resolverFree (c : CheckedFrameConfig) (lbl : Kraken.Label := defaultProbeLabel) :
    resolverFreeB (enter c lbl).prog = true :=
  resolverFreeB_of_safeIn ((geometry c.cfg).enterProg_safeIn lbl)
theorem enter_noCalls [PACFunction] (c : CheckedFrameConfig)
    (lbl : Kraken.Label := defaultProbeLabel) :
    noCalls (alignedMachine R) (enter c lbl).prog = true :=
  noCalls_of_safeIn ((geometry c.cfg).enterProg_safeIn lbl)

/-- **The emitted probe loop carries no CFI**: a `probeLoop` step of the prologue runs with the
CFA on `x29` (`FrameConfig.probeLoop_fp`) and changes no CFA (`FrameConfig.probeLoop_cfa`), so
its fragment has no CFI directive: every instruction of the loop has the row in effect at the
loop's entry, which need not be the row of the instruction before it (after `.setFp`, the
`add x29, sp, #0` still has the `sp`-based row, and its CFI moves the CFA to `x29` from the next
address on). -/
theorem Geometry.enterStep_loop_cfi (cfg : FrameConfig) (lbl : Kraken.Label) {k q : Nat}
    (h : cfg.prologue[k]? = some (.probeLoop q)) :
    ((geometry cfg).enterStep lbl k (.probeLoop q)).cfi = [] := by
  simp [Geometry.enterStep, piece, cfaChange, cfg.probeLoop_cfa h]

/-- **The prologue's length, CFI (`enter_cfi`) and clobbers do not depend on its loop's
label.** -/
theorem enter_length (c : CheckedFrameConfig) (lbl : Kraken.Label) :
    (enter c lbl).prog.length = (enter c).prog.length :=
  (geometry c.cfg).enterProg_length lbl defaultProbeLabel

@[simp] theorem enter_clobbers (c : CheckedFrameConfig) (lbl : Kraken.Label) :
    (enter c lbl).clobbers = (enter c).clobbers := rfl

theorem enter_cfi (c : CheckedFrameConfig) (lbl : Kraken.Label) :
    (enter c lbl).cfi = (enter c).cfi :=
  (geometry c.cfg).enterCfi_label lbl defaultProbeLabel

/-- **The function's fragment's length and CFI do not depend on its loop's label**, so its
unwind rows are read from `fnFrag c parts` at the default label. -/
theorem fnFrag_shape (c : CheckedFrameConfig) (parts : List FnPart) (lbl : Kraken.Label) :
    (fnFrag c parts lbl).prog.length = (fnFrag c parts).prog.length ∧
      (fnFrag c parts lbl).cfi = (fnFrag c parts).cfi := by
  refine concat_shape ?_
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, enter_length, enter_cfi]

theorem fnFrag_length (c : CheckedFrameConfig) (parts : List FnPart) (lbl : Kraken.Label) :
    (fnFrag c parts lbl).prog.length = (fnFrag c parts).prog.length :=
  (fnFrag_shape c parts lbl).1

theorem fnFrag_cfi (c : CheckedFrameConfig) (parts : List FnPart) (lbl : Kraken.Label) :
    (fnFrag c parts lbl).cfi = (fnFrag c parts).cfi :=
  (fnFrag_shape c parts lbl).2

theorem geometry_epilogue_noLoop (c : CheckedFrameConfig) :
    ∀ st ∈ (geometry c.cfg).epilogue, st.isLoop = false := by
  rw [geometry_epilogue]; exact c.cfg.epilogue_noLoop

theorem leave_safe (c : CheckedFrameConfig) : (leave c).prog.all frameSafe = true :=
  (geometry c.cfg).leaveProg_safe (geometry_epilogue_noLoop c)

theorem epilogue_safe (c : CheckedFrameConfig) (last : Bool) :
    (epilogue c last).prog.all frameSafe = true :=
  (geometry c.cfg).epilogueFrag_safe (geometry_epilogue_noLoop c) last

/-- **The epilogue (without `ret`) is label-closed, resolver-free and call-free.** -/
theorem leave_closed [PACFunction] (c : CheckedFrameConfig) :
    (alignedMachine R).Closed (leave c).prog :=
  closed_of_safe (leave_safe c)
theorem leave_resolverFree (c : CheckedFrameConfig) : resolverFreeB (leave c).prog = true :=
  resolverFreeB_of_safe (leave_safe c)
theorem leave_noCalls [PACFunction] (c : CheckedFrameConfig) :
    noCalls (alignedMachine R) (leave c).prog = true :=
  alignedNoCalls_of_safe (leave_safe c)

/-- **The epilogue with `ret`** (final or early) is label-closed, resolver-free and call-free. -/
theorem epilogue_closed [PACFunction] (c : CheckedFrameConfig) (last : Bool) :
    (alignedMachine R).Closed (epilogue c last).prog :=
  closed_of_safe (epilogue_safe c last)
theorem epilogue_resolverFree (c : CheckedFrameConfig) (last : Bool) :
    resolverFreeB (epilogue c last).prog = true :=
  resolverFreeB_of_safe (epilogue_safe c last)
theorem epilogue_noCalls [PACFunction] (c : CheckedFrameConfig) (last : Bool) :
    noCalls (alignedMachine R) (epilogue c last).prog = true :=
  alignedNoCalls_of_safe (epilogue_safe c last)

theorem epilogue_prog (c : CheckedFrameConfig) (last : Bool) :
    (epilogue c last).prog = (leave c).prog ++ retProg c.cfg.pacRet :=
  (geometry c.cfg).epilogueFrag_prog last

theorem sign_safe (c : CheckedFrameConfig) : (sign c).prog.all frameSafe = true :=
  signProg_safe _

/-- **The signing is label-closed, resolver-free and call-free.** -/
theorem sign_closed [PACFunction] (c : CheckedFrameConfig) :
    (alignedMachine R).Closed (sign c).prog :=
  closed_of_safe (sign_safe c)
theorem sign_resolverFree (c : CheckedFrameConfig) : resolverFreeB (sign c).prog = true :=
  resolverFreeB_of_safe (sign_safe c)

/-- The return is label-closed and resolver-free. -/
theorem ret_closed [PACFunction] (c : CheckedFrameConfig) :
    (alignedMachine R).Closed (retProg c.cfg.pacRet) :=
  closed_of_safe (retProg_safe _)
theorem ret_resolverFree (c : CheckedFrameConfig) :
    resolverFreeB (retProg c.cfg.pacRet) = true :=
  resolverFreeB_of_safe (retProg_safe _)

end

end AArch64Asm.Frame
