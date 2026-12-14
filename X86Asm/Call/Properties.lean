/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Call.Classify

/-!
# Properties of `Call.classify`

For every signature and every list of unnamed arguments:

* the INTEGER argument registers used are exactly the first `gpUsed` of
  `%rdi, %rsi, %rdx, %rcx, %r8, %r9` (the hidden return pointer's `%rdi` first), with
  `gpUsed ≤ 6`, so no register is assigned twice (`gpRegs_nodup`);
* the SSE argument registers used are exactly `%xmm0`–`%xmm(sseUsed-1)` with `sseUsed ≤ 8`
  (`xmmRegs_eq`, `xmmRegs_nodup`);
* every stack slot is aligned to its argument's stack alignment and to 8, lies within
  `[0, stackSize)`, and the slots are in increasing order and don't overlap
  (`stack_aligned`, `stackSlots_disjoint`, `stackSlots_bounded`);
* a variadic call's `%al` is the number of SSE registers used, at most 8 (`al_eq`).
-/

@[expose] public section
open VerifiedAsm

open VerifiedAsm VerifiedAsm.Call
namespace X86Asm.Call

open CallLayout

/-! ## Rounding up -/

theorem Layout.alignUp_mod (n a : Nat) (h : 0 < a) : Layout.alignUp n a % a = 0 := by
  simp [Layout.alignUp, Nat.pos_iff_ne_zero.mp h, Nat.mul_mod_left]

theorem Layout.le_alignUp (n a : Nat) (h : 0 < a) : n ≤ Layout.alignUp n a := by
  simp only [Layout.alignUp, Nat.pos_iff_ne_zero.mp h, ite_false]
  have h1 := Nat.div_add_mod (n + a - 1) a
  have h2 := Nat.mod_lt (n + a - 1) h
  rw [Nat.mul_comm] at h1
  omega

theorem slotAlign_pos (t : CType) : 0 < slotAlign t := by
  simp only [slotAlign]; have := Nat.le_max_left 1 ((t.align + 7) / 8); omega

theorem slotAlign_mod8 (t : CType) : slotAlign t % 8 = 0 := by
  simp [slotAlign, Nat.mul_mod_right]

/-! ## Registers of one argument -/

theorem argPieces_gpr (size : Nat) (cs : List ArgClass) (eb gp sse : Nat) :
    (argPieces size cs eb gp sse).filterMap gprOf = (List.range' gp (numInt cs)).map intArgReg := by
  induction cs generalizing eb gp sse with
  | nil => simp [argPieces, numInt]
  | cons c cs ih =>
    cases c <;> simp [argPieces, numInt, gprOf, ih, List.range'_succ, List.filterMap_cons]

theorem argPieces_xmm (size : Nat) (cs : List ArgClass) (eb gp sse : Nat) :
    (argPieces size cs eb gp sse).filterMap xmmOf = List.range' sse (numSse cs) := by
  induction cs generalizing eb gp sse with
  | nil => simp [argPieces, numSse]
  | cons c cs ih =>
    cases c <;> simp [argPieces, numSse, xmmOf, ih, List.range'_succ, List.filterMap_cons]

/-! ## The assignment fold -/

theorem range'_split (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) :
    List.range' a (b - a) ++ List.range' b (c - b) = List.range' a (c - a) := by
  have := @List.range'_append_1 a (b - a) (c - b)
  rwa [show a + (b - a) = b by omega, show b - a + (c - b) = c - a by omega] at this

/-- The argument registers and stack slots of a list of placed arguments. -/
def gprsOf (as : List ArgInfo) : List Gpr := as.flatMap fun a => (argPiecesOf a).filterMap gprOf
def xmmsOf (as : List ArgInfo) : List Nat := as.flatMap fun a => (argPiecesOf a).filterMap xmmOf
def slotsOf (as : List ArgInfo) : List (Nat × Nat) := as.flatMap slotOf

theorem placeArg_regs (st : PlaceState) (t : CType) :
    let r := placeArg st t
    (argPiecesOf r.1).filterMap gprOf = (List.range' st.gp (r.2.gp - st.gp)).map intArgReg ∧
    (argPiecesOf r.1).filterMap xmmOf = List.range' st.sse (r.2.sse - st.sse) ∧
    st.gp ≤ r.2.gp ∧ st.sse ≤ r.2.sse ∧
    (st.gp ≤ 6 → r.2.gp ≤ 6) ∧ (st.sse ≤ 8 → r.2.sse ≤ 8) := by
  simp only [placeArg]
  split
  · rename_i h
    simp only [fitsInRegs, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [argPiecesOf, argPieces_gpr, argPieces_xmm]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | (congr 1; omega) | skip
    · congr 2; omega
  · simp [argPiecesOf]

theorem placeArgs_regs (st : PlaceState) (ts : List CType) :
    let r := placeArgs st ts
    gprsOf r.1 = (List.range' st.gp (r.2.gp - st.gp)).map intArgReg ∧
    xmmsOf r.1 = List.range' st.sse (r.2.sse - st.sse) ∧
    st.gp ≤ r.2.gp ∧ st.sse ≤ r.2.sse ∧
    (st.gp ≤ 6 → r.2.gp ≤ 6) ∧ (st.sse ≤ 8 → r.2.sse ≤ 8) := by
  induction ts generalizing st with
  | nil => simp [placeArgs, gprsOf, xmmsOf]
  | cons t ts ih =>
    obtain ⟨g1, x1, lg1, lx1, bg1, bx1⟩ := placeArg_regs st t
    obtain ⟨g2, x2, lg2, lx2, bg2, bx2⟩ := ih (placeArg st t).2
    simp only [placeArgs, gprsOf, xmmsOf, List.flatMap_cons] at *
    refine ⟨?_, ?_, by omega, by omega, fun h => bg2 (bg1 h), fun h => bx2 (bx1 h)⟩
    · rw [g1, g2, ← List.map_append, range'_split _ _ _ lg1 lg2]
    · rw [x1, x2, range'_split _ _ _ lx1 lx2]

theorem placeArg_stack (st : PlaceState) (t : CType) (h8 : st.stack % 8 = 0) :
    let r := placeArg st t
    st.stack ≤ r.2.stack ∧ r.2.stack % 8 = 0 ∧
    ∀ off, r.1.loc = .stack off →
      off % slotAlign r.1.ty = 0 ∧ st.stack ≤ off ∧ off + r.1.ty.size ≤ r.2.stack := by
  simp only [placeArg]
  split
  · simp_all
  · have hp := slotAlign_pos t
    have hm := Layout.alignUp_mod st.stack (slotAlign t) hp
    have hl := Layout.le_alignUp st.stack (slotAlign t) hp
    have h8' := slotAlign_mod8 t
    have hs := Layout.le_alignUp t.size 8 (by decide)
    have hs8 := Layout.alignUp_mod t.size 8 (by decide)
    have : Layout.alignUp st.stack (slotAlign t) % 8 = 0 := by
      rw [← Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h8'), hm]
    simp only [ArgLoc.stack.injEq]
    refine ⟨by omega, by omega, ?_⟩
    rintro off rfl
    exact ⟨hm, hl, by omega⟩

theorem placeArgs_stack (st : PlaceState) (ts : List CType) (h8 : st.stack % 8 = 0) :
    let r := placeArgs st ts
    st.stack ≤ r.2.stack ∧ r.2.stack % 8 = 0 ∧
    (∀ a ∈ r.1, ∀ off, a.loc = .stack off → off % slotAlign a.ty = 0) ∧
    (∀ p ∈ slotsOf r.1, st.stack ≤ p.1 ∧ p.1 + p.2 ≤ r.2.stack) ∧
    (slotsOf r.1).Pairwise (fun p q => p.1 + p.2 ≤ q.1) := by
  induction ts generalizing st with
  | nil => simp [placeArgs, slotsOf, h8]
  | cons t ts ih =>
    obtain ⟨l1, m1, s1⟩ := placeArg_stack st t h8
    obtain ⟨l2, m2, a2, b2, p2⟩ := ih (placeArg st t).2 m1
    simp only [placeArgs, slotsOf, List.flatMap_cons, List.mem_cons, forall_eq_or_imp] at *
    refine ⟨by omega, m2, ⟨fun off h => (s1 off h).1, a2⟩, ?_⟩
    rcases hloc : (placeArg st t).1.loc with ps | off
    · simp only [slotOf, hloc, List.nil_append]
      exact ⟨fun p hp => by have := b2 p hp; omega, p2⟩
    · obtain ⟨_, hlo, hhi⟩ := s1 off hloc
      simp only [slotOf, hloc, List.cons_append, List.nil_append, List.mem_cons,
        forall_eq_or_imp, List.pairwise_cons]
      refine ⟨⟨⟨hlo, by omega⟩, fun p hp => by have := b2 p hp; omega⟩,
        fun p hp => by have := b2 p hp; omega, p2⟩

/-! ## The layout of a call -/

section
variable (sig : Signature) (varArgs : List CType)

local notation "R" => placeArgs (initState (retLocOf sig.ret)) (sig.params ++ varArgs)

theorem classify_gpRegs :
    (classify sig varArgs).gpRegs = (List.range (classify sig varArgs).gpUsed).map intArgReg ∧
    (classify sig varArgs).gpUsed ≤ 6 := by
  have e1 : (classify sig varArgs).gpRegs =
      (if decide (retLocOf sig.ret = .memory) = true then [Gpr.rdi] else []) ++ gprsOf R.1 := rfl
  have e2 : (classify sig varArgs).gpUsed = R.2.gp := rfl
  obtain ⟨g, -, lg, -, bg, -⟩ := placeArgs_regs (initState (retLocOf sig.ret)) (sig.params ++ varArgs)
  rw [e1, e2, g, List.range_eq_range']
  by_cases h : retLocOf sig.ret = .memory
  · simp only [initState, h, decide_true, ite_true] at lg bg ⊢
    generalize placeArgs ⟨1, 0, 0, 16⟩ (sig.params ++ varArgs) = r at *
    refine ⟨?_, bg (by decide)⟩
    obtain ⟨k, hk⟩ : ∃ k, r.2.gp = k + 1 := ⟨r.2.gp - 1, by omega⟩
    rw [hk, List.range'_succ]
    simp [intArgReg]
  · simp only [initState, h, decide_false, ite_false, Bool.false_eq_true] at lg bg ⊢
    exact ⟨by simp, bg (by decide)⟩

theorem intArgReg_nodup : ∀ n : Fin 7, ((List.range n).map intArgReg).Nodup := by decide

/-- No INTEGER argument register is assigned twice. -/
theorem gpRegs_nodup : (classify sig varArgs).gpRegs.Nodup := by
  obtain ⟨h, b⟩ := classify_gpRegs sig varArgs
  rw [h]; exact intArgReg_nodup ⟨_, Nat.lt_succ_of_le b⟩

theorem classify_xmmRegs :
    (classify sig varArgs).xmmRegs = List.range (classify sig varArgs).sseUsed ∧
    (classify sig varArgs).sseUsed ≤ 8 := by
  have e1 : (classify sig varArgs).xmmRegs = xmmsOf R.1 := rfl
  have e2 : (classify sig varArgs).sseUsed = R.2.sse := rfl
  obtain ⟨-, x, -, -, -, bx⟩ := placeArgs_regs (initState (retLocOf sig.ret)) (sig.params ++ varArgs)
  rw [e1, e2, x, List.range_eq_range']
  exact ⟨by simp [initState], bx (by simp [initState])⟩

/-- No SSE argument register is assigned twice, and only `%xmm0`–`%xmm7` are used. -/
theorem xmmRegs_nodup : (classify sig varArgs).xmmRegs.Nodup ∧
    ∀ i ∈ (classify sig varArgs).xmmRegs, i < 8 := by
  obtain ⟨h, b⟩ := classify_xmmRegs sig varArgs
  rw [h]
  exact ⟨List.nodup_range, fun i hi => by have := List.mem_range.mp hi; omega⟩

theorem classify_stack :
    let l := classify sig varArgs
    l.stackSize % 8 = 0 ∧
    (∀ a ∈ l.args, ∀ off, a.loc = .stack off → off % slotAlign a.ty = 0 ∧ off % 8 = 0) ∧
    (∀ p ∈ l.stackSlots, p.1 + p.2 ≤ l.stackSize) ∧
    l.stackSlots.Pairwise (fun p q => p.1 + p.2 ≤ q.1) := by
  have e1 : (classify sig varArgs).args = R.1 := rfl
  have e2 : (classify sig varArgs).stackSize = R.2.stack := rfl
  have e3 : (classify sig varArgs).stackSlots = slotsOf R.1 := rfl
  obtain ⟨-, m, a, b, p⟩ := placeArgs_stack (initState (retLocOf sig.ret)) (sig.params ++ varArgs) rfl
  simp only [e1, e2, e3]
  refine ⟨m, fun x hx off h => ?_, fun q hq => (b q hq).2, p⟩
  have h1 := a x hx off h
  exact ⟨h1, Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (slotAlign_mod8 x.ty)) (Nat.dvd_of_mod_eq_zero h1))⟩

/-- Stack slots are aligned (to their argument's stack alignment, hence to 8). -/
theorem stack_aligned : ∀ a ∈ (classify sig varArgs).args, ∀ off, a.loc = .stack off →
    off % slotAlign a.ty = 0 ∧ off % 8 = 0 := (classify_stack sig varArgs).2.1

/-- Stack slots are in increasing order and don't overlap. -/
theorem stackSlots_disjoint :
    (classify sig varArgs).stackSlots.Pairwise (fun p q => p.1 + p.2 ≤ q.1) :=
  (classify_stack sig varArgs).2.2.2

/-- Stack slots lie within the stack-argument area. -/
theorem stackSlots_bounded : ∀ p ∈ (classify sig varArgs).stackSlots,
    p.1 + p.2 ≤ (classify sig varArgs).stackSize :=
  (classify_stack sig varArgs).2.2.1

/-- A variadic call's `%al` is the number of vector registers used, at most 8. -/
theorem al_eq (h : sig.variadic = true) :
    (classify sig varArgs).al = some (classify sig varArgs).xmmRegs.length ∧
    (classify sig varArgs).xmmRegs.length ≤ 8 := by
  obtain ⟨hx, b⟩ := classify_xmmRegs sig varArgs
  rw [hx, List.length_range]
  exact ⟨by simp only [classify, h, ite_true], b⟩

/-- A non-variadic call has no `%al` requirement. -/
theorem al_none (h : sig.variadic = false) : (classify sig varArgs).al = none := by
  simp [classify, h]

/-- With a hidden return pointer, `%rdi` carries it. -/
theorem sret_rdi (h : (classify sig varArgs).sret = true) :
    (classify sig varArgs).gpRegs.head? = some .rdi := by
  have := (classify_gpRegs sig varArgs).1
  simp only [gpRegs, h, ite_true, List.singleton_append, List.head?_cons] at this ⊢

end

end X86Asm.Call
