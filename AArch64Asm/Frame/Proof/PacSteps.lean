/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Program.PacFix
public import AArch64Asm.Frame.Proof.Bti

/-!
# The PAC check's transfer over the frame's code

Milestone 21, step 21.10b. What `Pac.next` makes of each instruction the frame code emits
(`nextD_subSp`, `nextD_push`, `nextD_pop`, …), and of its sequences (`run`): `movInto` puts its
value in the trace's `x16` (`run_movInto`), and a step's code moves the trace's `sp` as the step
moves the frame's depth (`run_subSp`, `run_addSp`, `run_simple`).
-/

@[expose] public section

open VerifiedAsm
open Kraken.AArch64

namespace AArch64Asm.Pac.Gen

open Frame

/-- The transfer of a directive: an instruction's, nothing for the others. -/
def nextD (σ : St) : Directive → St
  | .instr i => next σ i
  | _ => σ

/-- The transfer of straight code. -/
def run (σ : St) (c : Code) : St := c.foldl nextD σ

@[simp] theorem run_nil (σ : St) : run σ [] = σ := rfl
@[simp] theorem run_cons (σ : St) (d : Directive) (c : Code) :
    run σ (d :: c) = run (nextD σ d) c := rfl
theorem run_append (σ : St) (a b : Code) : run σ (a ++ b) = run (run σ a) b := by
  simp [run, List.foldl_append]

theorem toInt_ofNat {n : Nat} (h : n < 2 ^ 63) : (Int64.ofNat n).toInt = n :=
  Int64.toInt_ofNat_of_lt h

theorem toInt_ofInt {v : Int} (h0 : -2 ^ 63 ≤ v) (h1 : v < 2 ^ 63) :
    (Int64.ofInt v).toInt = v := by
  rw [Int64.toInt_ofInt]
  exact Int.bmod_eq_of_le (by simp [Int64.size]; omega) (by simp [Int64.size]; omega)

theorem bmod_of {v : Int} (h0 : -2 ^ 63 ≤ v) (h1 : v < 2 ^ 63) : v.bmod Int64.size = v :=
  Int.bmod_eq_of_le (by simp [Int64.size]; omega) (by simp [Int64.size]; omega)

/-- Kraken's derived `==` on registers is equality. -/
theorem xreg_beq (a b : XReg) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

theorem writes_append (a b : Writes) : a ++ b = ⟨a.xregs ++ b.xregs, a.sp || b.sp⟩ := rfl

/-- The states the frame code is traced from have no copy of the authenticated value. -/
def NoCopy (σ : St) : Prop := σ.copy = none

/-! ## Instructions -/

section
variable {σ : St}

/-- The common simp set of an instruction's transfer. -/
syntax "pac_next" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| pac_next) => `(tactic| (simp only [nextD, Emit.ins, next, Writes.ofInstr, Writes.ofOp,
    Writes.ofSp, Writes.ofZr, Writes.ofAddr, Writes.ofAddrOrLit, spAfter, fpAfter, c16After,
    lrAfter, lrLoad, amt, imm12, immAmt, cnst, copyAfter, copyAfter.kept, movOf, store, phaseAfter,
    isCallI, wbAddr, wbAmt, addrAt, uAddrAt, bAddrAt, isX30, isX16, isX16Ext, spReg, xs, xz,
    x16uxtx, subImm, addImm, stpSp, ldpSp, strSp, ldrSp, spAddr, probeInstr, paciaspInstr,
    autiaspInstr, retaaInstr, retInstr, depthOf, storeSlot, writes_append]; try simp [xreg_beq,
    -Int64.toInt_ofNat', -Int64.toInt_ofInt, -Int64.ofInt_neg, -Int64.toInt_neg]))
  | `(tactic| pac_next [$ts,*]) => `(tactic| (simp only [nextD, Emit.ins, next, Writes.ofInstr, Writes.ofOp,
    Writes.ofSp, Writes.ofZr, Writes.ofAddr, Writes.ofAddrOrLit, spAfter, fpAfter, c16After,
    lrAfter, lrLoad, amt, imm12, immAmt, cnst, copyAfter, copyAfter.kept, movOf, store, phaseAfter,
    isCallI, wbAddr, wbAmt, addrAt, uAddrAt, bAddrAt, isX30, isX16, isX16Ext, spReg, xs, xz,
    x16uxtx, subImm, addImm, stpSp, ldpSp, strSp, ldrSp, spAddr, probeInstr, paciaspInstr,
    autiaspInstr, retaaInstr, retInstr, depthOf, storeSlot, writes_append, $ts,*]; try simp [xreg_beq,
    -Int64.toInt_ofNat', -Int64.toInt_ofInt, -Int64.ofInt_neg, -Int64.toInt_neg, $ts,*]))

theorem nextD_paciasp (hc : NoCopy σ) :
    nextD σ paciaspInstr = { σ with lr := .signed .A, ph := some .body } := by
  obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
  simp only [NoCopy] at hc; subst hc
  pac_next

theorem nextD_subSp {n : Nat} (hn : n < 2 ^ 12) (hi : Bool) :
    nextD σ (subImm spReg spReg n hi) =
      { σ with sp := σ.sp.map (· + (if hi then n * 4096 else n)) } := by
  obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
  cases hi <;> cases sp <;> cases copy <;>
    pac_next [toInt_ofNat (show n < 2 ^ 63 by omega)]

theorem nextD_addSp {n : Nat} (hn : n < 2 ^ 12) (hi : Bool) :
    nextD σ (addImm spReg spReg n hi) =
      { σ with sp := σ.sp.map (· - (if hi then n * 4096 else n)) } := by
  obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
  cases hi <;> cases sp <;> cases copy <;>
    pac_next [toInt_ofNat (show n < 2 ^ 63 by omega)]

theorem nextD_setFp (hc : NoCopy σ) :
    nextD σ (addImm (xs .X29) spReg 0) = { σ with fp := σ.sp } := by
  obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
  simp only [NoCopy] at hc; subst hc
  cases sp <;> pac_next

theorem nextD_fromFp : nextD σ (addImm spReg (xs .X29) 0) = { σ with sp := σ.fp } := by
  obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
  cases fp <;> cases copy <;> pac_next

theorem nextD_subX16 : nextD σ (Emit.ins (.SUB_e spReg spReg x16uxtx)) =
    { σ with sp := σ.sp.bind fun d => σ.c16.map fun k => d + k } := by
  obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
  cases sp <;> cases c16 <;> cases copy <;> pac_next

theorem nextD_addX16 : nextD σ (Emit.ins (.ADD_e spReg spReg x16uxtx)) =
    { σ with sp := σ.sp.bind fun d => σ.c16.map fun k => d - k } := by
  obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
  cases sp <;> cases c16 <;> cases copy <;> pac_next

theorem half_ofNat {v : Nat} (hv : v < 65536) : half (.int64 (.ofNat v)) = some v := by
  simp only [half, cnst, toInt_ofNat (show v < 2 ^ 63 by omega)]
  rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]; simp

theorem nextD_movz {v s : Nat} (hc : NoCopy σ) (hv : v < 65536)
    (hs : s = 0 ∨ s = 16 ∨ s = 32 ∨ s = 48) :
    nextD σ (Emit.ins (.MOVZ (xz .X16) (.int64 (.ofNat v)) (movShift s))) =
      { σ with c16 := some (v * 2 ^ s) } := by
  obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
  simp only [NoCopy] at hc; subst hc
  pac_next [half_ofNat hv, movShift_toNat hs]

theorem nextD_movk {v s : Nat} (hc : NoCopy σ) (hv : v < 65536)
    (hs : s = 0 ∨ s = 16 ∨ s = 32 ∨ s = 48) :
    nextD σ (Emit.ins (.MOVK (xz .X16) (.int64 (.ofNat v)) (movShift s))) =
      { σ with c16 := σ.c16.map fun c => c - c / 2 ^ s % 65536 * 2 ^ s + v * 2 ^ s } := by
  obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
  simp only [NoCopy] at hc; subst hc
  cases c16 <;> pac_next [half_ofNat hv, movShift_toNat hs]

theorem nextD_autiasp (hc : NoCopy σ) :
    nextD σ autiaspInstr = { σ with lr := .authed, ph := some .post } := by
  obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
  simp only [NoCopy] at hc; subst hc
  pac_next

theorem nextD_probe : nextD σ probeInstr = σ := by
  obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
  cases copy <;> pac_next

set_option maxRecDepth 8000 in
theorem nextD_decX16 (hc : NoCopy σ) :
    nextD σ (subImm (xs .X16) (xs .X16) 1) = { σ with c16 := none } := by
  obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
  simp only [NoCopy] at hc; subst hc
  pac_next

theorem nextD_push {d : Int} {k : PACKey} {n : Nat} (hc : NoCopy σ) (hn : n < 2 ^ 62)
    (hd : σ.sp = some d) (hl : σ.lr = .signed k) :
    nextD σ (stpSp .X29 .X30 (-(n : Int)) (some .Pre)) =
      { σ with sp := some (d + n), slot := some (d + n - 8, k) } := by
  obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
  simp only [NoCopy] at hc hd hl; subst hc hd hl
  pac_next [toInt_ofInt (v := -(n : Int)) (by omega) (by omega)]

set_option maxRecDepth 8000 in
theorem nextD_pop {d : Int} {n : Nat} (hc : NoCopy σ) (hn : n < 2 ^ 62) (hd : σ.sp = some d) :
    nextD σ (ldpSp .X29 .X30 n (some .Post)) =
      { σ with sp := some (d - n), fp := none,
               lr := match σ.slot with
                 | some (s, k) => if d - 8 = s then .signed k else .other
                 | none => .other } := by
  obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
  simp only [NoCopy] at hc hd; subst hc hd
  rcases slot with _ | ⟨s, k⟩ <;>
    pac_next [toInt_ofInt (v := (n : Int)) (by omega) (by omega)]

end

/-! ## Sequences -/

section
variable {σ : St}

theorem noCopy_with {σ : St} (h : NoCopy σ) {sp fp : Option Int} {lr : Val}
    {slot : Option (Int × PACKey)} {c16 : Option Nat} {ph : Option Phase} :
    NoCopy { σ with sp := sp, fp := fp, lr := lr, slot := slot, c16 := c16, ph := ph } := h

theorem movk_add {c v s : Nat} (h : c < 2 ^ s) :
    c - c / 2 ^ s % 65536 * 2 ^ s + v * 2 ^ s = c + v * 2 ^ s := by
  rw [Nat.div_eq_of_lt h]; simp

theorem run_movPart (hc : NoCopy σ) {n s c : Nat} (hs : s = 16 ∨ s = 32 ∨ s = 48)
    (h16 : σ.c16 = some c) (hlt : c < 2 ^ s) :
    run σ ((Adjust.movPart n s).map fun (v, s) =>
        Emit.ins (.MOVK (xz .X16) (.int64 (.ofNat v)) (movShift s))) =
      { σ with c16 := some (c + n / 2 ^ s % 2 ^ 16 * 2 ^ s) } := by
  unfold Adjust.movPart
  split
  · rename_i h; rw [h]; simp only [List.map_nil, run_nil, Nat.zero_mul, Nat.add_zero]
    rw [← h16]
  · simp only [List.map_cons, List.map_nil, run_cons, run_nil]
    rw [nextD_movk hc (Nat.mod_lt _ (by decide)) (by omega), h16]
    simp only [Option.map_some, movk_add hlt]

theorem noCopy_c16 {σ : St} (h : NoCopy σ) (c : Option Nat) : NoCopy { σ with c16 := c } := h

/-- **`movInto x16 n` puts `n` in the trace's `x16`.** -/
theorem run_movInto (hc : NoCopy σ) {n : Nat} (hn : n < 2 ^ 64) :
    run σ (movInto .X16 n) = { σ with c16 := some n } := by
  unfold movInto Adjust.movParts
  simp only [List.map_append, run_cons, run_append]
  rw [nextD_movz hc (Nat.mod_lt _ (by decide)) (by omega)]
  rw [run_movPart (σ := { σ with c16 := some (n % 2 ^ 16 * 2 ^ 0) }) (noCopy_c16 hc _)
    (by omega) rfl (by omega)]
  rw [run_movPart (σ := { σ with c16 := some (n % 2 ^ 16 * 2 ^ 0 + n / 2 ^ 16 % 2 ^ 16 * 2 ^ 16) })
    (noCopy_c16 hc _) (by omega) rfl (by omega)]
  rw [run_movPart (σ := { σ with c16 := some (n % 2 ^ 16 * 2 ^ 0 + n / 2 ^ 16 % 2 ^ 16 * 2 ^ 16 +
    n / 2 ^ 32 % 2 ^ 16 * 2 ^ 32) }) (noCopy_c16 hc _) (by omega) rfl (by omega)]
  have : n % 2 ^ 16 * 2 ^ 0 + n / 2 ^ 16 % 2 ^ 16 * 2 ^ 16 + n / 2 ^ 32 % 2 ^ 16 * 2 ^ 32 +
      n / 2 ^ 48 % 2 ^ 16 * 2 ^ 48 = n := by
    have h' : n < 18446744073709551616 := hn
    show n % 65536 * 1 + n / 65536 % 65536 * 65536 + n / 4294967296 % 65536 * 4294967296 +
      n / 281474976710656 % 65536 * 281474976710656 = n
    omega
  rw [this]

/-- **A `sub sp` adjustment moves the trace's `sp` down by its amount** (`x16` aside). -/
theorem run_subSp (hc : NoCopy σ) {n : Nat} (hn : n < 2 ^ 62) :
    ∃ c, run σ (subSp (Adjust.of n)) = { σ with sp := σ.sp.map (· + n), c16 := c } := by
  unfold Adjust.of
  by_cases h0 : n = 0
  · subst h0; exact ⟨σ.c16, by cases σ with | mk sp => cases sp <;> simp [subSp]⟩
  by_cases h1 : n < 2 ^ 12
  · refine ⟨σ.c16, ?_⟩
    simp only [h0, h1, ite_false, ite_true, subSp, run_cons, run_nil, nextD_subSp h1 false]
    simp
  by_cases h2 : n < 2 ^ 24
  · refine ⟨σ.c16, ?_⟩
    simp only [h0, h1, h2, ite_false, ite_true, subSp, run_cons]
    rw [nextD_subSp (by omega) true]
    by_cases h3 : n % 2 ^ 12 = 0
    · simp only [h3, ite_true, run_nil]
      cases σ with | mk sp => cases sp <;> simp <;> omega
    · simp only [h3, ite_false, run_cons, run_nil]
      rw [nextD_subSp (by omega) false]
      cases σ with | mk sp => cases sp <;> simp <;> omega
  · refine ⟨some n, ?_⟩
    simp only [h0, h1, h2, ite_false, subSp, run_append,
      run_movInto hc (show n < 2 ^ 64 by omega), run_cons, run_nil, nextD_subX16]
    cases σ with | mk sp => cases sp <;> simp

/-- **An `add sp` adjustment moves the trace's `sp` up by its amount** (`x16` aside). -/
theorem run_addSp (hc : NoCopy σ) {n : Nat} (hn : n < 2 ^ 62) :
    ∃ c, run σ (addSp (Adjust.of n)) = { σ with sp := σ.sp.map (· - n), c16 := c } := by
  unfold Adjust.of
  by_cases h0 : n = 0
  · subst h0; exact ⟨σ.c16, by cases σ with | mk sp => cases sp <;> simp [addSp]⟩
  by_cases h1 : n < 2 ^ 12
  · refine ⟨σ.c16, ?_⟩
    simp only [h0, h1, ite_false, ite_true, addSp, run_cons, run_nil, nextD_addSp h1 false]
    simp
  by_cases h2 : n < 2 ^ 24
  · refine ⟨σ.c16, ?_⟩
    simp only [h0, h1, h2, ite_false, ite_true, addSp, run_append]
    by_cases h3 : n % 2 ^ 12 = 0
    · simp only [h3, ite_true, run_nil, run_cons]
      rw [nextD_addSp (by omega) true]
      cases σ with | mk sp => cases sp <;> simp <;> omega
    · simp only [h3, ite_false, run_cons, run_nil]
      rw [nextD_addSp (by omega) false, nextD_addSp (by omega) true]
      cases σ with | mk sp => cases sp <;> simp <;> omega
  · refine ⟨some n, ?_⟩
    simp only [h0, h1, h2, ite_false, addSp, run_append,
      run_movInto hc (show n < 2 ^ 64 by omega), run_cons, run_nil, nextD_addX16]
    cases σ with | mk sp => cases sp <;> simp

end

/-! ## Stores and reloads -/

section
variable {σ : St}

/-- A register the frame code stores or reloads besides the record: not `x16`, `x29` or `x30`. -/
def Plainreg (r : XReg) : Prop := r ≠ .X16 ∧ r ≠ .X29 ∧ r ≠ .X30

theorem nextD_stp {a b : XReg} {off d : Int} (hc : NoCopy σ) (ha : a ≠ .X30) (hb : b ≠ .X30)
    (h0 : -2 ^ 63 ≤ off) (h1 : off < 2 ^ 63) (hd : σ.sp = some d)
    (hno : ∀ s k, σ.slot = some (s, k) → overlaps (d - off) 16 s = false) :
    nextD σ (stpSp a b off) = σ := by
  obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
  simp only [NoCopy] at hc hd hno; subst hc hd
  rcases slot with _ | ⟨s, k⟩
  · pac_next [toInt_ofInt h0 h1]
    simp [ha, hb]
  · have := hno s k rfl
    pac_next [toInt_ofInt h0 h1]
    simp_all

theorem nextD_str {a : XReg} {off : Nat} {d : Int} (hc : NoCopy σ) (ha : a ≠ .X30)
    (h1 : off < 2 ^ 62) (hd : σ.sp = some d)
    (hno : ∀ s k, σ.slot = some (s, k) → overlaps (d - off) 8 s = false) :
    nextD σ (strSp a off) = σ := by
  obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
  simp only [NoCopy] at hc hd hno; subst hc hd
  rcases slot with _ | ⟨s, k⟩
  · pac_next [toInt_ofInt (v := (off : Int)) (by omega) (by omega)]
    simp [ha]
  · have := hno s k rfl
    pac_next [toInt_ofInt (v := (off : Int)) (by omega) (by omega)]
    simp_all

theorem nextD_ldp {a b : XReg} {off : Int} (hc : NoCopy σ) (ha : Plainreg a) (hb : Plainreg b) :
    nextD σ (ldpSp a b off) = σ := by
  obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
  simp only [NoCopy] at hc; subst hc
  obtain ⟨a1, a2, a3⟩ := ha; obtain ⟨b1, b2, b3⟩ := hb
  pac_next
  simp [Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm b1, Ne.symm b2, Ne.symm b3, a3, b3]

theorem nextD_ldr {a : XReg} {off : Nat} (hc : NoCopy σ) (ha : Plainreg a) :
    nextD σ (ldrSp a off) = σ := by
  obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
  simp only [NoCopy] at hc; subst hc
  obtain ⟨a1, a2, a3⟩ := ha
  pac_next
  simp [Ne.symm a1, Ne.symm a2, Ne.symm a3, a3]

/-- **The stores of the saved registers leave the trace's state**, when they miss the save
cell. -/
theorem run_storesProg (hc : NoCopy σ) {depth : Nat} (hdep : depth < 2 ^ 62)
    (hd : σ.sp = some depth) :
    ∀ regs : List (XReg × Nat × List CfiDirective),
      (∀ x ∈ regs, x.1 ≠ .X30 ∧ x.2.1 ≤ depth ∧ ∀ s k, σ.slot = some (s, k) → (x.2.1 : Int) + 8 ≤ s) →
      run σ (storesProg depth regs).prog = σ
  | [], _ => by rw [storesProg_nil]; rfl
  | [x], h => by
    rw [storesProg_one]
    obtain ⟨h1, h2, h3⟩ := h x (by simp)
    simp only [run_cons, run_nil]
    refine nextD_str hc h1 (by omega) hd fun s k hs => ?_
    have := h3 s k hs
    simp only [overlaps, decide_eq_false_iff_not]; omega
  | x :: y :: rest, h => by
    rw [storesProg_cons₂]
    obtain ⟨h1, h2, h3⟩ := h x (by simp)
    obtain ⟨h1', -, -⟩ := h y (by simp)
    simp only [run_cons]
    rw [nextD_stp hc h1 h1' (by omega) (by omega) hd fun s k hs => ?_]
    · exact run_storesProg hc hdep hd rest fun z hz => h z (by simp [hz])
    · have := h3 s k hs
      simp only [overlaps, decide_eq_false_iff_not]; omega

/-- **The reloads of the saved registers leave the trace's state.** -/
theorem run_reloadsProg (hc : NoCopy σ) {depth : Nat} :
    ∀ regs : List (XReg × Nat × List CfiDirective), (∀ x ∈ regs, Plainreg x.1) →
      run σ (reloadsProg depth regs).prog = σ
  | [], _ => by rw [reloadsProg_nil]; rfl
  | [x], h => by
    rw [reloadsProg_one]
    simp only [run_cons, run_nil]
    exact nextD_ldr hc (h x (by simp))
  | x :: y :: rest, h => by
    rw [reloadsProg_cons₂, run_append, run_reloadsProg hc rest fun z hz => h z (by simp [hz])]
    simp only [run_cons, run_nil]
    exact nextD_ldp hc (h x (by simp)) (h y (by simp))

end

/-! ## Instructions that touch only scratch registers -/

/-- An instruction that writes neither `sp`, `x29` nor `x30`, stores nothing and is no signing
or authentication: the trace's state changes only in `x16`. -/
def plainB : Directive → Bool
  | .instr i =>
    !(Writes.ofInstr i).sp && !(Writes.ofInstr i).xregs.contains .X29 &&
      !(Writes.ofInstr i).xregs.contains .X30 && (store i).isNone && !isSign i &&
      (authKey i).isNone
  | _ => false

section
variable {σ : St}

theorem phaseAfter_of {i : Instr} (hs : isSign i = false) (ha : authKey i = none)
    (p : Option Phase) : phaseAfter p i = p := by
  rcases i with ⟨w, op⟩
  cases op <;> first | rfl | simp_all [isSign, authKey]

theorem nextD_plain {d : Directive} (hd : plainB d = true) (hc : NoCopy σ)
    (hl : σ.lr ≠ .authed) : ∃ c, nextD σ d = { σ with c16 := c } := by
  cases d with
  | instr i =>
    simp only [plainB, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hd
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hd
    refine ⟨if isCallI i then none else if (Writes.ofInstr i).xregs.contains .X16 then
      c16After σ i else σ.c16, ?_⟩
    simp only [nextD, next, h1, h2, h3, h4, Bool.false_eq_true, ite_false]
    obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
    simp only [NoCopy] at hc; subst hc
    simp only [St.mk.injEq, true_and, phaseAfter_of h5 h6, and_true]
    unfold copyAfter copyAfter.kept
    split
    · simp only at hl; simp [hl]
    · rfl
  | _ => simp [plainB] at hd

theorem run_plain {c : Code} (hd : ∀ d ∈ c, plainB d = true) (hc : NoCopy σ)
    (hl : σ.lr ≠ .authed) : ∃ k, run σ c = { σ with c16 := k } := by
  induction c generalizing σ with
  | nil => exact ⟨σ.c16, by cases σ; rfl⟩
  | cons d c ih =>
    obtain ⟨k, hk⟩ := nextD_plain (hd d (by simp)) hc hl
    rw [run_cons, hk]
    obtain ⟨k', hk'⟩ := ih (fun e he => hd e (by simp [he])) (σ := { σ with c16 := k }) hc hl
    exact ⟨k', by rw [hk']⟩

theorem movInto_plain {r : XReg} (h29 : r ≠ .X29) (h30 : r ≠ .X30) (n : Nat) :
    ∀ d ∈ movInto r n, plainB d = true := by
  intro d hd
  unfold movInto at hd
  split at hd
  · simp at hd
  · simp only [List.mem_cons, List.mem_map] at hd
    rcases hd with rfl | ⟨_, _, rfl⟩ <;>
      simp [plainB, Emit.ins, Writes.ofInstr, Writes.ofOp, Writes.ofZr, xz, store, isSign,
        authKey, xreg_beq, Ne.symm h29, Ne.symm h30]

theorem nextD_andSp (hc : NoCopy σ) {k : Nat} :
    nextD σ (Emit.ins (.AND_i spReg (xz .X16) (.int64 (-(.ofNat (2 ^ k)))))) =
      { σ with sp := none } := by
  obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
  simp only [NoCopy] at hc; subst hc
  pac_next

theorem run_plain_and (hc : NoCopy σ) (hl : σ.lr ≠ .authed) {c : Code}
    (hp : ∀ d ∈ c, plainB d = true) (k : Nat) :
    ∃ x, run σ (c ++ [Emit.ins (.AND_i spReg (xz .X16) (.int64 (-(.ofNat (2 ^ k)))))]) =
      { σ with sp := none, c16 := x } := by
  obtain ⟨x, hx⟩ := run_plain hp hc hl
  refine ⟨x, ?_⟩
  rw [run_append, hx, run_cons, run_nil]
  exact nextD_andSp (σ := { σ with c16 := x }) hc

/-- **The realignment** leaves `sp` unknown (and `x16`). -/
theorem run_realign (hc : NoCopy σ) (hl : σ.lr ≠ .authed) (a : Adjust) (k : Nat) :
    ∃ c, run σ (realignProg a k) = { σ with sp := none, c16 := c } := by
  cases a with
  | reg n =>
    refine run_plain_and hc hl (fun d hd => ?_) k
    simp only [List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact movInto_plain (by decide) (by decide) n d hd
    · rfl
  | shifted hi lo =>
    refine run_plain_and hc hl (fun d hd => ?_) k
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · rfl
    · split at hd
      · simp at hd
      · simp only [List.mem_singleton] at hd; subst hd; rfl
  | none =>
    refine run_plain_and hc hl (fun d hd => ?_) k
    simp only [List.mem_singleton] at hd; subst hd; rfl
  | imm n =>
    refine run_plain_and hc hl (fun d hd => ?_) k
    simp only [List.mem_singleton] at hd; subst hd; rfl

end

/-! ## Steps -/

/-- What the trace knows of `x29` in the prologue, from the tracked CFA: the record's depth once
`setFp` has based the CFA on `x29`, nothing before. -/
def fpRel (t : Track) : Option Int := if t.cfa.reg = dwarfFp then some (t.cfa.offset : Int) else none

/-- The prologue's steps the trace follows exactly: `sub sp`, `setFp` and a probe. -/
inductive Simple : Step → Prop
  | down {n : Nat} : n < 2 ^ 62 → Simple (.down n)
  | setFp : Simple .setFp
  | probe : Simple .probe

section
variable {σ : St}

theorem run_down (hc : NoCopy σ) {n : Nat} (hn : n < 2 ^ 62) (lbl : Kraken.Label) :
    ∃ c, run σ (stepProg lbl (.down n)) = { σ with sp := σ.sp.map (· + n), c16 := c } :=
  run_subSp hc hn

theorem run_up (hc : NoCopy σ) {n : Nat} (hn : n < 2 ^ 62) (lbl : Kraken.Label) :
    ∃ c, run σ (stepProg lbl (.up n)) = { σ with sp := σ.sp.map (· - n), c16 := c } :=
  run_addSp hc hn

/-- **`add sp, sp` steps** move the trace's `sp` up by their total. -/
theorem run_ups (lbl : Kraken.Label) :
    ∀ (l : List Nat) (σ : St), NoCopy σ → (∀ n ∈ l, n < 2 ^ 62) →
      ∃ c, run σ ((l.map .up).flatMap (stepProg lbl)) =
        { σ with sp := σ.sp.map (· - l.sum), c16 := c }
  | [], σ, _, _ => ⟨σ.c16, by cases σ with | mk sp => cases sp <;> simp⟩
  | n :: l, σ, hc, hl => by
    obtain ⟨c, hc'⟩ := run_up hc (hl n (by simp)) lbl
    simp only [List.map_cons, List.flatMap_cons, run_append, hc']
    obtain ⟨c', hc''⟩ := run_ups lbl l { σ with sp := σ.sp.map (· - n), c16 := c } hc
      (fun m hm => hl m (by simp [hm]))
    refine ⟨c', ?_⟩
    rw [hc'']
    cases σ with | mk sp => cases sp <;> simp; omega

theorem dwarfSp_ne_fp : (dwarfSp = dwarfFp) = False := by simp [dwarfSp, dwarfFp]

/-- **The simple steps** move the trace's `sp` and `x29` as they move the tracked depth and
CFA. -/
theorem run_simple (lbl : Kraken.Label) :
    ∀ (l : List Step) (t : Track) (σ : St), (∀ s ∈ l, Simple s) → NoCopy σ →
      σ.lr ≠ .authed → σ.sp = some (t.depth : Int) → σ.fp = fpRel t →
      ∃ c, run σ (l.flatMap (stepProg lbl)) =
        { σ with sp := some ((Step.run l t).depth : Int), fp := fpRel (Step.run l t), c16 := c }
  | [], t, σ, _, _, _, hs, hf => ⟨σ.c16, by
      obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
      simp only at hs hf; subst hs hf; rfl⟩
  | s :: l, t, σ, hl, hc, hla, hs, hf => by
    have hl' : ∀ x ∈ l, Simple x := fun x hx => hl x (by simp [hx])
    simp only [List.flatMap_cons, run_append, Step.run_cons]
    cases hl s (by simp) with
    | @down n hn =>
      obtain ⟨c, hc'⟩ := run_down hc hn lbl
      rw [hc']
      obtain ⟨c', h'⟩ := run_simple lbl l (Step.apply (.down n) t)
        { σ with sp := σ.sp.map (· + n), c16 := c } hl' hc hla (by simp [hs, Step.apply]) (by
          simp only [hf, fpRel, Step.apply]
          by_cases h1 : t.cfa.reg = dwarfSp <;> by_cases h2 : t.cfa.reg = dwarfFp <;>
            simp_all [dwarfSp, dwarfFp])
      exact ⟨c', h'⟩
    | setFp =>
      have h1 := nextD_setFp hc
      simp only [stepProg, run_cons, run_nil, h1]
      obtain ⟨c', h'⟩ := run_simple lbl l (Step.apply .setFp t) { σ with fp := σ.sp } hl' hc hla
        (by simp [hs, Step.apply]) (by simp [hs, fpRel, Step.apply])
      exact ⟨c', by rw [h']⟩
    | probe =>
      simp only [stepProg, run_cons, run_nil, nextD_probe]
      exact run_simple lbl l (Step.apply .probe t) σ hl' hc hla hs hf

end

end AArch64Asm.Pac.Gen
