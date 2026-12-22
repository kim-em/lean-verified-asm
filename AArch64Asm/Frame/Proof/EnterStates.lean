/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.States
public import AArch64Asm.Frame.Proof.Enter
import Kraken.SeparationTactics
import all Kraken.Separation

/-!
# The prologue's states

Milestone 20, step 20.14d: every state of every raw prefix of the prologue, at its index `k`,
is in `ProAt k` (`enter_states`), with the facts 20.14c reads off it (`ProAt.saved`,
`ProAt.reserve`, `ProAt.sp_bounds`).

**The chain.** The prologue is straight-line code of determined steps (`StateSteps`), so it is
a chain (`GSteps`) through its ghost (`proOps`, one op per instruction): from a state in the
chain's invariant at index `k`, the instruction steps to exactly one state, in the invariant
at `k + 1`. The invariant (`ProInv`, private) is `ProAt`'s description (`ProDesc`) of the
ghost after `k` ops, with `sp` aligned and, besides, `x16` as the ghost says while it is live:
a register-class `sub sp, sp, x16` and the realignment's `and sp, x16, #-2^k` read the value
the `movz`/`movk`s or the `sub x16, sp, …` before them computed, which `ProAt` (`x16`
unconstrained) does not record. `enter_states` projects it to `ProAt`.

The chain is proved segment by segment, as `Enter.lean`'s `enter_run`, shape by shape: the
record's push (`push_gsteps`), the stores of the saves and of the general-purpose save area
(`stores_steps`, over `storedPart`), `add x29, sp, #0`, the `sub sp`s by an adjustment's pieces
(`subSp_gsteps`, with `movInto`'s values for the register class), and the realignment
(`realign_gsteps`).
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open Std.ExtHashMap
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

/-! ## The chain's invariant -/

/-- **The prologue chain's invariant at the ghost `g`**: `sp` aligned, `ProDesc`, and `x16` as
the ghost says. -/
private def ProInv (cfg : FrameConfig) (e : Nat) (Rm : Mem 64 → Prop) (ra : Int64)
    (t : MachineData) (g : ProGhost) (s : MachineData) : Prop :=
  SpAligned s ∧ ProDesc cfg e Rm ra t g s ∧
    ∀ v, g.x16 = some v → (s.regs.getXReg .X16).toBitVec = v.value t.regs.SP.toBitVec

section

variable {cfg : FrameConfig} {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}

/-- The ghost's memory fields: the same frame parts. -/
private theorem proParts_congr {g g' : ProGhost} (h1 : g'.record = g.record)
    (h2 : g'.saves = g.saves) (h3 : g'.gps = g.gps) :
    ProParts cfg ra t g' = ProParts cfg ra t g := by
  unfold ProParts; rw [h1, h2, h3]

/-- **A step that writes registers only**, to the ghost `g'` with the same memory fields. -/
private theorem ProInv.regs {g g' : ProGhost} {s : MachineData} {rs : Reg64s}
    (h : ProInv cfg e Rm ra t g s) (h1 : g'.record = g.record) (h2 : g'.saves = g.saves)
    (h3 : g'.gps = g.gps)
    (hsp : rs.SP.toBitVec = g'.sp.value (geometry cfg) t.regs.SP.toBitVec)
    (hal : rs.SP.toBitVec.toNat % 16 = 0)
    (h29 : rs.X29.toBitVec =
      g'.fp.elim t.regs.X29.toBitVec (SpAt.value (geometry cfg) t.regs.SP.toBitVec))
    (hr : ∀ r, r ≠ .X16 → r ≠ .X29 → rs.getXReg r = s.regs.getXReg r)
    (h16 : ∀ v, g'.x16 = some v → (rs.getXReg .X16).toBitVec = v.value t.regs.SP.toBitVec) :
    ProInv cfg e Rm ra t g' { s with regs := rs } := by
  obtain ⟨-, ⟨hst, hpa, htp, hex, hun, -, -, hregs, hm⟩, -⟩ := h
  refine ⟨hal, ⟨hst, hpa, htp, hex, hun, hsp, h29,
    fun r r1 r2 => (hr r r1 r2).trans (hregs r r1 r2), ?_⟩, h16⟩
  rw [proParts_congr h1 h2 h3]
  exact hm

/-- **A step that moves `sp` only.** -/
private theorem ProInv.withSp {g g' : ProGhost} {s : MachineData} {v : BitVec 64}
    (h : ProInv cfg e Rm ra t g s) (h1 : g'.record = g.record) (h2 : g'.saves = g.saves)
    (h3 : g'.gps = g.gps) (h4 : g'.fp = g.fp) (h5 : g'.x16 = g.x16)
    (hsp : v = g'.sp.value (geometry cfg) t.regs.SP.toBitVec) (hal : v.toNat % 16 = 0) :
    ProInv cfg e Rm ra t g' { s with regs := { s.regs with SP := UInt64.ofBitVec v } } :=
  h.regs h1 h2 h3 (by simpa using hsp) (by simpa using hal) (by rw [h4]; exact h.2.1.2.2.2.2.2.2.1)
    (fun r _ _ => by simp) (fun w hw => by rw [h5] at hw; simpa using h.2.2 w hw)

/-- **A step that writes `x16` only.** -/
private theorem ProInv.withX16 {g g' : ProGhost} {s : MachineData} {v : BitVec 64}
    (h : ProInv cfg e Rm ra t g s) (h1 : g'.record = g.record) (h2 : g'.saves = g.saves)
    (h3 : g'.gps = g.gps) (h4 : g'.fp = g.fp) (h6 : g'.sp = g.sp)
    (h16 : ∀ w, g'.x16 = some w → v = w.value t.regs.SP.toBitVec) :
    ProInv cfg e Rm ra t g' { s with regs := s.regs.setXReg .X16 v } := by
  refine h.regs h1 h2 h3 ?_ ?_ ?_ (fun r r1 _ => by simp [r1]) (fun w hw => by simpa using h16 w hw)
  · rw [SP_setXReg', h6]; exact h.2.1.2.2.2.2.2.1
  · rw [SP_setXReg']; exact h.1
  · have : (s.regs.setXReg .X16 v).X29 = s.regs.X29 :=
      getXReg_setXReg_ne s.regs (r := .X16) (r' := .X29) v (by decide)
    rw [this, h4]; exact h.2.1.2.2.2.2.2.2.1

end

theorem below_add_eq (E : BitVec 64) (d n : Nat) :
    below E (d + n) = below E d - BitVec.ofNat 64 n := by
  rw [below, below, BitVec.sub_sub, BitVec.ofNat_add]

@[simp] theorem below_zero (E : BitVec 64) : below E 0 = E := by simp [below]

/-! ## One instruction -/

section

variable {cfg : FrameConfig} {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
  [PACFunction] {R : SymbolResolver} {W : Code} [WellFormedLayout W] {k : Nat}

/-- The chain's step at an op: from the invariant at `g`, one determined step to the invariant at
`o.apply g`. -/
private abbrev ProStep (cfg : FrameConfig) (e : Nat) (Rm : Mem 64 → Prop) (ra : Int64)
    (t : MachineData) (R : SymbolResolver) (W : Code) [Layout W] (k : Nat) (o : ProOp)
    (g : ProGhost) : Prop :=
  ∀ s, ProInv cfg e Rm ra t g s → ∃ s', StepTo R W k s s' ∧ ProInv cfg e Rm ra t (o.apply g) s'

/-- `sub sp, sp, #n` (with `lsl #12` when `hi`). -/
private theorem subImm_pro {g : ProGhost} {d n : Nat} {hi : Bool} (hn : n < 2 ^ 12)
    (hk : W[k]? = some (subImm spReg spReg n hi)) (hsp : g.sp = .depth d)
    (h16 : (if hi then n * 2 ^ 12 else n) % 16 = 0) :
    ProStep cfg e Rm ra t R W k (.down (if hi then n * 2 ^ 12 else n)) g := fun s hs => by
  refine ⟨_, subImm_step (s := s) hn hk, ?_⟩
  have h := hs.withSp (g' := (ProOp.down (if hi then n * 2 ^ 12 else n)).apply g)
    (v := s.regs.SP.toBitVec - .ofNat 64 (if hi then n * 2 ^ 12 else n)) rfl rfl rfl rfl rfl
    (by rw [hs.2.1.2.2.2.2.2.1]; simp [ProOp.apply, SpAt.down, SpAt.value, hsp, below_add_eq])
    (aligned_sub hs.1 h16)
  simpa [spReg] using h

/-- `sub sp, sp, x16, uxtx`, with `x16 = n`. -/
private theorem subX16_pro {g : ProGhost} {d n : Nat} (hn : n < 2 ^ 64)
    (hk : W[k]? = some (.instr ⟨.W64, .SUB_e spReg spReg x16uxtx⟩)) (hsp : g.sp = .depth d)
    (hx : g.x16 = some (.const (Adjust.movValue (Adjust.movParts n)))) (h16 : n % 16 = 0) :
    ProStep cfg e Rm ra t R W k (.down n) g := fun s hs => by
  refine ⟨_, subUxtx_step (s := s) (m := .X16) hk, ?_⟩
  have hv : (s.regs.getXReg .X16).toBitVec = .ofNat 64 n := by
    rw [hs.2.2 _ hx, X16.value, Adjust.movValue_movParts hn]
  have h := hs.withSp (g' := (ProOp.down n).apply g) (v := s.regs.SP.toBitVec - .ofNat 64 n)
    rfl rfl rfl rfl rfl
    (by rw [hs.2.1.2.2.2.2.2.1]; simp [ProOp.apply, SpAt.down, SpAt.value, hsp, below_add_eq])
    (aligned_sub hs.1 h16)
  simpa [spReg, hv] using h

/-- The `j`-th instruction of `movInto x16 n`, after the first `j` left their value. -/
private theorem movInto_pro {g : ProGhost} {n j : Nat} (hc : CodeAt W k (movInto .X16 n))
    (hj : j < (movInto .X16 n).length)
    (hx : 0 < j → g.x16 = some (.const (Adjust.movValue ((Adjust.movParts n).take j)))) :
    ProStep cfg e Rm ra t R W (k + j)
      (.scratch (.const (Adjust.movValue ((Adjust.movParts n).take (j + 1))))) g := fun s hs => by
  refine ⟨_, movInto_value_step (s := s) hc hj fun hj0 => ?_, ?_⟩
  · rw [hs.2.2 _ (hx hj0)]; rfl
  · exact hs.withX16 rfl rfl rfl rfl rfl fun w hw => by
      simp only [ProOp.apply, Option.some.injEq] at hw
      subst hw; rfl

/-- `add x29, sp, #0`. -/
private theorem setFp_pro {g : ProGhost} (hc : CodeAt W k (stepProg .setFp)) :
    ProStep cfg e Rm ra t R W k .setFp g := fun s hs => by
  refine ⟨_, addImm_step (s := s) (hi := false) (by decide) (CodeAt.head hc), ?_⟩
  have h := hs.regs (g' := ProOp.setFp.apply g) (rs := s.regs.setXReg .X29 s.regs.SP.toBitVec)
    rfl rfl rfl (by rw [SP_setXReg']; exact hs.2.1.2.2.2.2.2.1) (by rw [SP_setXReg']; exact hs.1)
    (by
      have : (s.regs.setXReg .X29 s.regs.SP.toBitVec).X29 = s.regs.SP :=
        (getXReg_setXReg_self s.regs .X29 s.regs.SP.toBitVec).trans (by simp)
      rw [this]; exact hs.2.1.2.2.2.2.2.1)
    (fun r _ r2 => getXReg_setXReg_ne s.regs _ r2)
    (fun w hw => by
      rw [getXReg_setXReg_ne s.regs _ (by decide)]
      exact hs.2.2 w hw)
  simpa [xs, spReg] using h

/-- `sub x16, sp, #n` (with `lsl #12` when `hi`), from `sp = E − d`. -/
private theorem subImmX16_pro {g : ProGhost} {d n : Nat} {hi : Bool} (hn : n < 2 ^ 12)
    (hk : W[k]? = some (subImm (xs .X16) spReg n hi)) (hsp : g.sp = .depth d) :
    ProStep cfg e Rm ra t R W k (.scratch (.below (d + if hi then n * 2 ^ 12 else n))) g :=
  fun s hs => by
  refine ⟨_, subImm_step (s := s) hn hk, ?_⟩
  have h := hs.withX16 (g' := (ProOp.scratch (.below (d + if hi then n * 2 ^ 12 else n))).apply g)
    (v := s.regs.SP.toBitVec - .ofNat 64 (if hi then n * 2 ^ 12 else n)) rfl rfl rfl rfl rfl
    fun w hw => by
      simp only [ProOp.apply, Option.some.injEq] at hw
      subst hw
      rw [hs.2.1.2.2.2.2.2.1, hsp, X16.value, SpAt.value, below_add_eq]
  simpa [xs, spReg] using h

/-- `sub x16, x16, #lo`, from `x16 = E − d`. -/
private theorem subImmX16X16_pro {g : ProGhost} {d n : Nat} (hn : n < 2 ^ 12)
    (hk : W[k]? = some (subImm (xs .X16) (xs .X16) n false)) (hx : g.x16 = some (.below d)) :
    ProStep cfg e Rm ra t R W k (.scratch (.below (d + n))) g := fun s hs => by
  refine ⟨_, subImm_step (s := s) hn hk, ?_⟩
  have h := hs.withX16 (g' := (ProOp.scratch (.below (d + n))).apply g)
    (v := (s.regs.getXReg .X16).toBitVec - .ofNat 64 n) rfl rfl rfl rfl rfl
    fun w hw => by
      simp only [ProOp.apply, Option.some.injEq] at hw
      subst hw
      rw [hs.2.2 _ hx, X16.value, X16.value, below_add_eq]
  simpa [xs] using h

/-- `sub x16, sp, x16, uxtx`, with `x16 = n`, from `sp = E − d`. -/
private theorem subX16X16_pro {g : ProGhost} {d n : Nat} (hn : n < 2 ^ 64)
    (hk : W[k]? = some (.instr ⟨.W64, .SUB_e (xs .X16) spReg x16uxtx⟩)) (hsp : g.sp = .depth d)
    (hx : g.x16 = some (.const (Adjust.movValue (Adjust.movParts n)))) :
    ProStep cfg e Rm ra t R W k (.scratch (.below (d + n))) g := fun s hs => by
  refine ⟨_, subUxtx_step (s := s) (m := .X16) hk, ?_⟩
  have hv : (s.regs.getXReg .X16).toBitVec = .ofNat 64 n := by
    rw [hs.2.2 _ hx, X16.value, Adjust.movValue_movParts hn]
  have h := hs.withX16 (g' := (ProOp.scratch (.below (d + n))).apply g)
    (v := s.regs.SP.toBitVec - .ofNat 64 n) rfl rfl rfl rfl rfl
    fun w hw => by
      simp only [ProOp.apply, Option.some.injEq] at hw
      subst hw
      rw [hs.2.1.2.2.2.2.2.1, hsp, X16.value, SpAt.value, below_add_eq]
  simpa [xs, spReg, hv] using h

/-- `and sp, x16, #-2^kk`, with `x16 = E − d` rounding down to the body's `B`. -/
private theorem andSp_pro {g : ProGhost} {d kk : Nat}
    (hk : W[k]? = some (Emit.ins (.AND_i spReg (xz .X16) (.int64 (-(.ofNat (2 ^ kk)))))))
    (hx : g.x16 = some (.below d))
    (hB : below t.regs.SP.toBitVec d &&& -(BitVec.ofNat 64 (2 ^ kk)) =
      (geometry cfg).bodySp t.regs.SP.toBitVec)
    (hal : ((geometry cfg).bodySp t.regs.SP.toBitVec).toNat % 16 = 0) :
    ProStep cfg e Rm ra t R W k .realign g := fun s hs => by
  refine ⟨_, andSp_step (s := s) hk, ?_⟩
  have hv : (s.regs.getXReg .X16).toBitVec &&& -(BitVec.ofNat 64 (2 ^ kk)) =
      (geometry cfg).bodySp t.regs.SP.toBitVec := by
    rw [hs.2.2 _ hx, X16.value, hB]
  exact hs.withSp rfl rfl rfl rfl rfl (by rw [hv]; rfl) (by rw [hv]; exact hal)

/-- **`stp x29, x30, [sp, #-n]!`** from the entry's `sp`, the record at `E − n` not yet
stored: it is stored (the caller's `x29`, and `x30`, the return address). -/
private theorem push_pro {g : ProGhost} {n : Nat} (hc : CodeAt W k (pushProg n))
    (hrecE : cfg.recordFromE = some n) (hsp : g.sp = .depth 0) (hrec : g.record = false)
    (hfp : g.fp = none) (hn16 : n % 16 = 0) (hra : t.regs.X30.toBitVec = ra.toBitVec) :
    ProStep cfg e Rm ra t R W k (.push n) g := fun s hs => by
  obtain ⟨hal, ⟨hst, hpa, htp, hex, hun, hsp', h29, hregs, hm⟩, h16⟩ := hs
  have hE : s.regs.SP.toBitVec = t.regs.SP.toBitVec := by rw [hsp', hsp]; simp [SpAt.value]
  have hA : s.regs.SP.toBitVec - .ofNat 64 n = below t.regs.SP.toBitVec n := by rw [hE]
  have hx29 : s.regs.X29 = t.regs.X29 := by
    rw [hfp] at h29; exact UInt64.toBitVec_inj.mp h29
  have hx30 : s.regs.X30 = t.regs.X30 := hregs .X30 (by decide) (by decide)
  unfold ProParts at hm
  simp only [Geometry.RecordPart, hrec, Bool.false_eq_true, ↓reduceIte, geometry_recordFromE,
    hrecE] at hm
  obtain ⟨m, hm', hst'⟩ := push_step (R := R) (s := s) (Rest :=
      storedPart t.regs.getXReg t.regs.SP.toBitVec (geometry cfg).gpSlots g.gps ⋆
      storedPart t.regs.getXReg t.regs.SP.toBitVec (geometry cfg).saveRegs g.saves ⋆
      Owned (geometry cfg).padSize
        (below t.regs.SP.toBitVec ((geometry cfg).P - (geometry cfg).recordSize)) ⋆
      Owned ((geometry cfg).gap t.regs.SP.toBitVec.toNat)
        ((geometry cfg).bodySp t.regs.SP.toBitVec + .ofNat 64 (geometry cfg).A_b) ⋆
      Owned (geometry cfg).A_b ((geometry cfg).bodyAddr t.regs.SP.toBitVec) ⋆
      Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ Rm) hc hal
    (by rw [hA]; ecancel)
  refine ⟨_, hst', ?_⟩
  rw [hA, hx29, hx30, cell_eq_raCell hra] at hm'
  refine ⟨aligned_sub hal hn16, ⟨hst, hpa, htp, hex, hun, ?_, ?_, fun r r1 r2 => ?_, ?_⟩, ?_⟩
  · show (UInt64.ofBitVec (s.regs.SP.toBitVec - .ofNat 64 n)).toBitVec = _
    rw [UInt64.toBitVec_ofBitVec, hA]
    simp [ProOp.apply, SpAt.down, SpAt.value, hsp]
  · show s.regs.X29.toBitVec = _
    rw [h29]; simp [ProOp.apply, hfp]
  · show ({ s.regs with SP := _ } : Reg64s).getXReg r = _
    rw [getXReg_withSp]; exact hregs r r1 r2
  · dsimp only
    unfold ProParts
    simp only [ProOp.apply, Geometry.RecordPart, ↓reduceIte, Geometry.RecordCell,
      geometry_recordFromE, hrecE]
    ecancel
  · intro w hw
    show ((({ s.regs with SP := _ } : Reg64s)).getXReg .X16).toBitVec = _
    rw [getXReg_withSp]; exact h16 w hw

end

/-! ## The ghost through a segment -/

theorem SpAt.down_down (a : SpAt) (m n : Nat) : (a.down m).down n = a.down (m + n) := by
  cases a <;> simp [SpAt.down, Nat.add_assoc]

/-- `scratch` ops set `x16` only. -/
theorem foldl_scratch (L : List X16) (g : ProGhost) :
    (L.map ProOp.scratch).foldl (fun a o => o.apply a) g =
      { g with x16 := L.getLast?.elim g.x16 some } := by
  induction L generalizing g with
  | nil => rfl
  | cons v L ih =>
    rw [List.map_cons, List.foldl_cons, ih]
    cases h : L.getLast? <;> simp [ProOp.apply, List.getLast?_cons, h]

theorem movScratch_getLast? {n j : Nat} (hj : 0 < j) (hj' : j ≤ (Adjust.movParts n).length) :
    ((movScratch n).take j).getLast? =
      some (.const (Adjust.movValue ((Adjust.movParts n).take j))) := by
  rw [List.getLast?_eq_getElem?, List.length_take]
  simp only [movScratch, List.length_map, List.length_range]
  rw [Nat.min_eq_left hj', List.getElem?_take_of_lt (by omega), List.getElem?_map,
    List.getElem?_range (by omega)]
  simp only [Option.map_some, Nat.sub_add_cancel hj]

theorem movScratch_ghost (n : Nat) (g : ProGhost) :
    ((movScratch n).map ProOp.scratch).foldl (fun a o => o.apply a) g =
      { g with x16 := some (.const (Adjust.movValue (Adjust.movParts n))) } := by
  have hpos : 0 < (Adjust.movParts n).length := by simp [Adjust.movParts]
  have := movScratch_getLast? (n := n) hpos (Nat.le_refl _)
  rw [foldl_scratch]
  have hl : (movScratch n).take (Adjust.movParts n).length = movScratch n := by
    rw [List.take_of_length_le (by simp [movScratch])]
  rw [hl, List.take_length] at this
  rw [this]; rfl

/-- The ghost after the `sub sp`s of `n`: `sp` down by `n`, the frame's memory fields and `x29`
unchanged. -/
theorem subSpOps_ghost {n : Nat} (hn : n < 2 ^ 64) (g : ProGhost) :
    let g' := (subSpOps (Adjust.of n)).foldl (fun a o => o.apply a) g
    g'.sp = g.sp.down n ∧ g'.fp = g.fp ∧ g'.record = g.record ∧ g'.saves = g.saves ∧
      g'.gps = g.gps := by
  have hs := Adjust.pieces_sum n
  cases ha : Adjust.of n with
  | none =>
    rw [ha] at hs; simp only [Adjust.pieces, List.sum_nil] at hs; subst hs
    simp [subSpOps, SpAt.down]; cases g.sp <;> rfl
  | imm m =>
    rw [ha] at hs; simp only [Adjust.pieces, List.sum_cons, List.sum_nil, Nat.add_zero] at hs
    subst hs; simp [subSpOps, ProOp.apply]
  | shifted hi lo =>
    rw [ha] at hs; simp only [Adjust.pieces] at hs
    by_cases hz : lo = 0
    · subst hz; simp only [↓reduceIte, List.sum_cons, List.sum_nil, Nat.add_zero] at hs; subst hs
      simp [subSpOps, ProOp.apply]
    · simp only [hz, ↓reduceIte, List.sum_cons, List.sum_nil, Nat.add_zero] at hs; subst hs
      simp [subSpOps, ProOp.apply, hz, SpAt.down_down]
  | reg m =>
    rw [ha] at hs; simp only [Adjust.pieces, List.sum_cons, List.sum_nil, Nat.add_zero] at hs
    subst hs
    simp only [subSpOps, List.foldl_append, movScratch_ghost]
    simp [ProOp.apply]

/-! ## Segments -/

section

variable {cfg : FrameConfig} {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
  [PACFunction] {R : SymbolResolver} {W : Code} [WellFormedLayout W] {k : Nat}

/-- **`movInto x16 n`**: its values in `x16`, one per instruction. -/
private theorem movInto_gsteps {g : ProGhost} {n : Nat} (hc : CodeAt W k (movInto .X16 n)) :
    GSteps R W k (ProInv cfg e Rm ra t) ProOp.apply ((movScratch n).map ProOp.scratch) g := by
  refine GSteps.of_getElem fun j hj s hs => ?_
  simp only [List.length_map] at hj
  have hj' : j < (movInto .X16 n).length := by rwa [← movScratch_length .X16]
  have hjp : j < (Adjust.movParts n).length := by rwa [movInto_length] at hj'
  rw [← List.map_take, foldl_scratch] at hs ⊢
  have hop : ((movScratch n).map ProOp.scratch)[j] =
      .scratch (.const (Adjust.movValue ((Adjust.movParts n).take (j + 1)))) := by
    simp [movScratch]
  rw [hop]
  exact movInto_pro hc hj' (fun hj0 => by
    rw [movScratch_getLast? hj0 (by omega)]; rfl) s hs

/-- **`sub sp, sp, …` by `n`** (`subSp (Adjust.of n)`), from `sp = E − d`. -/
private theorem subSp_gsteps {g : ProGhost} {d n : Nat} (hn : n < 2 ^ 64) (h16 : n % 16 = 0)
    (hc : CodeAt W k (subSp (Adjust.of n))) (hsp : g.sp = .depth d) :
    GSteps R W k (ProInv cfg e Rm ra t) ProOp.apply (subSpOps (Adjust.of n)) g := by
  have henc := Adjust.alloc_encodable hn
  have hp16 := Adjust.pieces_mod16 h16
  have hs := Adjust.pieces_sum n
  cases ha : Adjust.of n with
  | none => exact GSteps.nil _
  | imm m =>
    rw [ha] at henc hp16 hs hc
    simp only [Adjust.pieces, List.sum_cons, List.sum_nil, Nat.add_zero] at hs
    subst hs
    exact GSteps.single (subImm_pro (hi := false) henc (CodeAt.head hc) hsp (by simpa using h16))
  | shifted hi lo =>
    rw [ha] at henc hp16 hs hc
    obtain ⟨-, hhi, hlo⟩ := henc
    have h1 : hi * 2 ^ 12 % 16 = 0 := by omega
    refine GSteps.cons (subImm_pro (hi := true) hhi (CodeAt.head hc) hsp (by simpa using h1)) ?_
    by_cases hz : lo = 0
    · simp only [hz, ↓reduceIte]; exact GSteps.nil _
    · have hlo16 : lo % 16 = 0 := hp16 lo (by simp [Adjust.pieces, hz])
      have hc' := CodeAt.tail hc
      simp only [hz, ↓reduceIte] at hc'
      simp only [hz, ↓reduceIte]
      exact GSteps.single (subImm_pro (hi := false) (d := d + hi * 2 ^ 12) hlo (CodeAt.head hc')
        (by simp [ProOp.apply, hsp, SpAt.down]) (by simpa using hlo16))
  | reg m =>
    rw [ha] at hs hc
    simp only [Adjust.pieces, List.sum_cons, List.sum_nil, Nat.add_zero] at hs
    subst hs
    unfold subSp at hc
    refine GSteps.append (movInto_gsteps (CodeAt.left hc)) ?_
    have hc' := CodeAt.right hc
    rw [← movScratch_length .X16, ← List.length_map (f := ProOp.scratch)] at hc'
    refine GSteps.single (subX16_pro (d := d) hn (CodeAt.head hc') ?_ ?_ h16)
    · rw [movScratch_ghost]; exact hsp
    · rw [movScratch_ghost]

/-- **The `sub sp`s by the amounts `L`** (`Step.down`s), from `sp = E − d`. -/
private theorem downs_gsteps (D : Nat) : ∀ (L : List Nat) {g : ProGhost} {d k : Nat},
    (∀ x ∈ L, x % 16 = 0) → (∀ x ∈ L, x < 2 ^ 64) →
    CodeAt W k ((L.map Step.down).flatMap stepProg) → g.sp = .depth d →
    GSteps R W k (ProInv cfg e Rm ra t) ProOp.apply ((L.map Step.down).flatMap (ProOp.ofStep D)) g
  | [], _, _, _, _, _, _, _ => GSteps.nil _
  | x :: L, g, d, k, h16, hlt, hc, hsp => by
    simp only [List.map_cons, List.flatMap_cons] at hc ⊢
    refine GSteps.append (subSp_gsteps (hlt x (by simp)) (h16 x (by simp)) (CodeAt.left hc) hsp) ?_
    have hc' := CodeAt.right hc
    rw [stepProg, allocProg, ← subSpOps_length] at hc'
    obtain ⟨hsp', -⟩ := subSpOps_ghost (hlt x (by simp)) g
    exact downs_gsteps D L (fun y hy => h16 y (by simp [hy])) (fun y hy => hlt y (by simp [hy]))
      hc' (d := d + x) (by show (List.foldl _ g (subSpOps (Adjust.of x))).sp = _; rw [hsp', hsp]; rfl)

end

/-! ## The stores -/

section

variable {v : XReg → UInt64} {E : BitVec 64}

@[simp] theorem storedPart_nil (j : Nat) : storedPart v E [] j = emp := by simp [storedPart]

theorem storedPart_cons_zero (x : XReg × Nat) (l : List (XReg × Nat)) :
    storedPart v E (x :: l) 0 = Owned 8 (below E x.2) ⋆ storedPart v E l 0 := by
  simp [storedPart]

theorem storedPart_cons_succ (x : XReg × Nat) (l : List (XReg × Nat)) (j : Nat) :
    storedPart v E (x :: l) (j + 1) = Cell (v x.1) (below E x.2) ⋆ storedPart v E l j := by
  simp [storedPart]

theorem storedPart_append (l₁ l₂ : List (XReg × Nat)) (j : Nat) :
    storedPart v E (l₁ ++ l₂) (l₁.length + j) =
      sepAll (l₁.map fun x => Cell (v x.1) (below E x.2)) ⋆ storedPart v E l₂ j := by
  unfold storedPart
  rw [List.take_length_add_append, List.drop_length_add_append, List.map_append, sepAll_append,
    sepAll_append, sepAll_append, sep_assoc]

theorem storedPart_min (l : List (XReg × Nat)) (j : Nat) :
    storedPart v E l (min j l.length) = storedPart v E l j := by
  unfold storedPart
  rw [← List.take_eq_take_min]
  congr 3
  simp only [List.drop_eq_drop_iff, Nat.min_assoc, Nat.le_refl, Nat.min_eq_left]

end

section

variable [PACFunction] {R : SymbolResolver} {W : Code} [WellFormedLayout W]

/-- **The stores of `storesProg D L`** from `sp = E − D`, one pair (or odd last register) per
step, through an invariant `P q` whose memory is `storedPart` with the first `2 q` stored (the
registers before `L`, `pre`, already are), the rest `F`. -/
private theorem stores_steps {D : Nat} {E : BitVec 64} {v : XReg → UInt64} {F : Mem 64 → Prop}
    {P : Nat → MachineData → Prop} {l₀ : List (XReg × Nat)} :
    ∀ (L : List (XReg × Nat × List CfiDirective)) (pre : List (XReg × Nat)) {c i q₀ : Nat},
    l₀ = pre ++ L.map (fun x => (x.1, x.2.1)) → pre.length = 2 * q₀ →
    Run8 c (L.map (·.2.1)) → c ≤ D → CodeAt W i (storesProg D L).prog →
    (∀ q s, q₀ ≤ q → P q s → SpAligned s ∧ s.regs.SP.toBitVec = below E D ∧
      (∀ x ∈ L, s.regs.getXReg x.1 = v x.1) ∧ (s.dmem =⋆ storedPart v E l₀ (2 * q) ⋆ F)) →
    (∀ q s m, q₀ ≤ q → P q s → (m =⋆ storedPart v E l₀ (2 * q + 2) ⋆ F) →
      P (q + 1) { s with dmem := m }) →
    Steps R W i (storesProg D L).prog.length fun q => P (q₀ + q)
  | [], _, _, _, _, _, _, _, _, _, _, _ => fun k hk => absurd hk (by simp [storesProg_nil])
  | [x], pre, c, i, q₀, hl, hpre, hr, hcD, hc, hv, hb => by
    obtain ⟨hx, h8, -⟩ := hr
    dsimp only at hx
    rw [storesProg_one] at hc ⊢
    intro k hk s hs
    obtain rfl : k = 0 := by simpa using hk
    obtain ⟨hal, hsp, hregs, hm⟩ := hv q₀ s (Nat.le_refl _) (by simpa using hs)
    have ha1 := spOff_addr hsp (show x.2.1 ≤ D by omega)
    rw [hl, show 2 * q₀ = pre.length + 0 by omega, storedPart_append, List.map_singleton,
      storedPart_cons_zero, storedPart_nil] at hm
    obtain ⟨m, hm', hst⟩ := str_sp_step (R := R) (s := s) (a := x.1) (i := none)
      (Rest := sepAll (pre.map fun x => Cell (v x.1) (below E x.2)) ⋆ emp ⋆ F) hc.head hal
      (by rw [ha1]; ecancel)
    refine ⟨_, hst, ?_⟩
    have := hb q₀ s m (Nat.le_refl _) (by simpa using hs) (by
      rw [hl, show 2 * q₀ + 2 = pre.length + (1 + 1) by omega, storedPart_append,
        List.map_singleton, storedPart_cons_succ, storedPart_nil]
      rw [ha1, hregs x (by simp)] at hm'
      ecancel)
    exact this
  | x :: y :: rest, pre, c, i, q₀, hl, hpre, hr, hcD, hc, hv, hb => by
    obtain ⟨hx, h8, hy, h8', hr⟩ := hr
    dsimp only at hx hy
    rw [storesProg_cons₂] at hc ⊢
    rw [List.length_cons, Nat.add_comm]
    refine Steps.append (n₁ := 1) (fun k hk s hs => ?_) ?_
    · obtain rfl : k = 0 := by omega
      obtain ⟨hal, hsp, hregs, hm⟩ := hv q₀ s (Nat.le_refl _) (by simpa using hs)
      have ha1 := spOff_addr hsp (show x.2.1 ≤ D by omega)
      have ha2 : below E x.2.1 + 8 = below E y.2.1 := by
        rw [hy, hx]; exact below_add_eight E h8
      rw [hl, show 2 * q₀ = pre.length + 0 by omega, storedPart_append, List.map_cons,
        List.map_cons, storedPart_cons_zero, storedPart_cons_zero] at hm
      obtain ⟨m, hm', hst⟩ := stp_sp_step (R := R) (s := s) (a := x.1) (b := y.1) (i := none)
        (Rest := sepAll (pre.map fun x => Cell (v x.1) (below E x.2)) ⋆
          storedPart v E (rest.map fun x => (x.1, x.2.1)) 0 ⋆ F) hc.head hal
        (by rw [ha1, ha2]; ecancel)
      refine ⟨_, hst, ?_⟩
      have := hb q₀ s m (Nat.le_refl _) (by simpa using hs) (by
        rw [hl, show 2 * q₀ + 2 = pre.length + (0 + 1 + 1) by omega, storedPart_append,
          List.map_cons, List.map_cons, storedPart_cons_succ, storedPart_cons_succ]
        rw [ha1, ha2, hregs x (by simp), hregs y (by simp)] at hm'
        ecancel)
      exact this
    · have h := stores_steps rest (pre ++ [(x.1, x.2.1), (y.1, y.2.1)]) (c := c - 8 - 8)
        (q₀ := q₀ + 1) (by rw [hl]; simp) (by simp [hpre]; omega) hr (by omega) hc.tail
        (fun q s hq hs => by
          obtain ⟨a, b, hregs, d⟩ := hv q s (by omega) hs
          exact ⟨a, b, fun z hz => hregs z (by simp [hz]), d⟩)
        (fun q s m hq hs hm => hb q s m (by omega) hs hm)
      exact h.congr fun k _ => by rw [show q₀ + 1 + k = q₀ + (1 + k) by omega]

end

theorem ProOp.apply_saves (m : Nat) (g : ProGhost) :
    (ProOp.saves m).apply g = { g with saves := g.saves + m } := rfl

theorem ProOp.apply_gps (m : Nat) (g : ProGhost) :
    (ProOp.gps m).apply g = { g with gps := g.gps + m } := rfl

theorem storeOps_take_saves {α : Type} : ∀ (l : List α) (q : Nat) (g : ProGhost),
    ((storeOps .saves l).take q).foldl (fun a o => o.apply a) g =
      { g with saves := g.saves + min (2 * q) l.length }
  | [], q, g => by simp [storeOps, pairs]
  | [x], 0, g => by simp [storeOps, pairs]
  | [x], q + 1, g => by simp [storeOps, pairs, ProOp.apply]; omega
  | x :: y :: l, 0, g => by simp [storeOps, pairs]
  | x :: y :: l, q + 1, g => by
    have ih := storeOps_take_saves l q { g with saves := g.saves + 2 }
    simp only [storeOps] at ih ⊢
    simp only [pairs, List.map_cons, Option.isSome_some, ↓reduceIte, List.take_succ_cons,
      List.foldl_cons, ProOp.apply_saves, ih, List.length_cons,
      ProGhost.mk.injEq, true_and, and_true]
    omega

theorem storeOps_take_gps {α : Type} : ∀ (l : List α) (q : Nat) (g : ProGhost),
    ((storeOps .gps l).take q).foldl (fun a o => o.apply a) g =
      { g with gps := g.gps + min (2 * q) l.length }
  | [], q, g => by simp [storeOps, pairs]
  | [x], 0, g => by simp [storeOps, pairs]
  | [x], q + 1, g => by simp [storeOps, pairs, ProOp.apply]; omega
  | x :: y :: l, 0, g => by simp [storeOps, pairs]
  | x :: y :: l, q + 1, g => by
    have ih := storeOps_take_gps l q { g with gps := g.gps + 2 }
    simp only [storeOps] at ih ⊢
    simp only [pairs, List.map_cons, Option.isSome_some, ↓reduceIte, List.take_succ_cons,
      List.foldl_cons, ProOp.apply_gps, ih, List.length_cons,
      ProGhost.mk.injEq, true_and, and_true]
    omega

theorem storeOps_saves_ghost {α : Type} (l : List α) (g : ProGhost) :
    (storeOps .saves l).foldl (fun a o => o.apply a) g = { g with saves := g.saves + l.length } := by
  have := storeOps_take_saves l (storeOps .saves l).length g
  rw [List.take_length, storeOps_length, Nat.min_eq_right (by omega)] at this
  exact this

theorem storeOps_gps_ghost {α : Type} (l : List α) (g : ProGhost) :
    (storeOps .gps l).foldl (fun a o => o.apply a) g = { g with gps := g.gps + l.length } := by
  have := storeOps_take_gps l (storeOps .gps l).length g
  rw [List.take_length, storeOps_length, Nat.min_eq_right (by omega)] at this
  exact this

section

variable {cfg : FrameConfig} {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
  [PACFunction] {R : SymbolResolver} {W : Code} [WellFormedLayout W] {k : Nat}

omit [PACFunction] in
/-- **A step that writes memory only**, to a ghost with the same `sp`, `x29` and `x16`. -/
private theorem ProInv.withMem {g g' : ProGhost} {s : MachineData} {m : Mem 64}
    (h : ProInv cfg e Rm ra t g s) (hsp : g'.sp = g.sp) (hfp : g'.fp = g.fp)
    (hx : g'.x16 = g.x16)
    (hm : m =⋆ ProParts cfg ra t g' ⋆ Owned (geometry cfg).A_b
      ((geometry cfg).bodyAddr t.regs.SP.toBitVec) ⋆
      Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ Rm) :
    ProInv cfg e Rm ra t g' { s with dmem := m } := by
  obtain ⟨hal, ⟨hst, hpa, htp, hex, hun, hsp', h29, hregs, -⟩, h16⟩ := h
  exact ⟨hal, ⟨hst, hpa, htp, hex, hun, by rw [hsp]; exact hsp', by rw [hfp]; exact h29, hregs, hm⟩,
    fun w hw => h16 w (by rw [← hx]; exact hw)⟩

/-- **The saves** (`saveProg`), from `sp = E − storeDepth`, none stored yet. -/
private theorem saves_gsteps {g : ProGhost} (hsp : g.sp = .depth cfg.storeDepth)
    (hsv : g.saves = 0) (hc : CodeAt W k (geometry cfg).saveProg.prog) :
    GSteps R W k (ProInv cfg e Rm ra t) ProOp.apply (storeOps .saves (geometry cfg).saveSlots) g := by
  have hlen : (storeOps ProOp.saves (geometry cfg).saveSlots).length =
      (geometry cfg).saveProg.prog.length := by
    rw [storeOps_length, Geometry.saveProg, storesProg_length, List.length_map]
  have hdepth := cfg.storeDepth_ge
  have hP := cfg.P_ge
  have hG := cfg.G_le
  have hlen' : (geometry cfg).saveRegs.length = (geometry cfg).saveSlots.length := by
    simp [Geometry.saveRegs]
  unfold GSteps
  rw [hlen]
  have h := stores_steps (R := R) (W := W) (D := cfg.storeDepth) (E := t.regs.SP.toBitVec)
    (v := t.regs.getXReg) (l₀ := (geometry cfg).saveRegs)
    (F := storedPart t.regs.getXReg t.regs.SP.toBitVec (geometry cfg).gpSlots g.gps ⋆
      (geometry cfg).RecordPart g.record t.regs.X29 ra t.regs.SP.toBitVec ⋆
      Owned (geometry cfg).padSize
        (below t.regs.SP.toBitVec ((geometry cfg).P - (geometry cfg).recordSize)) ⋆
      Owned ((geometry cfg).gap t.regs.SP.toBitVec.toNat)
        ((geometry cfg).bodySp t.regs.SP.toBitVec + .ofNat 64 (geometry cfg).A_b) ⋆
      Owned (geometry cfg).A_b ((geometry cfg).bodyAddr t.regs.SP.toBitVec) ⋆
      Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ Rm)
    (P := fun q => ProInv cfg e Rm ra t
      (((storeOps ProOp.saves (geometry cfg).saveSlots).take q).foldl (fun a o => o.apply a) g))
    ((geometry cfg).saveSlots.map fun (r, k) => (r.xreg, k, [.offset r.dwarf (-(k : Int))])) []
    (c := cfg.G + cfg.Sv) (q₀ := 0) (by simp [Geometry.saveRegs]) rfl
    (by rw [List.map_map]; exact saveSlots_run8 cfg) (by omega) hc
    (fun q s _ hs => by
      rw [storeOps_take_saves] at hs
      obtain ⟨hal, ⟨-, -, -, -, -, hsp', -, hregs, hm⟩, -⟩ := hs
      refine ⟨hal, by rw [hsp', hsp]; rfl, fun x hx => ?_, ?_⟩
      · simp only [List.mem_map] at hx
        obtain ⟨⟨r, k⟩, -, rfl⟩ := hx
        obtain ⟨h1, h2, -⟩ := r.xreg_ne
        exact hregs _ h1 h2
      · unfold ProParts at hm
        dsimp only at hm
        rw [hsv, Nat.zero_add, ← hlen', storedPart_min] at hm
        ecancel)
    (fun q s m _ hs hm => by
      rw [storeOps_take_saves] at hs ⊢
      refine hs.withMem rfl rfl rfl ?_
      unfold ProParts
      dsimp only
      rw [hsv, Nat.zero_add, ← hlen', storedPart_min, show 2 * (q + 1) = 2 * q + 2 by omega]
      ecancel)
  rw [Geometry.saveProg]
  exact h.congr fun q _ => by rw [Nat.zero_add]

/-- **The general-purpose save area** (`gpSaveProg`), from `sp = E − storeDepth`, none stored
yet. -/
private theorem gps_gsteps {g : ProGhost} (hsp : g.sp = .depth cfg.storeDepth)
    (hgp : g.gps = 0) (hc : CodeAt W k (geometry cfg).gpSaveProg.prog) :
    GSteps R W k (ProInv cfg e Rm ra t) ProOp.apply (storeOps .gps (geometry cfg).gpRegs) g := by
  have hlen : (storeOps ProOp.gps (geometry cfg).gpRegs).length =
      (geometry cfg).gpSaveProg.prog.length := by
    rw [storeOps_length, Geometry.gpSaveProg, storesProg_length]
  have hdepth := cfg.storeDepth_ge
  have hP := cfg.P_ge
  have hG := cfg.G_le
  have hlen' : (geometry cfg).gpSlots.length = (geometry cfg).gpRegs.length := by
    simp [Geometry.gpSlots]
  have hgp8 := gpRegs_run8 cfg
  simp only [geometry_gpFromE] at hgp8
  unfold GSteps
  rw [hlen]
  have h := stores_steps (R := R) (W := W) (D := cfg.storeDepth) (E := t.regs.SP.toBitVec)
    (v := t.regs.getXReg) (l₀ := (geometry cfg).gpSlots)
    (F := storedPart t.regs.getXReg t.regs.SP.toBitVec (geometry cfg).saveRegs g.saves ⋆
      (geometry cfg).RecordPart g.record t.regs.X29 ra t.regs.SP.toBitVec ⋆
      Owned (geometry cfg).padSize
        (below t.regs.SP.toBitVec ((geometry cfg).P - (geometry cfg).recordSize)) ⋆
      Owned ((geometry cfg).gap t.regs.SP.toBitVec.toNat)
        ((geometry cfg).bodySp t.regs.SP.toBitVec + .ofNat 64 (geometry cfg).A_b) ⋆
      Owned (geometry cfg).A_b ((geometry cfg).bodyAddr t.regs.SP.toBitVec) ⋆
      Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ Rm)
    (P := fun q => ProInv cfg e Rm ra t
      (((storeOps ProOp.gps (geometry cfg).gpRegs).take q).foldl (fun a o => o.apply a) g))
    (geometry cfg).gpRegs [] (c := cfg.G) (q₀ := 0) (by simp [Geometry.gpSlots]) rfl
    hgp8 (by omega) hc
    (fun q s _ hs => by
      rw [storeOps_take_gps] at hs
      obtain ⟨hal, ⟨-, -, -, -, -, hsp', -, hregs, hm⟩, -⟩ := hs
      refine ⟨hal, by rw [hsp', hsp]; rfl, fun x hx => ?_, ?_⟩
      · obtain ⟨h1, h2, -⟩ := (geometry cfg).gpRegs_ne hx
        exact hregs _ h1 h2
      · unfold ProParts at hm
        dsimp only at hm
        rw [hgp, Nat.zero_add, ← hlen', storedPart_min] at hm
        ecancel)
    (fun q s m _ hs hm => by
      rw [storeOps_take_gps] at hs ⊢
      refine hs.withMem rfl rfl rfl ?_
      unfold ProParts
      dsimp only
      rw [hgp, Nat.zero_add, ← hlen', storedPart_min, show 2 * (q + 1) = 2 * q + 2 by omega]
      ecancel)
  rw [Geometry.gpSaveProg]
  exact h.congr fun q _ => by rw [Nat.zero_add]

end

/-! ## The realignment, `add x29, sp, #0` and the steps after the stores -/

section

variable {cfg : FrameConfig} {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
  [PACFunction] {R : SymbolResolver} {W : Code} [WellFormedLayout W]

/-- **The realignment** (`realignProg a kk`) from `sp = E − d`: `x16 := sp − n` (its values, one
per instruction), then `and sp, x16, #-2^kk`, where `E − d − n` rounds down to the body's `B`. -/
private theorem realign_gsteps {g : ProGhost} {d kk k : Nat} {a : Adjust} (henc : a.Encodable)
    (hn : a.pieces.sum < 2 ^ 64) (hc : CodeAt W k (realignProg a kk)) (hsp : g.sp = .depth d)
    (hB : below t.regs.SP.toBitVec (d + a.pieces.sum) &&& -(BitVec.ofNat 64 (2 ^ kk)) =
      (geometry cfg).bodySp t.regs.SP.toBitVec)
    (hal : ((geometry cfg).bodySp t.regs.SP.toBitVec).toNat % 16 = 0) :
    GSteps R W k (ProInv cfg e Rm ra t) ProOp.apply (realignOps d a ++ [.realign]) g := by
  cases a with
  | none =>
    simp only [realignProg, List.cons_append, List.nil_append] at hc
    simp only [Adjust.pieces, List.sum_nil, Nat.add_zero] at hB
    refine GSteps.cons (subImmX16_pro (hi := false) (n := 0) (by decide) (CodeAt.head hc) hsp) ?_
    exact GSteps.single (andSp_pro (CodeAt.head (CodeAt.tail hc)) rfl hB hal)
  | imm n =>
    simp only [realignProg, List.cons_append, List.nil_append] at hc
    simp only [Adjust.pieces, List.sum_cons, List.sum_nil, Nat.add_zero] at hB
    refine GSteps.cons (subImmX16_pro (hi := false) henc (CodeAt.head hc) hsp) ?_
    exact GSteps.single (andSp_pro (CodeAt.head (CodeAt.tail hc)) rfl hB hal)
  | shifted hi lo =>
    obtain ⟨-, hhi, hlo⟩ := henc
    by_cases hz : lo = 0
    · subst hz
      simp only [realignProg, ↓reduceIte, List.cons_append, List.nil_append] at hc
      simp only [Adjust.pieces, ↓reduceIte, List.sum_cons, List.sum_nil, Nat.add_zero] at hB
      simp only [realignOps, ↓reduceIte, List.cons_append, List.nil_append]
      refine GSteps.cons (subImmX16_pro (hi := true) hhi (CodeAt.head hc) hsp) ?_
      exact GSteps.single (andSp_pro (CodeAt.head (CodeAt.tail hc)) rfl hB hal)
    · simp only [realignProg, hz, ↓reduceIte, List.cons_append, List.nil_append] at hc
      simp only [Adjust.pieces, hz, ↓reduceIte, List.sum_cons, List.sum_nil, Nat.add_zero,
        ← Nat.add_assoc] at hB
      simp only [realignOps, hz, ↓reduceIte, List.cons_append, List.nil_append]
      refine GSteps.cons (subImmX16_pro (hi := true) hhi (CodeAt.head hc) hsp) ?_
      refine GSteps.cons (subImmX16X16_pro hlo (CodeAt.head (CodeAt.tail hc)) rfl) ?_
      exact GSteps.single (andSp_pro (CodeAt.head (CodeAt.tail (CodeAt.tail hc))) rfl hB hal)
  | reg n =>
    simp only [realignProg, List.append_assoc, List.singleton_append] at hc
    simp only [Adjust.pieces, List.sum_cons, List.sum_nil, Nat.add_zero] at hB hn
    simp only [realignOps, List.append_assoc, List.singleton_append]
    refine GSteps.append (movInto_gsteps (CodeAt.left hc)) ?_
    have hc' := CodeAt.right hc
    rw [← movScratch_length .X16, ← List.length_map (f := ProOp.scratch)] at hc'
    rw [movScratch_ghost]
    refine GSteps.cons (subX16X16_pro (d := d) hn (CodeAt.head hc') hsp rfl) ?_
    exact GSteps.single (andSp_pro (CodeAt.head (CodeAt.tail hc')) rfl hB hal)

/-- **`add x29, sp, #0` when there is a frame pointer, then the `sub sp`s by `L`**, from
`sp = E − d`. -/
private theorem fpDowns_gsteps (D : Nat) {g : ProGhost} {d k : Nat} (fp : Bool) (L : List Nat)
    (h16 : ∀ x ∈ L, x % 16 = 0) (hlt : ∀ x ∈ L, x < 2 ^ 64)
    (hc : CodeAt W k (((if fp then [Step.setFp] else []) ++ L.map Step.down).flatMap stepProg))
    (hsp : g.sp = .depth d) :
    GSteps R W k (ProInv cfg e Rm ra t) ProOp.apply
      (((if fp then [Step.setFp] else []) ++ L.map Step.down).flatMap (ProOp.ofStep D)) g := by
  cases fp with
  | false => exact downs_gsteps D L h16 hlt (by simpa using hc) hsp
  | true =>
    simp only [↓reduceIte, List.singleton_append, List.flatMap_cons] at hc ⊢
    refine GSteps.cons (setFp_pro (CodeAt.left hc)) ?_
    exact downs_gsteps D L h16 hlt (CodeAt.right hc) hsp

end

/-! ## The entry and the prologue's shapes -/

/-- **The body's `sp` is 16-byte aligned**, for an aligned entry `sp` with room for the frame. -/
theorem bodySp_aligned (cfg : FrameConfig) {E : BitVec 64} (hE : E.toNat % 16 = 0)
    (hN : cfg.N ≤ E.toNat) : ((geometry cfg).bodySp E).toNat % 16 = 0 := by
  have hlt := E.isLt
  have hN16 := cfg.N_mod16
  rw [Geometry.bodySp, geometry_bodyFromE, FrameConfig.bodyFromE]
  cases hre : cfg.realign with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := E.toNat - cfg.N) (by omega)]; omega
  | true =>
    simp only [↓reduceIte, BitVec.toNat_ofNat]
    obtain ⟨-, -, -, -, h5, -⟩ := cfg.realign_step (cfg.realign_shape hre)
    have hp : 2 ^ cfg.maxLog2Align = 2 ^ (cfg.maxLog2Align - 4) * 16 := by
      rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hmod := Nat.mod_mod_of_dvd (E.toNat - cfg.N) (Nat.dvd_mul_left 16 (2 ^ (cfg.maxLog2Align - 4)))
    unfold alignDown
    rw [hp]
    have hle := Nat.mod_le (E.toNat - cfg.N) (2 ^ (cfg.maxLog2Align - 4) * 16)
    rw [Nat.mod_eq_of_lt (a := E.toNat - cfg.N - (E.toNat - cfg.N) %
      (2 ^ (cfg.maxLog2Align - 4) * 16)) (by omega)]
    omega

section

variable {cfg : FrameConfig} {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}

/-- Nothing stored: the frame's parts owned. -/
theorem proParts_entry : ProParts cfg ra t {} = FrameOwned cfg t.regs.SP.toBitVec := by
  unfold ProParts FrameOwned
  simp only [storedPart, List.take_zero, List.map_nil, List.drop_zero, List.nil_append,
    Geometry.RecordPart, Bool.false_eq_true, ↓reduceIte, Geometry.RecordOwned]
  rw [gpOwned_eq, saveOwned_eq]
  simp [Geometry.gpSlots, Geometry.saveRegs, Function.comp_def] <;> rfl

/-- **The entry state** is in the chain's invariant at the empty ghost. -/
private theorem ProInv.entry (hal : SpAligned t)
    (hm : t.dmem =⋆ FrameOwned cfg t.regs.SP.toBitVec ⋆
      Owned cfg.A_b ((geometry cfg).bodyAddr t.regs.SP.toBitVec) ⋆
      Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ Rm) :
    ProInv cfg e Rm ra t {} t :=
  ⟨hal, ⟨rfl, rfl, rfl, rfl, rfl, by simp [SpAt.value], rfl, fun _ _ _ => rfl,
    by rw [proParts_entry]; exact hm⟩, fun _ h => by cases h⟩

end

section

variable {cfg : FrameConfig} {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
  [PACFunction] {R : SymbolResolver} {W : Code} [WellFormedLayout W]

/-- **A prologue with a first step**: the first step's ops, the stores at `storeDepth`, then the
other steps', each segment's chain given. -/
private theorem cons_gsteps {first : Step} {rest : List Step} {i : Nat}
    (hpro : cfg.prologue = first :: rest) (hc : CodeAt W i (geometry cfg).enterProg)
    (hfirst : CodeAt W i (stepProg first) → GSteps R W i (ProInv cfg e Rm ra t) ProOp.apply
      (ProOp.ofStep cfg.storeDepth first) {})
    (hsp : ((ProOp.ofStep cfg.storeDepth first).foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) {}).sp =
      .depth cfg.storeDepth)
    (hsv :
      ((ProOp.ofStep cfg.storeDepth first).foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) {}).saves = 0)
    (hgp :
      ((ProOp.ofStep cfg.storeDepth first).foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) {}).gps = 0)
    (hrest : ∀ i, CodeAt W i (rest.flatMap stepProg) →
      GSteps R W i (ProInv cfg e Rm ra t) ProOp.apply (rest.flatMap (ProOp.ofStep cfg.storeDepth))
        { ((ProOp.ofStep cfg.storeDepth first).foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) {}) with
          saves := (geometry cfg).saveSlots.length, gps := (geometry cfg).gpRegs.length }) :
    GSteps R W i (ProInv cfg e Rm ra t) ProOp.apply (geometry cfg).proOps {} := by
  have hp := cfg.prologue_isPro
  rw [hpro] at hp
  rw [Geometry.enterProg_eq, geometry_prologue, hpro] at hc
  rw [Geometry.proOps, geometry_prologue, hpro]
  simp only [geometry_storeDepth]
  have hl1 := ProOp.ofStep_length cfg.storeDepth (hp first (by simp))
  refine GSteps.append (hfirst (CodeAt.left hc)) ?_
  have hc₁ := CodeAt.right hc
  rw [← hl1] at hc₁
  refine GSteps.append (saves_gsteps hsp hsv (CodeAt.left hc₁)) ?_
  have hc₂ := CodeAt.right hc₁
  have hl2 : (storeOps ProOp.saves (geometry cfg).saveSlots).length =
      (geometry cfg).saveProg.prog.length := by
    rw [storeOps_length, Geometry.saveProg, storesProg_length, List.length_map]
  rw [← hl2] at hc₂
  rw [storeOps_saves_ghost, hsv, Nat.zero_add]
  refine GSteps.append (gps_gsteps (by exact hsp) (by exact hgp) (CodeAt.left hc₂)) ?_
  have hc₃ := CodeAt.right hc₂
  have hl3 : (storeOps ProOp.gps (geometry cfg).gpRegs).length =
      (geometry cfg).gpSaveProg.prog.length := by
    rw [storeOps_length, Geometry.gpSaveProg, storesProg_length]
  rw [← hl3] at hc₃
  rw [storeOps_gps_ghost]
  simp only [hgp, Nat.zero_add]
  exact hrest _ hc₃

/-- **The prologue that pushes the record first** (`onePush`, `twoStep`, `realigned`): the ghost
after `stp x29, x30, [sp, #-n]!`. -/
private theorem push_first_gsteps {n i : Nat} (hrecE : cfg.recordFromE = some n) (hn16 : n % 16 = 0)
    (hra : t.regs.X30.toBitVec = ra.toBitVec) (hc : CodeAt W i (stepProg (.pushRecord n))) :
    GSteps R W i (ProInv cfg e Rm ra t) ProOp.apply (ProOp.ofStep cfg.storeDepth (.pushRecord n))
      {} :=
  GSteps.single (push_pro hc hrecE rfl rfl rfl hn16 hra)

end

theorem le_sum_of_mem' : ∀ {L : List Nat} {x : Nat}, x ∈ L → x ≤ L.sum
  | _ :: L, _, .head _ => by simp
  | y :: L, x, .tail _ h => by have := le_sum_of_mem' h; simp; omega

section

variable {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
  [PACFunction] {R : SymbolResolver} {W : Code} [WellFormedLayout W]

/-- **A prologue without saves** (`empty`, and `noRecord` with `P = 0`): the `sub sp`s by the
pieces of `A_b`. -/
private theorem noSave_gsteps {c : CheckedFrameConfig}
    (hsh : c.cfg.shape = .empty ∨ (c.cfg.shape = .noRecord ∧ c.cfg.P = 0)) {i : Nat}
    (hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat) (hc : CodeAt W i (geometry c.cfg).enterProg) :
    GSteps R W i (ProInv c.cfg e Rm ra t) ProOp.apply (geometry c.cfg).proOps {} := by
  have hlt := t.regs.SP.toBitVec.isLt
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hpl : ∀ x ∈ (Adjust.of c.cfg.A_b).pieces, x < 2 ^ 64 := fun x hx => by
    have := le_sum_of_mem' hx; rw [Adjust.pieces_sum] at this; omega
  have hp16 := Adjust.pieces_mod16 c.cfg.A_b_mod16
  have hrec : c.cfg.record = false := by
    rcases hsh with hsh | ⟨hsh, -⟩
    · cases hr : c.cfg.record
      · rfl
      · have := c.cfg.record_P hr; have := c.cfg.shape_empty hsh; omega
    · exact (c.cfg.shape_noRecord hsh).1
  have hP : c.cfg.P = 0 := by
    rcases hsh with hsh | ⟨-, hP⟩
    · have := c.cfg.shape_empty hsh; omega
    · exact hP
  have hPge := c.cfg.P_ge
  have hsv : (geometry c.cfg).saveSlots = [] := by
    have := saveSlots_length' c.cfg
    have : c.cfg.Sv = 0 := by omega
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hgp : (geometry c.cfg).gpRegs = [] := by
    have := gpRegs_length' c.cfg
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hL : c.cfg.prologue = ((Adjust.of c.cfg.A_b).pieces).map Step.down := by
    rcases hsh with hsh | ⟨hsh, -⟩
    · rw [c.cfg.prologue_empty hsh]
      have : c.cfg.A_b = 0 := by have := c.cfg.shape_empty hsh; omega
      rw [this]; rfl
    · rw [c.cfg.prologue_noRecord hsh]; simp [hP]
  have hops : (geometry c.cfg).proOps =
      ((Adjust.of c.cfg.A_b).pieces.map Step.down).flatMap (ProOp.ofStep c.cfg.storeDepth) := by
    rw [Geometry.proOps, geometry_prologue, hL, hsv, hgp]
    cases (Adjust.of c.cfg.A_b).pieces <;> simp [storeOps, pairs]
  have hprog : (geometry c.cfg).enterProg =
      ((Adjust.of c.cfg.A_b).pieces.map Step.down).flatMap stepProg := by
    have h1 : (geometry c.cfg).saveProg.prog = [] := by
      simp only [Geometry.saveProg, hsv, List.map_nil]; rfl
    have h2 : (geometry c.cfg).gpSaveProg.prog = [] := by
      simp only [Geometry.gpSaveProg, hgp]; rfl
    rw [Geometry.enterProg_eq, geometry_prologue, hL, h1, h2]
    cases (Adjust.of c.cfg.A_b).pieces <;> simp
  rw [hops]
  rw [hprog] at hc
  exact downs_gsteps _ _ hp16 hpl hc (d := 0) rfl

/-- **The prologue's chain**, shape by shape: from the entry, through its ghost, to its end. -/
private theorem enter_gsteps (c : CheckedFrameConfig) {i : Nat}
    (hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat) (hE : SpAligned t)
    (hra : t.regs.X30.toBitVec = ra.toBitVec) (hc : CodeAt W i (geometry c.cfg).enterProg) :
    GSteps R W i (ProInv c.cfg e Rm ra t) ProOp.apply (geometry c.cfg).proOps {} := by
  have hlt := t.regs.SP.toBitVec.isLt
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hP16 := c.cfg.P_mod16
  have hpl : ∀ x ∈ (Adjust.of c.cfg.A_b).pieces, x < 2 ^ 64 := fun x hx => by
    have := le_sum_of_mem' hx; rw [Adjust.pieces_sum] at this; omega
  have hp16 := Adjust.pieces_mod16 c.cfg.A_b_mod16
  cases hsh : c.cfg.shape with
  | twoStep =>
    obtain ⟨-, -, hrecE, hdepth, -, -⟩ :=
      (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.2.1 hsh
    simp only [geometry_recordFromE, geometry_storeDepth, geometry_P] at hrecE hdepth
    refine cons_gsteps (c.cfg.prologue_twoStep hsh) hc
      (fun hc => push_first_gsteps hrecE hP16 hra hc)
      (by simp [ProOp.ofStep, ProOp.apply, SpAt.down, hdepth]) rfl rfl fun i hc => ?_
    exact fpDowns_gsteps _ _ _ hp16 hpl hc (d := c.cfg.P)
      (by simp [ProOp.ofStep, ProOp.apply, SpAt.down])
  | onePush =>
    obtain ⟨-, -, hrecE, hdepth, -, -⟩ :=
      (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.1 hsh
    simp only [geometry_recordFromE, geometry_storeDepth, geometry_N] at hrecE hdepth
    refine cons_gsteps (c.cfg.prologue_onePush hsh) hc
      (fun hc => push_first_gsteps hrecE c.cfg.N_mod16 hra hc)
      (by simp [ProOp.ofStep, ProOp.apply, SpAt.down, hdepth]) rfl rfl fun i hc => ?_
    exact fpDowns_gsteps _ _ _ (by simp) (by simp) hc (d := c.cfg.N)
      (by simp [ProOp.ofStep, ProOp.apply, SpAt.down])
  | realigned =>
    obtain ⟨hpro, -, hsum, henc, h5, hk12, -⟩ := c.cfg.realign_step hsh
    have hk : c.cfg.maxLog2Align < 64 := by have := hk12 c.valid; omega
    obtain ⟨hbody, -, hrecE, hdepth, -, -⟩ :=
      (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.2.2 hsh
    simp only [geometry_recordFromE, geometry_storeDepth, geometry_P, geometry_bodyFromE,
      geometry_N] at hbody hrecE hdepth
    refine cons_gsteps hpro hc (fun hc => push_first_gsteps hrecE hP16 hra hc)
      (by simp [ProOp.ofStep, ProOp.apply, SpAt.down, hdepth]) rfl rfl fun i hc => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc ⊢
    refine GSteps.cons (setFp_pro (CodeAt.left hc)) ?_
    have hc' : CodeAt W (i + 1) (realignProg (Adjust.fromSp c.cfg.A_b) c.cfg.maxLog2Align) :=
      CodeAt.right hc
    show GSteps _ _ _ _ _ (realignOps c.cfg.storeDepth _ ++ [.realign]) _
    refine realign_gsteps (d := c.cfg.storeDepth) (henc (by omega)) (by rw [hsum]; omega) hc'
      (by simp [ProOp.ofStep, ProOp.apply, SpAt.down, hdepth]) ?_ (bodySp_aligned c.cfg hE hN)
    apply BitVec.eq_of_toNat_eq
    rw [and_neg_pow _ hk, hsum, hdepth, ← hNd, Geometry.bodySp, BitVec.toNat_ofNat, geometry_bodyFromE,
      hbody, ← ofNat_sub_toNat _ hN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by unfold alignDown; omega)]
  | noRecord =>
    obtain ⟨hrec, -⟩ := c.cfg.shape_noRecord hsh
    obtain ⟨-, -, -, -, hdepth, -⟩ :=
      (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.1 hsh
    simp only [geometry_storeDepth, geometry_P] at hdepth
    by_cases hP : c.cfg.P = 0
    · exact noSave_gsteps (.inr ⟨hsh, hP⟩) hN hc
    · have hpro := c.cfg.prologue_noRecord hsh
      simp only [hP, ↓reduceIte, List.singleton_append] at hpro
      obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := subSpOps_ghost (n := c.cfg.P) (by omega) {}
      refine cons_gsteps hpro hc
        (fun hc => subSp_gsteps (d := 0) (by omega) hP16 hc rfl)
        (by rw [ProOp.ofStep, hs1]; simp [SpAt.down, hdepth]) (by rw [ProOp.ofStep, hs4])
        (by rw [ProOp.ofStep, hs5]) fun i hc => ?_
      exact downs_gsteps _ _ hp16 hpl hc (d := c.cfg.P)
        (by
          show (List.foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) {}
            (subSpOps (Adjust.of c.cfg.P))).sp = _
          rw [hs1]; simp [SpAt.down])
  | empty => exact noSave_gsteps (.inl hsh) hN hc

end

/-! ## Where the prologue leaves `sp` -/

/-- **`sp` no higher**: `E − d` is above `E − d'` for `d ≤ d'`, and above the body's `B`. -/
def SpAt.Le : SpAt → SpAt → Prop
  | .depth d, .depth d' => d ≤ d'
  | _, .body => True
  | .body, .depth _ => False

theorem SpAt.Le.refl : ∀ a : SpAt, a.Le a
  | .depth _ => Nat.le_refl _
  | .body => trivial

theorem SpAt.Le.trans : ∀ {a b c : SpAt}, a.Le b → b.Le c → a.Le c
  | .depth _, .depth _, .depth _, h1, h2 => Nat.le_trans h1 h2
  | .depth _, _, .body, _, _ => trivial
  | .body, _, .body, _, _ => trivial
  | .body, .depth _, .depth _, h, _ => h.elim
  | .depth _, .body, .depth _, _, h => h.elim
  | .body, .body, .depth _, _, h => h.elim

/-- Each op moves `sp` down or leaves it. -/
theorem ProOp.apply_le (o : ProOp) (g : ProGhost) : g.sp.Le (o.apply g).sp := by
  cases o <;> cases h : g.sp <;>
    simp [ProOp.apply, SpAt.Le, SpAt.down, h]

theorem foldl_le (os : List ProOp) (g : ProGhost) :
    g.sp.Le (os.foldl (fun a o => o.apply a) g).sp := by
  induction os generalizing g with
  | nil => exact SpAt.Le.refl _
  | cons o os ih => exact (o.apply_le g).trans (ih _)

/-- The ghost after a prefix is no lower than at the end. -/
theorem foldl_take_le (os : List ProOp) (k : Nat) (g : ProGhost) :
    ((os.take k).foldl (fun a o => o.apply a) g).sp.Le (os.foldl (fun a o => o.apply a) g).sp := by
  conv => rhs; rw [← List.take_append_drop k os]
  rw [List.foldl_append]
  exact foldl_le _ _

/-- The `sub sp`s by `L`: `sp` down by `L.sum`. -/
theorem downs_ghost_sp (D : Nat) : ∀ (L : List Nat) (g : ProGhost) {d : Nat},
    (∀ x ∈ L, x < 2 ^ 64) → g.sp = .depth d →
    (((L.map Step.down).flatMap (ProOp.ofStep D)).foldl (fun a o => o.apply a) g).sp =
      .depth (d + L.sum)
  | [], g, d, _, h => by simpa using h
  | x :: L, g, d, hlt, h => by
    simp only [List.map_cons, List.flatMap_cons, List.foldl_append, List.sum_cons]
    obtain ⟨h1, -⟩ := subSpOps_ghost (hlt x (by simp)) g
    rw [show ProOp.ofStep D (.down x) = subSpOps (Adjust.of x) from rfl,
      downs_ghost_sp D L _ (fun y hy => hlt y (by simp [hy])) (d := d + x)
        (by rw [h1, h]; rfl), Nat.add_assoc]

theorem setFps_ghost_sp (D : Nat) (fp : Bool) (L : List Nat) (g : ProGhost) {d : Nat}
    (hlt : ∀ x ∈ L, x < 2 ^ 64) (h : g.sp = .depth d) :
    ((((if fp then [Step.setFp] else []) ++ L.map Step.down).flatMap
      (ProOp.ofStep D)).foldl (fun a o => o.apply a) g).sp = .depth (d + L.sum) := by
  cases fp
  · simpa using downs_ghost_sp D L g hlt h
  · simp only [↓reduceIte, List.singleton_append, List.flatMap_cons, List.foldl_append]
    exact downs_ghost_sp D L _ hlt h

/-- **Where the prologue leaves `sp`**: at the body's `B` in `realigned`, else `E − N`. -/
theorem proGhost_end_sp (c : CheckedFrameConfig) :
    ((geometry c.cfg).proOps.foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) {}).sp =
      if c.cfg.realign then SpAt.body else SpAt.depth c.cfg.N := by
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hNlt : c.cfg.N < 2 ^ 64 := by
    have := c.cfg.valid_N c.valid; omega
  have hpl : ∀ x ∈ (Adjust.of c.cfg.A_b).pieces, x < 2 ^ 64 := fun x hx => by
    have := le_sum_of_mem' hx; rw [Adjust.pieces_sum] at this; omega
  have hcons : ∀ {first : Step} {rest : List Step}, c.cfg.prologue = first :: rest →
      ∃ g' : ProGhost, g'.sp = ((ProOp.ofStep c.cfg.storeDepth first).foldl
          (fun (a : ProGhost) (o : ProOp) => o.apply a) {}).sp ∧
        (geometry c.cfg).proOps.foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) {} =
          (rest.flatMap (ProOp.ofStep c.cfg.storeDepth)).foldl
            (fun (a : ProGhost) (o : ProOp) => o.apply a) g' := by
    intro first rest hpro
    rw [Geometry.proOps, geometry_prologue, hpro]
    simp only [List.foldl_append, geometry_storeDepth, storeOps_saves_ghost, storeOps_gps_ghost]
    refine ⟨_, ?_, rfl⟩
    rfl
  cases hsh : c.cfg.shape with
  | twoStep =>
    obtain ⟨-, hre, -⟩ := c.cfg.shape_twoStep hsh
    obtain ⟨g', hg', he⟩ := hcons (c.cfg.prologue_twoStep hsh)
    rw [he, setFps_ghost_sp _ _ _ _ hpl (d := c.cfg.P)
      (by rw [hg']; simp [ProOp.ofStep, ProOp.apply, SpAt.down]), hre, Adjust.pieces_sum]
    rfl
  | onePush =>
    obtain ⟨-, hre, -⟩ := c.cfg.shape_onePush hsh
    obtain ⟨g', hg', he⟩ := hcons (c.cfg.prologue_onePush hsh)
    rw [he, setFps_ghost_sp _ _ _ _ (by simp) (d := c.cfg.N)
      (by rw [hg']; simp [ProOp.ofStep, ProOp.apply, SpAt.down]), hre]
    rfl
  | realigned =>
    obtain ⟨hpro, -⟩ := c.cfg.realign_step hsh
    obtain ⟨g', -, he⟩ := hcons hpro
    rw [he, c.cfg.shape_realigned hsh]
    simp [ProOp.ofStep, List.foldl_append, ProOp.apply]
  | noRecord =>
    obtain ⟨hrec, -⟩ := c.cfg.shape_noRecord hsh
    have hre : c.cfg.realign = false := by
      cases hr : c.cfg.realign
      · rfl
      · rw [c.cfg.fp_record (c.cfg.realign_fp hr)] at hrec; cases hrec
    rw [hre]
    have hpro := c.cfg.prologue_noRecord hsh
    by_cases hP : c.cfg.P = 0
    · simp only [hP, ↓reduceIte, List.nil_append] at hpro
      have hPge := c.cfg.P_ge
      have hsv : (geometry c.cfg).saveSlots = [] := by
        have := saveSlots_length' c.cfg
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hgp : (geometry c.cfg).gpRegs = [] := by
        have := gpRegs_length' c.cfg
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hops : (geometry c.cfg).proOps =
          ((Adjust.of c.cfg.A_b).pieces.map Step.down).flatMap (ProOp.ofStep c.cfg.storeDepth) := by
        rw [Geometry.proOps, geometry_prologue, hpro, hsv, hgp]
        cases (Adjust.of c.cfg.A_b).pieces <;> simp [storeOps, pairs]
      rw [hops, downs_ghost_sp _ _ _ hpl (d := 0) rfl, Adjust.pieces_sum, hNd, hP]
      simp
    · simp only [hP, ↓reduceIte, List.singleton_append] at hpro
      obtain ⟨hs1, -⟩ := subSpOps_ghost (n := c.cfg.P) (by omega) {}
      obtain ⟨g', hg', he⟩ := hcons hpro
      rw [he, downs_ghost_sp _ _ _ hpl (d := c.cfg.P)
        (by rw [hg']; show (List.foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) {}
              (subSpOps (Adjust.of c.cfg.P))).sp = _
            rw [hs1]; simp [SpAt.down]), Adjust.pieces_sum]
      rfl
  | empty =>
    have hN := c.cfg.shape_empty hsh
    have hrec : c.cfg.record = false := by
      cases hr : c.cfg.record
      · rfl
      · have := c.cfg.record_P hr; omega
    have hre : c.cfg.realign = false := by
      cases hr : c.cfg.realign
      · rfl
      · rw [c.cfg.fp_record (c.cfg.realign_fp hr)] at hrec; cases hrec
    have hPge := c.cfg.P_ge
    have hsv : (geometry c.cfg).saveSlots = [] := by
      have := saveSlots_length' c.cfg
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hgp : (geometry c.cfg).gpRegs = [] := by
      have := gpRegs_length' c.cfg
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [Geometry.proOps, geometry_prologue, c.cfg.prologue_empty hsh, hsv, hgp, hre, hN]
    rfl

/-- **The realigned prologue's ops**: those before the `and`, which leave `sp` at `E − P`, then
the `and`. -/
theorem proOps_realigned {c : CheckedFrameConfig} (hsh : c.cfg.shape = .realigned) :
    ∃ X, (geometry c.cfg).proOps = X ++ [.realign] ∧
      (X.foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) {}).sp = .depth c.cfg.P := by
  obtain ⟨hpro, -⟩ := c.cfg.realign_step hsh
  have hr : ∀ (d : Nat) (a : Adjust) (g : ProGhost),
      ((realignOps d a).foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) g).sp = g.sp := by
    intro d a g
    cases a with
    | none => rfl
    | imm _ => rfl
    | shifted hi lo => by_cases h : lo = 0 <;> simp [realignOps, h, ProOp.apply]
    | reg n =>
      simp only [realignOps, List.foldl_append, foldl_scratch]
      simp [ProOp.apply]
  rw [Geometry.proOps, geometry_prologue, hpro]
  refine ⟨[.push c.cfg.P] ++ (storeOps .saves (geometry c.cfg).saveSlots ++
    (storeOps .gps (geometry c.cfg).gpRegs ++ ([.setFp] ++
      realignOps (geometry c.cfg).storeDepth (Adjust.fromSp c.cfg.A_b)))), ?_, ?_⟩
  · simp [ProOp.ofStep]
  · simp only [List.foldl_append, storeOps_saves_ghost, storeOps_gps_ghost, hr]
    simp [ProOp.apply, SpAt.down]

/-- **`sp` at every prologue index**: at the body's `B`, or `E − d` with `d ≤ N`. -/
theorem proGhost_sp (c : CheckedFrameConfig) (k : Nat) :
    ((geometry c.cfg).proGhost k).sp = .body ∨
      ∃ d ≤ c.cfg.N, ((geometry c.cfg).proGhost k).sp = .depth d := by
  unfold Geometry.proGhost
  cases hre : c.cfg.realign with
  | false =>
    have hle := foldl_take_le (geometry c.cfg).proOps k {}
    rw [proGhost_end_sp, hre] at hle
    simp only [Bool.false_eq_true, ↓reduceIte] at hle
    revert hle
    cases (List.foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) {}
      ((geometry c.cfg).proOps.take k)).sp with
    | depth d => exact fun h => .inr ⟨d, h, rfl⟩
    | body => exact fun h => h.elim
  | true =>
    obtain ⟨X, hX, hXsp⟩ := proOps_realigned (c.cfg.realign_shape hre)
    have hP : c.cfg.P ≤ c.cfg.N := by have : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl; omega
    rw [hX]
    by_cases hk : k ≤ X.length
    · rw [List.take_append_of_le_length hk]
      have hle := foldl_take_le X k {}
      rw [hXsp] at hle
      revert hle
      cases (List.foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) {} (X.take k)).sp with
      | depth d => exact fun h => .inr ⟨d, Nat.le_trans h hP, rfl⟩
      | body => exact fun h => h.elim
    · rw [List.take_append, List.take_of_length_le (by omega),
        List.take_of_length_le (by simp; omega)]
      left
      simp [List.foldl_append, ProOp.apply]

/-- The body's `sp` is at most `E − N`. -/
theorem bodySp_le (cfg : FrameConfig) {E : BitVec 64} (hN : cfg.N ≤ E.toNat) :
    ((geometry cfg).bodySp E).toNat ≤ E.toNat - cfg.N := by
  have hlt := E.isLt
  have hb : cfg.bodyFromE E.toNat ≤ E.toNat - cfg.N := by
    unfold FrameConfig.bodyFromE alignDown; split <;> omega
  rw [Geometry.bodySp, geometry_bodyFromE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hb

section

variable {c : CheckedFrameConfig} {e : Nat} {R : Mem 64 → Prop} {ra : Int64} {t : MachineData}
  {k : Nat} {s : MachineData}

/-- **`sp` between the body's `B` and the entry's `E`** at every prologue state, for an entry `sp`
with room for the frame. -/
theorem ProAt.sp_bounds (h : ProAt c e R ra t k s) (hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat) :
    ((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat ≤ s.regs.SP.toBitVec.toNat ∧
      s.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat := by
  have hsp := h.2.2.2.2.2.1
  have hb := bodySp_le c.cfg hN
  rcases proGhost_sp c k with hg | ⟨d, hd, hg⟩
  · rw [hsp, hg, SpAt.value]; omega
  · have hlt := t.regs.SP.toBitVec.isLt
    rw [hsp, hg, SpAt.value, ← ofNat_sub_toNat _ (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    omega

theorem storedPart_owned {v : XReg → UInt64} {E : BitVec 64} {l : List (XReg × Nat)} {j : Nat}
    {m : Mem 64} (h : storedPart v E l j m) : storedPart v E l 0 m := by
  unfold storedPart at h ⊢
  simp only [List.take_zero, List.map_nil, List.drop_zero, List.nil_append]
  rw [← List.take_append_drop j l, List.map_append, sepAll_append]
  rw [sepAll_append] at h
  exact sep_mono (fun _ h => sepAll_mono (fun _ _ _ h => Cell.owned h) h) (fun _ h => h) h

theorem recordPart_owned {G : Geometry} {b : Bool} {x29 : UInt64} {E : BitVec 64} {m : Mem 64}
    (h : G.RecordPart b x29 ra E m) : G.RecordPart false x29 ra E m := by
  cases b with
  | false => exact h
  | true =>
    have := G.recordCell_owned h
    exact this

/-- The frame's parts after any ghost, owned. -/
theorem proParts_owned {g : ProGhost} {m : Mem 64} (h : ProParts c.cfg ra t g m) :
    FrameOwned c.cfg t.regs.SP.toBitVec m := by
  rw [← proParts_entry (ra := ra)]
  exact sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => sep_mono
    (fun _ h => storedPart_owned h) (fun _ h => storedPart_owned h) h)
    (fun _ h => recordPart_owned h) h) (fun _ h => h) h) (fun _ h => h) h

/-- **Memory is the caller's reservation and the rest `R`** at every prologue state: the frame's
writes stay inside the reservation (`AAPCS64.Call`'s split), for an entry `sp` with room for it. -/
theorem ProAt.reserve (h : ProAt c e R ra t k s)
    (hneed : stackNeed c.cfg e t ≤ t.regs.SP.toBitVec.toNat) :
    s.dmem =⋆ Reserve (stackNeed c.cfg e t) t.regs.SP.toBitVec ⋆ R := by
  rw [reserve_stackNeed c.cfg e t hneed]
  exact sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => proParts_owned h)
    (fun _ h => h) h) (fun _ h => h) h) (fun _ h => h) h.2.2.2.2.2.2.2.2

/-- The frame's parts after the ghost `g` contain its stored cells. -/
theorem proParts_stored {g : ProGhost} {m : Mem 64} (h : ProParts c.cfg ra t g m) :
    (ProStored c.cfg ra t g ⋆ fun _ => True) m := by
  unfold ProParts at h
  unfold ProStored
  unfold storedPart at h
  rw [sepAll_append, sepAll_append] at h
  cases hr : g.record with
  | true =>
    simp only [hr, Geometry.RecordPart, ↓reduceIte] at h ⊢
    have : (((sepAll (((geometry c.cfg).gpSlots.take g.gps).map fun x =>
          Cell (t.regs.getXReg x.1) (below t.regs.SP.toBitVec x.2))) ⋆
        (sepAll (((geometry c.cfg).saveRegs.take g.saves).map fun x =>
          Cell (t.regs.getXReg x.1) (below t.regs.SP.toBitVec x.2))) ⋆
        ((geometry c.cfg).RecordCell t.regs.X29 ra t.regs.SP.toBitVec)) ⋆
        ((sepAll (((geometry c.cfg).gpSlots.drop g.gps).map fun x =>
          Owned 8 (below t.regs.SP.toBitVec x.2))) ⋆
        (sepAll (((geometry c.cfg).saveRegs.drop g.saves).map fun x =>
          Owned 8 (below t.regs.SP.toBitVec x.2))) ⋆
        (Owned (geometry c.cfg).padSize
          (below t.regs.SP.toBitVec ((geometry c.cfg).P - (geometry c.cfg).recordSize))) ⋆
        (Owned ((geometry c.cfg).gap t.regs.SP.toBitVec.toNat)
          ((geometry c.cfg).bodySp t.regs.SP.toBitVec + .ofNat 64 (geometry c.cfg).A_b)))) m := by
      ecancel
    exact sep_mono (fun _ h => h) (fun _ _ => trivial) this
  | false =>
    simp only [hr, Bool.false_eq_true, ↓reduceIte, sep_emp] at h ⊢
    have : (((sepAll (((geometry c.cfg).gpSlots.take g.gps).map fun x =>
          Cell (t.regs.getXReg x.1) (below t.regs.SP.toBitVec x.2))) ⋆
        (sepAll (((geometry c.cfg).saveRegs.take g.saves).map fun x =>
          Cell (t.regs.getXReg x.1) (below t.regs.SP.toBitVec x.2)))) ⋆
        ((sepAll (((geometry c.cfg).gpSlots.drop g.gps).map fun x =>
          Owned 8 (below t.regs.SP.toBitVec x.2))) ⋆
        (sepAll (((geometry c.cfg).saveRegs.drop g.saves).map fun x =>
          Owned 8 (below t.regs.SP.toBitVec x.2))) ⋆
        ((geometry c.cfg).RecordPart false t.regs.X29 ra t.regs.SP.toBitVec) ⋆
        (Owned (geometry c.cfg).padSize
          (below t.regs.SP.toBitVec ((geometry c.cfg).P - (geometry c.cfg).recordSize))) ⋆
        (Owned ((geometry c.cfg).gap t.regs.SP.toBitVec.toNat)
          ((geometry c.cfg).bodySp t.regs.SP.toBitVec + .ofNat 64 (geometry c.cfg).A_b)))) m := by
      simp only [Geometry.RecordPart, Bool.false_eq_true, ↓reduceIte] at h ⊢
      ecancel
    exact sep_mono (fun _ h => h) (fun _ _ => trivial) this

/-- **Each save slot written so far holds its saved value**: at every prologue state, the
general-purpose save-area registers, the saved registers and the record stored so far
(`ProStored`) hold their entry values (`ra` for the record's second cell). -/
theorem ProAt.saved (h : ProAt c e R ra t k s) :
    s.dmem =⋆ ProStored c.cfg ra t ((geometry c.cfg).proGhost k) ⋆ fun _ => True := by
  have hm := h.2.2.2.2.2.2.2.2
  have h1 := sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => proParts_stored h)
    (fun _ h => h) h) (fun _ h => h) h) (fun _ h => h) hm
  have h2 := sep_true_left (sep_true_left (sep_true_left
    (sep_mono (fun _ h => h) (fun _ _ => trivial) h1)))
  exact h2

end

/-! ## Every state of the prologue -/

/-- **Every state of every raw prefix of the prologue**, at index `i` of `W` and linked against
any resolver, for an entry `sp` with room for the frame and the caller's reservation
(`EnterContract`'s premises): the prefix takes at most the prologue's length in steps, and its
last state is at the index of its length, aligned, in `ProAt` of it. Any stop holding at the
prologue's end (`hS`) will do. -/
theorem enter_states [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {i : Nat} (hW : CodeAt W i (enter c).prog) {e : Nat} {R : Mem 64 → Prop}
    {ra : Int64}
    {t : MachineData} (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t) {S : MachineState → Prop}
    (hS : ∀ st : MachineState, st.pc = W.toExecutable.addrOf (i + (enter c).prog.length) → S st)
    {tr : List (MachineState × List Bool)} {u : MachineState}
    (hr : VerifiedAsm.Reach machine Rs W.toExecutable S
      ⟨t, W.toExecutable.addrOf i⟩ tr u) :
    tr.length ≤ (enter c).prog.length ∧ u.pc = W.toExecutable.addrOf (i + tr.length) ∧
      SpAligned u.data ∧ ProAt c e R ra t tr.length u.data := by
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have h := enter_gsteps (R := Rs) (e := e) (Rm := R) (ra := ra) c hN hcall.1 hcall.2.1 hW
  have hlen : (geometry c.cfg).proOps.length = (enter c).prog.length := proOps_length c.cfg
  unfold GSteps at h
  rw [hlen] at h
  obtain ⟨hle, hpc, hinv⟩ := h.reach (ProInv.entry hcall.1 (enter_mem hroom hcall)) hS hr
  exact ⟨hle, hpc, hinv.1, hinv.2.1⟩

end AArch64Asm.Frame
