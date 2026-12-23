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

Milestone 20, step 20.14d: every state of every raw prefix of the prologue, after `n` executed
instructions, is at the index `proPc n` and in `ProAt n` (`enter_states`), with the facts read
off it (`ProAt.saved`, `ProAt.reserve`, `ProAt.sp_bounds`).

**The chain.** The prologue is code of determined steps (`StateSteps`), so it is a chain
(`PGSteps`) through its ghost (`proOps`, one op per executed instruction) along its executed
indices (`proPcs`): from a state in the chain's invariant after `k` ops, the instruction at the
`k`-th index steps to exactly one state, in the invariant after `k + 1`, at the next index. It is
straight-line code but for the probe loop (milestone 21, step 21.3), whose four instructions after
its head run once per page, the `cbnz` back to the head's address (`iters_pgsteps`). The
invariant (`ProInv`, private) is `ProAt`'s description (`ProDesc`) of the ghost, with `sp`
aligned and, besides, `x16` as the ghost says while it is live: a register-class
`sub sp, sp, x16`, the realignment's `and sp, x16, #-2^k` and the loop's `cbnz` read the value
the `movz`/`movk`s or the `sub x16, …` before them computed, which `ProAt` (`x16` unconstrained)
does not record. `enter_states` projects it to `ProAt`.

The chain is proved segment by segment, as `Enter.lean`'s `enter_run`, shape by shape: the
record's push (`push_pro`), the stores of the saves and of the general-purpose save area
(`stores_steps`, over `storedPart`), `add x29, sp, #0`, the descents (`DescCh`, as `DescRun`: the
`sub sp`s by an adjustment's pieces, the probes, each reading 8 bytes the frame owns, and the
loop), and the realignment (`realign_gsteps`) with its probe of `B`.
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
  [PACFunction] {R : SymbolResolver} {W : Code} [WellFormedLayout W] {k : Nat} {lbl : Kraken.Label}

/-- The chain's step at an op: from the invariant at `g`, one determined step to the invariant at
`o.apply g`. -/
private abbrev ProStep [PACFunction] (cfg : FrameConfig) (e : Nat) (Rm : Mem 64 → Prop) (ra : Int64)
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
private theorem setFp_pro {g : ProGhost} (hc : CodeAt W k (stepProg lbl .setFp)) :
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

/-- **A probe**, `ldr xzr, [sp]`, over 8 readable bytes at `sp`: nothing changes. -/
private theorem probe_pro {g : ProGhost} (hk : W[k]? = some probeInstr)
    (hr : ∀ s, ProInv cfg e Rm ra t g s → Readable s.dmem s.regs.SP.toBitVec) :
    ProStep cfg e Rm ra t R W k .probe g := fun s hs =>
  ⟨s, probe_step hk hs.1 (hr s hs), hs⟩

/-- The probe loop's `sub x16, x16, #1`, from `x16 = r + 1`. -/
private theorem decX16_pro {g : ProGhost} {r : Nat}
    (hk : W[k]? = some (subImm (xs .X16) (xs .X16) 1)) (hx : g.x16 = some (.const (r + 1))) :
    ProStep cfg e Rm ra t R W k (.scratch (.const r)) g := fun s hs => by
  refine ⟨_, subImm_step (s := s) (by decide) hk, ?_⟩
  have h := hs.withX16 (g' := (ProOp.scratch (.const r)).apply g)
    (v := (s.regs.getXReg .X16).toBitVec - .ofNat 64 1) rfl rfl rfl rfl rfl
    fun w hw => by
      simp only [ProOp.apply, Option.some.injEq] at hw
      subst hw
      rw [hs.2.2 _ hx, X16.value, X16.value]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
  simpa [xs] using h

omit [PACFunction] in
/-- **The probe loop's `cbnz x16`** at `h + 4`, from `x16 = r`, its head at `h`: back to the
instruction after the head while `r ≠ 0`, on once `r = 0`. -/
private theorem cbnz_pro [PACFunction] {g : ProGhost} {r h : Nat} (hr : r < 2 ^ 64)
    (hj : W[h]? = some (.label lbl))
    (hk : W[h + 1 + 3]? = some (Emit.ins (.CBNZ (xz .X16) (.label lbl))))
    (hx : g.x16 = some (.const r)) :
    ∀ s, ProInv cfg e Rm ra t g s → ∃ s', StepToAt R W (h + 1 + 3)
      (h + 1 + if r = 0 then 4 else 0) s s' ∧ ProInv cfg e Rm ra t (ProOp.branch.apply g) s' :=
  fun s hs => by
  have hv : (s.regs.getXReg .X16).toBitVec = .ofNat 64 r := hs.2.2 _ hx
  refine ⟨s, ?_, hs⟩
  by_cases hz : r = 0
  · simp only [hz, ↓reduceIte]
    have h0 : s.regs.getXReg .X16 = 0 := by
      apply UInt64.toBitVec_inj.mp; rw [hv, hz]; rfl
    exact cbnz_not_step hk h0
  · simp only [hz, ↓reduceIte]
    refine (cbnz_taken_step hj hk fun h0 => ?_).congr (addrOf_label_succ hj).symm
    rw [h0] at hv
    have := congrArg BitVec.toNat hv
    simp only [UInt64.toBitVec_zero, BitVec.toNat_ofNat] at this
    omega

end

/-! ## The ghost through a segment -/

theorem SpAt.down_zero (a : SpAt) : a.down 0 = a := by cases a <;> rfl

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
  [PACFunction] {R : SymbolResolver} {W : Code} [WellFormedLayout W] {k : Nat} {lbl : Kraken.Label}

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

omit [PACFunction] in
theorem le_sum_of_mem' : ∀ {L : List Nat} {x : Nat}, x ∈ L → x ≤ L.sum
  | _ :: L, _, .head _ => by simp
  | y :: L, x, .tail _ h => by have := le_sum_of_mem' h; simp; omega

/-- **The `sub sp`s by the amounts `L`** (`Step.down`s), from `sp = E − d`. -/
private theorem downs_gsteps : ∀ (L : List Nat) {g : ProGhost} {D d k : Nat},
    (∀ x ∈ L, x % 16 = 0) → (∀ x ∈ L, x < 2 ^ 64) →
    CodeAt W k ((L.map Step.down).flatMap (stepProg lbl)) → g.sp = .depth d →
    GSteps R W k (ProInv cfg e Rm ra t) ProOp.apply (stepsOps D (L.map Step.down)) g
  | [], _, _, _, _, _, _, _, _ => GSteps.nil _
  | x :: L, g, D, d, k, h16, hlt, hc, hsp => by
    simp only [List.map_cons, List.flatMap_cons] at hc
    simp only [List.map_cons, stepsOps]
    refine GSteps.append (subSp_gsteps (hlt x (by simp)) (h16 x (by simp)) (CodeAt.left hc) hsp) ?_
    have hc' := CodeAt.right hc
    rw [stepProg, allocProg, ← subSpOps_length] at hc'
    obtain ⟨hsp', -⟩ := subSpOps_ghost (hlt x (by simp)) g
    exact downs_gsteps L (fun y hy => h16 y (by simp [hy])) (fun y hy => hlt y (by simp [hy]))
      hc' (d := d + x)
      (by show (List.foldl _ g (subSpOps (Adjust.of x))).sp = _; rw [hsp', hsp]; rfl)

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

/-! ## The realignment -/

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

end

/-! ## The ghost through a descent -/

/-- The probe loop's iterations: `sp` down a page each, the record as it was. -/
theorem iterOps_ghost : ∀ (r : Nat) (g : ProGhost),
    ((iterOps r).foldl (fun a o => o.apply a) g).sp = g.sp.down (4096 * r) ∧
      ((iterOps r).foldl (fun a o => o.apply a) g).record = g.record
  | 0, g => ⟨(SpAt.down_zero _).symm, rfl⟩
  | r + 1, g => by
    have e : (iterOps (r + 1)).foldl (fun a o => o.apply a) g = (iterOps r).foldl
        (fun a o => o.apply a) (ProOp.branch.apply ((ProOp.scratch (.const r)).apply
          (ProOp.probe.apply ((ProOp.down 4096).apply g)))) := rfl
    obtain ⟨h1, h2⟩ := iterOps_ghost r (ProOp.branch.apply ((ProOp.scratch (.const r)).apply
      (ProOp.probe.apply ((ProOp.down 4096).apply g))))
    rw [e, h1, h2]
    refine ⟨?_, rfl⟩
    simp only [ProOp.apply, SpAt.down_down]
    congr 1; omega

/-- **A descending step's ops**: `sp` down by its amount, the record as it was. -/
theorem ofStep_descends_ghost {s : Step} (hs : s.Descends) (hlt : s.amount < 2 ^ 64) (d : Nat)
    (g : ProGhost) :
    ((ProOp.ofStep d s).foldl (fun a o => o.apply a) g).sp = g.sp.down s.amount ∧
      ((ProOp.ofStep d s).foldl (fun a o => o.apply a) g).record = g.record := by
  cases s <;> try exact (hs : False).elim
  case down n => obtain ⟨h1, -, h3, -⟩ := subSpOps_ghost hlt g; exact ⟨h1, h3⟩
  case probe => exact ⟨(SpAt.down_zero _).symm, rfl⟩
  case probeLoop q =>
    simp only [ProOp.ofStep, List.foldl_append, movScratch_ghost]
    obtain ⟨h1, h2⟩ := iterOps_ghost q
      { g with x16 := some (.const (Adjust.movValue (Adjust.movParts q))) }
    refine ⟨?_, h2⟩
    rw [h1]
    simp only [Step.amount, probeInterval]
    congr 1
    omega

/-- **A descent's ops**: `sp` down by its total, the record as it was. -/
theorem stepsOps_descends_ghost : ∀ (l : List Step), (∀ s ∈ l, s.Descends) →
    Step.total l < 2 ^ 64 → ∀ (d : Nat) (g : ProGhost),
    ((stepsOps d l).foldl (fun a o => o.apply a) g).sp = g.sp.down (Step.total l) ∧
      ((stepsOps d l).foldl (fun a o => o.apply a) g).record = g.record
  | [], _, _, _, g => ⟨(SpAt.down_zero _).symm, rfl⟩
  | s :: l, hl, hlt, d, g => by
    simp only [Step.total_cons] at hlt
    obtain ⟨h1, h2⟩ := ofStep_descends_ghost (hl s (by simp)) (by omega) d g
    obtain ⟨h3, h4⟩ := stepsOps_descends_ghost l (fun x hx => hl x (by simp [hx])) (by omega)
      (d + s.amount) ((ProOp.ofStep d s).foldl (fun a o => o.apply a) g)
    simp only [stepsOps, List.foldl_append, Step.total_cons]
    exact ⟨by rw [h3, h1, SpAt.down_down], by rw [h4, h2]⟩

/-- **The steps after a frame's stores** (`add x29, sp, #0` and descents): `sp` down by their
total. -/
theorem stepsOps_sp : ∀ (l : List Step), (∀ s ∈ l, s.Descends ∨ s = .setFp) →
    Step.total l < 2 ^ 64 → ∀ (d : Nat) (g : ProGhost),
    ((stepsOps d l).foldl (fun a o => o.apply a) g).sp = g.sp.down (Step.total l)
  | [], _, _, _, g => (SpAt.down_zero _).symm
  | s :: l, hl, hlt, d, g => by
    simp only [Step.total_cons] at hlt
    have h3 := stepsOps_sp l (fun x hx => hl x (by simp [hx])) (by omega) (d + s.amount)
      ((ProOp.ofStep d s).foldl (fun a o => o.apply a) g)
    simp only [stepsOps, List.foldl_append, Step.total_cons]
    rw [h3]
    rcases hl s (by simp) with hs | rfl
    · rw [(ofStep_descends_ghost hs (by omega) d g).1, SpAt.down_down]
    · simp [ProOp.ofStep, ProOp.apply, Step.amount]

/-- The realignment's computation of `x16`: `sp` and the record as they were. -/
theorem realignOps_ghost (d : Nat) (a : Adjust) (g : ProGhost) :
    ((realignOps d a).foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) g).sp = g.sp ∧
      ((realignOps d a).foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) g).record =
        g.record := by
  cases a with
  | none => exact ⟨rfl, rfl⟩
  | imm _ => exact ⟨rfl, rfl⟩
  | shifted hi lo => by_cases h : lo = 0 <;> simp [realignOps, h, ProOp.apply]
  | reg n =>
    simp only [realignOps, List.foldl_append, foldl_scratch]
    simp [ProOp.apply]

/-! ## Descents -/

/-- **A descent's chain**: the steps `D` (`Descends`, by `A` in all), from any ghost with
`sp = E − d`, the 8 bytes `j` below it readable for every multiple of 16 `lo ≤ j ≤ A` (where it
probes), along their executed indices (`DescRun`'s chain). -/
private def DescCh [PACFunction] (cfg : FrameConfig) (e : Nat) (Rm : Mem 64 → Prop) (ra : Int64)
    (t : MachineData) (R : SymbolResolver) (W : Code) [WellFormedLayout W]
    (lbl : Kraken.Label) (D : List Step) (A lo : Nat) : Prop :=
  (∀ s ∈ D, s.Descends) ∧ Step.total D = A ∧
  ∀ (k d : Nat) (g : ProGhost), CodeAt W k (D.flatMap (stepProg lbl)) → g.sp = .depth d →
    d + A < 2 ^ 64 →
    (∀ j, lo ≤ j → j ≤ A → j % 16 = 0 → ∀ g' s, ProInv cfg e Rm ra t g' s →
      Readable s.dmem (below t.regs.SP.toBitVec (d + j))) →
    PGSteps R W k (ProInv cfg e Rm ra t) ProOp.apply (stepsOps d D) (segPcs (D.map Step.seg))
      (D.flatMap (stepProg lbl)).length g

section

variable {cfg : FrameConfig} {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
  [PACFunction] {R : SymbolResolver} {W : Code} [WellFormedLayout W] {lbl : Kraken.Label}

/-- **The probe loop's iterations**, `r` left, its head at `h`, from `sp = E − d` and `x16 = r`,
the page below each iteration's `sp` readable. -/
private theorem iters_pgsteps {h : Nat} (hj : W[h]? = some (.label lbl))
    (hc : CodeAt W (h + 1) [subImm spReg spReg 1 true, probeInstr, subImm (xs .X16) (xs .X16) 1,
      Emit.ins (.CBNZ (xz .X16) (.label lbl))]) :
    ∀ (r : Nat) (g : ProGhost) (d : Nat), r < 2 ^ 64 → g.sp = .depth d →
    g.x16 = some (.const r) →
    (∀ m < r, ∀ g' s, ProInv cfg e Rm ra t g' s →
      Readable s.dmem (below t.regs.SP.toBitVec (d + 4096 * (m + 1)))) →
    PGSteps R W (h + 1) (ProInv cfg e Rm ra t) ProOp.apply (iterOps r) (iterPcs r) 4 g
  | 0, g, _, _, _, _, _ => PGSteps.nil 4 g
  | r + 1, g, d, hr, hsp, hx, hrd => by
    have h0 := CodeAt.head hc
    have h1 := CodeAt.head (CodeAt.tail hc)
    have h2 := CodeAt.head (CodeAt.tail (CodeAt.tail hc))
    have h3 : W[h + 1 + 3]? = some (Emit.ins (.CBNZ (xz .X16) (.label lbl))) :=
      CodeAt.head (CodeAt.tail (CodeAt.tail (CodeAt.tail hc)))
    have hb : GSteps R W (h + 1) (ProInv cfg e Rm ra t) ProOp.apply
        [.down 4096, .probe, .scratch (.const r)] g :=
      GSteps.cons (subImm_pro (hi := true) (by decide) h0 hsp (by decide))
        (GSteps.cons (probe_pro h1 fun s hs => by
            rw [hs.2.1.2.2.2.2.2.1]
            simpa [ProOp.apply, SpAt.down, SpAt.value, hsp] using hrd 0 (by omega) _ s hs)
          (GSteps.single (decX16_pro h2 hx)))
    have hcb := PGSteps.single (R := R) (W := W) (i := h + 1) (q := 3)
      (E := (iterPcs r).getD 0 4) (o := ProOp.branch) (Inv := ProInv cfg e Rm ra t)
      (ap := ProOp.apply)
      (g₀ := [ProOp.down 4096, .probe, .scratch (.const r)].foldl (fun a o => o.apply a) g)
      fun s hs => by
        have := cbnz_pro (R := R) (r := r) (h := h) (by omega) hj h3 rfl s hs
        rw [show (iterPcs r).getD 0 4 = if r = 0 then 4 else 0 by cases r <;> rfl]
        exact this
    have hbody := hb.toPGSteps.app hcb rfl
    have hrest := iters_pgsteps hj hc r
      (([ProOp.down 4096, .probe, .scratch (.const r)] ++ [ProOp.branch]).foldl
        (fun a o => o.apply a) g) (d + 4096) (by omega)
      (by simp [ProOp.apply, SpAt.down, hsp]) rfl
      (fun m hm g' s hs => by
        have := hrd (m + 1) (by omega) g' s hs
        rwa [show d + 4096 * (m + 1 + 1) = d + 4096 + 4096 * (m + 1) by omega] at this)
    exact hbody.app hrest rfl

/-- **The probe loop** of `q > 0` pages from `sp = E − d`: `movz`/`movk x16, #q`, then its `q`
iterations, the page below each readable. -/
private theorem loop_pgsteps {q d k : Nat} {g : ProGhost} (hq : 0 < q)
    (hlt : d + 4096 * q < 2 ^ 64) (hc : CodeAt W k (stepProg lbl (.probeLoop q)))
    (hsp : g.sp = .depth d)
    (hrd : ∀ m < q, ∀ g' s, ProInv cfg e Rm ra t g' s →
      Readable s.dmem (below t.regs.SP.toBitVec (d + 4096 * (m + 1)))) (d₀ : Nat) :
    PGSteps R W k (ProInv cfg e Rm ra t) ProOp.apply (ProOp.ofStep d₀ (.probeLoop q))
      (Step.probeLoop q).pcs (stepProg lbl (.probeLoop q)).length g := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hc' : CodeAt W k (loopProg lbl (q' + 1)) := hc
  rw [loopProg_eq] at hc'
  have hl := CodeAt.right hc'
  have hj := CodeAt.head hl
  have h₁ := (movInto_gsteps (cfg := cfg) (e := e) (Rm := Rm) (ra := ra) (t := t) (R := R)
    (g := g) (CodeAt.left hc')).toPGSteps
  have hml : ((movScratch (q' + 1)).map ProOp.scratch).length = (movInto .X16 (q' + 1)).length := by
    rw [List.length_map, movScratch_length .X16]
  rw [hml] at h₁
  have h₁' := h₁.exit_congr (E' := (movInto .X16 (q' + 1)).length + 1)
    (by rw [← Nat.add_assoc, addrOf_label_succ hj])
  have h₂ := iters_pgsteps (R := R) hj (CodeAt.tail hl) (q' + 1)
    (((movScratch (q' + 1)).map ProOp.scratch).foldl (fun a o => o.apply a) g) d (by omega)
    (by rw [movScratch_ghost]; exact hsp)
    (by rw [movScratch_ghost, Adjust.movValue_movParts (by omega)]) hrd
  have h₂' : PGSteps R W (k + ((movInto .X16 (q' + 1)).length + 1)) (ProInv cfg e Rm ra t)
      ProOp.apply (iterOps (q' + 1)) (iterPcs (q' + 1)) 4
      (((movScratch (q' + 1)).map ProOp.scratch).foldl (fun a o => o.apply a) g) := by
    rw [← Nat.add_assoc]; exact h₂
  have h₃ := h₁'.app h₂'.shift (by rw [getD_map_add]; rfl)
  have hlen : (stepProg lbl (.probeLoop (q' + 1))).length =
      (movInto .X16 (q' + 1)).length + 1 + 4 := by
    rw [show stepProg lbl (.probeLoop (q' + 1)) = loopProg lbl (q' + 1) from rfl, loopProg_length]
  rw [hlen]
  exact h₃

namespace DescCh

private theorem nil (lo : Nat) : DescCh cfg e Rm ra t R W lbl [] 0 lo :=
  ⟨by simp, rfl, fun _ _ g _ _ _ _ => PGSteps.steps_nil lbl g⟩

private theorem downs {L : List Nat} (h16 : ∀ d ∈ L, d % 16 = 0) (hlt : L.sum < 2 ^ 64) (lo : Nat) :
    DescCh cfg e Rm ra t R W lbl (L.map .down) L.sum lo := by
  refine ⟨fun s hs => ?_, total_downs L, fun k d g hc hsp _ _ => ?_⟩
  · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hs; trivial
  · refine GSteps.toSteps lbl (fun s hs => ?_) (fun s hs => ?_)
      (downs_gsteps L h16 (fun x hx => Nat.lt_of_le_of_lt (le_sum_of_mem' hx) hlt) hc hsp)
    · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hs; rfl
    · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hs; trivial

private theorem probe : DescCh cfg e Rm ra t R W lbl [.probe] 0 0 := by
  refine ⟨by simp [Step.Descends], rfl, fun k d g hc hsp _ hr => ?_⟩
  have hc' : CodeAt W k [probeInstr] := by simpa [stepProg] using hc
  refine PGSteps.steps_single lbl
    ((GSteps.single (probe_pro (CodeAt.head hc') fun s hs => ?_)).toStep lbl rfl trivial)
  rw [hs.2.1.2.2.2.2.2.1, hsp]
  simpa [SpAt.value] using hr 0 (Nat.le_refl _) (Nat.le_refl _) rfl g s hs

private theorem loop {q : Nat} (hq : 0 < q) :
    DescCh cfg e Rm ra t R W lbl [.probeLoop q] (4096 * q) 16 := by
  refine ⟨by simp [Step.Descends], by simp [Step.total, Step.amount, probeInterval, Nat.mul_comm],
    fun k d g hc hsp hlt hr => ?_⟩
  have hc' : CodeAt W k (stepProg lbl (.probeLoop q)) := by
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using hc
  exact PGSteps.steps_single lbl (loop_pgsteps hq hlt hc' hsp (fun m hm g' s hs =>
    hr (4096 * (m + 1)) (by omega) (by omega) (by omega) g' s hs) d)

/-- One after the other: the second's probes are the first's amount further down. -/
private theorem append {D₁ D₂ : List Step} {A₁ A₂ lo₁ lo₂ : Nat}
    (h₁ : DescCh cfg e Rm ra t R W lbl D₁ A₁ lo₁) (h₂ : DescCh cfg e Rm ra t R W lbl D₂ A₂ lo₂)
    (hA₁ : A₁ % 16 = 0) (hlo : lo₁ ≤ A₁ + lo₂) :
    DescCh cfg e Rm ra t R W lbl (D₁ ++ D₂) (A₁ + A₂) lo₁ := by
  obtain ⟨hd₁, rfl, h₁⟩ := h₁
  obtain ⟨hd₂, rfl, h₂⟩ := h₂
  refine ⟨fun s hs => ?_, Step.total_append _ _, fun k d g hc hsp hlt hr => ?_⟩
  · rcases List.mem_append.mp hs with hs | hs
    · exact hd₁ s hs
    · exact hd₂ s hs
  rw [List.flatMap_append] at hc
  refine PGSteps.steps_append lbl (h₁ k d g (CodeAt.left hc) hsp (by omega)
    fun j a b c => hr j a (by omega) c) (h₂ _ (d + Step.total D₁) _ (CodeAt.right hc) ?_
      (by omega) fun j a b c g' s hs => ?_)
  · rw [(stepsOps_descends_ghost D₁ hd₁ (by omega) d g).1, hsp]; rfl
  · rw [Nat.add_assoc]
    exact hr (Step.total D₁ + j) (by omega) (by omega) (by omega) g' s hs

/-- `sub sp, sp, #n` and a probe of the new `sp`. -/
private theorem downProbe {n : Nat} (h16 : n % 16 = 0) (hn : 0 < n) (hlt : n < 2 ^ 64) :
    DescCh cfg e Rm ra t R W lbl [.down n, .probe] n 16 := by
  have := (downs (cfg := cfg) (e := e) (Rm := Rm) (ra := ra) (t := t) (R := R) (W := W)
    (lbl := lbl) (L := [n]) (by simpa using h16) (by simpa using hlt) 16).append probe
    (by simpa using h16) (by simp; omega)
  simpa using this

/-- Pieces, each `sub sp` and a probe. -/
private theorem pieces : ∀ {L : List Nat}, (∀ n ∈ L, n % 16 = 0 ∧ 0 < n) → L.sum < 2 ^ 64 →
    DescCh cfg e Rm ra t R W lbl (L.flatMap fun n => [.down n, .probe]) L.sum 16
  | [], _, _ => by simpa using (nil 16 : DescCh cfg e Rm ra t R W lbl [] 0 16)
  | n :: L, h, hlt => by
    have hn := h n (by simp)
    simp only [List.sum_cons] at hlt
    have := (downProbe (cfg := cfg) (e := e) (Rm := Rm) (ra := ra) (t := t) (R := R) (W := W)
      (lbl := lbl) hn.1 hn.2 (by omega)).append
      (pieces (fun m (hm : m ∈ L) => h m (List.mem_cons_of_mem _ hm)) (by omega)) hn.1
      (by omega)
    simpa using this

/-- **A probed descent of `d` bytes.** -/
private theorem probedDescent {d : Nat} (h16 : d % 16 = 0) (hlt : d < 2 ^ 64) :
    DescCh cfg e Rm ra t R W lbl (Frame.probedDescent d) d 16 := by
  unfold Frame.probedDescent
  split
  · have := pieces (cfg := cfg) (e := e) (Rm := Rm) (ra := ra) (t := t) (R := R) (W := W)
      (lbl := lbl) (L := probedPieces d)
      (fun n hn => ⟨probedPieces_mod16 h16 n hn, probedPieces_pos d n hn⟩)
      (by rw [probedPieces_sum]; exact hlt)
    rwa [probedPieces_sum] at this
  · rename_i hge
    have hL : loopMin = 65536 := rfl
    have hPI : probeInterval = 4096 := rfl
    simp only [hPI]
    have hq : 0 < d / 4096 := by omega
    have hd := Nat.div_add_mod d 4096
    have hl := loop (cfg := cfg) (e := e) (Rm := Rm) (ra := ra) (t := t) (R := R) (W := W)
      (lbl := lbl) hq
    split
    · have := hl.append (nil 16) (by omega) (by omega)
      simp only [List.append_nil, Nat.add_zero] at this
      rwa [show 4096 * (d / 4096) = d by omega] at this
    · have := hl.append (downProbe (n := d % 4096) (by omega) (by omega) (by omega)) (by omega)
        (by omega)
      simp only [List.singleton_append] at this
      rwa [hd] at this

/-- **The descent of the body area, `d` bytes.** -/
private theorem descentSteps {d : Nat} (h16 : d % 16 = 0) (hlt : d < 2 ^ 64) :
    DescCh cfg e Rm ra t R W lbl (Frame.descentSteps d) d 16 := by
  unfold Frame.descentSteps
  split
  · have := downs (cfg := cfg) (e := e) (Rm := Rm) (ra := ra) (t := t) (R := R) (W := W)
      (lbl := lbl) (Adjust.pieces_mod16 h16) (by rw [Adjust.pieces_sum]; exact hlt) 16
    rwa [Adjust.pieces_sum] at this
  · exact probedDescent h16 hlt

/-- **A `twoStep` frame's body descent** (probed whatever its size with a dynamic area). -/
private theorem bodyDescent {dyn : Bool} {d : Nat} (h16 : d % 16 = 0) (hlt : d < 2 ^ 64) :
    DescCh cfg e Rm ra t R W lbl (Frame.bodyDescent dyn d) d 16 := by
  unfold Frame.bodyDescent
  split
  · exact probedDescent h16 hlt
  · exact descentSteps h16 hlt

/-- **A recordless frame's header probe, then the body area's descent.** -/
private theorem header {pad d : Nat} (h16 : d % 16 = 0) (hlt : d < 2 ^ 64) :
    DescCh cfg e Rm ra t R W lbl (headerProbe pad d ++ Frame.descentSteps d) d
      (if pad ≠ 0 ∧ probeMin ≤ d then 0 else 16) := by
  unfold headerProbe
  split
  · have := (probe (cfg := cfg) (e := e) (Rm := Rm) (ra := ra) (t := t) (R := R) (W := W)
      (lbl := lbl)).append (descentSteps h16 hlt) rfl (by omega)
    simpa using this
  · simpa using descentSteps (cfg := cfg) (e := e) (Rm := Rm) (ra := ra) (t := t) (R := R)
      (W := W) (lbl := lbl) h16 hlt

end DescCh

end

/-! ## Reading the frame's probes -/

section

variable {cfg : FrameConfig} {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
  {g : ProGhost} {s : MachineData}

/-- **A probe of a static frame's body area**, at `E − j` for `P + 8 ≤ j ≤ N`. -/
private theorem ProInv.read_body (h : ProInv cfg e Rm ra t g s) (hre : cfg.realign = false)
    (hbase : (geometry cfg).bodyBase = 0) (hN : cfg.N ≤ t.regs.SP.toBitVec.toNat) {j : Nat}
    (h1 : cfg.P + 8 ≤ j) (h2 : j ≤ cfg.N) : Readable s.dmem (below t.regs.SP.toBitVec j) := by
  obtain ⟨-, ⟨-, -, -, -, -, -, -, -, hm⟩, -⟩ := h
  have hNd : cfg.N = cfg.P + cfg.A_b := rfl
  obtain ⟨R', hb⟩ : ∃ R', s.dmem =⋆ Owned (geometry cfg).A_b
      ((geometry cfg).bodyAddr t.regs.SP.toBitVec) ⋆ R' := ⟨_, by ecancel⟩
  refine Readable.sep_left hb fun x hx => ?_
  have hba : (geometry cfg).bodyAddr t.regs.SP.toBitVec = below t.regs.SP.toBitVec cfg.N := by
    rw [Geometry.bodyAddr, hbase, cfg.bodySp_static hre hN]; simp
  rw [hba, geometry_A_b] at hx
  exact readable_below hx hN (by omega) (by omega) (by omega)

/-- **A recordless frame's header probe**: the save area's padding, at `E − P`. -/
private theorem ProInv.read_pad (h : ProInv cfg e Rm ra t g s) (hrs : cfg.recordSize = 0)
    (hpad : cfg.P - cfg.recordSize - cfg.Sv - cfg.G ≠ 0)
    (hP : cfg.P ≤ t.regs.SP.toBitVec.toNat) :
    Readable s.dmem (below t.regs.SP.toBitVec cfg.P) := by
  obtain ⟨-, ⟨-, -, -, -, -, -, -, -, hm⟩, -⟩ := h
  have h8 := cfg.pad_eight hpad
  simp only [ProParts] at hm
  obtain ⟨R', hb⟩ : ∃ R', s.dmem =⋆ Owned (geometry cfg).padSize
      (below t.regs.SP.toBitVec ((geometry cfg).P - (geometry cfg).recordSize)) ⋆ R' :=
    ⟨_, by ecancel⟩
  refine Readable.sep_left hb fun x hx => ?_
  rw [geometry_padSize, geometry_P, geometry_recordSize, hrs, Nat.sub_zero] at hx
  exact readable_below hx hP (Nat.le_refl _) (by omega) (by omega)

/-- **A probe of a realigned frame's gap and body area**, `[B, E − P)`, at `E − j` for
`P + 8 ≤ j ≤ N + gap`. -/
private theorem ProInv.read_block (h : ProInv cfg e Rm ra t g s)
    (hbase : (geometry cfg).bodyBase = 0)
    (hNg : cfg.N + cfg.gap t.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat) {j : Nat}
    (h1 : cfg.P + 8 ≤ j) (h2 : j ≤ cfg.N + cfg.gap t.regs.SP.toBitVec.toNat) :
    Readable s.dmem (below t.regs.SP.toBitVec j) := by
  obtain ⟨-, ⟨-, -, -, -, -, -, -, -, hm⟩, -⟩ := h
  have hNd : cfg.N = cfg.P + cfg.A_b := rfl
  have hB := cfg.bodySp_gap (E := t.regs.SP.toBitVec) (by omega)
  simp only [ProParts] at hm
  obtain ⟨R', hb⟩ : ∃ R', s.dmem =⋆ Owned ((geometry cfg).gap t.regs.SP.toBitVec.toNat)
      ((geometry cfg).bodySp t.regs.SP.toBitVec + .ofNat 64 (geometry cfg).A_b) ⋆
      Owned (geometry cfg).A_b ((geometry cfg).bodyAddr t.regs.SP.toBitVec) ⋆ R' :=
    ⟨_, by ecancel⟩
  have hblock : s.dmem =⋆ Owned (cfg.A_b + cfg.gap t.regs.SP.toBitVec.toNat)
      (below t.regs.SP.toBitVec (cfg.N + cfg.gap t.regs.SP.toBitVec.toNat)) ⋆ R' := by
    rw [Owned.split _ _ _ (by omega), ← hB]
    have hba : (geometry cfg).bodyAddr t.regs.SP.toBitVec =
        (geometry cfg).bodySp t.regs.SP.toBitVec := by
      rw [Geometry.bodyAddr, hbase]; simp
    rw [hba] at hb
    simp only [geometry_gap, geometry_A_b] at hb
    rwa [sep_comm (Owned cfg.A_b _)]
  exact Readable.sep_left hblock fun x hx =>
    readable_below hx hNg (by omega) (by omega) (by omega)

/-- **The realigned frame's last probe**, of its body's `B`: in the gap and the body area, or,
both empty, the record's `x29`. -/
private theorem ProInv.read_top (h : ProInv cfg e Rm ra t g s) (hrec : g.record = true)
    (hrecE : cfg.recordFromE = some cfg.P) (hbase : (geometry cfg).bodyBase = 0)
    (hg16 : cfg.gap t.regs.SP.toBitVec.toNat % 16 = 0)
    (hNg : cfg.N + cfg.gap t.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat) :
    Readable s.dmem (below t.regs.SP.toBitVec (cfg.N + cfg.gap t.regs.SP.toBitVec.toNat)) := by
  have hNd : cfg.N = cfg.P + cfg.A_b := rfl
  by_cases hz : cfg.A_b + cfg.gap t.regs.SP.toBitVec.toNat = 0
  · rw [show cfg.N + cfg.gap t.regs.SP.toBitVec.toNat = cfg.P by omega]
    obtain ⟨-, ⟨-, -, -, -, -, -, -, -, hm⟩, -⟩ := h
    unfold ProParts at hm
    simp only [Geometry.RecordPart, hrec, ↓reduceIte, Geometry.RecordCell, geometry_recordFromE,
      hrecE] at hm
    obtain ⟨R', hb⟩ : ∃ R', s.dmem =⋆ Cell t.regs.X29 (below t.regs.SP.toBitVec cfg.P) ⋆ R' :=
      ⟨_, by ecancel⟩
    exact Readable.sep_left hb fun x hx => Readable.of_cell hx
  · have := cfg.A_b_mod16
    exact h.read_block hbase hNg (by omega) (Nat.le_refl _)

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
    have h5 : 5 ≤ cfg.maxLog2Align := by
      have := hre
      simp only [FrameConfig.realign, VerifiedAsm.Frame.FrameDesc.overAligned,
        decide_eq_true_eq] at this; omega
    have hp : 2 ^ cfg.maxLog2Align = 2 ^ (cfg.maxLog2Align - 4) * 16 := by
      rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hmod := Nat.mod_mod_of_dvd (E.toNat - cfg.N)
      (Nat.dvd_mul_left 16 (2 ^ (cfg.maxLog2Align - 4)))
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

/-- A frame without saves: its ops are its steps'. -/
theorem proOps_noSave {cfg : FrameConfig} (hsv : (geometry cfg).saveSlots = [])
    (hgp : (geometry cfg).gpRegs = []) (hd : ∀ s ∈ cfg.prologue, s.Descends) :
    (geometry cfg).proOps = stepsOps cfg.storeDepth cfg.prologue := by
  rw [Geometry.proOps, geometry_prologue, hsv, hgp]
  cases hp : cfg.prologue with
  | nil => simp [storeOps, pairs, stepsOps]
  | cons s rest =>
    rw [hp] at hd
    simp only [storeOps, pairs, List.map_nil, List.nil_append, stepsOps, geometry_storeDepth]
    rw [stepsOps_congr rest (fun x hx => hd x (by simp [hx])) cfg.storeDepth
      (cfg.storeDepth + s.amount)]

section

variable {cfg : FrameConfig} {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
  [PACFunction] {R : SymbolResolver} {W : Code} [WellFormedLayout W] {lbl : Kraken.Label}

/-- **A prologue with a first step**: the first step's ops, the stores at `storeDepth`, then the
other steps', each segment's chain given. -/
private theorem cons_pgsteps {first : Step} {rest : List Step} {i : Nat}
    (hpro : cfg.prologue = first :: rest) (hc : CodeAt W i ((geometry cfg).enterProg lbl))
    (hfirst : CodeAt W i (stepProg lbl first) → PGSteps R W i (ProInv cfg e Rm ra t) ProOp.apply
      (ProOp.ofStep cfg.storeDepth first) first.pcs (stepProg lbl first).length {})
    (hsp : ((ProOp.ofStep cfg.storeDepth first).foldl
      (fun (a : ProGhost) (o : ProOp) => o.apply a) {}).sp = .depth cfg.storeDepth)
    (hsv : ((ProOp.ofStep cfg.storeDepth first).foldl
      (fun (a : ProGhost) (o : ProOp) => o.apply a) {}).saves = 0)
    (hgp : ((ProOp.ofStep cfg.storeDepth first).foldl
      (fun (a : ProGhost) (o : ProOp) => o.apply a) {}).gps = 0)
    (hrest : ∀ i, CodeAt W i (rest.flatMap (stepProg lbl)) →
      PGSteps R W i (ProInv cfg e Rm ra t) ProOp.apply (stepsOps cfg.storeDepth rest)
        (segPcs (rest.map Step.seg)) (rest.flatMap (stepProg lbl)).length
        { ((ProOp.ofStep cfg.storeDepth first).foldl
            (fun (a : ProGhost) (o : ProOp) => o.apply a) {}) with
          saves := (geometry cfg).saveSlots.length, gps := (geometry cfg).gpRegs.length }) :
    PGSteps R W i (ProInv cfg e Rm ra t) ProOp.apply (geometry cfg).proOps (geometry cfg).proPcs
      ((geometry cfg).enterProg lbl).length {} := by
  rw [← (geometry cfg).enterSegs_sum lbl]
  rw [Geometry.enterProg_eq, geometry_prologue, hpro] at hc
  simp only [Geometry.proPcs, Geometry.enterSegs, Geometry.proOps, geometry_prologue, hpro,
    geometry_storeDepth]
  have h₁ := hfirst (CodeAt.left hc)
  have hc₁ := CodeAt.right hc
  rw [stepProg_length lbl defaultProbeLabel] at h₁ hc₁
  have hl2 : (storeOps ProOp.saves (geometry cfg).saveSlots).length =
      (geometry cfg).saveProg.prog.length := by
    rw [storeOps_length, Geometry.saveProg, storesProg_length, List.length_map]
  have hl3 : (storeOps ProOp.gps (geometry cfg).gpRegs).length =
      (geometry cfg).gpSaveProg.prog.length := by
    rw [storeOps_length, Geometry.gpSaveProg, storesProg_length]
  have h₂ := (saves_gsteps (R := R) (e := e) (Rm := Rm) (ra := ra) (t := t) hsp hsv
    (CodeAt.left hc₁)).toPGSteps
  rw [hl2] at h₂
  have hc₂ := CodeAt.right hc₁
  have h₃ := (gps_gsteps (R := R) (e := e) (Rm := Rm) (ra := ra) (t := t)
    (g := (storeOps ProOp.saves (geometry cfg).saveSlots).foldl
      (fun (a : ProGhost) (o : ProOp) => o.apply a)
      ((ProOp.ofStep cfg.storeDepth first).foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) {}))
    (by rw [storeOps_saves_ghost]; exact hsp) (by rw [storeOps_saves_ghost]; exact hgp)
    (CodeAt.left hc₂)).toPGSteps
  rw [hl3] at h₃
  have h₄ := hrest _ (CodeAt.right hc₂)
  have e₄ : (storeOps ProOp.gps (geometry cfg).gpRegs).foldl
      (fun (a : ProGhost) (o : ProOp) => o.apply a)
      ((storeOps ProOp.saves (geometry cfg).saveSlots).foldl
        (fun (a : ProGhost) (o : ProOp) => o.apply a)
        ((ProOp.ofStep cfg.storeDepth first).foldl
          (fun (a : ProGhost) (o : ProOp) => o.apply a) {})) =
      { ((ProOp.ofStep cfg.storeDepth first).foldl
            (fun (a : ProGhost) (o : ProOp) => o.apply a) {}) with
          saves := (geometry cfg).saveSlots.length, gps := (geometry cfg).gpRegs.length } := by
    rw [storeOps_gps_ghost, storeOps_saves_ghost]
    simp only [hsv, hgp, Nat.zero_add]
  rw [← e₄, ← steps_seg_sum lbl] at h₄
  have hseg0 : ∀ x ∈ rest.map Step.seg, x.1.getD 0 x.2 = 0 := fun x hx => by
    obtain ⟨st, -, rfl⟩ := List.mem_map.mp hx
    exact Step.seg_start st
  refine PGSteps.segCons h₁ (PGSteps.segCons h₂ (PGSteps.segCons h₃ h₄ hseg0) ?_) ?_
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact getD_range (Nat.zero_le _)
    · exact hseg0 x hx
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact getD_range (Nat.zero_le _)
    · exact getD_range (Nat.zero_le _)
    · exact hseg0 x hx

/-- **A prologue without saves** (`empty`, and `noRecord` with `P = 0`): its steps' chain. -/
private theorem noSave_pgsteps (hsv : (geometry cfg).saveSlots = [])
    (hgp : (geometry cfg).gpRegs = []) (hd : ∀ s ∈ cfg.prologue, s.Descends) {i : Nat}
    (hc : CodeAt W i ((geometry cfg).enterProg lbl))
    (h : CodeAt W i (cfg.prologue.flatMap (stepProg lbl)) →
      PGSteps R W i (ProInv cfg e Rm ra t) ProOp.apply (stepsOps cfg.storeDepth cfg.prologue)
        (segPcs (cfg.prologue.map Step.seg)) (cfg.prologue.flatMap (stepProg lbl)).length {}) :
    PGSteps R W i (ProInv cfg e Rm ra t) ProOp.apply (geometry cfg).proOps (geometry cfg).proPcs
      ((geometry cfg).enterProg lbl).length {} := by
  have h1 : (geometry cfg).saveProg.prog = [] := by
    simp only [Geometry.saveProg, hsv, List.map_nil]; rfl
  have h2 : (geometry cfg).gpSaveProg.prog = [] := by
    simp only [Geometry.gpSaveProg, hgp]; rfl
  have hprog : (geometry cfg).enterProg lbl = cfg.prologue.flatMap (stepProg lbl) := by
    rw [Geometry.enterProg_eq, geometry_prologue, h1, h2]
    cases cfg.prologue <;> simp
  have hpcs : (geometry cfg).proPcs = segPcs (cfg.prologue.map Step.seg) := by
    rw [Geometry.proPcs, Geometry.enterSegs, h1, h2, geometry_prologue]
    cases cfg.prologue <;> simp [segPcs, Step.seg]
  rw [proOps_noSave hsv hgp hd, hpcs, hprog]
  rw [hprog] at hc
  exact h hc

/-- **`add x29, sp, #0` when there is a frame pointer, then a descent**, from `sp = E − d`. -/
private theorem fpDesc_pgsteps {fp : Bool} {D : List Step} {A lo d k : Nat} {g : ProGhost}
    (hD : DescCh cfg e Rm ra t R W lbl D A lo)
    (hc : CodeAt W k (((if fp then [Step.setFp] else []) ++ D).flatMap (stepProg lbl)))
    (hsp : g.sp = .depth d) (hlt : d + A < 2 ^ 64)
    (hr : ∀ j, lo ≤ j → j ≤ A → j % 16 = 0 → ∀ g' s, ProInv cfg e Rm ra t g' s →
      Readable s.dmem (below t.regs.SP.toBitVec (d + j))) :
    PGSteps R W k (ProInv cfg e Rm ra t) ProOp.apply
      (stepsOps d ((if fp then [Step.setFp] else []) ++ D))
      (segPcs (((if fp then [Step.setFp] else []) ++ D).map Step.seg))
      (((if fp then [Step.setFp] else []) ++ D).flatMap (stepProg lbl)).length g := by
  cases fp with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at hc ⊢
    exact hD.2.2 k d g hc hsp hlt hr
  | true =>
    simp only [↓reduceIte] at hc ⊢
    rw [List.flatMap_append] at hc
    refine PGSteps.steps_append lbl (PGSteps.steps_single lbl
      ((GSteps.single (setFp_pro (lbl := lbl) (by simpa using CodeAt.left hc))).toStep lbl rfl
        trivial)) ?_
    exact hD.2.2 _ _ _ (CodeAt.right hc)
      (by simp [stepsOps, ProOp.ofStep, ProOp.apply, hsp, Step.amount])
      (by simpa [Step.amount] using hlt) (by simpa [Step.amount] using hr)

end

section

variable [PACFunction] {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
  {R : SymbolResolver} {W : Code} [WellFormedLayout W] {lbl : Kraken.Label}

/-- **The realigned prologue's last two steps** from `sp = E − d`, with `d` and the realignment's
amount adding up to `N`: `x16 := sp − n`, `and sp, x16, #-2^k` (to the body's `B`), and the
probe of `B`. -/
private theorem realignProbe_pgsteps {c : CheckedFrameConfig} (hsh : c.cfg.shape = .realigned)
    {a : Adjust} (henc : a.Encodable) (hn : a.pieces.sum < 2 ^ 64) {d k : Nat} {g : ProGhost}
    (hdN : d + a.pieces.sum = c.cfg.N) (hsp : g.sp = .depth d) (hrec : g.record = true)
    (hE : SpAligned t)
    (hNg : c.cfg.N + c.cfg.gap t.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat)
    (hc : CodeAt W k (([Step.realign a c.cfg.maxLog2Align] ++ [Step.probe]).flatMap
      (stepProg lbl))) :
    PGSteps R W k (ProInv c.cfg e Rm ra t) ProOp.apply
      (stepsOps d ([Step.realign a c.cfg.maxLog2Align] ++ [Step.probe]))
      (segPcs (([Step.realign a c.cfg.maxLog2Align] ++ [Step.probe]).map Step.seg))
      (([Step.realign a c.cfg.maxLog2Align] ++ [Step.probe]).flatMap (stepProg lbl)).length g := by
  have hlt := t.regs.SP.toBitVec.isLt
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by omega
  have hk : c.cfg.maxLog2Align < 64 := by
    have := (c.cfg.check_spec.1 c.valid).2.1; omega
  obtain ⟨hbody, hbase, hrecE, -, -, -⟩ :=
    (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.2.2 hsh
  simp only [geometry_recordFromE, geometry_P, geometry_bodyFromE, geometry_N] at hbody hrecE
  rw [List.flatMap_append] at hc
  have hB : below t.regs.SP.toBitVec (d + a.pieces.sum) &&&
      -(BitVec.ofNat 64 (2 ^ c.cfg.maxLog2Align)) = (geometry c.cfg).bodySp t.regs.SP.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [and_neg_pow _ hk, hdN, Geometry.bodySp, BitVec.toNat_ofNat, geometry_bodyFromE, hbody,
      ← ofNat_sub_toNat _ hN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by unfold alignDown; omega)]
  have hre := c.cfg.shape_realigned hsh
  refine PGSteps.steps_append lbl (PGSteps.steps_single lbl
    ((realign_gsteps henc hn (by simpa [stepProg] using CodeAt.left hc) hsp hB
      (bodySp_aligned c.cfg hE hN)).toStep lbl rfl trivial)) ?_
  have hc2 : CodeAt W (k + ([Step.realign a c.cfg.maxLog2Align].flatMap (stepProg lbl)).length)
      [probeInstr] := by simpa [stepProg] using CodeAt.right hc
  refine PGSteps.steps_single lbl ((GSteps.single (probe_pro (CodeAt.head hc2)
    fun s hs => ?_)).toStep lbl rfl trivial)
  have hg := realignOps_ghost d a g
  have hg' : (List.foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) g
      (stepsOps d [Step.realign a c.cfg.maxLog2Align])).sp = .body := by
    simp [stepsOps, ProOp.ofStep, List.foldl_append, ProOp.apply]
  rw [hs.2.1.2.2.2.2.2.1, hg', SpAt.value, c.cfg.bodySp_gap hN]
  refine hs.read_top ?_ hrecE hbase (c.cfg.gap_mod16 hE hN) hNg
  have e₁ : List.foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) g
      (stepsOps d [Step.realign a c.cfg.maxLog2Align]) = ProOp.realign.apply
        (List.foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) g (realignOps d a)) := by
    simp [stepsOps, ProOp.ofStep, List.foldl_append]
  rw [e₁]
  show (List.foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) g (realignOps d a)).record = true
  rw [hg.2, hrec]

end

section

variable [PACFunction] {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
  {R : SymbolResolver} {W : Code} [WellFormedLayout W] {lbl : Kraken.Label}

/-- **The realigned prologue after its push**, from `sp = E − P`: `add x29, sp, #0`, the descent
`D` by `A` (probed), then the realignment and the probe of `B`. -/
private theorem realigned_rest {c : CheckedFrameConfig} (hsh : c.cfg.shape = .realigned)
    {D : List Step} {A : Nat} {a : Adjust} (hD : DescCh c.cfg e Rm ra t R W lbl D A 16)
    (hAa : A + a.pieces.sum = c.cfg.A_b) (henc : a.Encodable) (hE : SpAligned t)
    (hNg : c.cfg.N + c.cfg.gap t.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat)
    {k : Nat} {g : ProGhost} (hsp : g.sp = .depth c.cfg.P) (hrec : g.record = true)
    (hc : CodeAt W k (([Step.setFp] ++
      (D ++ ([Step.realign a c.cfg.maxLog2Align] ++ [Step.probe]))).flatMap (stepProg lbl))) :
    PGSteps R W k (ProInv c.cfg e Rm ra t) ProOp.apply
      (stepsOps c.cfg.P
        ([Step.setFp] ++ (D ++ ([Step.realign a c.cfg.maxLog2Align] ++ [Step.probe]))))
      (segPcs (([Step.setFp] ++
        (D ++ ([Step.realign a c.cfg.maxLog2Align] ++ [Step.probe]))).map Step.seg))
      (([Step.setFp] ++ (D ++ ([Step.realign a c.cfg.maxLog2Align] ++ [Step.probe]))).flatMap
        (stepProg lbl)).length g := by
  have hlt := t.regs.SP.toBitVec.isLt
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  obtain ⟨-, hbase, -, -, -, -⟩ := (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.2.2 hsh
  obtain ⟨hdD, htD, hD⟩ := hD
  have ht1 : Step.total [Step.setFp] = 0 := rfl
  rw [List.flatMap_append] at hc
  have hc' := CodeAt.right hc
  rw [List.flatMap_append] at hc'
  refine PGSteps.steps_append lbl (PGSteps.steps_single lbl
    ((GSteps.single (setFp_pro (lbl := lbl) (by simpa using CodeAt.left hc))).toStep lbl rfl
      trivial)) ?_
  have hsp₁ : ((stepsOps c.cfg.P [Step.setFp]).foldl (fun (a : ProGhost) (o : ProOp) => o.apply a)
      g).sp = .depth (c.cfg.P + Step.total [Step.setFp]) := by
    rw [ht1]; simp [stepsOps, ProOp.ofStep, ProOp.apply, hsp]
  have hrec₁ : ((stepsOps c.cfg.P [Step.setFp]).foldl
      (fun (a : ProGhost) (o : ProOp) => o.apply a) g).record = true := by
    simp [stepsOps, ProOp.ofStep, ProOp.apply, hrec]
  refine PGSteps.steps_append lbl (hD _ _ _ (CodeAt.left hc') hsp₁ (by omega)
    fun j h1 h2 h3 g' s hs => ?_) ?_
  · rw [ht1, Nat.add_zero]
    exact hs.read_block hbase hNg (by omega) (by omega)
  · obtain ⟨hg1, hg2⟩ := stepsOps_descends_ghost D hdD (by omega)
      (c.cfg.P + Step.total [Step.setFp])
      ((stepsOps c.cfg.P [Step.setFp]).foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) g)
    exact realignProbe_pgsteps hsh henc (by omega) (by omega) (by rw [hg1, hsp₁]; rfl)
      (by rw [hg2, hrec₁]) hE hNg (CodeAt.right hc')

/-- **A prologue without saves** (`empty`, and `noRecord` with `P = 0`): the descent of the body
area. -/
private theorem noSave_enter {c : CheckedFrameConfig}
    (hsh : c.cfg.shape = .empty ∨ (c.cfg.shape = .noRecord ∧ c.cfg.P = 0)) {i : Nat}
    (hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat)
    (hc : CodeAt W i ((geometry c.cfg).enterProg lbl)) :
    PGSteps R W i (ProInv c.cfg e Rm ra t) ProOp.apply (geometry c.cfg).proOps
      (geometry c.cfg).proPcs ((geometry c.cfg).enterProg lbl).length {} := by
  have hlt := t.regs.SP.toBitVec.isLt
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hrec : c.cfg.record = false := by
    rcases hsh with hsh | ⟨hsh, -⟩
    · cases hr : c.cfg.record
      · rfl
      · have := c.cfg.record_P hr; have := c.cfg.shape_empty hsh; omega
    · exact (c.cfg.shape_noRecord hsh).1
  have hre : c.cfg.realign = false := by
    cases hr : c.cfg.realign
    · rfl
    · rw [c.cfg.fp_record (c.cfg.realign_fp hr)] at hrec; cases hrec
  have hP : c.cfg.P = 0 := by
    rcases hsh with hsh | ⟨-, hP⟩
    · have := c.cfg.shape_empty hsh; omega
    · exact hP
  have hshape : c.cfg.shape ≠ .onePush := by
    rcases hsh with hsh | ⟨hsh, -⟩ <;> rw [hsh] <;> decide
  have hdepth : c.cfg.storeDepth = 0 := by simp [FrameConfig.storeDepth, hshape, hP]
  have hbase : (geometry c.cfg).bodyBase = 0 := by
    simp [geometry_bodyBase, FrameConfig.bodyBase, hshape]
  have hPge := c.cfg.P_ge
  have hsv : (geometry c.cfg).saveSlots = [] := by
    have := saveSlots_length' c.cfg
    have : c.cfg.Sv = 0 := by omega
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hgp : (geometry c.cfg).gpRegs = [] := by
    have := gpRegs_length' c.cfg
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hL : c.cfg.prologue = descentSteps c.cfg.A_b := by
    rcases hsh with hsh | ⟨hsh, -⟩
    · rw [c.cfg.prologue_empty hsh]
      have : c.cfg.A_b = 0 := by have := c.cfg.shape_empty hsh; omega
      rw [this]; rfl
    · rw [c.cfg.prologue_noRecord hsh]; simp [hP]
  refine noSave_pgsteps hsv hgp (by rw [hL]; exact descentSteps_descends _) hc fun hc' => ?_
  rw [hL] at hc' ⊢
  exact (DescCh.descentSteps c.cfg.A_b_mod16 (by omega)).2.2 i c.cfg.storeDepth {} hc'
    (by rw [hdepth]) (by omega) fun j h1 h2 h3 g' s hs => by
      rw [hdepth, Nat.zero_add]
      exact hs.read_body hre hbase hN (by omega) (by omega)

/-- **The prologue's chain**, shape by shape: from the entry, along its executed indices, through
its ghost, to its end. -/
private theorem enter_pgsteps (c : CheckedFrameConfig) {i : Nat}
    (hNg : c.cfg.N + c.cfg.gap t.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat)
    (hE : SpAligned t) (hra : t.regs.X30.toBitVec = ra.toBitVec)
    (hc : CodeAt W i ((geometry c.cfg).enterProg lbl)) :
    PGSteps R W i (ProInv c.cfg e Rm ra t) ProOp.apply (geometry c.cfg).proOps
      (geometry c.cfg).proPcs ((geometry c.cfg).enterProg lbl).length {} := by
  have hlt := t.regs.SP.toBitVec.isLt
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by omega
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hP16 := c.cfg.P_mod16
  have hA16 := c.cfg.A_b_mod16
  cases hsh : c.cfg.shape with
  | twoStep =>
    obtain ⟨-, hre, -⟩ := c.cfg.shape_twoStep hsh
    obtain ⟨-, hbase, hrecE, hdepth, -, -⟩ :=
      (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.2.1 hsh
    simp only [geometry_recordFromE, geometry_storeDepth, geometry_P] at hrecE hdepth
    refine cons_pgsteps (c.cfg.prologue_twoStep hsh) hc
      (fun hc => (GSteps.single (push_pro hc hrecE rfl rfl rfl hP16 hra)).toStep lbl rfl trivial)
      (by simp [ProOp.ofStep, ProOp.apply, SpAt.down, hdepth]) rfl rfl fun i hc => ?_
    exact fpDesc_pgsteps (d := c.cfg.storeDepth) (DescCh.bodyDescent hA16 (by omega)) hc
      (by simp [ProOp.ofStep, ProOp.apply, SpAt.down, hdepth]) (by omega)
      fun j h1 h2 h3 g' s hs => by
        rw [hdepth]; exact hs.read_body hre hbase hN (by omega) (by omega)
  | onePush =>
    obtain ⟨-, -, hrecE, hdepth, -, -⟩ :=
      (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.1 hsh
    simp only [geometry_recordFromE, geometry_storeDepth, geometry_N] at hrecE hdepth
    refine cons_pgsteps (c.cfg.prologue_onePush hsh) hc
      (fun hc => (GSteps.single (push_pro hc hrecE rfl rfl rfl c.cfg.N_mod16 hra)).toStep lbl rfl
        trivial)
      (by simp [ProOp.ofStep, ProOp.apply, SpAt.down, hdepth]) rfl rfl fun i hc => ?_
    exact fpDesc_pgsteps (d := c.cfg.storeDepth) (DescCh.nil 16) hc
      (by simp [ProOp.ofStep, ProOp.apply, SpAt.down, hdepth]) (by omega)
      fun j h1 h2 => absurd h1 (by omega)
  | realigned =>
    obtain ⟨-, -, hrecE, hdepth, -, -⟩ :=
      (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.2.2 hsh
    simp only [geometry_recordFromE, geometry_storeDepth, geometry_P] at hrecE hdepth
    have key : ∀ {D : List Step} {A : Nat} {a : Adjust},
        c.cfg.prologue = [.pushRecord c.cfg.P, .setFp] ++ D ++
          [.realign a c.cfg.maxLog2Align, .probe] →
        DescCh c.cfg e Rm ra t R W lbl D A 16 → A + a.pieces.sum = c.cfg.A_b → a.Encodable →
        PGSteps R W i (ProInv c.cfg e Rm ra t) ProOp.apply (geometry c.cfg).proOps
          (geometry c.cfg).proPcs ((geometry c.cfg).enterProg lbl).length {} := by
      intro D A a hpro hD hAa henc
      have hpro' : c.cfg.prologue = .pushRecord c.cfg.P :: ([Step.setFp] ++
          (D ++ ([Step.realign a c.cfg.maxLog2Align] ++ [Step.probe]))) := by
        rw [hpro]; simp
      refine cons_pgsteps hpro' hc
        (fun hc => (GSteps.single (push_pro hc hrecE rfl rfl rfl hP16 hra)).toStep lbl rfl
          trivial)
        (by simp [ProOp.ofStep, ProOp.apply, SpAt.down, hdepth]) rfl rfl fun i hc => ?_
      rw [hdepth]
      exact realigned_rest hsh hD hAa henc hE hNg (by simp [ProOp.ofStep, ProOp.apply, SpAt.down])
        rfl hc
    cases hp : realignProbed c.cfg.A_b c.cfg.maxLog2Align
    · obtain ⟨hpro, -, hsum, henc, -⟩ := c.cfg.realign_step hsh hp
      exact key (D := []) (by simpa using hpro) (DescCh.nil 16) (by simpa using hsum)
        (henc (by omega))
    · exact key (c.cfg.realignProbed_step hsh hp) (DescCh.probedDescent hA16 (by omega))
        (by simp [Adjust.fromSp_pieces_sum]) (Adjust.fromSp_encodable (by omega))
  | noRecord =>
    obtain ⟨hrec, -⟩ := c.cfg.shape_noRecord hsh
    have hre : c.cfg.realign = false := by
      cases hr : c.cfg.realign
      · rfl
      · rw [c.cfg.fp_record (c.cfg.realign_fp hr)] at hrec; cases hrec
    obtain ⟨-, hbase, -, -, hdepth, -⟩ :=
      (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.1 hsh
    simp only [geometry_storeDepth, geometry_P] at hdepth
    have hrs : c.cfg.recordSize = 0 := by simp [FrameConfig.recordSize, hrec]
    by_cases hP : c.cfg.P = 0
    · exact noSave_enter (.inr ⟨hsh, hP⟩) hN hc
    · have hpro := c.cfg.prologue_noRecord hsh
      simp only [hP, ↓reduceIte, List.cons_append] at hpro
      obtain ⟨hs1, -, -, hs4, hs5⟩ := subSpOps_ghost (n := c.cfg.P) (by omega) {}
      refine cons_pgsteps hpro hc
        (fun hc => (subSp_gsteps (d := 0) (by omega) hP16 hc rfl).toStep lbl rfl trivial)
        (by rw [ProOp.ofStep, hs1]; simp [SpAt.down, hdepth]) (by rw [ProOp.ofStep, hs4])
        (by rw [ProOp.ofStep, hs5]) fun i hc => ?_
      refine (DescCh.header hA16 (by omega)).2.2 i c.cfg.storeDepth _ hc
        (by
          show (List.foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) {}
            (subSpOps (Adjust.of c.cfg.P))).sp = _
          rw [hs1]; simp [SpAt.down, hdepth]) (by omega) fun j h1 h2 h3 g' s hs => ?_
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · have hpad : c.cfg.P - c.cfg.recordSize - c.cfg.Sv - c.cfg.G ≠ 0 := by
          intro hz; simp [hz] at h1
        rw [hdepth, Nat.add_zero]
        exact hs.read_pad hrs hpad (by omega)
      · rw [hdepth]
        exact hs.read_body hre hbase hN (by omega) (by omega)
  | empty => exact noSave_enter (.inl hsh) hN hc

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
    ((os.take k).foldl (fun a o => o.apply a) g).sp.Le
      (os.foldl (fun a o => o.apply a) g).sp := by
  conv => rhs; rw [← List.take_append_drop k os]
  rw [List.foldl_append]
  exact foldl_le _ _

theorem headerProbe_total (pad A_b : Nat) : Step.total (headerProbe pad A_b) = 0 := by
  unfold headerProbe; split <;> rfl

theorem fpPart_ok (fp : Bool) :
    (∀ s ∈ (if fp then [Step.setFp] else []), s.Descends ∨ s = .setFp) ∧
      Step.total (if fp then [Step.setFp] else []) = 0 := by
  cases fp <;> simp [Step.total, Step.amount]

/-- **Where a static prologue leaves `sp`**: at `E − N`. -/
theorem proGhost_end_sp (c : CheckedFrameConfig) (hre : c.cfg.realign = false) :
    ((geometry c.cfg).proOps.foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) {}).sp =
      SpAt.depth c.cfg.N := by
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hNlt : c.cfg.N < 2 ^ 64 := by
    have := c.cfg.valid_N c.valid; omega
  have hcons : ∀ {first : Step} {rest : List Step}, c.cfg.prologue = first :: rest →
      (∀ s ∈ rest, s.Descends ∨ s = .setFp) → Step.total rest < 2 ^ 64 →
      ((geometry c.cfg).proOps.foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) {}).sp =
        ((ProOp.ofStep c.cfg.storeDepth first).foldl
          (fun (a : ProGhost) (o : ProOp) => o.apply a) {}).sp.down (Step.total rest) := by
    intro first rest hpro hr hlt
    rw [Geometry.proOps, geometry_prologue, hpro]
    simp only [List.foldl_append, geometry_storeDepth, storeOps_saves_ghost, storeOps_gps_ghost]
    rw [stepsOps_sp rest hr hlt]
  have hdesc : ∀ (l : List Step), (∀ s ∈ l, s.Descends) → ∀ s ∈ l, s.Descends ∨ s = .setFp :=
    fun l h s hs => .inl (h s hs)
  cases hsh : c.cfg.shape with
  | twoStep =>
    obtain ⟨h1, h2⟩ := fpPart_ok c.cfg.fp
    rw [hcons (c.cfg.prologue_twoStep hsh) (fun s hs => ?_) (by
      rw [Step.total_append, h2, bodyDescent_total]; omega)]
    · rw [Step.total_append, h2, bodyDescent_total]
      simp [ProOp.ofStep, ProOp.apply, SpAt.down, hNd]
    · rcases List.mem_append.mp hs with hs | hs
      · exact h1 s hs
      · exact .inl (bodyDescent_descends _ _ s hs)
  | onePush =>
    obtain ⟨h1, h2⟩ := fpPart_ok c.cfg.fp
    rw [hcons (c.cfg.prologue_onePush hsh) (by simp) (by simp [h2])]
    simp [h2, ProOp.ofStep, ProOp.apply, SpAt.down]
  | realigned => rw [c.cfg.shape_realigned hsh] at hre; cases hre
  | noRecord =>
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
      rw [proOps_noSave hsv hgp (by rw [hpro]; exact descentSteps_descends _), hpro,
        stepsOps_sp _ (hdesc _ (descentSteps_descends _)) (by rw [descentSteps_total]; omega),
        descentSteps_total]
      simp [SpAt.down, hNd, hP]
    · simp only [hP, ↓reduceIte, List.cons_append] at hpro
      obtain ⟨hs1, -⟩ := subSpOps_ghost (n := c.cfg.P) (by omega) {}
      rw [hcons hpro (fun s hs => ?_) (by
        rw [Step.total_append, headerProbe_total, descentSteps_total]; omega)]
      · rw [Step.total_append, headerProbe_total, descentSteps_total]
        show ((List.foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) {}
          (subSpOps (Adjust.of c.cfg.P))).sp.down _) = _
        rw [hs1]; simp [SpAt.down, hNd]
      · rcases List.mem_append.mp hs with hs | hs
        · rw [headerProbe_mem hs]; exact .inl trivial
        · exact .inl (descentSteps_descends _ s hs)
  | empty =>
    have hN := c.cfg.shape_empty hsh
    have hrec : c.cfg.record = false := by
      cases hr : c.cfg.record
      · rfl
      · have := c.cfg.record_P hr; omega
    have hPge := c.cfg.P_ge
    have hsv : (geometry c.cfg).saveSlots = [] := by
      have := saveSlots_length' c.cfg
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hgp : (geometry c.cfg).gpRegs = [] := by
      have := gpRegs_length' c.cfg
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [proOps_noSave hsv hgp (by rw [c.cfg.prologue_empty hsh]; simp), c.cfg.prologue_empty hsh,
      hN]
    rfl

/-- **The realigned prologue's ops**: those before the `and`, which leave `sp` at `E − d` with
`d ≤ N`, then the `and` and the probe of `B`. -/
theorem proOps_realigned {c : CheckedFrameConfig} (hsh : c.cfg.shape = .realigned) :
    ∃ X d, (geometry c.cfg).proOps = X ++ [.realign, .probe] ∧
      (X.foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) {}).sp = .depth d ∧
        d ≤ c.cfg.N := by
  have hNlt : c.cfg.N < 2 ^ 64 := by
    have := c.cfg.valid_N c.valid; omega
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  obtain ⟨-, -, -, hdepth, -, -⟩ := (c.cfg.geometry_spec 0).2.2.2.2 hsh
  simp only [geometry_storeDepth, geometry_P] at hdepth
  have key : ∀ {D : List Step} {a : Adjust}, c.cfg.prologue = [.pushRecord c.cfg.P, .setFp] ++
      D ++ [.realign a c.cfg.maxLog2Align, .probe] → (∀ s ∈ D, s.Descends) →
      Step.total D ≤ c.cfg.A_b → ∃ X d, (geometry c.cfg).proOps = X ++ [.realign, .probe] ∧
        (X.foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) {}).sp = .depth d ∧
          d ≤ c.cfg.N := by
    intro D a hpro hD hA
    refine ⟨[ProOp.push c.cfg.P] ++ (storeOps .saves (geometry c.cfg).saveSlots ++
      (storeOps .gps (geometry c.cfg).gpRegs ++ ([ProOp.setFp] ++
        (stepsOps c.cfg.P D ++ realignOps (c.cfg.P + Step.total D) a)))),
      c.cfg.P + Step.total D, ?_, ?_, by omega⟩
    · rw [Geometry.proOps, geometry_prologue, hpro]
      simp [stepsOps_append, stepsOps, ProOp.ofStep, hdepth, Step.amount]
    · simp only [List.foldl_append, storeOps_saves_ghost, storeOps_gps_ghost]
      rw [(realignOps_ghost _ _ _).1, (stepsOps_descends_ghost D hD (by omega) _ _).1]
      simp [ProOp.apply, SpAt.down]
  cases hp : realignProbed c.cfg.A_b c.cfg.maxLog2Align
  · obtain ⟨hpro, -⟩ := c.cfg.realign_step hsh hp
    exact key (D := []) (by simpa using hpro) (by simp) (by simp)
  · exact key (c.cfg.realignProbed_step hsh hp) (probedDescent_descends _)
      (by rw [probedDescent_total]; exact Nat.le_refl _)

/-- **`sp` at every prologue index**: at the body's `B`, or `E − d` with `d ≤ N`. -/
theorem proGhost_sp (c : CheckedFrameConfig) (k : Nat) :
    ((geometry c.cfg).proGhost k).sp = .body ∨
      ∃ d ≤ c.cfg.N, ((geometry c.cfg).proGhost k).sp = .depth d := by
  unfold Geometry.proGhost
  cases hre : c.cfg.realign with
  | false =>
    have hle := foldl_take_le (geometry c.cfg).proOps k {}
    rw [proGhost_end_sp c hre] at hle
    revert hle
    cases (List.foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) {}
      ((geometry c.cfg).proOps.take k)).sp with
    | depth d => exact fun h => .inr ⟨d, h, rfl⟩
    | body => exact fun h => h.elim
  | true =>
    obtain ⟨X, d, hX, hXsp, hd⟩ := proOps_realigned (c.cfg.realign_shape hre)
    rw [hX]
    by_cases hk : k ≤ X.length
    · rw [List.take_append_of_le_length hk]
      have hle := foldl_take_le X k {}
      rw [hXsp] at hle
      revert hle
      cases (List.foldl (fun (a : ProGhost) (o : ProOp) => o.apply a) {} (X.take k)).sp with
      | depth d' => exact fun h => .inr ⟨d', Nat.le_trans h hd, rfl⟩
      | body => exact fun h => h.elim
    · rw [List.take_append, List.take_of_length_le (by omega)]
      left
      rcases (show k - X.length = 1 ∨ 2 ≤ k - X.length by omega) with h | h
      · rw [h]; simp [List.foldl_append, ProOp.apply]
      · rw [List.take_of_length_le (by simp; omega)]; simp [List.foldl_append, ProOp.apply]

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

/-- **Every state of every raw prefix of the prologue**, at index `i` of `W` (its loop's label
`lbl`) and linked against any resolver, for an entry `sp` with room for the frame and the
caller's reservation (`EnterContract`'s premises): the prefix takes at most the prologue's
executed instructions (`enterSteps`), and its last state is at the index of the next
(`proPc`), aligned, in `ProAt` of its length. Any stop holding at the prologue's end (`hS`) will
do. -/
theorem enter_states [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W]
    {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog) {e : Nat}
    {R : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t) {S : MachineState → Prop}
    (hS : ∀ st : MachineState, st.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length) →
      S st)
    {tr : List (MachineState × List Bool)} {u : MachineState}
    (hr : VerifiedAsm.Reach machine Rs W.toExecutable S
      ⟨t, W.toExecutable.addrOf i⟩ tr u) :
    tr.length ≤ enterSteps c ∧ u.pc = W.toExecutable.addrOf (i + proPc c tr.length) ∧
      SpAligned u.data ∧ ProAt c e R ra t tr.length u.data := by
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have hgap := c.cfg.realignGap_le hcall.1 hN
  have hNg : c.cfg.N + c.cfg.gap t.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat := by
    simp only [geometry_N] at hroom; omega
  have h := enter_pgsteps (R := Rs) (e := e) (Rm := R) (ra := ra) c hNg hcall.1 hcall.2.1 hW
  have h0 := (geometry c.cfg).proPcs_start lbl
  obtain ⟨hle, hpc, hinv⟩ := h.reach (ProInv.entry hcall.1 (enter_mem hroom hcall)) hS
    (by rw [h0, Nat.add_zero]; exact hr)
  rw [proOps_length] at hle
  refine ⟨hle, ?_, hinv.1, hinv.2.1⟩
  rw [hpc, (geometry c.cfg).enterProg_length lbl defaultProbeLabel]
  rfl

/-- **The prologue's next step**: from the state of a raw prefix of the prologue after
`k < enterSteps` instructions (`enter_states`), the instruction at `proPc k` steps exactly to
one state, at `proPc (k + 1)`. -/
theorem enter_next [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W]
    {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog) {e : Nat}
    {R : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t) {S : MachineState → Prop}
    (hS : ∀ st : MachineState, st.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length) →
      S st)
    {tr : List (MachineState × List Bool)} {u : MachineState}
    (hr : VerifiedAsm.Reach machine Rs W.toExecutable S
      ⟨t, W.toExecutable.addrOf i⟩ tr u) (hk : tr.length < enterSteps c) :
    ∃ s', StepToAt Rs W (i + proPc c tr.length) (i + proPc c (tr.length + 1)) u.data s' := by
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have hgap := c.cfg.realignGap_le hcall.1 hN
  have hNg : c.cfg.N + c.cfg.gap t.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat := by
    simp only [geometry_N] at hroom; omega
  have h := enter_pgsteps (R := Rs) (e := e) (Rm := R) (ra := ra) c hNg hcall.1 hcall.2.1 hW
  have h0 := (geometry c.cfg).proPcs_start lbl
  obtain ⟨-, -, hinv⟩ := h.reach (ProInv.entry hcall.1 (enter_mem hroom hcall)) hS
    (by rw [h0, Nat.add_zero]; exact hr)
  obtain ⟨s', hs', -⟩ := h.2 tr.length (by rw [proOps_length]; exact hk) u.data hinv
  have he : ∀ n, (geometry c.cfg).proPcs.getD n ((geometry c.cfg).enterProg lbl).length =
      proPc c n := by
    intro n
    rw [(geometry c.cfg).enterProg_length lbl defaultProbeLabel]
    rfl
  rw [he, he] at hs'
  exact ⟨s', hs'⟩

end AArch64Asm.Frame
