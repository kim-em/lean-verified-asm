/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.EnterStates
public import AArch64Asm.Frame.Proof.Progressing
import Kraken.SeparationTactics
import all Kraken.Separation

/-!
# The epilogue's states

Milestone 20, step 20.14d: every state of every raw prefix of an epilogue and its `ret`, from a
body state in `FrameInv`, is at its index `k` in `EpiAt k`, or is the return after the `ret`
(`leave_states`), with the facts 20.14c reads off it (`EpiAt.frameMem`, `EpiAt.unwindCells`,
`EpiAt.sp_bounds`, `EpiAt.atRet`). Milestone 21, step 21.8a: `epi_states`, the same with the
return of a signed frame (`retProg`: `autiasp; ret` or `retaa`), from `FrameInv` with the
link-register value `lr` and the entry's PAuth state, under `PacReady`: after the epilogue, the
states of its return's run (`retChain`, `ret_chain`), in the data after the authentication
(`Pac.retState`).

As for the prologue (`EnterStates`), the epilogue is a chain (`GSteps`) through its ghost
(`epiOps`), whose invariant (`EpiInv`, private) is `EpiAt`'s description with `sp` aligned and
`x16` as the ghost says while it is live (a register-class `add sp, sp, x16`). The epilogue
writes no memory, so every state's memory is the exit's, in `FrameInv`: the reloads read the
saved registers' cells (`SaveArea`) and the record's pop the record (`RecordCell`) from it.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open Std.ExtHashMap
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

/-! ## The reloads, generically -/

theorem pairs_map {α β : Type} (f : α → β) : ∀ l : List α,
    pairs (l.map f) = (pairs l).map fun x => (f x.1, x.2.map f)
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: l => by simp [pairs, pairs_map f l]

section

variable [PACFunction] {R : SymbolResolver} {W : Code} [WellFormedLayout W]

/-- **The reloads of `reloadsProg D L`** from `sp = E − D`, one pair (or odd last register) per
step, from the top: through an invariant `P q` whose memory holds `L`'s cells (`v` of each
register), each step sets the registers of the next pair of `(pairs L).reverse` to their `v`. -/
private theorem reloads_steps {D : Nat} {E : BitVec 64} {v : XReg → UInt64} {F : Mem 64 → Prop}
    {P : Nat → MachineData → Prop} :
    ∀ (L : List (XReg × Nat × List CfiDirective)) {c i : Nat},
    Run8 c (L.map (·.2.1)) → c ≤ D → CodeAt W i (reloadsProg D L).prog →
    (∀ q u, q < (pairs L).length → P q u → SpAligned u ∧ u.regs.SP.toBitVec = below E D ∧
      (u.dmem =⋆ sepAll (L.map fun x => Cell (v x.1) (below E x.2.1)) ⋆ F)) →
    (∀ q u (x : (XReg × Nat × List CfiDirective) × Option (XReg × Nat × List CfiDirective))
      (rs : Reg64s), (pairs L).reverse[q]? = some x → P q u → rs.SP = u.regs.SP →
      (∀ r, rs.getXReg r = if r = x.1.1 ∨ x.2.map Prod.fst = some r then v r
        else u.regs.getXReg r) →
      P (q + 1) { u with regs := rs }) →
    Steps R W i (reloadsProg D L).prog.length P
  | [], _, _, _, _, _, _, _ => fun k hk => absurd hk (by simp [reloadsProg_nil])
  | [x], c, i, hr, hcD, hc, hv, hb => by
    obtain ⟨hx, h8, -⟩ := hr
    dsimp only at hx
    rw [reloadsProg_one] at hc ⊢
    intro k hk u hu
    obtain rfl : k = 0 := by simpa using hk
    obtain ⟨hal, hsp, hm⟩ := hv 0 u (by simp [pairs]) hu
    have ha1 := spOff_addr hsp (show x.2.1 ≤ D by omega)
    simp only [List.map_cons, List.map_nil, sepAll_cons, sepAll_nil, sep_emp] at hm
    have hst := ldr_sp_step (R := R) (s := u) (a := x.1) (i := none) (Rest := F) hc.head hal
      (by rw [ha1]; exact hm)
    refine ⟨_, hst, hb 0 u (x, none) _ (by simp [pairs]) hu (by simp [immWb]) fun r => ?_⟩
    by_cases h : r = x.1
    · subst h; simp [immWb]
    · simp [immWb, h]
  | x :: y :: rest, c, i, hr, hcD, hc, hv, hb => by
    obtain ⟨hx, h8, hy, h8', hr⟩ := hr
    dsimp only at hx hy
    rw [reloadsProg_cons₂] at hc ⊢
    have hpl : (pairs (x :: y :: rest)).reverse = (pairs rest).reverse ++ [(x, some y)] := by
      simp [pairs]
    have hlen : (reloadsProg D rest).prog.length = (pairs rest).length := by
      rw [reloadsProg_length, pairs_length]
    rw [List.length_append, List.length_singleton]
    refine Steps.append ?_ fun k hk u hu => ?_
    · refine reloads_steps (E := E) (v := v)
        (F := Cell (v x.1) (below E x.2.1) ⋆ Cell (v y.1) (below E y.2.1) ⋆ F) rest
        (c := c - 8 - 8) hr (by omega) (CodeAt.left hc)
        (fun q u hq hu => ?_) (fun q u z rs hz hu hrs hx' => ?_)
      · obtain ⟨hal, hsp, hm⟩ := hv q u (by simp [pairs]; omega) hu
        refine ⟨hal, hsp, ?_⟩
        simp only [List.map_cons, sepAll_cons] at hm
        ecancel
      · refine hb q u z rs ?_ hu hrs hx'
        rw [hpl, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hz).1]
        exact hz
    · obtain rfl : k = 0 := by omega
      rw [Nat.add_zero] at hu ⊢
      rw [hlen] at hu
      obtain ⟨hal, hsp, hm⟩ := hv _ u (by simp [pairs]) hu
      have ha1 := spOff_addr hsp (show x.2.1 ≤ D by omega)
      have ha2 : below E x.2.1 + 8 = below E y.2.1 := by
        rw [hy, hx]; exact below_add_eight E h8
      simp only [List.map_cons, sepAll_cons] at hm
      have hc' := CodeAt.right hc
      rw [hlen] at hc'
      have hst := ldp_sp_step (R := R) (s := u) (a := x.1) (b := y.1) (i := none)
        (Rest := sepAll (rest.map fun x => Cell (v x.1) (below E x.2.1)) ⋆ F) hc'.head hal
        (by rw [ha1, ha2]; ecancel)
      rw [hlen]
      refine ⟨_, hst, ?_⟩
      have := hb (pairs rest).length u (x, some y)
        (((immWb u.regs .SP (Int64.ofInt ((D - x.2.1 : Nat) : Int)) none).setXReg x.1
          (v x.1).toBitVec).setXReg y.1 (v y.1).toBitVec)
        (by rw [hpl]; simp) hu (by simp [immWb])
        fun r => ?_
      · simpa [Nat.add_comm] using this
      · simp only [getXReg_setXReg, UInt64.ofBitVec_toBitVec, Option.map_some, Option.some.injEq]
        by_cases h1 : r = y.1 <;> by_cases h2 : r = x.1 <;> simp_all [@eq_comm _ y.1]

end

/-! ## The chain's invariant -/

/-- **The epilogue chain's invariant at the ghost `g`**, from the exit state `s`: `sp` aligned,
`EpiDesc`, and `x16` as the ghost says. -/
private def EpiInv (cfg : FrameConfig) (ra : Int64) (t s : MachineData) (g : EpiGhost)
    (u : MachineData) : Prop :=
  SpAligned u ∧ EpiDesc cfg ra t s g u ∧
    ∀ v, g.x16 = some v → (u.regs.getXReg .X16).toBitVec = v.value t.regs.SP.toBitVec

section

variable {cfg : FrameConfig} {ra : Int64} {t s : MachineData}

/-- **A step that writes registers only.** -/
private theorem EpiInv.regs {g g' : EpiGhost} {u : MachineData} {rs : Reg64s}
    (h : EpiInv cfg ra t s g u)
    (hsp : rs.SP.toBitVec = g'.sp.value (geometry cfg) t.regs.SP.toBitVec)
    (hal : rs.SP.toBitVec.toNat % 16 = 0)
    (hrel : ∀ r ∈ (geometry cfg).reloadedRegs g'.reloads, rs.getXReg r.xreg = t.regs.getXReg r.xreg)
    (hpop : g'.popped = true → rs.X29 = t.regs.X29 ∧ rs.X30.toBitVec = ra.toBitVec)
    (hoth : ∀ r, r ≠ .X16 → (∀ c ∈ (geometry cfg).reloadedRegs g'.reloads, r ≠ c.xreg) →
      (g'.popped = true → r ≠ .X29 ∧ r ≠ .X30) → rs.getXReg r = s.regs.getXReg r)
    (h16 : ∀ v, g'.x16 = some v → (rs.getXReg .X16).toBitVec = v.value t.regs.SP.toBitVec) :
    EpiInv cfg ra t s g' { u with regs := rs } := by
  obtain ⟨-, ⟨hd, hst, hpa, htp, hex, -⟩, -⟩ := h
  exact ⟨hal, ⟨hd, hst, hpa, htp, hex, hsp, hrel, hpop, hoth⟩, h16⟩

/-- **A step that moves `sp` only.** -/
private theorem EpiInv.withSp {g g' : EpiGhost} {u : MachineData} {v : BitVec 64}
    (h : EpiInv cfg ra t s g u) (h1 : g'.reloads = g.reloads) (h2 : g'.popped = g.popped)
    (h3 : g'.x16 = g.x16) (hsp : v = g'.sp.value (geometry cfg) t.regs.SP.toBitVec)
    (hal : v.toNat % 16 = 0) :
    EpiInv cfg ra t s g' { u with regs := { u.regs with SP := UInt64.ofBitVec v } } := by
  obtain ⟨-, ⟨-, -, -, -, -, -, hrel, hpop, hoth⟩, h16⟩ := id h
  refine h.regs (by simpa using hsp) (by simpa using hal) (fun r hr => ?_) (fun hp => ?_)
    (fun r r1 r2 r3 => ?_) (fun w hw => ?_)
  · rw [getXReg_withSp]; exact hrel r (by rw [← h1]; exact hr)
  · rw [h2] at hp; exact hpop hp
  · rw [getXReg_withSp]; exact hoth r r1 (by rw [← h1]; exact r2) (by rw [← h2]; exact r3)
  · rw [getXReg_withSp]; exact h16 w (by rw [← h3]; exact hw)

/-- **A step that writes `x16` only.** -/
private theorem EpiInv.withX16 {g g' : EpiGhost} {u : MachineData} {v : BitVec 64}
    (h : EpiInv cfg ra t s g u) (h1 : g'.reloads = g.reloads) (h2 : g'.popped = g.popped)
    (h4 : g'.sp = g.sp)
    (h16 : ∀ w, g'.x16 = some w → v = w.value t.regs.SP.toBitVec) :
    EpiInv cfg ra t s g' { u with regs := u.regs.setXReg .X16 v } := by
  obtain ⟨hal, ⟨-, -, -, -, -, hsp, hrel, hpop, hoth⟩, -⟩ := id h
  refine h.regs (by rw [SP_setXReg', h4]; exact hsp) (by rw [SP_setXReg']; exact hal)
    (fun r hr => ?_) (fun hp => ?_) (fun r r1 r2 r3 => ?_) (fun w hw => by simpa using h16 w hw)
  · rw [getXReg_setXReg_ne _ _ r.xreg_ne.1]; exact hrel r (by rw [← h1]; exact hr)
  · rw [h2] at hp
    obtain ⟨a, b⟩ := hpop hp
    exact ⟨(getXReg_setXReg_ne u.regs (r := .X16) (r' := .X29) v (by decide)).trans a,
      by rw [show (u.regs.setXReg .X16 v).X30 = u.regs.X30 from
        getXReg_setXReg_ne u.regs (r := .X16) (r' := .X30) v (by decide)]; exact b⟩
  · rw [getXReg_setXReg_ne _ _ r1]
    exact hoth r r1 (by rw [← h1]; exact r2) (by rw [← h2]; exact r3)

end

theorem below_add' (E : BitVec 64) {d n : Nat} (h : n ≤ d) :
    below E d + .ofNat 64 n = below E (d - n) := by
  have := below_add E (show d - n ≤ d by omega)
  rwa [show d - (d - n) = n by omega] at this

/-! ## One instruction -/

section

variable {cfg : FrameConfig} {ra : Int64} {t s : MachineData}
  [PACFunction] {R : SymbolResolver} {W : Code} [WellFormedLayout W] {k : Nat}

/-- The chain's step at an op. -/
private abbrev EpiStep (cfg : FrameConfig) (ra : Int64) (t s : MachineData) (R : SymbolResolver)
    (W : Code) [Layout W] (k : Nat) (o : EpiOp) (g : EpiGhost) : Prop :=
  ∀ u, EpiInv cfg ra t s g u → ∃ u', StepTo R W k u u' ∧ EpiInv cfg ra t s (o.apply g) u'

/-- `add sp, sp, #n` (with `lsl #12` when `hi`), from `sp = E − d` with the amount at most `d`. -/
private theorem upImm_epi {g : EpiGhost} {d n : Nat} {hi : Bool} (hn : n < 2 ^ 12)
    (hk : W[k]? = some (addImm spReg spReg n hi)) (hsp : g.sp = .depth d)
    (hle : (if hi then n * 2 ^ 12 else n) ≤ d) (h16 : (if hi then n * 2 ^ 12 else n) % 16 = 0) :
    EpiStep cfg ra t s R W k (.up (if hi then n * 2 ^ 12 else n)) g := fun u hu => by
  refine ⟨_, addImm_step (s := u) hn hk, ?_⟩
  have h := hu.withSp (g' := (EpiOp.up (if hi then n * 2 ^ 12 else n)).apply g)
    (v := u.regs.SP.toBitVec + .ofNat 64 (if hi then n * 2 ^ 12 else n)) rfl rfl rfl
    (by rw [hu.2.1.2.2.2.2.2.1, hsp]
        simp only [EpiOp.apply, SpAt.up, SpAt.value, hsp]
        exact below_add' _ hle)
    (aligned_add hu.1 h16)
  simpa [spReg] using h

/-- `add sp, sp, x16, uxtx`, with `x16 = n`, from `sp = E − d` with `n ≤ d`. -/
private theorem upX16_epi {g : EpiGhost} {d n : Nat} (hn : n < 2 ^ 64)
    (hk : W[k]? = some (.instr ⟨.W64, .ADD_e spReg spReg x16uxtx⟩)) (hsp : g.sp = .depth d)
    (hx : g.x16 = some (.const (Adjust.movValue (Adjust.movParts n)))) (hle : n ≤ d)
    (h16 : n % 16 = 0) :
    EpiStep cfg ra t s R W k (.up n) g := fun u hu => by
  refine ⟨_, addUxtx_step (s := u) (m := .X16) hk, ?_⟩
  have hv : (u.regs.getXReg .X16).toBitVec = .ofNat 64 n := by
    rw [hu.2.2 _ hx, X16.value, Adjust.movValue_movParts hn]
  have h := hu.withSp (g' := (EpiOp.up n).apply g) (v := u.regs.SP.toBitVec + .ofNat 64 n)
    rfl rfl rfl
    (by rw [hu.2.1.2.2.2.2.2.1, hsp]
        simp only [EpiOp.apply, SpAt.up, SpAt.value, hsp]
        exact below_add' _ hle)
    (aligned_add hu.1 h16)
  simpa [spReg, hv] using h

/-- The `j`-th instruction of `movInto x16 n`, after the first `j` left their value. -/
private theorem movInto_epi {g : EpiGhost} {n j : Nat} (hc : CodeAt W k (movInto .X16 n))
    (hj : j < (movInto .X16 n).length)
    (hx : 0 < j → g.x16 = some (.const (Adjust.movValue ((Adjust.movParts n).take j)))) :
    EpiStep cfg ra t s R W (k + j)
      (.scratch (.const (Adjust.movValue ((Adjust.movParts n).take (j + 1))))) g := fun u hu => by
  refine ⟨_, movInto_value_step (s := u) hc hj fun hj0 => ?_, ?_⟩
  · rw [hu.2.2 _ (hx hj0)]; rfl
  · exact hu.withX16 rfl rfl rfl fun w hw => by
      simp only [EpiOp.apply, Option.some.injEq] at hw
      subst hw; rfl

/-- **`add sp, x29, #0`**, with `x29 = E − f` at the exit (`FrameInv`'s `fpToCfa`) and the
record not yet popped. -/
private theorem fromFp_epi {g : EpiGhost} {f : Nat}
    (hc : CodeAt W k (stepProg defaultProbeLabel .fromFp))
    (h29 : s.regs.X29.toBitVec = below t.regs.SP.toBitVec f) (hpop : g.popped = false)
    (hal : (below t.regs.SP.toBitVec f).toNat % 16 = 0) :
    EpiStep cfg ra t s R W k (.fromFp f) g := fun u hu => by
  refine ⟨_, addImm_step (s := u) (hi := false) (by decide) (CodeAt.head hc), ?_⟩
  have hx : u.regs.X29 = s.regs.X29 :=
    hu.2.1.2.2.2.2.2.2.2.2 .X29 (by decide) (fun c _ => c.xreg_ne.2.1.symm)
      (fun h => by rw [hpop] at h; cases h)
  have h := hu.withSp (g' := (EpiOp.fromFp f).apply g) (v := u.regs.X29.toBitVec) rfl rfl rfl
    (by rw [hx, h29]; rfl) (by rw [hx, h29]; exact hal)
  simpa [xs, spReg, show u.regs.getXReg .X29 = u.regs.X29 from rfl] using h

end

section

variable {cfg : FrameConfig} {e : Nat} {R' : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
  [PACFunction] {R : SymbolResolver} {W : Code} [WellFormedLayout W] {k : Nat}

/-- **`ldp x29, x30, [sp], #n`** at the record, `E − n`: `x29` and `x30` get the caller's `x29`
and `ra` from the record (`FrameInv`'s `RecordCell`), `sp` is back at `E`. -/
private theorem pop_epi {g : EpiGhost} {n : Nat} (hs : FrameInv cfg e R' ra t s)
    (hc : CodeAt W k (popProg n)) (hrecE : cfg.recordFromE = some n) (hsp : g.sp = .depth n)
    (hpop : g.popped = false) :
    EpiStep cfg ra t s R W k (.pop n) g := fun u hu => by
  have hd : u.dmem = s.dmem := dmem_of_memory hu.2.1.1
  have hsp' : u.regs.SP.toBitVec = below t.regs.SP.toBitVec n := by
    rw [hu.2.1.2.2.2.2.2.1, hsp]; rfl
  have hm := hs.2.2.2.2.2.2
  have hm₂ : u.dmem =⋆ Cell t.regs.X29 u.regs.SP.toBitVec ⋆
      Cell (UInt64.ofBitVec ra.toBitVec) (u.regs.SP.toBitVec + 8) ⋆
      ((geometry cfg).GpArea t ⋆ (geometry cfg).SaveArea t ⋆
        Owned (geometry cfg).padSize
          (below t.regs.SP.toBitVec ((geometry cfg).P - (geometry cfg).recordSize)) ⋆
        Owned ((geometry cfg).gap t.regs.SP.toBitVec.toNat)
          ((geometry cfg).bodySp t.regs.SP.toBitVec + .ofNat 64 (geometry cfg).A_b) ⋆
        (geometry cfg).BodyArea t.regs.SP.toBitVec
          (Owned (geometry cfg).A_b ((geometry cfg).bodyAddr t.regs.SP.toBitVec)) ⋆
        Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ R') := by
    dsimp only [FrameParts] at hm
    simp only [Geometry.RecordCell, geometry_recordFromE, hrecE] at hm
    rw [← cell_eq_raCell (v := UInt64.ofBitVec ra.toBitVec) (ra := ra) rfl] at hm
    rw [hd, hsp']
    ecancel
  refine ⟨_, pop_step hc hu.1 hm₂, ?_⟩
  obtain ⟨hal, ⟨-, -, -, -, -, -, hrel, -, hoth⟩, h16⟩ := id hu
  have hx : ∀ r, ((({ u.regs with
      SP := UInt64.ofBitVec (u.regs.SP.toBitVec + .ofNat 64 n) } : Reg64s).setXReg .X29
        t.regs.X29.toBitVec).setXReg .X30 (UInt64.ofBitVec ra.toBitVec).toBitVec).getXReg r =
      if r = .X30 then UInt64.ofBitVec ra.toBitVec else if r = .X29 then t.regs.X29
        else u.regs.getXReg r := by
    intro r
    simp only [getXReg_setXReg, getXReg_withSp, UInt64.ofBitVec_toBitVec]
  refine hu.regs ?_ ?_ (fun r hr => ?_) (fun _ => ?_) (fun r r1 r2 r3 => ?_) (fun w hw => ?_)
  · simp only [SP_setXReg', UInt64.toBitVec_ofBitVec, EpiOp.apply, hsp, SpAt.up, Nat.sub_self,
      SpAt.value, below_zero]
    rw [hsp', below_add_self]
  · simp only [SP_setXReg', UInt64.toBitVec_ofBitVec]
    rw [hsp', below_add_self]; exact hs.1
  · obtain ⟨-, h29, h30⟩ := r.xreg_ne
    rw [hx]; simp only [h29, h30, ↓reduceIte]; exact hrel r hr
  · have h29 := hx .X29
    have h30 := hx .X30
    simp only [↓reduceIte, reduceCtorEq] at h29 h30
    exact ⟨h29, congrArg UInt64.toBitVec h30⟩
  · obtain ⟨h29, h30⟩ := r3 rfl
    rw [hx]; simp only [h29, h30, ↓reduceIte]
    exact hoth r r1 r2 fun h => by rw [hpop] at h; cases h
  · rw [hx]; simp only [reduceCtorEq, ↓reduceIte]; exact h16 w hw

end

/-! ## The ghost through a segment -/

theorem SpAt.up_up (a : SpAt) (m n : Nat) : (a.up m).up n = a.up (m + n) := by
  cases a <;> simp [SpAt.up, Nat.sub_sub]

/-- `scratch` ops set `x16` only. -/
theorem foldl_escratch (L : List X16) (g : EpiGhost) :
    (L.map EpiOp.scratch).foldl (fun a o => o.apply a) g =
      { g with x16 := L.getLast?.elim g.x16 some } := by
  induction L generalizing g with
  | nil => rfl
  | cons v L ih =>
    rw [List.map_cons, List.foldl_cons, ih]
    cases h : L.getLast? <;> simp [EpiOp.apply, List.getLast?_cons, h]

theorem movScratch_eghost (n : Nat) (g : EpiGhost) :
    ((movScratch n).map EpiOp.scratch).foldl (fun a o => o.apply a) g =
      { g with x16 := some (.const (Adjust.movValue (Adjust.movParts n))) } := by
  have hpos : 0 < (Adjust.movParts n).length := by simp [Adjust.movParts]
  have := movScratch_getLast? (n := n) hpos (Nat.le_refl _)
  rw [foldl_escratch]
  have hl : (movScratch n).take (Adjust.movParts n).length = movScratch n := by
    rw [List.take_of_length_le (by simp [movScratch])]
  rw [hl, List.take_length] at this
  rw [this]; rfl

/-- The ghost after the `add sp`s of `n`: `sp` up by `n`, the reloads and the pop unchanged. -/
theorem addSpOps_ghost (n : Nat) (g : EpiGhost) :
    let g' := (addSpOps (Adjust.of n)).foldl (fun a o => o.apply a) g
    g'.sp = g.sp.up n ∧ g'.reloads = g.reloads ∧ g'.popped = g.popped := by
  have hs := Adjust.pieces_sum n
  cases ha : Adjust.of n with
  | none =>
    rw [ha] at hs; simp only [Adjust.pieces, List.sum_nil] at hs; subst hs
    simp [addSpOps]; cases g.sp <;> rfl
  | imm m =>
    rw [ha] at hs; simp only [Adjust.pieces, List.sum_cons, List.sum_nil, Nat.add_zero] at hs
    subst hs; simp [addSpOps, EpiOp.apply]
  | shifted hi lo =>
    rw [ha] at hs; simp only [Adjust.pieces] at hs
    by_cases hz : lo = 0
    · subst hz; simp only [↓reduceIte, List.sum_cons, List.sum_nil, Nat.add_zero] at hs; subst hs
      simp [addSpOps, EpiOp.apply]
    · simp only [hz, ↓reduceIte, List.sum_cons, List.sum_nil, Nat.add_zero] at hs; subst hs
      simp [addSpOps, EpiOp.apply, hz, SpAt.up_up, Nat.add_comm]
  | reg m =>
    rw [ha] at hs; simp only [Adjust.pieces, List.sum_cons, List.sum_nil, Nat.add_zero] at hs
    subst hs
    simp only [addSpOps, List.foldl_append, movScratch_eghost]
    simp [EpiOp.apply]

/-! ## Segments -/

section

variable {cfg : FrameConfig} {ra : Int64} {t s : MachineData}
  [PACFunction] {R : SymbolResolver} {W : Code} [WellFormedLayout W] {k : Nat}

/-- **`movInto x16 n`**: its values in `x16`, one per instruction. -/
private theorem movInto_egsteps {g : EpiGhost} {n : Nat} (hc : CodeAt W k (movInto .X16 n)) :
    GSteps R W k (EpiInv cfg ra t s) EpiOp.apply ((movScratch n).map EpiOp.scratch) g := by
  refine GSteps.of_getElem fun j hj u hu => ?_
  simp only [List.length_map] at hj
  have hj' : j < (movInto .X16 n).length := by rwa [← movScratch_length .X16]
  have hjp : j < (Adjust.movParts n).length := by rwa [movInto_length] at hj'
  rw [← List.map_take, foldl_escratch] at hu ⊢
  have hop : ((movScratch n).map EpiOp.scratch)[j] =
      .scratch (.const (Adjust.movValue ((Adjust.movParts n).take (j + 1)))) := by
    simp [movScratch]
  rw [hop]
  exact movInto_epi hc hj' (fun hj0 => by
    rw [movScratch_getLast? hj0 (by omega)]; rfl) u hu

/-- **`add sp, sp, …` by `n`** (`addSp (Adjust.of n)`), from `sp = E − d` with `n ≤ d`. -/
private theorem addSp_egsteps {g : EpiGhost} {d n : Nat} (hn : n < 2 ^ 64) (h16 : n % 16 = 0)
    (hle : n ≤ d) (hc : CodeAt W k (addSp (Adjust.of n))) (hsp : g.sp = .depth d) :
    GSteps R W k (EpiInv cfg ra t s) EpiOp.apply (addSpOps (Adjust.of n)) g := by
  have henc := Adjust.alloc_encodable hn
  have hp16 := Adjust.pieces_mod16 h16
  have hs := Adjust.pieces_sum n
  cases ha : Adjust.of n with
  | none => exact GSteps.nil _
  | imm m =>
    rw [ha] at henc hp16 hs hc
    simp only [Adjust.pieces, List.sum_cons, List.sum_nil, Nat.add_zero] at hs
    subst hs
    exact GSteps.single (upImm_epi (hi := false) henc (CodeAt.head hc) hsp (by simpa using hle)
      (by simpa using h16))
  | shifted hi lo =>
    rw [ha] at henc hp16 hs hc
    obtain ⟨-, hhi, hlo⟩ := henc
    simp only [Adjust.pieces] at hs
    have h1 : hi * 2 ^ 12 % 16 = 0 := hp16 _ (by simp [Adjust.pieces])
    by_cases hz : lo = 0
    · subst hz
      simp only [↓reduceIte, List.sum_cons, List.sum_nil, Nat.add_zero] at hs
      simp only [addSp, ↓reduceIte, List.nil_append] at hc
      simp only [addSpOps, ↓reduceIte, List.nil_append]
      exact GSteps.single (upImm_epi (hi := true) hhi (CodeAt.head hc) hsp
        (by simpa using (by omega : hi * 2 ^ 12 ≤ d))
        (by simpa using h1))
    · have hlo16 : lo % 16 = 0 := hp16 lo (by simp [Adjust.pieces, hz])
      simp only [hz, ↓reduceIte, List.sum_cons, List.sum_nil, Nat.add_zero] at hs
      simp only [addSp, hz, ↓reduceIte, List.singleton_append] at hc
      simp only [addSpOps, hz, ↓reduceIte, List.singleton_append]
      refine GSteps.cons (upImm_epi (hi := false) hlo (CodeAt.head hc) hsp
        (by simpa using (by omega : lo ≤ d)) (by simpa using hlo16)) ?_
      exact GSteps.single (upImm_epi (hi := true) (d := d - lo) hhi (CodeAt.head (CodeAt.tail hc))
        (by simp [EpiOp.apply, hsp, SpAt.up]) (by simpa using (by omega : hi * 2 ^ 12 ≤ d - lo))
        (by simpa using h1))
  | reg m =>
    rw [ha] at hs hc
    simp only [Adjust.pieces, List.sum_cons, List.sum_nil, Nat.add_zero] at hs
    subst hs
    unfold addSp at hc
    refine GSteps.append (movInto_egsteps (CodeAt.left hc)) ?_
    have hc' := CodeAt.right hc
    rw [← movScratch_length .X16, ← List.length_map (f := EpiOp.scratch)] at hc'
    refine GSteps.single (upX16_epi (d := d) hn (CodeAt.head hc') ?_ ?_ hle h16)
    · rw [movScratch_eghost]; exact hsp
    · rw [movScratch_eghost]

/-- **The `add sp`s by the amounts `L`** (`Step.up`s), from `sp = E − d` with `ΣL ≤ d`. -/
private theorem ups_egsteps (f : Nat) : ∀ (L : List Nat) {g : EpiGhost} {d k : Nat},
    (∀ x ∈ L, x % 16 = 0) → L.sum ≤ d → d < 2 ^ 64 →
    CodeAt W k ((L.map Step.up).flatMap (stepProg defaultProbeLabel)) → g.sp = .depth d →
    GSteps R W k (EpiInv cfg ra t s) EpiOp.apply ((L.map Step.up).flatMap (EpiOp.ofStep f)) g
  | [], _, _, _, _, _, _, _, _ => GSteps.nil _
  | x :: L, g, d, k, h16, hle, hlt, hc, hsp => by
    simp only [List.map_cons, List.flatMap_cons, List.sum_cons] at hc hle ⊢
    refine GSteps.append (addSp_egsteps (by omega) (h16 x (by simp)) (by omega) (CodeAt.left hc)
      hsp) ?_
    have hc' := CodeAt.right hc
    rw [stepProg, deallocProg, ← addSpOps_length] at hc'
    obtain ⟨hsp', -⟩ := addSpOps_ghost x g
    exact ups_egsteps f L (fun y hy => h16 y (by simp [hy])) (d := d - x) (by omega) (by omega)
      hc' (by show (List.foldl _ g (addSpOps (Adjust.of x))).sp = _; rw [hsp', hsp]; rfl)

end

/-! ## The reloads -/

theorem reloadOps_take (cfg : FrameConfig) (q : Nat) (g : EpiGhost) :
    (((geometry cfg).reloadOps).take q).foldl (fun a o => o.apply a) g =
      { g with reloads := g.reloads + min q (pairs (geometry cfg).saveSlots).length } := by
  rw [Geometry.reloadOps, ← List.length_reverse (as := pairs (geometry cfg).saveSlots)]
  generalize (pairs (geometry cfg).saveSlots).reverse = l
  induction l generalizing q g with
  | nil => simp
  | cons x l ih =>
    cases q with
    | zero => simp
    | succ q =>
      rw [List.map_cons, List.take_succ_cons, List.foldl_cons, ih]
      simp only [EpiOp.apply, List.length_cons, EpiGhost.mk.injEq, true_and, and_true]
      omega

/-- The registers of a pair of `saveSlots`. -/
def pairRegs (x : (CalleeSaved × Nat) × Option (CalleeSaved × Nat)) : List CalleeSaved :=
  x.1.1 :: (x.2.map (·.1)).toList

theorem reloadedRegs_succ (G : Geometry) {q : Nat} {x : (CalleeSaved × Nat) × Option (CalleeSaved × Nat)}
    (hx : (pairs G.saveSlots).reverse[q]? = some x) :
    G.reloadedRegs (q + 1) = G.reloadedRegs q ++ pairRegs x := by
  unfold Geometry.reloadedRegs
  rw [List.take_add_one, hx, List.flatMap_append]
  simp [pairRegs]

theorem reloadedRegs_mono (G : Geometry) {q : Nat} {c : CalleeSaved}
    (h : c ∈ G.reloadedRegs q) : c ∈ G.reloadedRegs (q + 1) := by
  unfold Geometry.reloadedRegs at h ⊢
  rw [List.take_add_one, List.flatMap_append]
  exact List.mem_append_left _ h

theorem CalleeSaved.xreg_inj {a b : CalleeSaved} (h : a.xreg = b.xreg) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

section

variable {cfg : FrameConfig} {e : Nat} {R' : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
  [PACFunction] {R : SymbolResolver} {W : Code} [WellFormedLayout W] {k : Nat}

/-- **The reloads** (`reloadProg`), from `sp = E − storeDepth`, none run yet: each saved register
reloaded gets its entry value from its slot (`FrameInv`'s `SaveArea`). -/
private theorem reloads_egsteps {g : EpiGhost} (hs : FrameInv cfg e R' ra t s)
    (hsp : g.sp = .depth cfg.storeDepth) (hrl : g.reloads = 0)
    (hc : CodeAt W k (geometry cfg).reloadProg.prog) :
    GSteps R W k (EpiInv cfg ra t s) EpiOp.apply (geometry cfg).reloadOps g := by
  have hdepth := cfg.storeDepth_ge
  have hP := cfg.P_ge
  have hG := cfg.G_le
  have hm := hs.2.2.2.2.2.2
  unfold GSteps
  rw [reloadOps_length]
  rw [Geometry.reloadProg] at hc ⊢
  have hf : ∀ (z : (CalleeSaved × Nat) × Option (CalleeSaved × Nat)),
      (z.1.1.xreg, z.1.2, [CfiDirective.restore z.1.1.dwarf]).1 = z.1.1.xreg := fun _ => rfl
  refine reloads_steps (E := t.regs.SP.toBitVec) (v := t.regs.getXReg) (c := cfg.G + cfg.Sv)
    (F := (geometry cfg).GpArea t ⋆ (geometry cfg).RecordCell t.regs.X29 ra t.regs.SP.toBitVec ⋆
      Owned (geometry cfg).padSize
        (below t.regs.SP.toBitVec ((geometry cfg).P - (geometry cfg).recordSize)) ⋆
      Owned ((geometry cfg).gap t.regs.SP.toBitVec.toNat)
        ((geometry cfg).bodySp t.regs.SP.toBitVec + .ofNat 64 (geometry cfg).A_b) ⋆
      (geometry cfg).BodyArea t.regs.SP.toBitVec
        (Owned (geometry cfg).A_b ((geometry cfg).bodyAddr t.regs.SP.toBitVec)) ⋆
      Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ R')
    _ (by rw [List.map_map]; exact saveSlots_run8 cfg) (by simp; omega) hc
    (fun q u _ hu => ?_) (fun q u x rs hx hu hrs hregs => ?_)
  · rw [reloadOps_take] at hu
    obtain ⟨hal, ⟨hd, -, -, -, -, hsp', -⟩, -⟩ := hu
    refine ⟨hal, by rw [hsp', hsp]; rfl, ?_⟩
    rw [List.map_map, saveArea_cells, dmem_of_memory hd]
    dsimp only [FrameParts] at hm
    ecancel
  · -- The pair of `saveSlots` this reload reloads.
    rw [pairs_map, ← List.map_reverse, List.getElem?_map] at hx
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
    have hq : q < (pairs (geometry cfg).saveSlots).length := by
      have := (List.getElem?_eq_some_iff.mp hp).1
      simpa using this
    rw [reloadOps_take] at hu ⊢
    rw [hrl, Nat.zero_add, Nat.min_eq_left (by omega)] at hu
    rw [hrl, Nat.zero_add, Nat.min_eq_left (by omega)]
    have hsucc := reloadedRegs_succ (geometry cfg) hp
    -- A register is in the pair exactly when it is one of the pair's registers' `xreg`.
    have hcond : ∀ r, (r = p.1.1.xreg ∨ (p.2.map fun y => (y.1.xreg, y.2,
        [CfiDirective.restore y.1.dwarf])).map Prod.fst = some r) ↔
        ∃ c ∈ pairRegs p, c.xreg = r := by
      intro r
      obtain ⟨⟨a, ka⟩, b⟩ := p
      cases b with
      | none => simp [pairRegs, eq_comm]
      | some b => simp [pairRegs, eq_comm]
    have hregs' : ∀ r, rs.getXReg r =
        if ∃ c ∈ pairRegs p, c.xreg = r then t.regs.getXReg r else u.regs.getXReg r := by
      intro r
      rw [hregs r]
      by_cases h : ∃ c ∈ pairRegs p, c.xreg = r
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ((hcond r).mpr h)),
          ite_eq_left_of_eq_true _ _ (eq_true h)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((hcond r).mp h')),
          ite_eq_right_of_eq_false _ _ (eq_false h)]
    obtain ⟨hal, ⟨-, -, -, -, -, hsp', hrel, hpop, hoth⟩, h16⟩ := id hu
    refine hu.regs (by rw [hrs]; exact hsp') (by rw [hrs]; exact hal) (fun c hc' => ?_)
      (fun hp' => ?_) (fun r r1 r2 r3 => ?_) (fun w hw => ?_)
    · rw [hregs']
      by_cases h : ∃ c' ∈ pairRegs p, c'.xreg = c.xreg
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
        rw [hsucc] at hc'
        rcases List.mem_append.mp hc' with h1 | h1
        · exact hrel c h1
        · exact absurd ⟨c, h1, rfl⟩ h
    · obtain ⟨a, b⟩ := hpop hp'
      have n29 : ¬∃ c ∈ pairRegs p, c.xreg = .X29 := fun ⟨c, _, h⟩ => c.xreg_ne.2.1 h
      have n30 : ¬∃ c ∈ pairRegs p, c.xreg = .X30 := fun ⟨c, _, h⟩ => c.xreg_ne.2.2 h
      have e29 := hregs' .X29
      have e30 := hregs' .X30
      rw [ite_eq_right_of_eq_false _ _ (eq_false n29)] at e29
      rw [ite_eq_right_of_eq_false _ _ (eq_false n30)] at e30
      exact ⟨e29.trans a, by rw [show rs.X30 = u.regs.X30 from e30]; exact b⟩
    · have hn : ¬∃ c ∈ pairRegs p, c.xreg = r := fun ⟨c, hc', h⟩ =>
        r2 c (by rw [hsucc]; exact List.mem_append_right _ hc') h.symm
      rw [hregs', ite_eq_right_of_eq_false _ _ (eq_false hn)]
      exact hoth r r1 (fun c hc' => r2 c (reloadedRegs_mono _ hc')) r3
    · have hn : ¬∃ c ∈ pairRegs p, c.xreg = .X16 := fun ⟨c, _, h⟩ => c.xreg_ne.1 h
      rw [hregs', ite_eq_right_of_eq_false _ _ (eq_false hn)]; exact h16 w hw

end

/-! ## The epilogue's shapes -/

namespace Geometry

variable (g : Geometry)

theorem epiOps_snoc {init : List Step} {last : Step} (h : g.epilogue = init ++ [last]) :
    g.epiOps = init.flatMap (EpiOp.ofStep (g.fpToCfa.getD 0)) ++
      (g.reloadOps ++ EpiOp.ofStep (g.fpToCfa.getD 0) last) := by
  unfold epiOps; rw [h]; simp

theorem epiOps_noSave (hr : g.reloadOps = []) :
    g.epiOps = g.epilogue.flatMap (EpiOp.ofStep (g.fpToCfa.getD 0)) := by
  unfold epiOps
  cases h : g.epilogue.reverse with
  | nil => rw [List.reverse_eq_nil_iff] at h; rw [h, hr]; rfl
  | cons last init =>
    have h' : g.epilogue = init.reverse ++ [last] := by
      rw [← List.reverse_reverse g.epilogue, h]; simp
    rw [h', hr]; simp

end Geometry

theorem reloadOps_ghost (cfg : FrameConfig) (g : EpiGhost) :
    (geometry cfg).reloadOps.foldl (fun a o => o.apply a) g =
      { g with reloads := g.reloads + (pairs (geometry cfg).saveSlots).length } := by
  have := reloadOps_take cfg (geometry cfg).reloadOps.length g
  rw [List.take_length, Nat.min_eq_right (by simp [Geometry.reloadOps])] at this
  exact this

/-- The ghost after the `add sp`s by `L`: `sp` up by `ΣL`, the reloads and the pop unchanged. -/
theorem ups_eghost (f : Nat) : ∀ (L : List Nat) (g : EpiGhost),
    let g' := ((L.map Step.up).flatMap (EpiOp.ofStep f)).foldl (fun a o => o.apply a) g
    g'.sp = g.sp.up L.sum ∧ g'.reloads = g.reloads ∧ g'.popped = g.popped
  | [], g => by simp; cases g.sp <;> rfl
  | x :: L, g => by
    simp only [List.map_cons, List.flatMap_cons, List.foldl_append, List.sum_cons]
    obtain ⟨h1, h2, h3⟩ := addSpOps_ghost x g
    obtain ⟨h1', h2', h3'⟩ := ups_eghost f L
      ((addSpOps (Adjust.of x)).foldl (fun a o => o.apply a) g)
    refine ⟨?_, h2'.trans h2, h3'.trans h3⟩
    rw [show EpiOp.ofStep f (.up x) = addSpOps (Adjust.of x) from rfl, h1', h1, SpAt.up_up]

section

variable {cfg : FrameConfig} {e : Nat} {R' : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
  [PACFunction] {R : SymbolResolver} {W : Code} [WellFormedLayout W]

omit [PACFunction] in
/-- **The exit state** is in the chain's invariant at the epilogue's start. -/
private theorem EpiInv.entry (hs : FrameInv cfg e R' ra t s) :
    EpiInv cfg ra t s (geometry cfg).epiStart s := by
  have hroom := hs.2.1
  have hN : cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  refine ⟨hs.sp_aligned, ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun _ h => by simp [Geometry.epiStart,
    Geometry.reloadedRegs] at h, fun h => by simp [Geometry.epiStart] at h,
    fun _ _ _ _ => rfl⟩, fun _ h => by simp [Geometry.epiStart] at h⟩
  rw [hs.2.2.1]
  simp only [Geometry.epiStart]
  by_cases hsh : (geometry cfg).shape = .realigned
  · simp only [hsh, ↓reduceIte]; rfl
  · simp only [hsh, ↓reduceIte]
    have hre : cfg.realign = false := by
      cases hr : cfg.realign
      · rfl
      · exact absurd (cfg.realign_shape hr) hsh
    exact cfg.bodySp_static hre hN

/-- **An epilogue with a last step**: the other steps' ops to `sp = E − storeDepth`, the reloads,
then the last step's, each segment's chain given. -/
private theorem snoc_egsteps {init : List Step} {last : Step} {i : Nat}
    (he : cfg.epilogue = init ++ [last]) (hc : CodeAt W i (geometry cfg).leaveProg)
    (hs : FrameInv cfg e R' ra t s)
    (hinit : CodeAt W i (init.flatMap (stepProg defaultProbeLabel)) →
      GSteps R W i (EpiInv cfg ra t s) EpiOp.apply
      (init.flatMap (EpiOp.ofStep (cfg.fpToCfa.getD 0))) (geometry cfg).epiStart)
    (hsp : ((init.flatMap (EpiOp.ofStep (cfg.fpToCfa.getD 0))).foldl
      (fun (a : EpiGhost) (o : EpiOp) => o.apply a) (geometry cfg).epiStart).sp =
        .depth cfg.storeDepth)
    (hrl : ((init.flatMap (EpiOp.ofStep (cfg.fpToCfa.getD 0))).foldl
      (fun (a : EpiGhost) (o : EpiOp) => o.apply a) (geometry cfg).epiStart).reloads = 0)
    (hlast : ∀ i, CodeAt W i (stepProg defaultProbeLabel last) →
      GSteps R W i (EpiInv cfg ra t s) EpiOp.apply
      (EpiOp.ofStep (cfg.fpToCfa.getD 0) last)
        { ((init.flatMap (EpiOp.ofStep (cfg.fpToCfa.getD 0))).foldl
          (fun (a : EpiGhost) (o : EpiOp) => o.apply a) (geometry cfg).epiStart) with
          reloads := (pairs (geometry cfg).saveSlots).length }) :
    GSteps R W i (EpiInv cfg ra t s) EpiOp.apply (geometry cfg).epiOps (geometry cfg).epiStart := by
  have hp := cfg.epilogue_isEpi
  rw [he] at hp
  rw [Geometry.leaveProg_eq_snoc _ (by rw [geometry_epilogue, he])] at hc
  rw [Geometry.epiOps_snoc _ (by rw [geometry_epilogue, he])]
  simp only [geometry_fpToCfa]
  have hl1 := flatMap_epiOfStep_length (cfg.fpToCfa.getD 0)
    (l := init) fun s hs => hp s (List.mem_append_left _ hs)
  refine GSteps.append (hinit (CodeAt.left hc)) ?_
  have hc₁ := CodeAt.right hc
  rw [← hl1] at hc₁
  refine GSteps.append (reloads_egsteps hs hsp hrl (CodeAt.left hc₁)) ?_
  have hc₂ := CodeAt.right hc₁
  rw [← reloadOps_length] at hc₂
  rw [reloadOps_ghost, hrl, Nat.zero_add]
  exact hlast _ hc₂

end

section

variable {e : Nat} {R' : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
  [PACFunction] {R : SymbolResolver} {W : Code} [WellFormedLayout W]

/-- **The epilogue's chain**, shape by shape: from the exit, through its ghost, to the `ret`. -/
private theorem leave_gsteps (c : CheckedFrameConfig) {i : Nat}
    (hs : FrameInv c.cfg e R' ra t s) (hc : CodeAt W i (geometry c.cfg).leaveProg) :
    GSteps R W i (EpiInv c.cfg ra t s) EpiOp.apply (geometry c.cfg).epiOps
      (geometry c.cfg).epiStart := by
  have hroom := hs.2.1
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have hlt := t.regs.SP.toBitVec.isLt
  have hE : t.regs.SP.toBitVec.toNat % 16 = 0 := hs.1
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hP16 := c.cfg.P_mod16
  have hrev16 : ∀ x ∈ (Adjust.of c.cfg.A_b).pieces.reverse, x % 16 = 0 := fun x hx =>
    Adjust.pieces_mod16 c.cfg.A_b_mod16 x (List.mem_reverse.mp hx)
  have hrevsum : (Adjust.of c.cfg.A_b).pieces.reverse.sum = c.cfg.A_b := by
    rw [List.sum_reverse, Adjust.pieces_sum]
  have hstart : ∀ (hre : c.cfg.shape ≠ .realigned),
      (geometry c.cfg).epiStart.sp = .depth c.cfg.N := fun hre => by
    simp [Geometry.epiStart, hre]
  -- An epilogue from the frame pointer (`realigned`, and a dynamic `twoStep`).
  have hfromFp (hepi : c.cfg.epilogue = [Step.fromFp] ++ [.popRecord c.cfg.P])
      (hrecE : c.cfg.recordFromE = some c.cfg.P) (hdepth : c.cfg.storeDepth = c.cfg.P)
      (hfpE : c.cfg.fpToCfa = some c.cfg.P) :
      GSteps R W i (EpiInv c.cfg ra t s) EpiOp.apply (geometry c.cfg).epiOps
        (geometry c.cfg).epiStart := by
    have h29 : s.regs.X29.toBitVec = below t.regs.SP.toBitVec c.cfg.P :=
      hs.2.2.2.1 _ (by rw [geometry_fpToCfa, hfpE])
    have hal : (below t.regs.SP.toBitVec c.cfg.P).toNat % 16 = 0 := by
      rw [← ofNat_sub_toNat _ (by omega), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (a := t.regs.SP.toBitVec.toNat - c.cfg.P) (by omega)]
      omega
    refine snoc_egsteps hepi hc hs (fun hc => ?_) ?_ rfl
      fun i hc => GSteps.single (pop_epi hs hc hrecE ?_ rfl)
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hfpE, Option.getD_some]
        at hc ⊢
      exact GSteps.single (fromFp_epi hc h29 rfl hal)
    · simp [EpiOp.ofStep, hfpE, EpiOp.apply, hdepth]
    · simp [EpiOp.ofStep, hfpE, EpiOp.apply]
  cases hsh : c.cfg.shape with
  | twoStep =>
    obtain ⟨-, -, hrecE, hdepth, hfpE, -⟩ :=
      (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.2.1 hsh
    simp only [geometry_recordFromE, geometry_storeDepth, geometry_fpToCfa, geometry_P]
      at hrecE hdepth hfpE
    cases hd : c.cfg.dynamic
    case true =>
      simp only [c.cfg.dynamic_fp hd, ↓reduceIte] at hfpE
      exact hfromFp (c.cfg.epilogue_dyn hd hsh) hrecE hdepth hfpE
    have h0 := hstart (by rw [hsh]; decide)
    obtain ⟨hu1, hu2, hu3⟩ := ups_eghost (c.cfg.fpToCfa.getD 0)
      (Adjust.of c.cfg.A_b).pieces.reverse (geometry c.cfg).epiStart
    refine snoc_egsteps (c.cfg.epilogue_twoStep hsh hd) hc hs
      (fun hc => ups_egsteps _ _ hrev16 (by omega) (by omega) hc h0)
      (by rw [hu1, h0, hrevsum]; simp [SpAt.up, hdepth]; omega) (by rw [hu2]; rfl)
      fun i hc => GSteps.single (pop_epi hs hc hrecE ?_ ?_)
    · show (List.foldl (fun (a : EpiGhost) (o : EpiOp) => o.apply a) _ _).sp = _
      rw [hu1, h0, hrevsum]; simp [SpAt.up]; omega
    · show (List.foldl (fun (a : EpiGhost) (o : EpiOp) => o.apply a) _ _).popped = _
      rw [hu3]; rfl
  | onePush =>
    obtain ⟨-, -, hrecE, hdepth, -, -⟩ :=
      (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.1 hsh
    simp only [geometry_recordFromE, geometry_storeDepth, geometry_N] at hrecE hdepth
    have h0 := hstart (by rw [hsh]; decide)
    refine snoc_egsteps (c.cfg.epilogue_onePush hsh) hc hs (fun _ => GSteps.nil _)
      (by simpa [hdepth] using h0) rfl fun i hc => GSteps.single (pop_epi hs hc hrecE ?_ rfl)
    simpa using h0
  | realigned =>
    obtain ⟨-, -, hrecE, hdepth, hfpE, -⟩ :=
      (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.2.2 hsh
    simp only [geometry_recordFromE, geometry_storeDepth, geometry_fpToCfa, geometry_P]
      at hrecE hdepth hfpE
    exact hfromFp (by simp [FrameConfig.epilogue, epilogueOf, hsh]) hrecE hdepth hfpE
  | noRecord =>
    obtain ⟨hrec, -⟩ := c.cfg.shape_noRecord hsh
    obtain ⟨-, -, -, -, hdepth, -⟩ := (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.1 hsh
    simp only [geometry_storeDepth, geometry_P] at hdepth
    have h0 := hstart (by rw [hsh]; decide)
    by_cases hP : c.cfg.P = 0
    · -- No reloads: the `add sp`s by the pieces of `A_b`.
      have hPge := c.cfg.P_ge
      have hsv : (geometry c.cfg).saveSlots = [] := by
        have := saveSlots_length' c.cfg
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hr0 : (geometry c.cfg).reloadOps = [] := by
        rw [Geometry.reloadOps, hsv]; rfl
      have hrp : (geometry c.cfg).reloadProg.prog = [] := by
        simp only [Geometry.reloadProg, hsv, List.map_nil]; rfl
      have hL : c.cfg.epilogue = ((Adjust.of c.cfg.A_b).pieces.reverse).map Step.up := by
        rw [c.cfg.epilogue_noRecord hsh]; simp [hP]
      rw [Geometry.epiOps_noSave _ hr0, geometry_epilogue, hL]
      rw [Geometry.leaveProg_noSave _ hrp, geometry_epilogue, hL] at hc
      exact ups_egsteps _ _ hrev16 (by omega) (by omega) hc h0
    · have he : c.cfg.epilogue =
          (Adjust.of c.cfg.A_b).pieces.reverse.map Step.up ++ [Step.up c.cfg.P] := by
        rw [c.cfg.epilogue_noRecord hsh]
        simp only [hP, ↓reduceIte]
      obtain ⟨hu1, hu2, -⟩ := ups_eghost (c.cfg.fpToCfa.getD 0)
        (Adjust.of c.cfg.A_b).pieces.reverse (geometry c.cfg).epiStart
      refine snoc_egsteps he hc hs
        (fun hc => ups_egsteps _ _ hrev16 (by omega) (by omega) hc h0)
        (by rw [hu1, h0, hrevsum]; simp [SpAt.up, hdepth]; omega) (by rw [hu2]; rfl)
        fun i hc => ?_
      refine addSp_egsteps (d := c.cfg.P) (by omega) hP16 (Nat.le_refl _) hc ?_
      show (List.foldl (fun (a : EpiGhost) (o : EpiOp) => o.apply a) _ _).sp = _
      rw [hu1, h0, hrevsum]; simp [SpAt.up]; omega
  | empty =>
    have hN0 := c.cfg.shape_empty hsh
    have hPge := c.cfg.P_ge
    have hsv : (geometry c.cfg).saveSlots = [] := by
      have := saveSlots_length' c.cfg
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hr0 : (geometry c.cfg).reloadOps = [] := by
        rw [Geometry.reloadOps, hsv]; rfl
    have hrp : (geometry c.cfg).reloadProg.prog = [] := by
      simp only [Geometry.reloadProg, hsv, List.map_nil]; rfl
    rw [Geometry.epiOps_noSave _ hr0, geometry_epilogue, c.cfg.epilogue_empty hsh]
    exact GSteps.nil _

end

/-! ## Where the epilogue ends -/

/-- **The epilogue's ghost at its end** (the `ret`): `sp` back at `E`, every reload run, and the
record reloaded when there is one. -/
theorem epiGhost_end (c : CheckedFrameConfig) :
    let g := (geometry c.cfg).epiOps.foldl (fun (a : EpiGhost) (o : EpiOp) => o.apply a)
      (geometry c.cfg).epiStart
    g.sp = .depth 0 ∧ g.reloads = (pairs (geometry c.cfg).saveSlots).length ∧
      g.popped = c.cfg.record := by
  intro g
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hrevsum : (Adjust.of c.cfg.A_b).pieces.reverse.sum = c.cfg.A_b := by
    rw [List.sum_reverse, Adjust.pieces_sum]
  have hstart : ∀ (hre : c.cfg.shape ≠ .realigned),
      (geometry c.cfg).epiStart = { sp := .depth c.cfg.N } := fun hre => by
    simp [Geometry.epiStart, hre]
  have hsnoc : ∀ {init : List Step} {last : Step}, c.cfg.epilogue = init ++ [last] →
      g = (EpiOp.ofStep (c.cfg.fpToCfa.getD 0) last).foldl
        (fun (a : EpiGhost) (o : EpiOp) => o.apply a)
        { ((init.flatMap (EpiOp.ofStep (c.cfg.fpToCfa.getD 0))).foldl
            (fun (a : EpiGhost) (o : EpiOp) => o.apply a) (geometry c.cfg).epiStart) with
          reloads := ((init.flatMap (EpiOp.ofStep (c.cfg.fpToCfa.getD 0))).foldl
            (fun (a : EpiGhost) (o : EpiOp) => o.apply a) (geometry c.cfg).epiStart).reloads +
            (pairs (geometry c.cfg).saveSlots).length } := by
    intro init last he
    simp only [g, Geometry.epiOps_snoc _ (by rw [geometry_epilogue, he]), List.foldl_append,
      reloadOps_ghost]
    rfl
  have hups := ups_eghost (c.cfg.fpToCfa.getD 0) (Adjust.of c.cfg.A_b).pieces.reverse
    (geometry c.cfg).epiStart
  generalize hg₁ : ((((Adjust.of c.cfg.A_b).pieces.reverse.map Step.up).flatMap
    (EpiOp.ofStep (c.cfg.fpToCfa.getD 0))).foldl (fun (a : EpiGhost) (o : EpiOp) => o.apply a)
      (geometry c.cfg).epiStart) = g₁ at hups
  obtain ⟨hu1, hu2, hu3⟩ := hups
  cases hsh : c.cfg.shape with
  | twoStep =>
    have hrec := (c.cfg.shape_twoStep hsh).1
    cases hd : c.cfg.dynamic
    case true =>
      obtain ⟨-, -, -, -, hfpE, -⟩ := (c.cfg.geometry_spec 0).2.2.2.1 hsh
      simp only [geometry_fpToCfa, geometry_P, c.cfg.dynamic_fp hd, ↓reduceIte] at hfpE
      rw [hsnoc (c.cfg.epilogue_dyn hd hsh)]
      simp [EpiOp.ofStep, EpiOp.apply, SpAt.up, hrec, Geometry.epiStart, hfpE]
    rw [hsnoc (c.cfg.epilogue_twoStep hsh hd), hg₁]
    rw [hstart (by rw [hsh]; decide)] at hu1 hu2 hu3
    refine ⟨?_, ?_, by rw [hrec]; rfl⟩
    · show (g₁.sp.up c.cfg.P) = _
      rw [hu1, hrevsum]; simp only [SpAt.up]; congr 1; omega
    · show g₁.reloads + _ = _
      rw [hu2]; simp
  | onePush =>
    have hrec := (c.cfg.shape_onePush hsh).1
    rw [hsnoc (c.cfg.epilogue_onePush hsh), hstart (by rw [hsh]; decide)]
    simp [EpiOp.ofStep, EpiOp.apply, SpAt.up, hrec]
  | realigned =>
    have hrec : c.cfg.record = true :=
      c.cfg.fp_record (c.cfg.realign_fp (c.cfg.shape_realigned hsh))
    obtain ⟨-, -, -, -, hfpE, -⟩ := (c.cfg.geometry_spec 0).2.2.2.2 hsh
    simp only [geometry_fpToCfa, geometry_P] at hfpE
    have hepi : c.cfg.epilogue = [Step.fromFp] ++ [.popRecord c.cfg.P] := by
      simp [FrameConfig.epilogue, epilogueOf, hsh]
    rw [hsnoc hepi]
    simp [EpiOp.ofStep, EpiOp.apply, SpAt.up, hrec, Geometry.epiStart, hfpE]
  | noRecord =>
    have hrec := (c.cfg.shape_noRecord hsh).1
    rw [hstart (by rw [hsh]; decide)] at hu1 hu2 hu3
    by_cases hP : c.cfg.P = 0
    · have hPge := c.cfg.P_ge
      have hsv : (geometry c.cfg).saveSlots = [] := by
        have := saveSlots_length' c.cfg
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hr0 : (geometry c.cfg).reloadOps = [] := by
        rw [Geometry.reloadOps, hsv]; rfl
      have hL : c.cfg.epilogue = ((Adjust.of c.cfg.A_b).pieces.reverse).map Step.up := by
        rw [c.cfg.epilogue_noRecord hsh]; simp [hP]
      have hg : g = g₁ := by
        rw [← hg₁]
        simp only [g, Geometry.epiOps_noSave _ hr0, geometry_epilogue, hL]
        rfl
      rw [hg]
      refine ⟨?_, ?_, ?_⟩
      · rw [hu1, hrevsum]; simp only [SpAt.up]; congr 1; omega
      · rw [hu2, hsv]; rfl
      · rw [hu3, hrec]
    · have he : c.cfg.epilogue =
          (Adjust.of c.cfg.A_b).pieces.reverse.map Step.up ++ [Step.up c.cfg.P] := by
        rw [c.cfg.epilogue_noRecord hsh]
        simp only [hP, ↓reduceIte]
      rw [hsnoc he, hg₁]
      obtain ⟨h1, h2, h3⟩ := addSpOps_ghost c.cfg.P
        { g₁ with reloads := g₁.reloads + (pairs (geometry c.cfg).saveSlots).length }
      refine ⟨?_, ?_, ?_⟩
      · show (List.foldl (fun (a : EpiGhost) (o : EpiOp) => o.apply a) _
          (addSpOps (Adjust.of c.cfg.P))).sp = _
        rw [h1]; show g₁.sp.up c.cfg.P = _
        rw [hu1, hrevsum]; simp only [SpAt.up]; congr 1; omega
      · show (List.foldl (fun (a : EpiGhost) (o : EpiOp) => o.apply a) _
          (addSpOps (Adjust.of c.cfg.P))).reloads = _
        rw [h2]; show g₁.reloads + _ = _
        rw [hu2]; simp
      · show (List.foldl (fun (a : EpiGhost) (o : EpiOp) => o.apply a) _
          (addSpOps (Adjust.of c.cfg.P))).popped = _
        rw [h3]; show g₁.popped = _
        rw [hu3, hrec]
  | empty =>
    have hN0 := c.cfg.shape_empty hsh
    have hPge := c.cfg.P_ge
    have hrec : c.cfg.record = false := by
      cases hr : c.cfg.record
      · rfl
      · have := c.cfg.record_P hr; omega
    have hsv : (geometry c.cfg).saveSlots = [] := by
      have := saveSlots_length' c.cfg
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hr0 : (geometry c.cfg).reloadOps = [] := by
      rw [Geometry.reloadOps, hsv]; rfl
    simp only [g, Geometry.epiOps_noSave _ hr0, geometry_epilogue, c.cfg.epilogue_empty hsh,
      List.flatMap_nil, List.foldl_nil, hstart (by rw [hsh]; decide), hN0, hsv, hrec]
    simp [pairs]

/-! ## The facts at each epilogue state -/

theorem pairs_flatMap {α β : Type} (f : α → β) : ∀ l : List α,
    (pairs l).flatMap (fun x => f x.1 :: (x.2.map f).toList) = l.map f
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: l => by simp [pairs, pairs_flatMap f l]

/-- **Every reload run reloads exactly the saved registers.** -/
theorem reloadedRegs_all (G : Geometry) (c : CalleeSaved) :
    c ∈ G.reloadedRegs (pairs G.saveSlots).length ↔ c ∈ G.saved := by
  unfold Geometry.reloadedRegs Geometry.saved
  rw [← List.length_reverse, List.take_length, ← pairs_flatMap (·.1) G.saveSlots]
  simp only [List.mem_flatMap, List.mem_reverse]

/-- `x29 = E − f` in the body is in the frame. -/
theorem fpToCfa_le (cfg : FrameConfig) : cfg.fpToCfa.getD 0 ≤ cfg.N := by
  have : cfg.N = cfg.P + cfg.A_b := rfl
  simp only [FrameConfig.fpToCfa, FrameConfig.recordFromE]
  by_cases h1 : cfg.fp <;> by_cases h2 : cfg.record <;> by_cases h3 : cfg.shape = .onePush <;>
    simp [h1, h2, h3] <;> omega

/-- The epilogue's `add sp, x29, #0` puts `sp` in the frame. -/
theorem epiOps_fromFp (cfg : FrameConfig) :
    ∀ o ∈ (geometry cfg).epiOps, ∀ f, o = .fromFp f → f ≤ cfg.N := by
  have hops : ∀ (st : Step) (o : EpiOp), o ∈ EpiOp.ofStep (cfg.fpToCfa.getD 0) st →
      ∀ f, o = .fromFp f → f ≤ cfg.N := by
    intro st o ho f hf
    subst hf
    cases st with
    | fromFp =>
      simp only [EpiOp.ofStep, List.mem_singleton, EpiOp.fromFp.injEq] at ho
      rw [ho]; exact fpToCfa_le cfg
    | up n =>
      simp only [EpiOp.ofStep] at ho
      generalize Adjust.of n = a at ho
      cases a <;> simp [addSpOps] at ho
    | popRecord _ => simp [EpiOp.ofStep] at ho
    | pushRecord _ => simp [EpiOp.ofStep] at ho
    | down _ => simp [EpiOp.ofStep] at ho
    | setFp => simp [EpiOp.ofStep] at ho
    | realign _ _ => simp [EpiOp.ofStep] at ho
    | probe => simp [EpiOp.ofStep] at ho
    | probeLoop _ => simp [EpiOp.ofStep] at ho
  have hrel : ∀ o ∈ (geometry cfg).reloadOps, ∀ f, o ≠ .fromFp f := by
    intro o ho f hf; subst hf; simp [Geometry.reloadOps] at ho
  intro o ho f hf
  unfold Geometry.epiOps at ho
  split at ho
  · exact absurd hf (hrel o ho f)
  · simp only [List.mem_append, List.mem_flatMap] at ho
    rcases ho with ⟨st, -, ho⟩ | ho | ho
    · exact hops st o ho f hf
    · exact absurd hf (hrel o ho f)
    · exact hops _ o ho f hf

/-- The epilogue's ghost stays in the frame. -/
theorem epi_sp_in (N : Nat) : ∀ (os : List EpiOp), (∀ o ∈ os, ∀ f, o = .fromFp f → f ≤ N) →
    ∀ (g : EpiGhost), (g.sp = .body ∨ ∃ d ≤ N, g.sp = .depth d) → ∀ k,
      ((os.take k).foldl (fun (a : EpiGhost) (o : EpiOp) => o.apply a) g).sp = .body ∨
        ∃ d ≤ N, ((os.take k).foldl (fun (a : EpiGhost) (o : EpiOp) => o.apply a) g).sp = .depth d
  | [], _, g, hg, k => by simpa using hg
  | o :: os, hos, g, hg, 0 => by simpa using hg
  | o :: os, hos, g, hg, k + 1 => by
    rw [List.take_succ_cons, List.foldl_cons]
    refine epi_sp_in N os (fun o' ho' => hos o' (by simp [ho'])) _ ?_ k
    have hf := hos o (by simp)
    rcases hg with hg | ⟨d, hd, hg⟩
    · cases o with
      | fromFp f => exact .inr ⟨f, hf f rfl, rfl⟩
      | _ => exact .inl (by simp [EpiOp.apply, SpAt.up, hg])
    · cases o with
      | fromFp f => exact .inr ⟨f, hf f rfl, rfl⟩
      | up n => exact .inr ⟨d - n, by omega, by simp [EpiOp.apply, SpAt.up, hg]⟩
      | pop n => exact .inr ⟨d - n, by omega, by simp [EpiOp.apply, SpAt.up, hg]⟩
      | _ => exact .inr ⟨d, hd, by simp [EpiOp.apply, hg]⟩

section

variable {c : CheckedFrameConfig} {e : Nat} {R' : Mem 64 → Prop} {ra : Int64}
  {t s u : MachineData} {k : Nat}

/-- **Memory is the exit's** at every epilogue state, so `FrameInv`'s split carries over. -/
theorem EpiAt.frameMem (hs : FrameInv c.cfg e R' ra t s) (h : EpiAt c ra t s k u) :
    u.dmem =⋆ FrameParts c.cfg ra t ⋆
      (geometry c.cfg).BodyArea t.regs.SP.toBitVec
        (Owned (geometry c.cfg).A_b ((geometry c.cfg).bodyAddr t.regs.SP.toBitVec)) ⋆
      Reserve e ((geometry c.cfg).bodySp t.regs.SP.toBitVec) ⋆ R' := by
  rw [dmem_of_memory h.1]; exact hs.2.2.2.2.2.2

/-- **The unwind cells hold** at every epilogue state: each cell not yet reloaded (and every
other) still holds its saved value. -/
theorem EpiAt.unwindCells (hs : FrameInv c.cfg e R' ra t s) (h : EpiAt c ra t s k u) :
    UnwindCells c.cfg ra t u := by
  have := FrameInvS.unwindCells hs
  unfold UnwindCells at this ⊢
  rw [dmem_of_memory h.1]; exact this

/-- **`sp` between the body's `B` and the entry's `E`** at every epilogue state. -/
theorem EpiAt.sp_bounds (hs : FrameInv c.cfg e R' ra t s) (h : EpiAt c ra t s k u) :
    ((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat ≤ u.regs.SP.toBitVec.toNat ∧
      u.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat := by
  have hroom := hs.2.1
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have hb := bodySp_le c.cfg hN
  have hsp := h.2.2.2.2.2.1
  have hstart : (geometry c.cfg).epiStart.sp = .body ∨
      ∃ d ≤ c.cfg.N, (geometry c.cfg).epiStart.sp = .depth d := by
    simp only [Geometry.epiStart]
    split
    · exact .inl rfl
    · exact .inr ⟨_, Nat.le_refl _, rfl⟩
  rcases epi_sp_in c.cfg.N _ (epiOps_fromFp c.cfg) _ hstart k with hg | ⟨d, hd, hg⟩
  · unfold EpiAt Geometry.epiGhost at hsp
    rw [hsp, hg, SpAt.value]; omega
  · unfold EpiAt Geometry.epiGhost at hsp
    have hlt := t.regs.SP.toBitVec.isLt
    rw [hsp, hg, SpAt.value, ← ofNat_sub_toNat _ (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := t.regs.SP.toBitVec.toNat - d) (by omega)]
    omega

/-- **The epilogue's state at its end** (at the `ret`) is `LeaveOut`. -/
theorem EpiAt.leaveOut (h : EpiAt c ra t s (leave c).prog.length u) : LeaveOut c.cfg ra t s u := by
  obtain ⟨hd, hst, hpa, htp, hex, hsp, hrel, hpop, hoth⟩ := h
  have hlen : (leave c).prog.length = (geometry c.cfg).epiOps.length :=
    (epiOps_length c.cfg).symm
  unfold Geometry.epiGhost at hsp hrel hpop hoth
  rw [hlen, List.take_length] at hsp hrel hpop hoth
  obtain ⟨h1, h2, h3⟩ := epiGhost_end c
  rw [h1] at hsp
  rw [h2] at hrel hoth
  rw [h3] at hpop hoth
  refine ⟨hd, hst, hpa, htp, hex, by rw [hsp]; simp [SpAt.value],
    fun r hr => hrel r ((reloadedRegs_all _ r).mpr hr),
    fun hg => hpop (by rw [← geometry_record]; exact hg),
    fun r h16 hr hg => hoth r h16 (fun c' hc' he => hr (he ▸ List.mem_map_of_mem
      ((reloadedRegs_all _ c').mp hc'))) (fun hg' => hg (by rw [geometry_record]; exact hg'))⟩

/-- **At the `ret`**: `sp` back at `E`, the callee-saved registers as on entry, `x30 = ra` and
memory the caller's reservation (`AfterLeave`). -/
theorem EpiAt.atRet (hs : FrameInv c.cfg e R' ra t s) (h : EpiAt c ra t s (leave c).prog.length u) :
    AfterLeave c.cfg e R' ra t u ∧ SpAligned u :=
  let h' := leave_of_out hs h.leaveOut
  ⟨h'.1, h'.2.1⟩

end

/-- **Every state of every raw prefix of an epilogue and its `ret`**: from a body state `s` in
`FrameInv` at the epilogue's index `i` in `W`, with its `ret` right after, every raw prefix up to
the return (`Returned ra E`) ends at the epilogue's index of its length, aligned, in `EpiAt` of
it; or is the return after the `ret`, aligned, with the `ret`'s state in `EpiAt` of the
epilogue's end (the `ret` changes only `pc`). -/
theorem leave_states [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {i : Nat} (hW : CodeAt W i (leave c).prog)
    (hk : W[i + (leave c).prog.length]? = some retInstr) {e : Nat} {R' : Mem 64 → Prop}
    {ra : Int64} {t s : MachineData} (hs : FrameInv c.cfg e R' ra t s)
    {tr : List (MachineState × List Bool)} {u : MachineState}
    (hr : VerifiedAsm.Reach machine Rs W.toExecutable
      (Returned ra t.regs.SP.toBitVec) ⟨s, W.toExecutable.addrOf i⟩ tr u) :
    (tr.length ≤ (leave c).prog.length ∧ u.pc = W.toExecutable.addrOf (i + tr.length) ∧
        SpAligned u.data ∧ EpiAt c ra t s tr.length u.data) ∨
      (tr.length = (leave c).prog.length + 1 ∧ Returned ra t.regs.SP.toBitVec u ∧
        SpAligned u.data ∧ EpiAt c ra t s (leave c).prog.length u.data) := by
  have h := leave_gsteps (R := Rs) (W := W) c hs hW
  unfold GSteps at h
  rw [epiOps_length, show (geometry c.cfg).leaveProg = (leave c).prog from rfl] at h
  have h0 := EpiInv.entry hs
  suffices H : ∀ {tr u}, VerifiedAsm.Reach machine Rs W.toExecutable
      (Returned ra t.regs.SP.toBitVec) ⟨s, W.toExecutable.addrOf i⟩ tr u →
      (tr.length ≤ (leave c).prog.length ∧ u.pc = W.toExecutable.addrOf (i + tr.length) ∧
        SpAligned u.data ∧ EpiAt c ra t s tr.length u.data) ∨
      (tr.length = (leave c).prog.length + 1 ∧ Returned ra t.regs.SP.toBitVec u ∧
        SpAligned u.data ∧ EpiAt c ra t s (leave c).prog.length u.data) from H hr
  intro tr u hr
  induction hr with
  | refl => exact .inl ⟨Nat.zero_le _, rfl, h0.1, h0.2.1⟩
  | @step tr st st' ls hr' hns hres ih =>
    simp only [List.length_append, List.length_singleton]
    rcases ih with ⟨hle, hpc, -, hat⟩ | ⟨-, hret, -⟩
    · rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · have := h.reach_le h0 (hr'.step hns hres) (by simp; omega)
        simp only [List.length_append, List.length_singleton] at this
        exact .inl ⟨by omega, this.1, this.2.1, this.2.2.1⟩
      · rw [heq] at hpc hat
        have hst : st = ⟨st.data, W.toExecutable.addrOf (i + (leave c).prog.length)⟩ := by
          rw [← hpc]
        rw [hst] at hres
        have hst' := step_next (M := machine) (ret_step1 Rs hk st.data) hres
        obtain ⟨hal, hal'⟩ := hat.atRet hs
        subst hst'
        exact .inr ⟨by omega, ⟨ret_target hal, hal.1⟩, hal', hat⟩
    · exact absurd hret hns


/-- **Every state of every raw prefix of an epilogue and its return** (`retProg`), with the
link-register value: from a body state `s` in `FrameInv` with `lr` (`FrameConfig.lr`) and the
entry's PAuth state (`KeysKept`) at the epilogue's index `i` in `W`, with `retProg` right after,
under `PacReady`, every raw prefix up to the return (`Returned ra E`) ends at the epilogue's index
of its length, aligned, in `EpiAt` of it; or, from a state `v` at the epilogue's end (aligned, in
`EpiAt` of its end), in the data after the authentication (`Pac.retState`), after `autiasp` at the
`ret` (with `pacRet = some .adjacent`) or the return. -/
theorem epi_states [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {i : Nat} (hW : CodeAt W i (leave c).prog)
    (hk : CodeAt W (i + (leave c).prog.length) (retProg c.cfg.pacRet)) {e : Nat}
    {R' : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
    (hs : FrameInv c.cfg e R' (c.cfg.lr t.pauth ra t.regs.SP.toBitVec) t s)
    (hkeys : KeysKept c.cfg t s) (hready : PacReady c.cfg t ra)
    {tr : List (MachineState × List Bool)} {u : MachineState}
    (hr : VerifiedAsm.Reach machine Rs W.toExecutable
      (Returned ra t.regs.SP.toBitVec) ⟨s, W.toExecutable.addrOf i⟩ tr u) :
    (tr.length ≤ (leave c).prog.length ∧ u.pc = W.toExecutable.addrOf (i + tr.length) ∧
        SpAligned u.data ∧
        EpiAt c (c.cfg.lr t.pauth ra t.regs.SP.toBitVec) t s tr.length u.data) ∨
      ∃ v, EpiAt c (c.cfg.lr t.pauth ra t.regs.SP.toBitVec) t s (leave c).prog.length v ∧
        SpAligned v ∧ u.data = Pac.retState c.cfg ra v ∧
        ((c.cfg.pacRet = some .adjacent ∧
            u.pc = W.toExecutable.addrOf (i + (leave c).prog.length + 1)) ∨
          Returned ra t.regs.SP.toBitVec u) := by
  generalize hlr : c.cfg.lr t.pauth ra t.regs.SP.toBitVec = lr at hs
  have h := leave_gsteps (R := Rs) (W := W) c hs hW
  unfold GSteps at h
  rw [epiOps_length, show (geometry c.cfg).leaveProg = (leave c).prog from rfl] at h
  have h0 := EpiInv.entry hs
  -- The return's run from a state at the epilogue's end.
  have hchain : ∀ v, EpiAt c lr t s (leave c).prog.length v → ∀ n < (retProg c.cfg.pacRet).length,
      @step1 _ Rs W.toExecutable
        (retChain c.cfg ra W.toExecutable (i + (leave c).prog.length) v n)
        (· = retChain c.cfg ra W.toExecutable (i + (leave c).prog.length) v (n + 1)) := by
    intro v hv n hn
    obtain ⟨hal, -⟩ := hv.atRet hs
    have hkv : KeysKept c.cfg t v := fun h => hv.2.2.1.trans (hkeys h)
    have hsp : v.regs.SP = t.regs.SP := UInt64.toBitVec_inj.1 hal.1
    refine ret_chain Rs hk ?_ (Pac.PacReady.congr hready hkv) hn
    rw [Pac.lr_congr hkv hsp, hlr]
    exact hal.2.2.1
  have hret : ∀ v, EpiAt c lr t s (leave c).prog.length v →
      (Pac.retState c.cfg ra v).regs.SP.toBitVec = t.regs.SP.toBitVec := fun v hv => by
    rw [Pac.retState_sp]; exact (hv.atRet hs).1.1
  have hr1 : 1 ≤ (retProg c.cfg.pacRet).length := by
    cases c.cfg.pacRet with
    | none => decide
    | some x => cases x <;> decide
  suffices H : ∀ {tr u}, VerifiedAsm.Reach machine Rs W.toExecutable
      (Returned ra t.regs.SP.toBitVec) ⟨s, W.toExecutable.addrOf i⟩ tr u →
      (tr.length ≤ (leave c).prog.length ∧ u.pc = W.toExecutable.addrOf (i + tr.length) ∧
        SpAligned u.data ∧ EpiAt c lr t s tr.length u.data) ∨
      ∃ v, EpiAt c lr t s (leave c).prog.length v ∧ SpAligned v ∧
        ∃ n, 0 < n ∧ n ≤ (retProg c.cfg.pacRet).length ∧
          u = retChain c.cfg ra W.toExecutable (i + (leave c).prog.length) v n by
    rcases H hr with h | ⟨v, hv, hal, n, hn0, hnr, rfl⟩
    · exact .inl h
    · refine .inr ⟨v, hv, hal, by simp [retChain, Nat.pos_iff_ne_zero.1 hn0], ?_⟩
      rcases Nat.lt_or_eq_of_le hnr with hlt | heq
      · refine .inl ⟨?_, ?_⟩
        · cases hp : c.cfg.pacRet with
          | none => rw [hp] at hlt; simp [retProg] at hlt; omega
          | some x =>
            cases x with
            | adjacent => rfl
            | combined => rw [hp] at hlt; simp [retProg] at hlt; omega
        · have hn1 : n = 1 := by
            have : (retProg c.cfg.pacRet).length ≤ 2 := by
              cases c.cfg.pacRet with
              | none => decide
              | some x => cases x <;> decide
            omega
          subst hn1
          simp [retChain, hlt]
      · subst heq
        rw [retChain_end]
        exact .inr ⟨rfl, hret v hv⟩
  intro tr u hr
  induction hr with
  | refl => exact .inl ⟨Nat.zero_le _, rfl, h0.1, h0.2.1⟩
  | @step tr st st' ls hr' hns hres ih =>
    simp only [List.length_append, List.length_singleton]
    rcases ih with ⟨hle, hpc, -, hat⟩ | ⟨v, hv, hal, n, hn0, hnr, rfl⟩
    · rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · have := h.reach_le h0 (hr'.step hns hres) (by simp; omega)
        simp only [List.length_append, List.length_singleton] at this
        exact .inl ⟨by omega, this.1, this.2.1, this.2.2.1⟩
      · rw [heq] at hpc hat
        have hst : st = retChain c.cfg ra W.toExecutable (i + (leave c).prog.length) st.data 0 := by
          rw [retChain_zero, ← hpc]
        rw [hst] at hres
        have hst' := step_next (M := machine) (hchain _ hat 0 (by omega)) hres
        exact .inr ⟨st.data, hat, (hat.atRet hs).2, 1, Nat.one_pos, hr1, hst'⟩
    · rcases Nat.lt_or_eq_of_le hnr with hlt | heq
      · have hst' := step_next (M := machine) (hchain _ hv n hlt) hres
        exact .inr ⟨v, hv, hal, n + 1, by omega, hlt, hst'⟩
      · subst heq
        rw [retChain_end] at hns
        exact absurd ⟨rfl, hret v hv⟩ hns

end AArch64Asm.Frame
