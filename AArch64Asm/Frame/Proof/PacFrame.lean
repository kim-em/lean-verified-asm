/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.PacDyn

/-!
# The prologue and the epilogues as segments of the PAC check

Milestone 21, step 21.10b. The frame code around the body is straight code, traced exactly:
* **the signing** (`signSeg_ok`): `paciasp` at the entry state;
* **the prologue** (`straightSeg_body`), whose states follow the frame's tracked depth and CFA
  (`run_rest`: `sp` the depth, `x29` the CFA's offset once it is `x29`-based, `sp` unknown after
  the realignment), the record's push making its `x30` cell the save cell, and the saves missing
  it; its probe loop is a segment of its own (`Gen.loopSeg_ok`), whose exit `counted` moves `sp`
  as the loop's step does. It ends in the body's states (`head_body`), and the canary store keeps
  them;
* **an epilogue** (`leave_exit`): from the body's states, its steps bring `sp` back to the entry
  and reload the signed `x30` from the save cell (or keep it, without a record), so the return
  (`retSeg_ok`) authenticates at the entry `sp` with `x30` signed with key A.
-/

@[expose] public section

open VerifiedAsm
open Kraken.AArch64

namespace AArch64Asm.Pac.Gen

open Frame

/-! ## Straight frame code -/

/-- A directive of straight frame code: an instruction that neither signs, authenticates,
branches nor is an `adrp`. -/
def strB : Directive → Bool
  | .instr x => !isSign x && (authKey x).isNone && !isBranchy x && !isAdrp x
  | _ => false

theorem strB_spec {d : Directive} (h : strB d = true) :
    ∃ x, d = .instr x ∧ isSign x = false ∧ authKey x = none ∧ isBranchy x = false ∧
      isAdrp x = false := by
  cases d with
  | instr x =>
    simp only [strB, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
    exact ⟨x, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  | _ => simp [strB] at h

theorem next_inv {σ : St} {x : Instr} (hc : σ.copy = none) (hl : σ.lr ≠ .authed)
    (ha : authKey x = none) : (next σ x).copy = none ∧ (next σ x).lr ≠ .authed := by
  refine ⟨copyAfter_none hc hl, ?_⟩
  simp only [next]
  split
  · unfold lrAfter
    split
    · simp
    · simp [authKey] at ha
    · split
      · split
        · split <;> simp
        · simp
      · split
        · rename_i hcp; rw [hc] at hcp; cases hcp
        · simp
  · exact hl

theorem next_ph' {σ : St} {x : Instr} (hs : isSign x = false) (ha : authKey x = none) :
    (next σ x).ph = σ.ph := phaseAfter_of hs ha _

/-- Straight frame code keeps the phase, and no copy with `x30` not authenticated. -/
theorem run_strB {D : List Directive} (hD : ∀ d ∈ D, strB d = true) :
    ∀ σ : St, σ.copy = none → σ.lr ≠ .authed →
      (run σ D).ph = σ.ph ∧ (run σ D).copy = none ∧ (run σ D).lr ≠ .authed := by
  induction D with
  | nil => intro σ hc hl; exact ⟨rfl, hc, hl⟩
  | cons d D ih =>
    intro σ hc hl
    obtain ⟨x, rfl, hs, ha, -, -⟩ := strB_spec (hD d (by simp))
    have h1 := next_inv hc hl ha
    obtain ⟨e1, e2, e3⟩ := ih (fun e he => hD e (by simp [he])) (next σ x) h1.1 h1.2
    exact ⟨by rw [run_cons]; exact e1.trans (next_ph' hs ha), e2, e3⟩

/-- **Straight frame code** as a segment, from states of the body's phase. -/
theorem straightSeg_body {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop}
    {off : Nat} {P : St → Prop} {D : List Directive} {Tn : St → Prop}
    (hD : ∀ d ∈ D, strB d = true)
    (hadrp : ∀ i x, D[i]? = some (Kraken.Directive.instr x) → adrpPaired ds (off + i) x = true)
    (hP : ∀ σ, P σ → σ.ph = some .body ∧ σ.copy = none ∧ σ.lr ≠ .authed)
    (hTn : D ≠ [] → ∀ σ, P σ → Tn (run σ D)) :
    SegOk cx ds L off ⟨D, straightT P D⟩ Tn := by
  have hx : ∀ (i : Nat) (x : Instr), D[i]? = some (Kraken.Directive.instr x) → isSign x = false ∧ authKey x = none ∧
      isBranchy x = false := by
    intro i x h
    obtain ⟨y, hy, h1, h2, h3, -⟩ := strB_spec (hD _ (List.mem_of_getElem? h))
    cases hy; exact ⟨h1, h2, h3⟩
  refine straightSeg_ok (fun i hi => ?_) hadrp (fun i x h => .inl (kind_plain (hx i x h).2.2))
    (fun i x h σ hσ => ?_)
  · obtain ⟨y, hy, -⟩ := strB_spec (hD _ (List.getElem_mem hi)); exact ⟨y, hy⟩
  · obtain ⟨h1, h2, h3⟩ := hx i x h
    have hk := kind_plain (cx := cx) (here := hereOf ds) (ds := ds) (j := off + i) h3
    obtain ⟨hph, -⟩ := run_strB (fun d hd => hD d (List.mem_of_mem_take hd)) σ (hP σ hσ).2.1
      (hP σ hσ).2.2
    refine ⟨⟨(fun h => by rw [h1] at h; cases h), fun k h => by rw [h2] at h; cases h⟩,
      fun ha => ?_, (fun r h => by rw [hk] at h; cases h), (fun k h => by rw [hk] at h; cases h),
      fun _ _ => hTn (List.ne_nil_of_mem (List.mem_of_getElem? h)) σ hσ⟩
    rw [authed_body (hph.trans (hP σ hσ).1)] at ha; cases ha

/-- **The signing** as a segment: `paciasp` at the entry state. -/
theorem signSeg_ok {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop}
    {off : Nat} {Tn : St → Prop}
    (hTn : Tn { St.entry with lr := .signed .A, ph := some .body }) :
    SegOk cx ds L off ⟨[paciaspInstr], straightT (· = St.entry) [paciaspInstr]⟩ Tn := by
  refine straightSeg_ok (fun i hi => ⟨_, by simp at hi; subst hi; rfl⟩)
    (fun i x h => by
      simp only [List.getElem?_singleton] at h
      split at h
      · cases h; exact adrpPaired_of rfl
      · cases h)
    (fun i x h => .inl (by
      simp only [List.getElem?_singleton] at h
      split at h
      · cases h; exact kind_plain rfl
      · cases h))
    (fun i x h σ hσ => ?_)
  simp only [List.getElem?_singleton] at h
  split at h
  · rename_i hi; subst hi; cases h; subst hσ
    have hk := kind_plain (cx := cx) (here := hereOf ds) (ds := ds) (j := off + 0)
      (i := ⟨.W64, .PACISP .A⟩) rfl
    refine ⟨⟨fun _ => rfl, fun k h => by cases h⟩, (fun h => by cases h),
      (fun r h => by rw [hk] at h; cases h), (fun k h => by rw [hk] at h; cases h), fun _ _ => ?_⟩
    simp only [run_cons, run_nil]
    rw [nextD_paciasp (show NoCopy St.entry from rfl)]
    exact hTn
  · cases h

/-! ## The return -/

/-- The state an epilogue's return needs: `x30` signed with key A, `sp` the entry's, no copy, in
the body's phase. -/
structure ExitOk (σ : St) : Prop where
  lr : σ.lr = .signed .A
  sp : σ.sp = some 0
  copy : σ.copy = none
  ph : σ.ph = some .body

/-- **The return** as a segment: `autiasp; ret` or `retaa`, from `ExitOk` states. -/
theorem retSeg_ok {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop}
    {off : Nat} {pr : PacRet} {Tn : St → Prop} :
    SegOk cx ds L off ⟨retProg (some pr), straightT ExitOk (retProg (some pr))⟩ Tn := by
  cases pr with
  | adjacent =>
    refine straightSeg_ok (fun i hi => ?_) (fun i x h => ?_) (fun i x h => ?_)
      (fun i x h σ hσ => ?_)
    · simp only [retProg, List.length_cons, List.length_nil] at hi
      match i, hi with
      | 0, _ => exact ⟨_, rfl⟩
      | 1, _ => exact ⟨_, rfl⟩
    · simp only [retProg] at h
      match i, h with
      | 0, h => cases h; exact adrpPaired_of rfl
      | 1, h => cases h; exact adrpPaired_of rfl
    · simp only [retProg] at h
      match i, h with
      | 0, h => cases h; exact .inl (kind_plain rfl)
      | 1, h => cases h; exact .inr (.inl ⟨some .X30, rfl⟩)
    · simp only [retProg] at h
      match i, h with
      | 0, h =>
        cases h
        have hk := kind_plain (cx := cx) (here := hereOf ds) (ds := ds) (j := off + 0)
          (i := ⟨.W64, .AUTISP .A⟩) rfl
        simp only [List.take_zero, run_nil]
        refine ⟨⟨(fun h => by cases h), fun k h => ?_⟩, fun h => ?_,
          (fun r h => by rw [hk] at h; cases h), (fun k h => by rw [hk] at h; cases h),
          fun _ h => by simp [retProg] at h⟩
        · cases h; simp [AuthOk, hσ.lr, hσ.sp]
        · rw [authed_body hσ.ph] at h; cases h
      | 1, h =>
        cases h
        have hrun : run σ ((retProg (some .adjacent)).take 1) =
            { σ with lr := .authed, ph := some .post } := by
          simp only [retProg, List.take_succ_cons, List.take_zero, run_cons, run_nil]
          exact nextD_autiasp hσ.copy
        rw [hrun]
        refine ⟨⟨(fun h => by cases h), fun k h => by cases h⟩,
          (fun _ => by simp [windowOk, isExitI]), fun r h => ?_, (fun k h => by simp [kind] at h),
          fun h => by simp [kind] at h⟩
        simp only [kind] at h; cases h
        simp [RetOk, xz]
  | combined =>
    refine straightSeg_ok (fun i hi => ?_) (fun i x h => ?_) (fun i x h => ?_)
      (fun i x h σ hσ => ?_)
    · simp only [retProg, List.length_cons, List.length_nil] at hi
      match i, hi with
      | 0, _ => exact ⟨_, rfl⟩
    · simp only [retProg] at h
      match i, h with
      | 0, h => cases h; exact adrpPaired_of rfl
    · simp only [retProg] at h
      match i, h with
      | 0, h => cases h; exact .inr (.inr ⟨.A, rfl⟩)
    · simp only [retProg] at h
      match i, h with
      | 0, h =>
        cases h
        simp only [List.take_zero, run_nil]
        refine ⟨⟨(fun h => by cases h), fun k h => by cases h⟩, fun h => ?_,
          (fun r h => by simp [kind] at h), fun k h => ?_, fun h => by simp [kind] at h⟩
        · rw [authed_body hσ.ph] at h; cases h
        · simp only [kind] at h; cases h
          simp [AuthOk, hσ.lr, hσ.sp]

/-! ## The prologue's steps -/

/-- The realignment step. -/
def isRe : Step → Bool
  | .realign .. => true
  | _ => false

/-- `E − sp` as the trace knows it from the tracked state: the depth, unknown once realigned. -/
def spOf (re : Bool) (t : Track) : Option Int := if re then none else some (t.depth : Int)

/-- The prologue's steps after the first that the trace follows: `sub sp`, `setFp`, a probe and
the realignment. -/
inductive Rest : Step → Prop
  | down {n : Nat} : n < 2 ^ 62 → Rest (.down n)
  | setFp : Rest .setFp
  | probe : Rest .probe
  | realign (a : Adjust) (k : Nat) : Rest (.realign a k)

theorem fpRel_down (n : Nat) (t : Track) : fpRel ((Step.down n).apply t) = fpRel t := by
  simp only [fpRel, Step.apply]
  by_cases h1 : t.cfa.reg = dwarfSp <;> by_cases h2 : t.cfa.reg = dwarfFp <;>
    simp_all [dwarfSp, dwarfFp]

theorem fpRel_loop (q : Nat) (t : Track) : fpRel ((Step.probeLoop q).apply t) = fpRel t := by
  simp only [fpRel, Step.apply]
  by_cases h1 : t.cfa.reg = dwarfSp <;> by_cases h2 : t.cfa.reg = dwarfFp <;>
    simp_all [dwarfSp, dwarfFp]

theorem st_eta (σ : St) : { σ with sp := σ.sp, fp := σ.fp, c16 := σ.c16 } = σ := rfl

/-- **The steps the trace follows** move its `sp` and `x29` as they move the tracked depth and
CFA, `sp` unknown from the realignment on (`setFp` comes only first, before it). -/
theorem run_rest (lbl : Kraken.Label) : ∀ (l : List Step) (re : Bool) (t : Track) (σ : St),
    (∀ s ∈ l, Rest s) → .setFp ∉ l.tail → (l.head? = some .setFp → re = false) →
    NoCopy σ → σ.lr ≠ .authed → σ.sp = spOf re t → σ.fp = fpRel t →
    ∃ c, run σ (l.flatMap (stepProg lbl)) =
      { σ with sp := spOf (re || l.any isRe) (Step.run l t), fp := fpRel (Step.run l t), c16 := c }
  | [], re, t, σ, _, _, _, _, _, hs, hf => ⟨σ.c16, by
      obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
      simp only at hs hf; subst hs hf; simp⟩
  | s :: l, re, t, σ, hl, hft, hfh, hc, hla, hs, hf => by
    have hl' : ∀ x ∈ l, Rest x := fun x hx => hl x (by simp [hx])
    simp only [List.tail_cons] at hft
    have hft' : .setFp ∉ l.tail := fun h => hft (List.mem_of_mem_tail h)
    have hfh' : ∀ re', l.head? = some .setFp → re' = false := fun _ h =>
      absurd (List.mem_of_mem_head? h) hft
    simp only [List.flatMap_cons, run_append, Step.run_cons, List.any_cons]
    cases hl s (by simp) with
    | @down n hn =>
      obtain ⟨c, hc'⟩ := run_down hc hn lbl
      rw [hc']
      obtain ⟨c', h'⟩ := run_rest lbl l re ((Step.down n).apply t)
        { σ with sp := σ.sp.map (· + n), c16 := c } hl' hft' (hfh' re) hc hla
        (by simp only [hs, spOf, Step.apply]; split <;> simp)
        (by simp only [hf, fpRel_down])
      exact ⟨c', by rw [h']; simp [isRe]⟩
    | setFp =>
      have hre := hfh rfl
      subst hre
      have h1 := nextD_setFp hc
      simp only [stepProg, run_cons, run_nil, h1]
      obtain ⟨c', h'⟩ := run_rest lbl l false (Step.setFp.apply t) { σ with fp := σ.sp } hl' hft'
        (hfh' false) hc hla (by simp [hs, spOf, Step.apply]) (by simp [hs, fpRel, Step.apply, spOf])
      exact ⟨c', by rw [h']; simp [isRe]⟩
    | probe =>
      simp only [stepProg, run_cons, run_nil, nextD_probe]
      obtain ⟨c', h'⟩ := run_rest lbl l re (Step.probe.apply t) σ hl' hft' (hfh' re) hc hla
        (by simp [hs, Step.apply]) (by simp [hf, Step.apply])
      exact ⟨c', by rw [h']; simp [isRe]⟩
    | realign a k =>
      obtain ⟨c, hc'⟩ := run_realign hc hla a k
      simp only [stepProg]
      rw [hc']
      obtain ⟨c', h'⟩ := run_rest lbl l true ((Step.realign a k).apply t)
        { σ with sp := none, c16 := c } hl' hft' (hfh' true) hc hla (by simp [spOf])
        (by simp [hf, Step.apply])
      exact ⟨c', by rw [h']; simp [isRe]⟩

/-! ## The prologue's form -/

/-- The probe loop's step, if any. -/
def loopSteps : Option Nat → List Step
  | none => []
  | some q => [.probeLoop q]

/-- **The prologue as the trace reads it**: a first step (the record's push at `storeDepth`, or
without a record `sub sp`, by `storeDepth` unless there is nothing to save), then `setFp` or
nothing, the probe loop or nothing, and steps the trace follows. -/
structure ProForm (cfg : FrameConfig) (first : Step) (r₁ : List Step) (lp : Option Nat)
    (r₂ : List Step) : Prop where
  eq : cfg.prologue = first :: (r₁ ++ loopSteps lp ++ r₂)
  first : (first = .pushRecord cfg.storeDepth ∧ cfg.record = true) ∨
    (cfg.record = false ∧ Rest first ∧ first.Descends ∧ (first = .down cfg.storeDepth ∨ cfg.P = 0))
  r₁ : r₁ = [] ∨ r₁ = [.setFp]
  rest : ∀ s ∈ r₂, Rest s
  nofp : .setFp ∉ r₂
  loop : ∀ q, lp = some q → 1 ≤ q ∧ q < 2 ^ 62
  re : r₂.any isRe = true ↔ cfg.shape = .realigned

theorem amount_le_total : ∀ {l : List Step} {s : Step}, s ∈ l → s.amount ≤ Step.total l
  | x :: l, s, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := amount_le_total h; simp; omega

theorem rest_of {l : List Step} (hl : ∀ s ∈ l, s.Descends) (hn : ∀ s ∈ l, s.isLoop = false)
    (ht : Step.total l < 2 ^ 62) : ∀ s ∈ l, Rest s := by
  intro s hs
  have h1 := hl s hs; have h2 := hn s hs; have h3 := amount_le_total hs
  cases s with
  | down n => exact .down (by simp [Step.amount] at h3; omega)
  | probe => exact .probe
  | probeLoop q => cases h2
  | _ => exact h1.elim

theorem nofp_of {l : List Step} (hl : ∀ s ∈ l, s.Descends) : .setFp ∉ l := fun h => hl _ h

theorem nore_of {l : List Step} (hl : ∀ s ∈ l, s.Descends) : l.any isRe = false := by
  rw [List.any_eq_false]
  intro s hs
  have := hl s hs
  cases s <;> simp only [isRe] <;> first | decide | exact this.elim

/-- A probed descent: without its loop, or the loop then steps the trace follows. -/
theorem probedDescent_form {d : Nat} (hd : d < 2 ^ 62) :
    ((∀ s ∈ probedDescent d, Rest s) ∧ (∀ s ∈ probedDescent d, s.Descends)) ∨
      ∃ q tl, probedDescent d = .probeLoop q :: tl ∧ (1 ≤ q ∧ q < 2 ^ 62) ∧ (∀ s ∈ tl, Rest s) ∧
        (∀ s ∈ tl, s.Descends) := by
  have hD := probedDescent_descends d
  have hT := probedDescent_total d
  by_cases hl : d < loopMin
  · exact .inl ⟨rest_of hD (probedDescent_noLoop hl) (by omega), hD⟩
  · refine .inr ⟨d / probeInterval,
      if d % probeInterval = 0 then [] else [.down (d % probeInterval), .probe],
      by simp [probedDescent, hl], ?_, ?_, ?_⟩
    · simp only [loopMin, probeInterval] at hl ⊢; omega
    · intro s hs
      have hs' : s ∈ probedDescent d := by simp [probedDescent, hl, hs]
      have h3 := amount_le_total hs'
      split at hs
      · simp at hs
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
        rcases hs with rfl | rfl
        · exact .down (by simp [Step.amount] at h3; omega)
        · exact .probe
    · intro s hs; exact hD s (by simp [probedDescent, hl, hs])

theorem descentSteps_form {d : Nat} (hd : d < 2 ^ 62) :
    ((∀ s ∈ descentSteps d, Rest s) ∧ (∀ s ∈ descentSteps d, s.Descends)) ∨
      ∃ q tl, descentSteps d = .probeLoop q :: tl ∧ (1 ≤ q ∧ q < 2 ^ 62) ∧ (∀ s ∈ tl, Rest s) ∧
        (∀ s ∈ tl, s.Descends) := by
  by_cases h : d < probeMin
  · have he : descentSteps d = (Adjust.of d).pieces.map .down := by simp [descentSteps, h]
    refine .inl ⟨rest_of (descentSteps_descends d) ?_ ?_, descentSteps_descends d⟩
    · intro s hs; rw [he] at hs; obtain ⟨n, -, rfl⟩ := List.mem_map.mp hs; rfl
    · rw [descentSteps_total]; exact hd
  · have he : descentSteps d = probedDescent d := by simp [descentSteps, h]
    rw [he]; exact probedDescent_form hd

theorem descentSteps_noLoop {d : Nat} (h : d < loopMin) :
    ∀ s ∈ descentSteps d, s.isLoop = false := by
  intro s hs
  unfold descentSteps at hs
  split at hs
  · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hs; rfl
  · exact probedDescent_noLoop h s hs

theorem rest_cons {s : Step} {l : List Step} (hs : Rest s) (hl : ∀ x ∈ l, Rest x) :
    ∀ x ∈ s :: l, Rest x := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx
  · exact hs
  · exact hl x hx

/-- **Every prologue has the trace's form**, but the empty shape's, which has no steps. -/
theorem prologue_form (cfg : FrameConfig) (hv : cfg.valid = true) :
    (cfg.prologue = [] ∧ cfg.shape = .empty) ∨ ∃ first r₁ lp r₂, ProForm cfg first r₁ lp r₂ := by
  have hN := cfg.valid_N hv
  have hNP : cfg.N = cfg.P + cfg.A_b := rfl
  have hfr := @FrameConfig.fp_record cfg
  have hb62 : cfg.A_b < 2 ^ 62 := by omega
  have hsd : cfg.shape ≠ .onePush → cfg.storeDepth = cfg.P := fun h => by
    simp [FrameConfig.storeDepth, h]
  have hpe : cfg.prologue = prologueOf cfg.shape cfg.fp cfg.dynamic cfg.P cfg.N cfg.A_b
      cfg.maxLog2Align (cfg.P - cfg.recordSize - cfg.Sv - cfg.G) := rfl
  cases hs : cfg.shape with
  | empty => exact .inl ⟨by rw [hpe, hs]; rfl, rfl⟩
  | noRecord =>
    right
    obtain ⟨hrec, hN0⟩ := cfg.shape_noRecord hs
    have hfp : cfg.fp = false := by
      cases h : cfg.fp
      · rfl
      · rw [hfr h] at hrec; cases hrec
    have hlm : cfg.A_b < loopMin := by
      refine Nat.lt_of_not_le fun h => ?_
      have := cfg.fp_spec.2 (.inr (.inr (.inr h)))
      rw [hfp] at this; cases this
    have hnl := descentSteps_noLoop hlm
    have hD := descentSteps_descends cfg.A_b
    have hR := rest_of hD hnl (by rw [descentSteps_total]; exact hb62)
    simp only [hs, prologueOf] at hpe
    by_cases hP : cfg.P = 0
    · simp only [hP, ↓reduceIte, List.nil_append] at hpe
      rcases he : descentSteps cfg.A_b with _ | ⟨f, tl⟩
      · have := descentSteps_total cfg.A_b
        rw [he] at this; simp at this; omega
      · rw [he] at hR hD
        refine ⟨f, [], none, tl, ⟨(by rw [hpe, he]; simp [loopSteps]), .inr ⟨hrec, hR f (by simp),
          hD f (by simp), .inr hP⟩, .inl rfl, fun x hx => hR x (by simp [hx]),
          nofp_of fun x hx => hD x (by simp [hx]), fun q h => (by cases h), ?_⟩⟩
        rw [nore_of fun x hx => hD x (by simp [hx])]; simp [hs]
    · simp only [hP, ↓reduceIte, List.cons_append] at hpe
      have hh : ∀ x ∈ headerProbe (cfg.P - cfg.recordSize - cfg.Sv - cfg.G) cfg.A_b,
          x = .probe := fun x hx => headerProbe_mem hx
      have hD' : ∀ x ∈ headerProbe (cfg.P - cfg.recordSize - cfg.Sv - cfg.G) cfg.A_b ++
          descentSteps cfg.A_b, x.Descends := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · rw [hh x hx]; trivial
        · exact hD x hx
      refine ⟨.down cfg.P, [], none, _, ⟨(by rw [hpe]; simp [loopSteps]), .inr ⟨hrec, .down (by
          have := cfg.P_le; omega), trivial, .inl (by rw [hsd (by rw [hs]; decide)])⟩, .inl rfl,
        fun x hx => ?_, nofp_of hD', fun q h => (by cases h), ?_⟩⟩
      · rcases List.mem_append.mp hx with hx | hx
        · rw [hh x hx]; exact .probe
        · exact hR x hx
      · rw [nore_of hD']; simp [hs]
  | onePush =>
    right
    have hrec := (cfg.shape_onePush hs).1
    simp only [hs, prologueOf] at hpe
    have hsd' : cfg.storeDepth = cfg.N := by simp [FrameConfig.storeDepth, hs]
    refine ⟨.pushRecord cfg.N, if cfg.fp then [.setFp] else [], none, [],
      ⟨(by rw [hpe]; simp [loopSteps]), .inl ⟨by rw [hsd'], hrec⟩, ?_, by simp, by simp,
        fun q h => (by cases h), by simp [hs]⟩⟩
    split
    · exact .inr rfl
    · exact .inl rfl
  | twoStep =>
    right
    have hrec := (cfg.shape_twoStep hs).1
    simp only [hs, prologueOf] at hpe
    have hsd' := hsd (by rw [hs]; decide)
    have hr₁ : (if cfg.fp = true then [Step.setFp] else []) = [] ∨
        (if cfg.fp = true then [Step.setFp] else []) = [.setFp] := by
      split
      · exact .inr rfl
      · exact .inl rfl
    have hform : ((∀ s ∈ bodyDescent cfg.dynamic cfg.A_b, Rest s) ∧
        (∀ s ∈ bodyDescent cfg.dynamic cfg.A_b, s.Descends)) ∨
        ∃ q tl, bodyDescent cfg.dynamic cfg.A_b = .probeLoop q :: tl ∧ (1 ≤ q ∧ q < 2 ^ 62) ∧
          (∀ s ∈ tl, Rest s) ∧ (∀ s ∈ tl, s.Descends) := by
      unfold bodyDescent
      split
      · exact probedDescent_form hb62
      · exact descentSteps_form hb62
    rcases hform with ⟨hR, hD⟩ | ⟨q, tl, he, hq, hR, hD⟩
    · refine ⟨.pushRecord cfg.P, _, none, bodyDescent cfg.dynamic cfg.A_b,
        ⟨(by rw [hpe]; simp [loopSteps]), .inl ⟨by rw [hsd'], hrec⟩, hr₁, hR, nofp_of hD,
          fun q h => (by cases h), ?_⟩⟩
      rw [nore_of hD]; simp [hs]
    · refine ⟨.pushRecord cfg.P, _, some q, tl,
        ⟨(by rw [hpe, he]; simp [loopSteps]), .inl ⟨by rw [hsd'], hrec⟩, hr₁, hR, nofp_of hD,
          fun q' h => (by cases h; exact hq), ?_⟩⟩
      rw [nore_of hD]; simp [hs]
  | realigned =>
    right
    have hrec := hfr (cfg.realign_fp (cfg.shape_realigned hs))
    simp only [hs, prologueOf] at hpe
    have hsd' := hsd (by rw [hs]; decide)
    split at hpe
    · rcases probedDescent_form hb62 with ⟨hR, hD⟩ | ⟨q, tl, he, hq, hR, hD⟩
      · refine ⟨.pushRecord cfg.P, [.setFp], none,
          probedDescent cfg.A_b ++ [.realign (Adjust.fromSp 0) cfg.maxLog2Align, .probe],
          ⟨(by rw [hpe]; simp [loopSteps]), .inl ⟨by rw [hsd'], hrec⟩, .inr rfl, fun x hx => ?_, ?_,
            fun q h => (by cases h), by simp [isRe, hs]⟩⟩
        · rcases List.mem_append.mp hx with hx | hx
          · exact hR x hx
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
            rcases hx with rfl | rfl
            · exact .realign _ _
            · exact .probe
        · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, not_or]
          exact ⟨nofp_of hD, by simp, by simp⟩
      · refine ⟨.pushRecord cfg.P, [.setFp], some q,
          tl ++ [.realign (Adjust.fromSp 0) cfg.maxLog2Align, .probe],
          ⟨(by rw [hpe, he]; simp [loopSteps]), .inl ⟨by rw [hsd'], hrec⟩, .inr rfl, fun x hx => ?_, ?_,
            fun q' h => (by cases h; exact hq), by simp [isRe, hs]⟩⟩
        · rcases List.mem_append.mp hx with hx | hx
          · exact hR x hx
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
            rcases hx with rfl | rfl
            · exact .realign _ _
            · exact .probe
        · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, not_or]
          exact ⟨nofp_of hD, by simp, by simp⟩
    · refine ⟨.pushRecord cfg.P, [.setFp], none,
        [.realign (Adjust.fromSp cfg.A_b) cfg.maxLog2Align, .probe],
        ⟨(by rw [hpe]; simp [loopSteps]), .inl ⟨by rw [hsd'], hrec⟩, .inr rfl, fun x hx => ?_, by simp,
          fun q h => (by cases h), by simp [isRe, hs]⟩⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · exact .realign _ _
      · exact .probe

/-! ## The prologue's run -/

/-- The state after the signing. -/
def σs : St := { St.entry with lr := .signed .A, ph := some .body }

/-- The save cell the record's push makes: `x30`'s cell, signed with key A. -/
def recSlot (cfg : FrameConfig) : Option (Int × PACKey) :=
  cfg.recordFromE.map fun r => ((r : Int) - 8, .A)

/-- A prologue state, `x16` holding `c`. -/
def headOf (cfg : FrameConfig) (re : Bool) (t : Track) (c : Option Nat) : St :=
  { σs with sp := spOf re t, fp := fpRel t, slot := recSlot cfg, c16 := c }

/-- **The prologue's states** after its first step: `sp` and `x29` as the tracked depth and CFA
say (`sp` unknown once realigned), the record's save cell, any `x16`. -/
def HeadSt (cfg : FrameConfig) (re : Bool) (t : Track) (σ : St) : Prop :=
  ∃ c, σ = headOf cfg re t c

theorem headSt_inv {cfg : FrameConfig} {re : Bool} {t : Track} {σ : St} (h : HeadSt cfg re t σ) :
    σ.ph = some .body ∧ σ.copy = none ∧ σ.lr ≠ .authed := by
  obtain ⟨c, rfl⟩ := h; exact ⟨rfl, rfl, by simp [headOf, σs]⟩

/-- The steps after the first keep the prologue's states (`run_rest`). -/
theorem headSt_rest {cfg : FrameConfig} (lbl : Kraken.Label) {l : List Step} {re : Bool}
    {t : Track} {σ : St} (h : HeadSt cfg re t σ) (hl : ∀ s ∈ l, Rest s) (hft : .setFp ∉ l.tail)
    (hfh : l.head? = some .setFp → re = false) :
    HeadSt cfg (re || l.any isRe) (Step.run l t) (run σ (l.flatMap (stepProg lbl))) := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨c', h'⟩ := run_rest lbl l re t (headOf cfg re t c) hl hft hfh rfl
    (by simp [headOf, σs]) rfl rfl
  exact ⟨c', by rw [h']; rfl⟩

/-- The state at the probe loop's head: the count `q` in `x16`. -/
def loopHead (cfg : FrameConfig) (t : Track) (q : Nat) : St :=
  { σs with sp := some (t.depth : Int), fp := fpRel t, slot := recSlot cfg, c16 := some q }

/-- The probe loop's count into `x16`. -/
theorem headSt_movInto {cfg : FrameConfig} {t : Track} {σ : St} (h : HeadSt cfg false t σ)
    {q : Nat} (hq : q < 2 ^ 62) : run σ (movInto .X16 q) = loopHead cfg t q := by
  obtain ⟨c, rfl⟩ := h
  rw [run_movInto (σ := headOf cfg false t c) rfl (by omega)]
  rfl

/-- **The probe loop's exit** is a prologue state, `q` pages further down. -/
theorem headSt_counted {cfg : FrameConfig} {t : Track} {q : Nat} (hq : 1 ≤ q) :
    HeadSt cfg false ((Step.probeLoop q).apply t) (counted (loopHead cfg t q)) := by
  refine ⟨some 0, ?_⟩
  simp only [loopHead, headOf, counted, hq, ↓reduceIte, spOf, Bool.false_eq_true, fpRel_loop]
  simp [Step.apply, probeInterval, Int.mul_comm]

theorem recordFromE_eq {cfg : FrameConfig} (h : cfg.record = true) :
    cfg.recordFromE = some cfg.storeDepth := by
  simp [FrameConfig.recordFromE, FrameConfig.storeDepth, h]

theorem recordFromE_none {cfg : FrameConfig} (h : cfg.record = false) :
    cfg.recordFromE = none := by
  simp [FrameConfig.recordFromE, h]

theorem argRegs_ne' (n : Nat) : Geometry.argRegs.getD n .X7 ≠ .X30 := by
  have hall : ∀ r ∈ Geometry.argRegs, r ≠ .X30 := by decide
  simp only [List.getD_eq_getElem?_getD]
  cases h : Geometry.argRegs[n]? with
  | none => decide
  | some r => exact hall r (List.mem_of_getElem? h)

/-- **The saves keep the prologue's state**: they miss the record's `x30` cell. -/
theorem run_saves {cfg : FrameConfig} {σ : St} (hc : NoCopy σ)
    (hd : σ.sp = some (cfg.storeDepth : Int)) (hs : σ.slot = recSlot cfg) :
    run σ ((geometry cfg).saveProg.prog ++ (geometry cfg).gpSaveProg.prog) = σ := by
  obtain ⟨hsv, hgp⟩ := cfg.save_offsets_ok
  have hP := cfg.P_ge
  obtain ⟨h1, h2, -⟩ := cfg.storeDepth_ge
  have hG := cfg.G_eq
  have hslot : ∀ s k, σ.slot = some (s, k) → (cfg.G : Int) + 8 ≤ s ∧
      (cfg.G + cfg.Sv : Int) + 8 ≤ s := by
    intro s k h
    rw [hs, recSlot] at h
    cases hr : cfg.record
    · rw [recordFromE_none hr] at h; cases h
    · rw [recordFromE_eq hr] at h
      simp only [Option.map] at h
      obtain ⟨rfl, -⟩ := h
      have hrs : cfg.recordSize = 16 := by simp [FrameConfig.recordSize, hr]
      omega
  rw [run_append]
  rw [Geometry.saveProg, run_storesProg hc (by simp; omega) (by simpa using hd)]
  · rw [Geometry.gpSaveProg, run_storesProg hc (by simp; omega) (by simpa using hd)]
    intro x hx
    simp only [Geometry.gpRegs, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [Geometry.gpCount, geometry_gpFromE] at hi
    have := hgp i (by omega)
    refine ⟨argRegs_ne' _, by simpa using this.1, fun s k h => ?_⟩
    have := (hslot s k h).1
    simp only [geometry_gpSlot, FrameConfig.gpSlot]; omega
  · intro x hx
    simp only [geometry_saveSlots, List.mem_map] at hx
    obtain ⟨⟨r, k⟩, hm, rfl⟩ := hx
    have := hsv _ hm
    refine ⟨(CalleeSaved.xreg_ne r).2.2, by simpa using this.2.2.1, fun s k' h => ?_⟩
    have hsl := (hslot s k' h).2
    obtain ⟨j, hj, hk⟩ := cfg.mem_saveSlots hm
    simp only at hk ⊢; subst hk
    omega

theorem saves_nil {cfg : FrameConfig} (hP : cfg.P = 0) :
    (geometry cfg).saveProg.prog ++ (geometry cfg).gpSaveProg.prog = [] := by
  have := cfg.P_ge
  have h1 := saveSlots_length' cfg
  have h2 := gpRegs_length' cfg
  have hs : (geometry cfg).saveSlots = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hg : (geometry cfg).gpRegs = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp only [Geometry.saveProg, Geometry.gpSaveProg, hs, hg, List.map_nil, storesProg_nil,
    List.append_nil]

/-- **The prologue's first step and the saves** reach a prologue state. -/
theorem head_first {cfg : FrameConfig} (hv : cfg.valid = true) {first : Step} {r₁ : List Step}
    {lp : Option Nat} {r₂ : List Step} (hf : ProForm cfg first r₁ lp r₂) (lbl : Kraken.Label) :
    HeadSt cfg false (first.apply .entry)
      (run σs (stepProg lbl first ++ ((geometry cfg).saveProg.prog ++
        (geometry cfg).gpSaveProg.prog))) := by
  have hN := cfg.valid_N hv
  obtain ⟨h1, h2, -⟩ := cfg.storeDepth_ge
  rw [run_append]
  rcases hf.first with ⟨rfl, hrec⟩ | ⟨hrec, hR, hD, hf'⟩
  · simp only [stepProg, pushProg, run_cons, run_nil]
    rw [nextD_push (σ := σs) (d := 0) rfl (by omega) rfl rfl]
    rw [run_saves (cfg := cfg)
      (σ := { σs with
              sp := some (0 + (cfg.storeDepth : Int))
              slot := some (0 + (cfg.storeDepth : Int) - 8, .A) }) rfl (by simp)
      (by simp [recSlot, recordFromE_eq hrec])]
    refine ⟨none, ?_⟩
    simp [headOf, σs, St.entry, spOf, fpRel, Step.apply, Track.entry, recSlot,
      recordFromE_eq hrec, dwarfSp_ne_fp]
  · have hslot : recSlot cfg = none := by simp [recSlot, recordFromE_none hrec]
    cases hR with
    | @down n hn =>
      obtain ⟨c, hc⟩ := run_down (σ := σs) rfl hn lbl
      rw [hc]
      have hst : HeadSt cfg false ((Step.down n).apply .entry)
          { σs with sp := σs.sp.map (· + n), c16 := c } :=
        ⟨c, by simp [headOf, σs, St.entry, spOf, fpRel, Step.apply, Track.entry, hslot,
          dwarfSp_ne_fp]⟩
      rcases hf' with he | hP
      · cases he
        rw [run_saves (cfg := cfg)
          (σ := { σs with
                  sp := σs.sp.map (· + cfg.storeDepth)
                  c16 := c }) rfl (by simp [σs, St.entry]) (by simp [σs, St.entry, hslot])]
        exact hst
      · rw [saves_nil hP]; exact hst
    | probe =>
      rcases hf' with he | hP
      · cases he
      · rw [saves_nil hP]
        simp only [stepProg, run_cons, run_nil, nextD_probe]
        exact ⟨none, by simp [headOf, σs, St.entry, spOf, fpRel, Step.apply, Track.entry, hslot,
          dwarfSp_ne_fp]⟩
    | setFp => exact hD.elim
    | realign a k => exact hD.elim

/-- **The body's states from the prologue's last**: the tracked state is `bodyTrack`. -/
theorem head_body {cfg : FrameConfig} (hne : cfg.shape ≠ .empty)
    {re : Bool} (hre : re = true ↔ cfg.shape = .realigned) {σ : St}
    (h : HeadSt cfg re cfg.bodyTrack σ) : Body (geometry cfg) σ := by
  obtain ⟨c, rfl⟩ := h
  have hfr := @FrameConfig.fp_record cfg
  unfold headOf
  refine ⟨?_, ?_, .inl rfl, rfl, rfl, rfl⟩
  · simp only [SpOk, geometry_dynamic, geometry_shape, geometry_N]
    by_cases hr : cfg.shape = .realigned
    · have : re = true := hre.2 hr
      simp [spOf, this, hr]
    · have : re = false := by cases re <;> simp_all
      have hd : cfg.bodyTrack.depth = cfg.N := by
        rw [cfg.bodyTrack_spec]
        cases hs : cfg.shape <;> simp_all
      simp only [spOf, this, Bool.false_eq_true, ↓reduceIte, hd, hr]
      split <;> simp
  · simp only [geometry_fpToCfa, FrameConfig.fpToCfa, fpRel]
    rw [cfg.bodyTrack_spec]
    cases hs : cfg.shape
    · exact absurd hs hne
    · have hrec := (cfg.shape_noRecord hs).1
      have : cfg.fp = false := by
        cases h : cfg.fp
        · rfl
        · rw [hfr h] at hrec; cases hrec
      simp [this, dwarfSp_ne_fp]
    · have hrec := (cfg.shape_onePush hs).1
      cases h : cfg.fp <;> simp [FrameConfig.recordFromE, hrec, hs, dwarfSp_ne_fp]
    · have hrec := (cfg.shape_twoStep hs).1
      cases h : cfg.fp <;> simp [FrameConfig.recordFromE, hrec, hs, dwarfSp_ne_fp]
    · have h := cfg.realign_fp (cfg.shape_realigned hs)
      simp [h, FrameConfig.recordFromE, hfr h, hs]

/-! ## The frame code is straight -/

theorem strB_movInto (r : XReg) (n : Nat) : ∀ d ∈ movInto r n, strB d = true := by
  intro d hd
  unfold movInto at hd
  split at hd
  · cases hd
  · simp only [List.mem_cons, List.mem_map] at hd
    rcases hd with rfl | ⟨_, _, rfl⟩ <;> rfl

theorem strB_subSp (a : Adjust) : ∀ d ∈ subSp a, strB d = true := by
  intro d hd
  cases a with
  | none => cases hd
  | imm n => simp only [subSp, List.mem_singleton] at hd; subst hd; rfl
  | shifted hi lo =>
    simp only [subSp, List.mem_cons] at hd
    rcases hd with rfl | hd
    · rfl
    · split at hd
      · cases hd
      · simp only [List.mem_singleton] at hd; subst hd; rfl
  | reg n =>
    simp only [subSp, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact strB_movInto _ _ d hd
    · rfl

theorem strB_addSp (a : Adjust) : ∀ d ∈ addSp a, strB d = true := by
  intro d hd
  cases a with
  | none => cases hd
  | imm n => simp only [addSp, List.mem_singleton] at hd; subst hd; rfl
  | shifted hi lo =>
    simp only [addSp, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · split at hd
      · cases hd
      · simp only [List.mem_singleton] at hd; subst hd; rfl
    · rfl
  | reg n =>
    simp only [addSp, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact strB_movInto _ _ d hd
    · rfl

theorem strB_realign (a : Adjust) (k : Nat) : ∀ d ∈ realignProg a k, strB d = true := by
  intro d hd
  simp only [realignProg, List.mem_append, List.mem_singleton] at hd
  rcases hd with hd | rfl
  · split at hd
    · simp only [List.mem_singleton] at hd; subst hd; rfl
    · simp only [List.mem_singleton] at hd; subst hd; rfl
    · simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · rfl
      · split at hd
        · cases hd
        · simp only [List.mem_singleton] at hd; subst hd; rfl
    · simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact strB_movInto _ _ d hd
      · rfl
  · rfl

/-- Every step's code but the probe loop's is straight. -/
theorem strB_stepProg (lbl : Kraken.Label) {s : Step} (h : s.isLoop = false) :
    ∀ d ∈ stepProg lbl s, strB d = true := by
  intro d hd
  cases s with
  | pushRecord n => simp only [stepProg, pushProg, List.mem_singleton] at hd; subst hd; rfl
  | down n => exact strB_subSp _ d hd
  | setFp => simp only [stepProg, List.mem_singleton] at hd; subst hd; rfl
  | realign a k => exact strB_realign a k d hd
  | probe => simp only [stepProg, List.mem_singleton] at hd; subst hd; rfl
  | probeLoop q => cases h
  | fromFp => simp only [stepProg, List.mem_singleton] at hd; subst hd; rfl
  | up n => exact strB_addSp _ d hd
  | popRecord n => simp only [stepProg, popProg, List.mem_singleton] at hd; subst hd; rfl

theorem strB_flatMap (lbl : Kraken.Label) {l : List Step} (h : ∀ s ∈ l, s.isLoop = false) :
    ∀ d ∈ l.flatMap (stepProg lbl), strB d = true := by
  intro d hd
  obtain ⟨s, hs, hd⟩ := List.mem_flatMap.mp hd
  exact strB_stepProg lbl (h s hs) d hd

theorem strB_stores (depth : Nat) :
    ∀ regs : List (XReg × Nat × List CfiDirective), ∀ d ∈ (storesProg depth regs).prog,
      strB d = true
  | [] => by simp [storesProg_nil]
  | [x] => by simp only [storesProg_one, List.mem_singleton]; rintro d rfl; rfl
  | x :: y :: rest => by
    rw [storesProg_cons₂]
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · rfl
    · exact strB_stores depth rest d hd

theorem strB_reloads (depth : Nat) :
    ∀ regs : List (XReg × Nat × List CfiDirective), ∀ d ∈ (reloadsProg depth regs).prog,
      strB d = true
  | [] => by simp [reloadsProg_nil]
  | [x] => by simp only [reloadsProg_one, List.mem_singleton]; rintro d rfl; rfl
  | x :: y :: rest => by
    rw [reloadsProg_cons₂]
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact strB_reloads depth rest d hd
    · simp only [List.mem_singleton] at hd; subst hd; rfl

theorem rest_noLoop {s : Step} (h : Rest s) : s.isLoop = false := by cases h <;> rfl

theorem pf_noLoop {cfg : FrameConfig} {first : Step} {r₁ : List Step} {lp : Option Nat}
    {r₂ : List Step} (hf : ProForm cfg first r₁ lp r₂) :
    first.isLoop = false ∧ (∀ s ∈ r₁, s.isLoop = false) ∧ ∀ s ∈ r₂, s.isLoop = false := by
  refine ⟨?_, ?_, fun s hs => rest_noLoop (hf.rest s hs)⟩
  · rcases hf.first with ⟨rfl, -⟩ | ⟨-, h, -⟩
    · rfl
    · exact rest_noLoop h
  · rcases hf.r₁ with rfl | rfl <;> simp [Step.isLoop]

theorem pf_ne {cfg : FrameConfig} {first : Step} {r₁ : List Step} {lp : Option Nat}
    {r₂ : List Step} (hf : ProForm cfg first r₁ lp r₂) : cfg.shape ≠ .empty := by
  intro hs
  have h := hf.eq
  rw [FrameConfig.prologue, hs] at h
  cases h

/-! ## The prologue as segments -/

/-- The prologue's code before its probe loop's head: the first step, the saves, the steps
before the loop and the count's `movz`/`movk`. -/
def headPre (cfg : FrameConfig) (lbl : Kraken.Label) (first : Step) (r₁ : List Step) (q : Nat) :
    List Directive :=
  stepProg lbl first ++ ((geometry cfg).saveProg.prog ++ ((geometry cfg).gpSaveProg.prog ++
    (r₁.flatMap (stepProg lbl) ++ movInto .X16 q)))

theorem enterProg_noLoop {cfg : FrameConfig} {first : Step} {r₁ r₂ : List Step}
    (hf : ProForm cfg first r₁ none r₂) (lbl : Kraken.Label) :
    (geometry cfg).enterProg lbl = stepProg lbl first ++ ((geometry cfg).saveProg.prog ++
      ((geometry cfg).gpSaveProg.prog ++ (r₁ ++ r₂).flatMap (stepProg lbl))) := by
  rw [Geometry.enterProg_eq, geometry_prologue, hf.eq]
  simp [loopSteps]

theorem enterProg_loop {cfg : FrameConfig} {first : Step} {r₁ r₂ : List Step} {q : Nat}
    (hf : ProForm cfg first r₁ (some q) r₂) (lbl : Kraken.Label) :
    (geometry cfg).enterProg lbl =
      headPre cfg lbl first r₁ q ++ (loopTail lbl ++ r₂.flatMap (stepProg lbl)) := by
  rw [Geometry.enterProg_eq, geometry_prologue, hf.eq]
  simp [loopSteps, headPre, stepProg, loopProg_eq]

/-- **The prologue without a probe loop** ends in the body's states. -/
theorem head_noLoop {cfg : FrameConfig} (hv : cfg.valid = true) {first : Step} {r₁ r₂ : List Step}
    (hf : ProForm cfg first r₁ none r₂) (lbl : Kraken.Label) :
    Body (geometry cfg) (run σs ((geometry cfg).enterProg lbl)) := by
  rw [enterProg_noLoop hf, ← List.append_assoc, ← List.append_assoc, run_append,
    List.append_assoc]
  have h1 := head_first hv hf lbl
  have hR : ∀ s ∈ r₁ ++ r₂, Rest s := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · rcases hf.r₁ with rfl | rfl
      · cases hs
      · simp only [List.mem_singleton] at hs; subst hs; exact .setFp
    · exact hf.rest s hs
  have hft : .setFp ∉ (r₁ ++ r₂).tail := by
    rcases hf.r₁ with rfl | rfl
    · exact fun h => hf.nofp (List.mem_of_mem_tail h)
    · exact hf.nofp
  have h2 := headSt_rest lbl h1 hR hft (fun _ => rfl)
  refine head_body (re := false || (r₁ ++ r₂).any isRe) (pf_ne hf) ?_ ?_
  · have : r₁.any isRe = false := by rcases hf.r₁ with rfl | rfl <;> rfl
    simp [List.any_append, this, hf.re]
  · have : cfg.bodyTrack = Step.run (r₁ ++ r₂) (first.apply .entry) := by
      rw [FrameConfig.bodyTrack, hf.eq]; simp [loopSteps]
    rw [this]; exact h2

/-- **The prologue up to its probe loop** reaches the loop's head state. -/
theorem head_pre {cfg : FrameConfig} (hv : cfg.valid = true) {first : Step} {r₁ r₂ : List Step}
    {q : Nat} (hf : ProForm cfg first r₁ (some q) r₂) (lbl : Kraken.Label) :
    run σs (headPre cfg lbl first r₁ q) =
      loopHead cfg (Step.run r₁ (first.apply .entry)) q := by
  have h1 := head_first hv hf lbl
  have hR : ∀ s ∈ r₁, Rest s := by
    rcases hf.r₁ with rfl | rfl
    · intro s hs; cases hs
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact .setFp
  have hft : .setFp ∉ r₁.tail := by rcases hf.r₁ with rfl | rfl <;> simp
  have h2 := headSt_rest lbl h1 hR hft (fun _ => rfl)
  have : r₁.any isRe = false := by rcases hf.r₁ with rfl | rfl <;> rfl
  rw [this] at h2
  simp only [headPre]
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, run_append, run_append,
    List.append_assoc]
  exact headSt_movInto h2 (hf.loop q rfl).2

/-- **The prologue after its probe loop** ends in the body's states. -/
theorem head_post {cfg : FrameConfig} {first : Step} {r₁ r₂ : List Step}
    {q : Nat} (hf : ProForm cfg first r₁ (some q) r₂) (lbl : Kraken.Label) :
    Body (geometry cfg) (run (counted (loopHead cfg (Step.run r₁ (first.apply .entry)) q))
      (r₂.flatMap (stepProg lbl))) := by
  have h1 := headSt_counted (cfg := cfg) (t := Step.run r₁ (first.apply .entry)) (hf.loop q rfl).1
  have h2 := headSt_rest lbl h1 hf.rest (fun h => hf.nofp (List.mem_of_mem_tail h))
    (fun _ => rfl)
  refine head_body (re := false || r₂.any isRe) (pf_ne hf) ?_ ?_
  · simp [hf.re]
  · have : cfg.bodyTrack = Step.run r₂ ((Step.probeLoop q).apply (Step.run r₁ (first.apply .entry))) := by
      rw [FrameConfig.bodyTrack, hf.eq]; simp [loopSteps, Step.run_append]
    rw [this]; exact h2

/-! ## The epilogue -/

theorem epilogue_noLoop (cfg : FrameConfig) : ∀ s ∈ cfg.epilogue, s.isLoop = false := by
  unfold FrameConfig.epilogue epilogueOf
  split
  all_goals (try split)
  all_goals simp [Step.isLoop]
  all_goals rintro s (⟨a, -, rfl⟩ | rfl) <;> rfl

theorem le_sum_nat : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ≤ l.sum
  | x :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := le_sum_nat h; simp; omega

/-- **The epilogue's reloads change nothing the trace follows.** -/
theorem leave_run {cfg : FrameConfig} {σ : St} (hc : σ.copy = none) (hl : σ.lr ≠ .authed) :
    run σ (geometry cfg).leaveProg =
      run σ (cfg.epilogue.flatMap (stepProg defaultProbeLabel)) := by
  have hreg : ∀ x ∈ (geometry cfg).saveSlots.map
      (fun (r, k) => (r.xreg, k, [CfiDirective.restore r.dwarf])), Plainreg x.1 := by
    intro x hx
    obtain ⟨⟨r, k⟩, -, rfl⟩ := List.mem_map.mp hx
    exact CalleeSaved.xreg_ne r
  rcases List.eq_nil_or_concat cfg.epilogue with he | ⟨init, last, he⟩
  · rw [Geometry.leaveProg_eq_nil (geometry cfg) (by simpa using he), he, Geometry.reloadProg,
      run_reloadsProg hc _ hreg]
    rfl
  · rw [List.concat_eq_append] at he
    rw [Geometry.leaveProg_eq_snoc (geometry cfg) (by simpa using he), he, List.flatMap_append, run_append,
      run_append, run_append, Geometry.reloadProg]
    have hnl := epilogue_noLoop cfg
    rw [he] at hnl
    have := run_strB (strB_flatMap defaultProbeLabel (fun s hs => hnl s (List.mem_append_left _ hs))) σ hc hl
    rw [run_reloadsProg this.2.1 _ hreg]
    simp

/-- The record's reload from `E − n` brings `sp` to the entry and `x30` from the save cell. -/
theorem pop_exit {σ : St} {n : Nat} (hc : σ.copy = none) (hn : n < 2 ^ 62)
    (hd : σ.sp = some (n : Int)) (hs : σ.slot = some ((n : Int) - 8, .A))
    (hph : σ.ph = some .body) :
    ExitOk (run σ (stepProg defaultProbeLabel (.popRecord n))) := by
  simp only [stepProg, popProg, run_cons, run_nil]
  rw [nextD_pop hc hn hd, hs]
  exact ⟨by simp, by simp, hc, hph⟩

theorem body_record {cfg : FrameConfig} {σ : St} (hb : Body (geometry cfg) σ)
    (hrec : cfg.record = true) : σ.slot = some ((cfg.storeDepth : Int) - 8, .A) := by
  rw [hb.slot, geometry_recordFromE, recordFromE_eq hrec]; rfl

theorem body_static {cfg : FrameConfig} {σ : St} (hb : Body (geometry cfg) σ)
    (hd : cfg.dynamic = false) (hr : cfg.shape ≠ .realigned) : σ.sp = some (cfg.N : Int) := by
  have := hb.sp
  simp only [SpOk, geometry_dynamic, hd, geometry_shape, hr, geometry_N] at this
  simpa using this

/-- **Every epilogue reaches the return's state** from the body's states. -/
theorem leave_exit {cfg : FrameConfig} (hv : cfg.valid = true) {σ : St}
    (hb : Body (geometry cfg) σ) : ExitOk (run σ (geometry cfg).leaveProg) := by
  have hN := cfg.valid_N hv
  have hNP : cfg.N = cfg.P + cfg.A_b := rfl
  have hPs := cfg.P_ge
  rw [leave_run hb.copy (by rcases hb.lr with h | ⟨-, h⟩ <;> rw [h] <;> simp)]
  have hdyn : cfg.dynamic = true → cfg.shape = .twoStep := fun h =>
    cfg.dynamic_shape h hv
  have hlr : cfg.record = false → σ.lr = .signed .A := fun hr => by
    rcases hb.lr with h | ⟨h, -⟩
    · exact h
    · rw [geometry_record] at h; rw [hr] at h; cases h
  have hsd : cfg.shape ≠ .onePush → cfg.storeDepth = cfg.P := fun h => by
    simp [FrameConfig.storeDepth, h]
  unfold FrameConfig.epilogue epilogueOf
  cases hs : cfg.shape with
  | empty =>
    show ExitOk σ
    have h0 := cfg.shape_empty hs
    have hrec : cfg.record = false := by
      cases h : cfg.record
      · rfl
      · have := cfg.record_P h; omega
    have hd : cfg.dynamic = false := by
      cases h : cfg.dynamic
      · rfl
      · rw [hdyn h] at hs; cases hs
    have hsp := body_static hb hd (by rw [hs]; decide)
    exact ⟨hlr hrec, by rw [hsp, h0]; rfl, hb.copy, hb.ph⟩
  | noRecord =>
    dsimp only
    have hrec := (cfg.shape_noRecord hs).1
    have hd : cfg.dynamic = false := by
      cases h : cfg.dynamic
      · rfl
      · rw [hdyn h] at hs; cases hs
    have hsp := body_static hb hd (by rw [hs]; decide)
    have he : (Adjust.of cfg.A_b).pieces.reverse.map Step.up ++
        (if cfg.P = 0 then [] else [Step.up cfg.P]) =
        ((Adjust.of cfg.A_b).pieces.reverse ++ (if cfg.P = 0 then [] else [cfg.P])).map .up := by
      split <;> simp
    have hsum : ((Adjust.of cfg.A_b).pieces.reverse ++
        (if cfg.P = 0 then [] else [cfg.P])).sum = cfg.N := by
      have := Adjust.pieces_sum cfg.A_b
      split <;> simp [this] <;> omega
    rw [he]
    obtain ⟨c, hc⟩ := run_ups defaultProbeLabel _ σ hb.copy (fun n hn => by
      have := le_sum_nat hn; rw [hsum] at this; omega)
    rw [hc, hsum]
    exact ⟨hlr hrec, by simp [hsp], hb.copy, hb.ph⟩
  | onePush =>
    dsimp only
    have hrec := (cfg.shape_onePush hs).1
    have hd : cfg.dynamic = false := by
      cases h : cfg.dynamic
      · rfl
      · rw [hdyn h] at hs; cases hs
    have hsp := body_static hb hd (by rw [hs]; decide)
    have hsl := body_record hb hrec
    have : cfg.storeDepth = cfg.N := by simp [FrameConfig.storeDepth, hs]
    rw [this] at hsl
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact pop_exit hb.copy (by omega) hsp hsl hb.ph
  | twoStep =>
    dsimp only
    have hrec := (cfg.shape_twoStep hs).1
    have hsl := body_record hb hrec
    rw [hsd (by rw [hs]; decide)] at hsl
    split
    · rename_i hd
      have hfp := cfg.dynamic_fp hd
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, run_append]
      simp only [stepProg, run_cons, run_nil, nextD_fromFp]
      refine pop_exit hb.copy (by omega) ?_ hsl hb.ph
      rw [hb.fp]
      simp [FrameConfig.fpToCfa, hfp, recordFromE_eq hrec, hsd (by rw [hs]; decide)]
    · rename_i hd
      have hsp := body_static hb (by simpa using hd) (by rw [hs]; decide)
      rw [List.flatMap_append, run_append]
      obtain ⟨c, hc⟩ := run_ups defaultProbeLabel (Adjust.of cfg.A_b).pieces.reverse σ hb.copy
        (fun n hn => by
          have := le_sum_nat hn; rw [List.sum_reverse_nat, Adjust.pieces_sum] at this; omega)
      rw [hc]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine pop_exit hb.copy (by omega) ?_ hsl hb.ph
      simp only [hsp, Option.map_some, List.sum_reverse_nat, Adjust.pieces_sum]
      congr 1; omega
  | realigned =>
    dsimp only
    have hfp := cfg.realign_fp (cfg.shape_realigned hs)
    have hrec := cfg.fp_record hfp
    have hsl := body_record hb hrec
    rw [hsd (by rw [hs]; decide)] at hsl
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, run_append]
    simp only [stepProg, run_cons, run_nil, nextD_fromFp]
    refine pop_exit hb.copy (by omega) ?_ hsl hb.ph
    rw [hb.fp]
    simp [FrameConfig.fpToCfa, hfp, recordFromE_eq hrec, hsd (by rw [hs]; decide)]

/-! ## The canary store -/

section
variable {cfg : FrameConfig}

/-- **The canary's store misses the record's `x30` cell**, in a frame without a dynamic area:
the canary is 8 bytes above the record's cell (`[sp, #co]` at the body's depth), or the store is
through `x16`, which the trace does not place. -/
theorem storeOk_canarySp (hpro : cfg.stackProtector = true) (hv : cfg.valid = true)
    (hnd : cfg.dynamic = false) :
    StoreOk (geometry cfg)
      ⟨.W64, .STR (xz .X17) (canaryMem (cfg.bodyBase + cfg.canaryOff))⟩ := by
  have hbb : cfg.bodyBase = 0 :=
    cfg.noOnePush_bodyBase (by simp [FrameConfig.noOnePush, hpro])
  have htop := cfg.canary_top hpro
  have hN := cfg.valid_N hv
  have hNP : cfg.N = cfg.P + cfg.A_b := rfl
  have hrec := cfg.protector_record hpro
  have hsh := cfg.protected_shape hpro
  intro st hst
  simp only [store, isX30, xz, Option.some.injEq] at hst
  subst hst
  intro b k ha d hb
  refine ⟨rfl, fun r hr => ?_⟩
  unfold canaryMem at ha
  split at ha
  · simp only [addrAt, spAddr, spReg, cnst, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    simp only [BaseDepth, SpOk, geometry_dynamic, hnd, Bool.false_eq_true, ↓reduceIte,
      geometry_shape, geometry_N] at hb
    rcases hsh with hs | hs
    · simp only [hs, reduceCtorEq, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      rw [geometry_recordFromE, recordFromE_eq hrec] at hr
      cases hr
      have hsd : cfg.storeDepth = cfg.P := by simp [FrameConfig.storeDepth, hs]
      rw [hsd, hbb, toInt_ofInt (by omega) (by omega)]
      simp only [overlaps, decide_eq_false_iff_not]
      omega
    · simp [hs] at hb
  · simp only [addrAt, xs, cnst, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, -⟩ := ha
    exact hb.elim

/-- **The canary's store misses the record's `x30` cell**, in a frame with a dynamic area: the
canary at `x29 − 8` is just below the record, whose `x30` cell is at `x29 + 8`. -/
theorem storeOk_canaryFp (hd : cfg.dynamic = true) :
    StoreOk (geometry cfg) ⟨.W64, .STUR (xz .X17) fpCanaryMem⟩ := by
  intro st hst
  simp only [store, isX30, xz, Option.some.injEq] at hst
  subst hst
  intro b k ha d hb
  refine ⟨rfl, fun r hr => ?_⟩
  simp only [fpCanaryMem, uAddrAt, xs, cnst, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  simp only [BaseDepth] at hb
  rw [fpToCfa_of_fp (fp_of_dynamic hd), hr] at hb
  simp only [Option.map_some, Option.some.injEq] at hb
  subst hb
  rw [toInt_ofInt (by omega) (by omega)]
  simp only [overlaps, decide_eq_false_iff_not, Int.ofNat_eq_natCast]
  omega

/-- **The canary store's store instruction** keeps the body's states and branches nowhere. -/
theorem canaryStr_in (hpro : cfg.stackProtector = true) (hv : cfg.valid = true) {x : Instr}
    (hx : Kraken.Directive.instr x = canaryStr cfg.canarySlot) :
    FrameI (geometry cfg) x ∧ FnPart.branchTarget? x = none := by
  have hrec : (geometry cfg).record = true := by
    rw [geometry_record]; exact cfg.protector_record hpro
  unfold FrameConfig.canarySlot at hx
  split at hx
  · rename_i hd
    simp only [canaryStr, Emit.ins, Kraken.Directive.instr.injEq] at hx
    subst hx
    exact ⟨frameI_of hrec rfl rfl (pacOk_mk rfl rfl rfl (storeOk_canaryFp hd)) rfl
      (fun _ h => by cases h), rfl⟩
  · rename_i hd
    have hbb : cfg.bodyBase = 0 :=
      cfg.noOnePush_bodyBase (by simp [FrameConfig.noOnePush, hpro])
    simp only [canaryStr, Emit.ins, Kraken.Directive.instr.injEq] at hx
    subst hx
    have h := storeOk_canarySp hpro hv (by simpa using hd)
    rw [hbb, Nat.zero_add] at h
    exact ⟨frameI_of hrec (by unfold canaryMem; split <;> rfl)
      (by unfold canaryMem; split <;> rfl)
      (pacOk_mk rfl rfl (by unfold canaryMem; split <;> rfl) h) rfl
      (fun _ h => by cases h), rfl⟩

theorem canaryStr_label {sl : CanarySlot} {l : Kraken.Label} :
    Kraken.Directive.label l ≠ canaryStr sl := by
  cases sl <;> simp [canaryStr, Emit.ins]

theorem canaryStr_adrp {sl : CanarySlot} {x : Instr} (hx : Kraken.Directive.instr x = canaryStr sl) :
    isAdrp x = false := by
  cases sl <;> simp only [canaryStr, Emit.ins, Kraken.Directive.instr.injEq] at hx <;> subst hx <;>
    rfl

/-- The canary store's code, split at the guard's address. -/
theorem canaryStoreProg_eq (sl : CanarySlot) :
    canaryStoreProg sl = [] ++ guardAddrProg ++ ([Emit.ldr .X17 .X16 (.int64 0)] ++
      slotAddrProg sl ++ [canaryStr sl, movZero .X17]) := by
  simp [canaryStoreProg]

/-- **The canary store's instructions** keep the body's states and branch nowhere. -/
theorem store_in (hpro : cfg.stackProtector = true) (hv : cfg.valid = true) :
    ∀ x, Kraken.Directive.instr x ∈ canaryStoreProg cfg.canarySlot →
      FrameI (geometry cfg) x ∧ FnPart.branchTarget? x = none := by
  intro x hx
  simp only [canaryStoreProg, guardAddrProg, Emit.gotLoad, List.mem_append, List.mem_cons,
    List.mem_nil_iff, or_false] at hx
  repeat' (obtain hx | hx := hx)
  · exact ⟨frameI_plain rfl rfl rfl, rfl⟩
  · exact ⟨frameI_plain rfl rfl rfl, rfl⟩
  · exact ⟨frameI_plain rfl rfl rfl, rfl⟩
  · have h := slotAddr_in (g := geometry cfg) (D := []) hx
    refine ⟨h.1, ?_⟩
    cases ht : FnPart.branchTarget? x with
    | none => rfl
    | some t => obtain ⟨l, -, hl⟩ := h.2.2 t ht; cases hl
  · exact canaryStr_in hpro hv hx
  · exact ⟨frameI_plain rfl rfl rfl, rfl⟩

/-- **The canary store** as a segment of the body's states. -/
theorem canaryStoreSeg_ok {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop}
    {off : Nat} {Tn : St → Prop} (hpro : cfg.stackProtector = true) (hv : cfg.valid = true)
    (hplace : ∀ k (h : k < (canaryStoreProg cfg.canarySlot).length),
      ds[off + k]? = some (canaryStoreProg cfg.canarySlot)[k])
    (hTn : ∀ σ, Body (geometry cfg) σ → Tn σ) :
    SegOk cx ds L off ⟨canaryStoreProg cfg.canarySlot,
      fun _ => Body (geometry cfg)⟩ Tn := by
  have hin := store_in hpro hv
  have hnl : ∀ l, Kraken.Directive.label l ∉ canaryStoreProg cfg.canarySlot :=
    fun l hl => ?nolab
  refine frameSeg_ok hplace (fun _ _ _ h => h) ⟨fun i l h => absurd (List.mem_of_getElem? h) (hnl l),
    fun i x h _ σ hb => after_const hTn _ ((hin x (List.mem_of_getElem? h)).1.keep σ hb),
    fun i x l h hl => (by
      rw [edgeLabels_nil (hin x (List.mem_of_getElem? h)).2
        (isBr_false (hin x (List.mem_of_getElem? h)).1.ret)] at hl
      cases hl),
    fun i x h hk => (by
      obtain ⟨r, l, rfl, -⟩ := kind_loop' hk
      have := (hin _ (List.mem_of_getElem? h)).2; cases this),
    fun i d h hx hl σ hb => after_const hTn _ hb⟩
    (fun l hl => absurd hl (hnl l)) ?_ (fun x hx => (hin x hx).1)
    (fun x t hx ht => by rw [(hin x hx).2] at ht; cases ht)
  case nolab =>
    simp only [canaryStoreProg, guardAddrProg, Emit.gotLoad, List.mem_append, List.mem_cons,
      List.mem_nil_iff, or_false] at hl
    rcases hl with (((hl | hl) | hl) | hl) | hl | hl
    · simp [Emit.adrp, Emit.ins] at hl
    · simp [Emit.ldr, Emit.ins] at hl
    · simp [Emit.ldr, Emit.ins] at hl
    · exact slotAddr_label hl
    · exact canaryStr_label hl
    · simp [movZero, Emit.ins] at hl
  · rw [canaryStoreProg_eq]
    refine adrp_guard (fun x hx => by cases hx) (fun x hx => ?_)
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with (hx | hx) | hx | hx
    · cases hx; rfl
    · exact (slotAddr_in (g := geometry cfg) (D := []) hx).2.1
    · exact canaryStr_adrp hx
    · cases hx; rfl

end

end AArch64Asm.Pac.Gen
