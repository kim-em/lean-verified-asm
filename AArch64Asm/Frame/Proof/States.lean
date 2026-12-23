/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.States
public import AArch64Asm.Frame.Proof.StateSteps

/-!
# The frame code's states: proofs

Milestone 20, step 20.14d. **The ghosts follow the code**: one op per executed instruction
(`proOps_length`, `epiOps_length`), so the ghost after `k` ops describes the state after `k`
executed instructions. The epilogue's are its instructions; the prologue's are at `proPcs`
(milestone 21, step 21.3: the probe loop's iterations unrolled), which are its instructions when
it does not loop (`proPcs_of_noLoop`), and which point at instructions of `enterProg`, before its
end (`proPcs_instr`).
-/

open Kraken.AArch64

@[expose] public section

namespace AArch64Asm.Frame

/-! ## One op per instruction -/

theorem pairs_length {α : Type} : ∀ l : List α, (pairs l).length = (l.length + 1) / 2
  | [] => by simp [pairs]
  | [_] => by simp [pairs]
  | _ :: _ :: l => by simp only [pairs, List.length_cons, pairs_length l]; omega

theorem storesProg_length (depth : Nat) :
    ∀ l : List (XReg × Nat × List VerifiedAsm.CfiDirective),
      (storesProg depth l).prog.length = (l.length + 1) / 2
  | [] => rfl
  | [x] => by rw [storesProg_one]; simp
  | x :: y :: l => by
    rw [storesProg_cons₂, List.length_cons, storesProg_length depth l]
    simp only [List.length_cons]
    omega

theorem reloadsProg_length (depth : Nat) :
    ∀ l : List (XReg × Nat × List VerifiedAsm.CfiDirective),
      (reloadsProg depth l).prog.length = (l.length + 1) / 2
  | [] => rfl
  | [x] => by rw [reloadsProg_one]; simp
  | x :: y :: l => by
    rw [reloadsProg_cons₂, List.length_append, reloadsProg_length depth l]
    simp only [List.length_cons, List.length_nil]
    omega

theorem storeOps_length {α : Type} (mk : Nat → ProOp) (l : List α) :
    (storeOps mk l).length = (l.length + 1) / 2 := by
  simp [storeOps, pairs_length]

theorem movScratch_length (r : XReg) (n : Nat) : (movScratch n).length = (movInto r n).length := by
  simp [movScratch, movInto_length]

theorem realignOps_length (d : Nat) (a : Adjust) (k : Nat) :
    (realignOps d a).length + 1 = (realignProg a k).length := by
  cases a with
  | none => rfl
  | imm n => rfl
  | shifted hi lo => by_cases h : lo = 0 <;> simp [realignOps, realignProg, h]
  | reg n => simp [realignOps, realignProg, movScratch_length .X16]

theorem subSpOps_length (a : Adjust) : (subSpOps a).length = (subSp a).length := by
  cases a with
  | none => rfl
  | imm n => rfl
  | shifted hi lo => by_cases h : lo = 0 <;> simp [subSpOps, subSp, h]
  | reg n => simp [subSpOps, subSp, movScratch_length .X16]

theorem addSpOps_length (a : Adjust) : (addSpOps a).length = (addSp a).length := by
  cases a with
  | none => rfl
  | imm n => rfl
  | shifted hi lo => by_cases h : lo = 0 <;> simp [addSpOps, addSp, h]
  | reg n => simp [addSpOps, addSp, movScratch_length .X16]

/-- A step of a prologue: the record's push, a `sub sp`, `setFp`, the realignment, a probe, the
probe loop. -/
def Step.IsPro : Step → Prop
  | .pushRecord _ | .down _ | .setFp | .realign .. | .probe | .probeLoop _ => True
  | .fromFp | .up _ | .popRecord _ => False

/-- A step of an epilogue: an `add sp`, `fromFp`, the record's pop. -/
def Step.IsEpi : Step → Prop
  | .up _ | .fromFp | .popRecord _ => True
  | .pushRecord _ | .down _ | .setFp | .realign .. | .probe | .probeLoop _ => False

/-- A step's code does not depend on the label, but the probe loop's. -/
theorem stepProg_label {st : Step} (h : st.isLoop = false) (lbl lbl' : Kraken.Label) :
    stepProg lbl st = stepProg lbl' st := by
  cases st <;> first | rfl | simp [Step.isLoop] at h

/-- Without a loop, a step's run executes each of its instructions once. -/
theorem Step.pcs_of_noLoop {st : Step} (h : st.isLoop = false) :
    st.pcs = List.range (stepProg defaultProbeLabel st).length := by
  cases st <;> first | rfl | simp [Step.isLoop] at h

theorem iterOps_length : ∀ r, (iterOps r).length = 4 * r
  | 0 => rfl
  | r + 1 => by simp only [iterOps, List.length_append, iterOps_length r]; simp; omega

theorem iterPcs_length : ∀ r, (iterPcs r).length = 4 * r
  | 0 => rfl
  | r + 1 => by simp only [iterPcs, List.length_append, iterPcs_length r]; simp; omega

theorem ProOp.ofStep_length (d : Nat) {s : Step} (h : s.IsPro) :
    (ProOp.ofStep d s).length = s.pcs.length := by
  cases s with
  | pushRecord n => rfl
  | down n => simp [ProOp.ofStep, Step.pcs, subSpOps_length, stepProg, allocProg]
  | setFp => rfl
  | realign a k =>
    simp only [ProOp.ofStep, List.length_append, List.length_singleton, Step.pcs,
      List.length_range, stepProg]
    exact realignOps_length d a k
  | probe => rfl
  | probeLoop q =>
    simp [ProOp.ofStep, Step.pcs, iterOps_length, iterPcs_length, movScratch_length .X16]
  | fromFp => exact h.elim
  | up _ => exact h.elim
  | popRecord _ => exact h.elim

theorem EpiOp.ofStep_length (f : Nat) {s : Step} (h : s.IsEpi) :
    (EpiOp.ofStep f s).length = (stepProg defaultProbeLabel s).length := by
  cases s with
  | up n => exact addSpOps_length _
  | fromFp => rfl
  | popRecord n => rfl
  | pushRecord _ => exact h.elim
  | down _ => exact h.elim
  | setFp => exact h.elim
  | realign _ _ => exact h.elim
  | probe => exact h.elim
  | probeLoop _ => exact h.elim

theorem stepsOps_append : ∀ (d : Nat) (l₁ l₂ : List Step),
    stepsOps d (l₁ ++ l₂) = stepsOps d l₁ ++ stepsOps (d + Step.total l₁) l₂
  | d, [], l₂ => by simp [stepsOps]
  | d, s :: l₁, l₂ => by
    simp only [List.cons_append, stepsOps, stepsOps_append (d + s.amount) l₁ l₂,
      Step.total_cons, List.append_assoc, Nat.add_assoc]

/-- A descent's ops do not depend on the depth. -/
theorem stepsOps_congr : ∀ (l : List Step), (∀ s ∈ l, s.Descends) → ∀ d d',
    stepsOps d l = stepsOps d' l
  | [], _, _, _ => rfl
  | s :: l, h, d, d' => by
    have hs := h s (by simp)
    simp only [stepsOps, stepsOps_congr l (fun x hx => h x (by simp [hx])) (d + s.amount)
      (d' + s.amount)]
    cases s <;> first | rfl | exact (hs : False).elim

theorem segPcs_length : ∀ l : List (List Nat × Nat), (segPcs l).length = (l.map (·.1.length)).sum
  | [] => rfl
  | (p, n) :: rest => by simp [segPcs, segPcs_length rest]

theorem stepsOps_length : ∀ (d : Nat) (l : List Step), (∀ s ∈ l, s.IsPro) →
    (stepsOps d l).length = (l.map fun s => s.pcs.length).sum
  | _, [], _ => rfl
  | d, s :: l, h => by
    simp only [stepsOps, List.length_append, List.map_cons, List.sum_cons,
      ProOp.ofStep_length d (h s (by simp)), stepsOps_length _ l fun s hs => h s (by simp [hs])]

theorem flatMap_epiOfStep_length (f : Nat) {l : List Step} (h : ∀ s ∈ l, s.IsEpi) :
    (l.flatMap (EpiOp.ofStep f)).length =
      (l.flatMap (stepProg defaultProbeLabel)).length := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [List.flatMap_cons, List.length_append]
    rw [EpiOp.ofStep_length f (h s (by simp)), ih fun s hs => h s (by simp [hs])]

namespace FrameConfig

variable (cfg : FrameConfig)

theorem prologue_isPro : ∀ s ∈ cfg.prologue, s.IsPro := by
  have hD : ∀ {l : List Step}, (∀ s ∈ l, s.Descends) → ∀ s ∈ l, s.IsPro := fun h s hs => by
    have := h s hs; cases s <;> simp_all [Step.Descends, Step.IsPro]
  have hdesc := fun d => hD (descentSteps_descends d)
  have hpd := fun d => hD (probedDescent_descends d)
  have hbd := fun d => hD (bodyDescent_descends cfg.dynamic d)
  have hhp : ∀ pad A s, s ∈ headerProbe pad A → s.IsPro := fun _ _ s hs => by
    rw [headerProbe_mem hs]; trivial
  intro s hs
  simp only [FrameConfig.prologue, prologueOf] at hs
  split at hs
  · simp at hs
  · simp only [List.mem_append] at hs
    rcases hs with hs | hs
    · split at hs
      · simp at hs
      · simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · trivial
        · exact hhp _ _ _ hs
    · exact hdesc _ _ hs
  · simp only [List.mem_cons] at hs
    rcases hs with rfl | hs
    · trivial
    · split at hs <;> simp_all [Step.IsPro]
  · simp only [List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | (hs | hs)
    · trivial
    · split at hs <;> simp_all [Step.IsPro]
    · exact hbd _ _ hs
  · split at hs
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ((rfl | rfl) | hs) | (rfl | rfl)
      all_goals first | trivial | exact hpd _ _ hs
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> trivial

theorem epilogue_isEpi : ∀ s ∈ cfg.epilogue, s.IsEpi := by
  intro s hs
  cases s <;> first
    | trivial
    | (exfalso
       simp only [FrameConfig.epilogue, epilogueOf] at hs
       split at hs <;> (try split at hs) <;> simp at hs)

end FrameConfig

/-- **One op per executed instruction of the prologue.** -/
theorem proOps_length (cfg : FrameConfig) :
    (geometry cfg).proOps.length = (geometry cfg).enterSteps := by
  have hpro := cfg.prologue_isPro
  rw [Geometry.enterSteps, Geometry.proPcs, Geometry.enterSegs, Geometry.proOps]
  simp only [geometry_prologue] at hpro ⊢
  have hsv : (storeOps ProOp.saves (geometry cfg).saveSlots).length =
      (geometry cfg).saveProg.prog.length := by
    rw [storeOps_length, Geometry.saveProg, storesProg_length, List.length_map]
  have hgp : (storeOps ProOp.gps (geometry cfg).gpRegs).length =
      (geometry cfg).gpSaveProg.prog.length := by
    rw [storeOps_length, Geometry.gpSaveProg, storesProg_length]
  cases hp : cfg.prologue with
  | nil =>
    rw [segPcs_length]
    simp only [List.length_append, hsv, hgp, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_range]
    omega
  | cons s rest =>
    rw [hp] at hpro
    simp only [List.length_append, hsv, hgp, segPcs_length, List.map_cons, List.sum_cons,
      ProOp.ofStep_length _ (hpro s (by simp)), Step.seg, List.length_range,
      stepsOps_length _ _ fun s hs => hpro s (List.mem_cons_of_mem _ hs), List.map_map]
    rfl

/-! ## The prologue's executed indices -/

theorem segPcs_range : ∀ l : List (List Nat × Nat), (∀ x ∈ l, x.1 = List.range x.2) →
    segPcs l = List.range (l.map (·.2)).sum
  | [], _ => rfl
  | (p, n) :: l, h => by
    have h1 : p = List.range n := h (p, n) (by simp)
    simp only [segPcs, List.map_cons, List.sum_cons, List.range_add, h1,
      segPcs_range l fun x hx => h x (by simp [hx])]

/-- The prologue's segments' lengths add up to its length. -/
theorem Geometry.enterSegs_sum (g : Geometry) (lbl : Kraken.Label) :
    (g.enterSegs.map (·.2)).sum = (g.enterProg lbl).length := by
  rw [Geometry.enterSegs, Geometry.enterProg_eq]
  cases g.prologue with
  | nil => simp
  | cons s rest =>
    have hs : Step.seg = fun x => (x.pcs, (stepProg defaultProbeLabel x).length) := rfl
    simp only [hs, List.map_cons, List.sum_cons, List.length_append, List.length_flatMap,
      List.map_map, Function.comp_def, stepProg_length lbl defaultProbeLabel]

theorem segPcs_append : ∀ l₁ l₂ : List (List Nat × Nat),
    segPcs (l₁ ++ l₂) = segPcs l₁ ++ (segPcs l₂).map ((l₁.map (·.2)).sum + ·)
  | [], l₂ => by simp [segPcs]
  | (p, n) :: l₁, l₂ => by
    simp only [List.cons_append, segPcs, segPcs_append l₁ l₂, List.map_append, List.map_map,
      List.append_assoc, List.map_cons, List.sum_cons]
    congr 2
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_def]
    omega

/-- Segments that start at their first index (or are empty) make code that does. -/
theorem segPcs_start : ∀ l : List (List Nat × Nat), (∀ x ∈ l, x.1.getD 0 x.2 = 0) →
    (segPcs l).getD 0 (l.map (·.2)).sum = 0
  | [], _ => rfl
  | (p, n) :: l, h => by
    have h1 : p.getD 0 n = 0 := h (p, n) (by simp)
    simp only [segPcs, List.map_cons, List.sum_cons]
    cases p with
    | nil =>
      rw [List.nil_append, getD_map_add, segPcs_start l fun x hx => h x (by simp [hx])]
      simpa using h1
    | cons a p' => simpa using h1

theorem movInto_pos (r : XReg) (n : Nat) : 0 < (movInto r n).length := by
  rw [movInto_length]; simp [Adjust.movParts]

/-- A step's run starts at its code's first index. -/
theorem Step.seg_start (st : Step) : st.pcs.getD 0 (stepProg defaultProbeLabel st).length = 0 := by
  cases hl : st.isLoop
  · rw [Step.pcs_of_noLoop hl]; exact getD_range (Nat.zero_le _)
  · cases st <;> simp [Step.isLoop] at hl
    rename_i q
    show (List.range (movInto .X16 q).length ++ _).getD 0 _ = 0
    rw [getD_append_left _ (movInto .X16 q).length (by simpa using movInto_pos .X16 q)]
    exact getD_range (Nat.zero_le _)

/-- The steps' segments' lengths are their code's length, whatever the label. -/
theorem steps_seg_sum (lbl : Kraken.Label) (l : List Step) :
    ((l.map Step.seg).map (·.2)).sum = (l.flatMap (stepProg lbl)).length := by
  have hs : Step.seg = fun x => (x.pcs, (stepProg defaultProbeLabel x).length) := rfl
  simp [hs, List.length_flatMap, Function.comp_def, stepProg_length lbl defaultProbeLabel]

theorem steps_start (lbl : Kraken.Label) (l : List Step) :
    (segPcs (l.map Step.seg)).getD 0 (l.flatMap (stepProg lbl)).length = 0 := by
  rw [← steps_seg_sum lbl]
  refine segPcs_start _ fun x hx => ?_
  obtain ⟨st, -, rfl⟩ := List.mem_map.mp hx
  exact Step.seg_start st

section

variable [PACFunction] {γ ω : Type} {R : SymbolResolver} {W : Code} [Kraken.WellFormedLayout W]
  {i : Nat}
  {Inv : γ → MachineData → Prop} {ap : ω → γ → γ}

/-- **A segment, then more segments**: a chain over a segment `(p, n)`, then one over the
segments `rest` after it, each starting at its first index. -/
theorem PGSteps.segCons {os₁ os₂ : List ω} {p : List Nat} {n : Nat}
    {rest : List (List Nat × Nat)} {g₀ : γ} (h₁ : PGSteps R W i Inv ap os₁ p n g₀)
    (h₂ : PGSteps R W (i + n) Inv ap os₂ (segPcs rest) (rest.map (·.2)).sum
      (os₁.foldl (fun a o => ap o a) g₀))
    (h0 : ∀ x ∈ rest, x.1.getD 0 x.2 = 0) :
    PGSteps R W i Inv ap (os₁ ++ os₂) (segPcs ((p, n) :: rest))
      (((p, n) :: rest).map (·.2)).sum g₀ := by
  have h := h₁.seq h₂ (segPcs_start rest h0)
  simp only [List.map_cons, List.sum_cons]
  exact h

/-- **Steps, then more steps**, the second from the first's depth plus its amount. -/
theorem PGSteps.steps_append {ap' : ProOp → γ → γ} {d : Nat} {l₁ l₂ : List Step}
    (lbl : Kraken.Label) {g₀ : γ}
    (h₁ : PGSteps R W i Inv ap' (stepsOps d l₁) (segPcs (l₁.map Step.seg))
      (l₁.flatMap (stepProg lbl)).length g₀)
    (h₂ : PGSteps R W (i + (l₁.flatMap (stepProg lbl)).length) Inv ap'
      (stepsOps (d + Step.total l₁) l₂) (segPcs (l₂.map Step.seg))
      (l₂.flatMap (stepProg lbl)).length ((stepsOps d l₁).foldl (fun a o => ap' o a) g₀)) :
    PGSteps R W i Inv ap' (stepsOps d (l₁ ++ l₂)) (segPcs ((l₁ ++ l₂).map Step.seg))
      ((l₁ ++ l₂).flatMap (stepProg lbl)).length g₀ := by
  have h := h₁.seq h₂ (steps_start lbl l₂)
  rw [stepsOps_append, List.map_append, segPcs_append, steps_seg_sum lbl, List.flatMap_append,
    List.length_append]
  exact h

/-- **One step**, as steps. -/
theorem PGSteps.steps_single {ap' : ProOp → γ → γ} {d : Nat} {st : Step}
    (lbl : Kraken.Label) {g₀ : γ}
    (h : PGSteps R W i Inv ap' (ProOp.ofStep d st) st.pcs (stepProg lbl st).length g₀) :
    PGSteps R W i Inv ap' (stepsOps d [st]) (segPcs ([st].map Step.seg))
      ([st].flatMap (stepProg lbl)).length g₀ := by
  simp only [stepsOps, List.map_cons, List.map_nil, Step.seg, segPcs, List.map_nil,
    List.append_nil, List.flatMap_cons, List.flatMap_nil]
  exact h

/-- **A straight-line step's chain** along its indices. -/
theorem GSteps.toStep {ap' : ProOp → γ → γ} {d : Nat} {st : Step} (lbl : Kraken.Label)
    {g₀ : γ} (hl : st.isLoop = false) (hp : st.IsPro)
    (h : GSteps R W i Inv ap' (ProOp.ofStep d st) g₀) :
    PGSteps R W i Inv ap' (ProOp.ofStep d st) st.pcs (stepProg lbl st).length g₀ := by
  have hlen := ProOp.ofStep_length d hp
  rw [Step.pcs_of_noLoop hl, List.length_range] at hlen
  rw [Step.pcs_of_noLoop hl, stepProg_length lbl defaultProbeLabel, ← hlen]
  exact h.toPGSteps

/-- **Straight-line steps' chain** along their indices. -/
theorem GSteps.toSteps {ap' : ProOp → γ → γ} {d : Nat} {l : List Step} (lbl : Kraken.Label)
    {g₀ : γ} (hl : ∀ s ∈ l, s.isLoop = false) (hp : ∀ s ∈ l, s.IsPro)
    (h : GSteps R W i Inv ap' (stepsOps d l) g₀) :
    PGSteps R W i Inv ap' (stepsOps d l) (segPcs (l.map Step.seg))
      (l.flatMap (stepProg lbl)).length g₀ := by
  have hseg : segPcs (l.map Step.seg) = List.range (l.flatMap (stepProg lbl)).length := by
    rw [segPcs_range, steps_seg_sum lbl]
    intro x hx
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hx
    exact Step.pcs_of_noLoop (hl st hst)
  have hlen : (stepsOps d l).length = (l.flatMap (stepProg lbl)).length := by
    rw [stepsOps_length d l hp, ← steps_seg_sum lbl, List.map_map]
    congr 1
    apply List.map_congr_left
    intro st hst
    simp [Step.seg, Step.pcs_of_noLoop (hl st hst)]
  rw [hseg, ← hlen]
  exact h.toPGSteps

theorem PGSteps.steps_nil {ap' : ProOp → γ → γ} {d : Nat} (lbl : Kraken.Label) (g₀ : γ) :
    PGSteps R W i Inv ap' (stepsOps d []) (segPcs ([].map Step.seg))
      (([] : List Step).flatMap (stepProg lbl)).length g₀ :=
  PGSteps.nil _ g₀

end

/-- **The prologue's run starts at its first index.** -/
theorem Geometry.proPcs_start (g : Geometry) (lbl : Kraken.Label) :
    g.proPcs.getD 0 (g.enterProg lbl).length = 0 := by
  rw [← g.enterSegs_sum lbl, Geometry.proPcs]
  refine segPcs_start _ fun x hx => ?_
  rw [Geometry.enterSegs] at hx
  cases hp : g.prologue with
  | nil =>
    simp only [hp, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact getD_range (Nat.zero_le _)
  | cons s rest =>
    simp only [hp, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | rfl | ⟨st, -, rfl⟩
    · exact Step.seg_start s
    · exact getD_range (Nat.zero_le _)
    · exact getD_range (Nat.zero_le _)
    · exact Step.seg_start st

/-- **Without a loop, the prologue's run executes each of its instructions once.** -/
theorem Geometry.proPcs_of_noLoop (g : Geometry) (lbl : Kraken.Label)
    (h : ∀ st ∈ g.prologue, st.isLoop = false) :
    g.proPcs = List.range (g.enterProg lbl).length := by
  rw [Geometry.proPcs, segPcs_range, g.enterSegs_sum lbl]
  intro x hx
  rw [Geometry.enterSegs] at hx
  cases hp : g.prologue with
  | nil =>
    simp only [hp, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl
  | cons s rest =>
    rw [hp] at h hx
    simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | rfl | ⟨st, hst, rfl⟩
    · exact Step.pcs_of_noLoop (h s (by simp))
    · rfl
    · rfl
    · exact Step.pcs_of_noLoop (h st (by simp [hst]))

/-- Without a loop, the prologue's run executes its instructions. -/
theorem Geometry.enterSteps_of_noLoop (g : Geometry) (lbl : Kraken.Label)
    (h : ∀ st ∈ g.prologue, st.isLoop = false) : g.enterSteps = (g.enterProg lbl).length := by
  rw [Geometry.enterSteps, g.proPcs_of_noLoop lbl h, List.length_range]

/-- **Without a loop, the prologue's code does not depend on the label.** -/
theorem Geometry.enterProg_label (g : Geometry) (h : ∀ st ∈ g.prologue, st.isLoop = false)
    (lbl lbl' : Kraken.Label) : g.enterProg lbl = g.enterProg lbl' := by
  rw [g.enterProg_eq, g.enterProg_eq]
  split
  · rfl
  next st rest hp =>
    rw [hp] at h
    have hl : ∀ l : List Step, (∀ x ∈ l, x.isLoop = false) →
        l.flatMap (stepProg lbl) = l.flatMap (stepProg lbl') := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x l ih =>
        simp only [List.flatMap_cons]
        rw [stepProg_label (hl x (by simp)) lbl lbl', ih fun y hy => hl y (by simp [hy])]
    rw [stepProg_label (h st (by simp)) lbl lbl', hl rest fun y hy => h y (by simp [hy])]

/-- **Without a loop, the prologue does not depend on the label.** -/
theorem enter_label (c : CheckedFrameConfig)
    (h : ∀ st ∈ (geometry c.cfg).prologue, st.isLoop = false) (lbl lbl' : Kraken.Label) :
    (enter c lbl).prog = (enter c lbl').prog :=
  (geometry c.cfg).enterProg_label h lbl lbl'

/-- **Indices at instructions of `cd`.** -/
def Pointed (ps : List Nat) (cd : Code) : Prop := ∀ x ∈ ps, ∃ i, cd[x]? = some (.instr i)

theorem Pointed.append {p₁ p₂ : List Nat} {c₁ c₂ : Code} (h₁ : Pointed p₁ c₁)
    (h₂ : Pointed p₂ c₂) : Pointed (p₁ ++ p₂.map (c₁.length + ·)) (c₁ ++ c₂) := by
  intro x hx
  simp only [List.mem_append, List.mem_map] at hx
  rcases hx with hx | ⟨y, hy, rfl⟩
  · obtain ⟨i, hi⟩ := h₁ x hx
    have hlt : x < c₁.length := (List.getElem?_eq_some_iff.mp hi).1
    exact ⟨i, by rw [List.getElem?_append_left hlt]; exact hi⟩
  · obtain ⟨i, hi⟩ := h₂ y hy
    exact ⟨i, by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hi⟩

theorem pointed_range {cd : Code} (h : cd.all fallsB = true) :
    Pointed (List.range cd.length) cd := by
  intro x hx
  have hlt : x < cd.length := List.mem_range.mp hx
  have hf : fallsB cd[x] = true := List.all_eq_true.mp h _ (List.getElem_mem hlt)
  revert hf
  cases hd : cd[x] with
  | instr i => exact fun _ => ⟨i, by rw [List.getElem?_eq_getElem hlt, hd]⟩
  | _ => simp [fallsB]

theorem mem_iterPcs : ∀ {r x : Nat}, x ∈ iterPcs r → x < 4
  | r + 1, x, h => by
    simp only [iterPcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · omega
    · exact mem_iterPcs h

/-- A step's executed indices are at its code's instructions. -/
theorem Step.pcs_pointed (lbl : Kraken.Label) (st : Step) : Pointed st.pcs (stepProg lbl st) := by
  cases hl : st.isLoop
  · rw [Step.pcs_of_noLoop hl, stepProg_length defaultProbeLabel lbl]
    exact pointed_range (stepProg_falls lbl hl)
  · cases st <;> simp [Step.isLoop] at hl
    rename_i q
    show Pointed (List.range (movInto .X16 q).length ++
      (iterPcs q).map ((movInto .X16 q).length + 1 + ·)) (loopProg lbl q)
    rw [loopProg]
    have h2 : Pointed ((iterPcs q).map (1 + ·)) [.label lbl, subImm spReg spReg 1 true, probeInstr,
        subImm (xs .X16) (xs .X16) 1, Emit.ins (.CBNZ (xz .X16) (.label lbl))] := by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have := mem_iterPcs hy
      rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) with rfl | rfl | rfl | rfl <;>
        exact ⟨_, rfl⟩
    have := (pointed_range (movInto_falls .X16 q)).append h2
    simpa [List.map_map, Function.comp_def, Nat.add_assoc] using this

theorem pointed_segPcs : ∀ l : List (List Nat × Code), (∀ x ∈ l, Pointed x.1 x.2) →
    Pointed (segPcs (l.map fun x => (x.1, x.2.length))) (l.flatMap (·.2))
  | [], _ => fun _ h => by cases h
  | (p, cd) :: l, h => by
    simp only [List.map_cons, segPcs, List.flatMap_cons]
    exact (h (p, cd) (by simp)).append (pointed_segPcs l fun x hx => h x (by simp [hx]))

/-- **The prologue's executed indices are at its instructions**, before its end. -/
theorem Geometry.proPcs_instr (g : Geometry) (lbl : Kraken.Label) :
    Pointed g.proPcs (g.enterProg lbl) := by
  have hsv := pointed_range (storesProg_falls g.storeDepth
    (g.saveSlots.map fun (r, k) => (r.xreg, k, [.offset r.dwarf (-(k : Int))])))
  have hgp := pointed_range (storesProg_falls g.storeDepth g.gpRegs)
  rw [Geometry.proPcs, Geometry.enterSegs, Geometry.enterProg_eq]
  cases g.prologue with
  | nil =>
    have := pointed_segPcs [(List.range g.saveProg.prog.length, g.saveProg.prog),
      (List.range g.gpSaveProg.prog.length, g.gpSaveProg.prog)] (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl)
        · exact hsv
        · exact hgp)
    simpa using this
  | cons s rest =>
    have := pointed_segPcs ((s.pcs, stepProg lbl s) ::
      (List.range g.saveProg.prog.length, g.saveProg.prog) ::
      (List.range g.gpSaveProg.prog.length, g.gpSaveProg.prog) ::
      rest.map fun st => (st.pcs, stepProg lbl st)) (by
        simp only [List.mem_cons, List.mem_map]
        rintro x (rfl | rfl | rfl | ⟨st, -, rfl⟩)
        · exact Step.pcs_pointed lbl s
        · exact hsv
        · exact hgp
        · exact Step.pcs_pointed lbl st)
    have hs : Step.seg = fun x => (x.pcs, (stepProg defaultProbeLabel x).length) := rfl
    rw [hs]
    simpa [List.map_map, Function.comp_def, stepProg_length lbl defaultProbeLabel,
      List.flatMap_map] using this

/-- **The prologue's `n`-th executed instruction**, before its end: an instruction of it. -/
theorem Geometry.proPc_instr (g : Geometry) (lbl : Kraken.Label) {n : Nat} (hn : n < g.enterSteps) :
    g.proPc n < (g.enterProg lbl).length ∧
      ∃ i, (g.enterProg lbl)[g.proPc n]? = some (.instr i) := by
  have hmem : g.proPc n ∈ g.proPcs := by
    rw [Geometry.proPc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
    exact List.getElem_mem hn
  obtain ⟨i, hi⟩ := g.proPcs_instr lbl _ hmem
  exact ⟨(List.getElem?_eq_some_iff.mp hi).1, i, hi⟩

/-- The prologue's run ends at its end. -/
theorem Geometry.proPc_end (g : Geometry) (lbl : Kraken.Label) :
    g.proPc g.enterSteps = (g.enterProg lbl).length := by
  rw [Geometry.proPc, Geometry.enterSteps, List.getD_eq_getElem?_getD, List.getElem?_eq_none
    (Nat.le_refl _), Option.getD_none]
  exact g.enterProg_length defaultProbeLabel lbl

theorem reloadOps_length (g : Geometry) : g.reloadOps.length = g.reloadProg.prog.length := by
  rw [Geometry.reloadOps, Geometry.reloadProg, reloadsProg_length]
  simp [pairs_length]

/-- **One op per instruction of the epilogue.** -/
theorem epiOps_length (cfg : FrameConfig) :
    (geometry cfg).epiOps.length = (geometry cfg).leaveProg.length := by
  have hepi := cfg.epilogue_isEpi
  rw [Geometry.epiOps]
  simp only [geometry_epilogue] at hepi ⊢
  cases h : cfg.epilogue.reverse with
  | nil =>
    rw [List.reverse_eq_nil_iff] at h
    rw [Geometry.leaveProg_eq_nil _ (by rw [geometry_epilogue, h]), reloadOps_length]
  | cons last init =>
    have h' : cfg.epilogue = init.reverse ++ [last] := by
      rw [← List.reverse_reverse cfg.epilogue, h]; simp
    rw [Geometry.leaveProg_eq_snoc _ (by rw [geometry_epilogue, h'])]
    rw [h'] at hepi
    simp only [List.length_append, reloadOps_length,
      EpiOp.ofStep_length _ (hepi last (by simp)),
      flatMap_epiOfStep_length _ fun s hs => hepi s (List.mem_append_left _ hs)]

end AArch64Asm.Frame
