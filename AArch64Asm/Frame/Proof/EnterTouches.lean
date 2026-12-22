/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.Spacing
public import AArch64Asm.Frame.Proof.DynTouches

/-!
# What the prologue touches

Milestone 21, step 21.6: the probe coverage of the prologue (`Frame.enter`), over the raw paths
of its run, and the caller's guard at calls.

* **The op of each executed instruction** (`Fits`, `fits_enter`): the instruction at each of
  `proPcs` runs its op of `proOps` (`ProOp.Runs`): a probe is `ldr xzr, [sp]`, the record's push
  is its `stp`, a save is a `stp`/`str` of its slot at `[sp, #off]` below `sp + storeDepth`, and
  every other op is register-only (`Touch.touchFree`).
* **What each step touches** (`touched_push`, `touched_stp`, `touched_str`), from the
  instruction lemmas of `AArch64Asm.Frame.Proof.Touch`.
* **`enter_touches`**: every raw prefix of the prologue's run touches only `[B, E)`, each touch
  at most a page below the lowest so far from `E`; at the end the lowest touch is less than 1 KiB
  above `sp` in a frame with a record, and at most `sp` in a dynamic or realigned frame. The
  proof follows the gap model of `AArch64Asm.Frame.Proof.Spacing` (`proOps_spaced`) along the
  run, with `enter_states` for `sp` at each step. `enter_gaps` is the docs' form, from any
  incoming touch `lo₀ ≤ E + 1024`.
* **The caller's guard** (`CallGuard`): after the prologue of a frame with a record
  (`callGuard_static`) and after a dynamic allocation (`callGuard_dynAlloc`), with any later
  touches and any higher `sp`.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open VerifiedAsm VerifiedAsm.Writes
open AArch64Asm.Atomic.RawStep (T)

@[expose] public section

namespace AArch64Asm.Frame

open Emit (ins)
open Touch

/-! ## The op of each executed instruction -/

/-- **A store of the saves** at `[sp, #off]` (`stp` or `str`), every byte it writes below
`sp + D`. -/
def SpStore (D off : Nat) (i : Instr) : Prop :=
  ((∃ a b, (.instr i : Directive) = stpSp a b off) ∧ off + 16 ≤ D) ∨
    ((∃ a, (.instr i : Directive) = strSp a off) ∧ off + 8 ≤ D)

/-- **The instruction that runs a prologue op** of the geometry `G`, after the ghost `g`: a
probe is `ldr xzr, [sp]`, the record's push its `stp`, a save stores the next slot (the
ghost's count) from `[sp, #off]`, and every other op is register-only. -/
def ProOp.Runs (G : Geometry) : ProOp → ProGhost → Instr → Prop
  | .probe, _, i => (.instr i : Directive) = probeInstr
  | .push n, _, i => (.instr i : Directive) = stpSp .X29 .X30 (-(n : Int)) (some .Pre)
  | .saves _, g, i => SpStore G.storeDepth (slotOff G.storeDepth (G.saveSlots.map (·.2)) g.saves) i
  | .gps _, g, i => SpStore G.storeDepth (slotOff G.storeDepth (G.gpRegs.map (·.2.1)) g.gps) i
  | _, _, i => touchFree i.operation = true

theorem ProOp.runs_saves (G : Geometry) (m : Nat) (g : ProGhost) (i : Instr) :
    (ProOp.saves m).Runs G g i =
      SpStore G.storeDepth (slotOff G.storeDepth (G.saveSlots.map (·.2)) g.saves) i := rfl

theorem ProOp.runs_gps (G : Geometry) (m : Nat) (g : ProGhost) (i : Instr) :
    (ProOp.gps m).Runs G g i =
      SpStore G.storeDepth (slotOff G.storeDepth (G.gpRegs.map (·.2.1)) g.gps) i := rfl

/-- The ops run by register-only instructions. -/
def ProOp.plain : ProOp → Bool
  | .probe | .push _ | .saves _ | .gps _ => false
  | _ => true

theorem ProOp.runs_of_plain {G : Geometry} {o : ProOp} (h : o.plain = true) {g : ProGhost}
    {i : Instr} (hi : touchFree i.operation = true) : o.Runs G g i := by
  cases o <;> simp_all [ProOp.plain, ProOp.Runs]

/-- **The ops `os` run at the indices `ps` of `cd`, from the ghost `g₀`**: one index per op,
each at an instruction that runs it after the ops before it. -/
def Fits (G : Geometry) (cd : Code) (os : List ProOp) (ps : List Nat) (g₀ : ProGhost) : Prop :=
  os.length = ps.length ∧ ∀ (j : Nat) (o : ProOp) (x : Nat), os[j]? = some o → ps[j]? = some x →
    ∃ i : Instr, cd[x]? = some (.instr i) ∧ o.Runs G (runOps (os.take j) g₀) i

theorem Fits.nil (G : Geometry) (cd : Code) (g₀ : ProGhost) : Fits G cd [] [] g₀ :=
  ⟨rfl, fun _ _ _ h => by simp at h⟩

theorem take_append_right {α : Type} (l₁ l₂ : List α) {j : Nat} (hj : l₁.length ≤ j) :
    (l₁ ++ l₂).take j = l₁ ++ l₂.take (j - l₁.length) := by
  rw [List.take_append, List.take_of_length_le hj]

/-- Fits compose along code. -/
theorem Fits.append {G : Geometry} {c₁ c₂ : Code} {o₁ o₂ : List ProOp} {p₁ p₂ : List Nat}
    {g₀ : ProGhost} (h₁ : Fits G c₁ o₁ p₁ g₀) (h₂ : Fits G c₂ o₂ p₂ (runOps o₁ g₀)) :
    Fits G (c₁ ++ c₂) (o₁ ++ o₂) (p₁ ++ p₂.map (c₁.length + ·)) g₀ := by
  refine ⟨by simp [h₁.1, h₂.1], fun j o x ho hx => ?_⟩
  by_cases hj : j < o₁.length
  · rw [List.getElem?_append_left hj] at ho
    rw [List.getElem?_append_left (h₁.1 ▸ hj)] at hx
    obtain ⟨i, hi, hr⟩ := h₁.2 j o x ho hx
    have hlt : x < c₁.length := (List.getElem?_eq_some_iff.mp hi).1
    refine ⟨i, by rw [List.getElem?_append_left hlt]; exact hi, ?_⟩
    rwa [List.take_append_of_le_length (by omega)]
  · rw [List.getElem?_append_right (by omega)] at ho
    rw [List.getElem?_append_right (by rw [← h₁.1]; omega), List.getElem?_map] at hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
    rw [← h₁.1] at hy
    obtain ⟨i, hi, hr⟩ := h₂.2 _ o y ho hy
    refine ⟨i, by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hi,
      ?_⟩
    rwa [take_append_right _ _ (by omega), runOps_append]

/-- Fits compose in the same code. -/
theorem Fits.app {G : Geometry} {cd : Code} {o₁ o₂ : List ProOp} {p₁ p₂ : List Nat}
    {g₀ : ProGhost} (h₁ : Fits G cd o₁ p₁ g₀) (h₂ : Fits G cd o₂ p₂ (runOps o₁ g₀)) :
    Fits G cd (o₁ ++ o₂) (p₁ ++ p₂) g₀ := by
  refine ⟨by simp [h₁.1, h₂.1], fun j o x ho hx => ?_⟩
  by_cases hj : j < o₁.length
  · rw [List.getElem?_append_left hj] at ho
    rw [List.getElem?_append_left (h₁.1 ▸ hj)] at hx
    rw [List.take_append_of_le_length (by omega)]
    exact h₁.2 j o x ho hx
  · rw [List.getElem?_append_right (by omega)] at ho
    rw [List.getElem?_append_right (by rw [← h₁.1]; omega), ← h₁.1] at hx
    rw [take_append_right _ _ (by omega), runOps_append]
    exact h₂.2 _ o x ho hx

/-- Code of register-only instructions (no labels). -/
def touchFreeI (c : Code) : Bool := c.all fun
  | .instr i => touchFree i.operation
  | _ => false

theorem touchFreeI_append {c c' : Code} (h : touchFreeI c = true) (h' : touchFreeI c' = true) :
    touchFreeI (c ++ c') = true := by
  simp only [touchFreeI, List.all_append, Bool.and_eq_true] at h h' ⊢
  exact ⟨h, h'⟩

theorem touchFreeI_movInto (r : XReg) (n : Nat) : touchFreeI (movInto r n) = true := by
  unfold movInto
  split
  · rfl
  · simp [touchFreeI, touchFree, Emit.ins]

/-- **Register-only code runs plain ops**, one per instruction, from any ghost. -/
theorem Fits.plain {G : Geometry} {cd : Code} {os : List ProOp} (hc : touchFreeI cd = true)
    (ho : ∀ o ∈ os, o.plain = true) (hl : os.length = cd.length) (g₀ : ProGhost) :
    Fits G cd os (List.range cd.length) g₀ := by
  refine ⟨by simp [hl], fun j o x hoj hx => ?_⟩
  rw [List.getElem?_range (by have := (List.getElem?_eq_some_iff.mp hoj).1; omega)] at hx
  cases hx
  have hlt : j < cd.length := by have := (List.getElem?_eq_some_iff.mp hoj).1; omega
  have hd := List.all_eq_true.mp hc _ (List.getElem_mem hlt)
  revert hd
  cases hcd : cd[j] with
  | instr i =>
    intro hd
    exact ⟨i, by rw [List.getElem?_eq_getElem hlt, hcd],
      ProOp.runs_of_plain (ho o (List.mem_of_getElem? hoj)) hd⟩
  | _ => simp

theorem subSpOps_plain (a : Adjust) : ∀ o ∈ subSpOps a, o.plain = true := by
  intro o ho
  cases a with
  | none => simp [subSpOps] at ho
  | imm n => simp only [subSpOps, List.mem_singleton] at ho; subst ho; rfl
  | shifted hi lo =>
    simp only [subSpOps] at ho
    split at ho <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ho <;>
      rcases ho with rfl | rfl <;> rfl
  | reg n =>
    simp only [subSpOps, List.mem_append, List.mem_map, List.mem_singleton] at ho
    rcases ho with ⟨_, _, rfl⟩ | rfl <;> rfl

theorem realignOps_plain (d : Nat) (a : Adjust) : ∀ o ∈ realignOps d a, o.plain = true := by
  intro o ho
  cases a with
  | none => simp only [realignOps, List.mem_singleton] at ho; subst ho; rfl
  | imm n => simp only [realignOps, List.mem_singleton] at ho; subst ho; rfl
  | shifted hi lo =>
    simp only [realignOps] at ho
    split at ho <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ho <;>
      rcases ho with rfl | rfl <;> rfl
  | reg n =>
    simp only [realignOps, List.mem_append, List.mem_map, List.mem_singleton] at ho
    rcases ho with ⟨_, _, rfl⟩ | rfl <;> rfl

theorem subSp_touchFree (a : Adjust) : touchFreeI (subSp a) = true := by
  cases a with
  | none => rfl
  | imm n => rfl
  | shifted hi lo => simp only [subSp]; split <;> rfl
  | reg n => exact touchFreeI_append (touchFreeI_movInto _ _) rfl

theorem realignProg_touchFree (a : Adjust) (k : Nat) : touchFreeI (realignProg a k) = true := by
  unfold realignProg
  refine touchFreeI_append ?_ rfl
  cases a with
  | none => rfl
  | imm n => rfl
  | shifted hi lo => dsimp only; split <;> rfl
  | reg n => exact touchFreeI_append (touchFreeI_movInto _ _) rfl

/-- The probe loop's body runs its iterations' ops. -/
theorem fits_iters (G : Geometry) (lbl : Kraken.Label) : ∀ (q : Nat) (g₀ : ProGhost),
    Fits G [.label lbl, subImm spReg spReg 1 true, probeInstr, subImm (xs .X16) (xs .X16) 1,
      ins (.CBNZ (xz .X16) (.label lbl))] (iterOps q) ((iterPcs q).map (1 + ·)) g₀
  | 0, g₀ => Fits.nil _ _ _
  | r + 1, g₀ => by
    simp only [iterOps, iterPcs, List.map_append]
    refine Fits.app ⟨rfl, fun j o x ho hx => ?_⟩ (fits_iters G lbl r _)
    rcases j with _ | _ | _ | _ | j <;> simp at ho hx <;> subst ho <;> subst hx <;>
      exact ⟨_, rfl, rfl⟩

/-- **Each prologue step's code runs its ops**, at its executed indices, from any ghost. -/
theorem fits_ofStep (G : Geometry) (lbl : Kraken.Label) (d : Nat) {st : Step} (h : st.IsPro)
    (g₀ : ProGhost) : Fits G (stepProg lbl st) (ProOp.ofStep d st) st.pcs g₀ := by
  cases st with
  | pushRecord n => exact ⟨rfl, fun j o x ho hx => by
      rcases j with _ | j <;> simp [ProOp.ofStep, Step.pcs, stepProg, pushProg] at ho hx ⊢
      subst ho; subst hx; exact ⟨_, rfl, rfl⟩⟩
  | down n =>
    exact Fits.plain (subSp_touchFree _) (subSpOps_plain _) (subSpOps_length _) _
  | setFp => exact Fits.plain rfl (by simp [ProOp.ofStep, ProOp.plain]) rfl _
  | realign a k =>
    refine Fits.plain (realignProg_touchFree a k) ?_ ?_ _
    · intro o ho
      simp only [ProOp.ofStep, List.mem_append, List.mem_singleton] at ho
      rcases ho with ho | rfl
      · exact realignOps_plain d a o ho
      · rfl
    · simp only [ProOp.ofStep, List.length_append, List.length_singleton]
      exact realignOps_length d a k
  | probe => exact ⟨rfl, fun j o x ho hx => by
      rcases j with _ | j <;> simp [ProOp.ofStep, Step.pcs, stepProg] at ho hx ⊢
      subst ho; subst hx; exact ⟨_, rfl, rfl⟩⟩
  | probeLoop q =>
    have h1 : Fits G (movInto .X16 q) ((movScratch q).map ProOp.scratch)
        (List.range (movInto .X16 q).length) g₀ :=
      Fits.plain (touchFreeI_movInto _ _) (by simp [ProOp.plain])
        (by simp [movScratch_length .X16]) _
    have := h1.append (fits_iters G lbl q _)
    simpa [ProOp.ofStep, Step.pcs, stepProg, loopProg, List.map_map, Function.comp_def,
      Nat.add_assoc] using this
  | fromFp => exact h.elim
  | up _ => exact h.elim
  | popRecord _ => exact h.elim

theorem pairs_map {α β : Type} (f : α → β) : ∀ l : List α,
    pairs (l.map f) = (pairs l).map fun x => (f x.1, x.2.map f)
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: l => by simp [pairs, pairs_map f l]

theorem storeOps_map {α β : Type} (mk : Nat → ProOp) (f : α → β) (l : List α) :
    storeOps mk (l.map f) = storeOps mk l := by
  simp [storeOps, pairs_map, Function.comp_def]

/-- **The stores run the save ops**, one per instruction, for slots `8 ≤ k ≤ D`: the ghost's
count (`cnt`) of the stores so far indexes the slot each stores first (`ks`). -/
theorem fits_stores {G : Geometry} {mk : Nat → ProOp} {cnt : ProGhost → Nat} {ks : List Nat}
    (hmk : ∀ m g i, (mk m).Runs G g i =
      SpStore G.storeDepth (slotOff G.storeDepth ks (cnt g)) i)
    (hcnt : ∀ m g, cnt ((mk m).apply g) = cnt g + m) :
    ∀ (regs : List (XReg × Nat × List CfiDirective)) (s : Nat),
      (∀ j (hj : j < regs.length), ks.getD (s + j) 0 = regs[j].2.1) →
      (∀ x ∈ regs, 8 ≤ x.2.1 ∧ x.2.1 ≤ G.storeDepth) →
      (∀ j (hj : j + 1 < regs.length), 16 ≤ regs[j].2.1) → ∀ g₀, cnt g₀ = s →
      Fits G (storesProg G.storeDepth regs).prog (storeOps mk regs)
        (List.range (storesProg G.storeDepth regs).prog.length) g₀
  | [], _, _, _, _, g₀, _ => Fits.nil _ _ _
  | [x], s, hk, h, _, g₀, hg => by
    rw [storesProg_one]
    have hx := h x (by simp)
    have hk0 := hk 0 (by simp)
    refine ⟨rfl, fun j o y ho hy => ?_⟩
    rcases j with _ | j <;> simp [storeOps, pairs] at ho hy
    subst ho; subst hy
    refine ⟨_, rfl, ?_⟩
    rw [hmk]
    simp only [List.take_zero, List.foldl_nil, slotOff, hg]
    simp only [Nat.add_zero, List.getElem_singleton] at hk0
    rw [hk0]
    exact .inr ⟨⟨x.1, rfl⟩, by omega⟩
  | x :: y :: rest, s, hk, h, hp, g₀, hg => by
    have hx := h x (by simp)
    have hk0 := hk 0 (by simp)
    have hx16 := hp 0 (by simp)
    simp only [List.getElem_cons_zero] at hx16
    have ih := fits_stores hmk hcnt rest (s + 2) (fun j hj => by
        have := hk (j + 2) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 2 j] using this)
      (fun z hz => h z (by simp [hz]))
      (fun j hj => by simpa using hp (j + 2) (by simp; omega)) ((mk 2).apply g₀) (by rw [hcnt, hg])
    have h1 : Fits G [stpSp x.1 y.1 (G.storeDepth - x.2.1 : Nat)] [mk 2] [0] g₀ :=
      ⟨rfl, fun j o z ho hz => by
        rcases j with _ | j <;> simp at ho hz
        subst ho; subst hz
        refine ⟨_, rfl, ?_⟩
        rw [hmk]
        simp only [List.take_zero, List.foldl_nil, slotOff, hg]
        simp only [Nat.add_zero, List.getElem_cons_zero] at hk0
        rw [hk0]
        exact .inl ⟨⟨x.1, y.1, rfl⟩, by omega⟩⟩
    have := h1.append ih
    rw [storesProg_cons₂]
    have hops : storeOps mk (x :: y :: rest) = mk 2 :: storeOps mk rest := by
      simp [storeOps, pairs]
    have e : List.range ((storesProg G.storeDepth rest).prog.length + 1) =
        [0] ++ (List.range (storesProg G.storeDepth rest).prog.length).map ([stpSp x.1 y.1
          (G.storeDepth - x.2.1 : Nat)].length + ·) := by
      rw [List.range_succ_eq_map]; simp [Nat.add_comm]
    rw [hops, List.length_cons, e]
    exact this

/-- **The later steps' code runs their ops**, from any ghost. -/
theorem fits_steps (G : Geometry) (lbl : Kraken.Label) : ∀ (d : Nat) (rest : List Step),
    (∀ s ∈ rest, s.IsPro) → ∀ g₀,
    Fits G (rest.flatMap (stepProg lbl)) (stepsOps d rest) (segPcs (rest.map Step.seg)) g₀
  | _, [], _, g₀ => Fits.nil _ _ _
  | d, s :: rest, h, g₀ => by
    have := (fits_ofStep G lbl d (h s (by simp)) g₀).append
      (fits_steps G lbl (d + s.amount) rest (fun x hx => h x (by simp [hx])) _)
    simpa [stepsOps, segPcs, Step.seg, stepProg_length lbl defaultProbeLabel] using this

/-- A store op. -/
def ProOp.isStore : ProOp → Bool
  | .saves _ | .gps _ => true
  | _ => false

/-- Ops other than stores keep the ghost's store counts. -/
theorem runOps_counts : ∀ {os : List ProOp}, (∀ o ∈ os, o.isStore = false) → ∀ g,
    (runOps os g).saves = g.saves ∧ (runOps os g).gps = g.gps
  | [], _, _ => ⟨rfl, rfl⟩
  | o :: os, h, g => by
    have ho := h o (by simp)
    have ih := runOps_counts (os := os) (fun x hx => h x (by simp [hx])) (o.apply g)
    simp only [runOps, List.foldl_cons] at ih ⊢
    rw [ih.1, ih.2]
    cases o <;> simp_all [ProOp.isStore, ProOp.apply]

theorem ofStep_noStore (d : Nat) {st : Step} (h : st.IsPro) :
    ∀ o ∈ ProOp.ofStep d st, o.isStore = false := by
  intro o ho
  cases st with
  | pushRecord n => simp [ProOp.ofStep] at ho; subst ho; rfl
  | down n =>
    have := subSpOps_plain _ o ho
    cases o <;> simp_all [ProOp.plain, ProOp.isStore]
  | setFp => simp [ProOp.ofStep] at ho; subst ho; rfl
  | realign a k =>
    simp only [ProOp.ofStep, List.mem_append, List.mem_singleton] at ho
    rcases ho with ho | rfl
    · have := realignOps_plain d a o ho
      cases o <;> simp_all [ProOp.plain, ProOp.isStore]
    · rfl
  | probe => simp [ProOp.ofStep] at ho; subst ho; rfl
  | probeLoop q =>
    simp only [ProOp.ofStep, List.mem_append, List.mem_map] at ho
    rcases ho with ⟨_, _, rfl⟩ | ho
    · rfl
    · have key : ∀ r, ∀ o ∈ iterOps r, o.isStore = false := by
        intro r
        induction r with
        | zero => simp [iterOps]
        | succ r ih =>
          intro o ho
          simp only [iterOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with (rfl | rfl | rfl | rfl) | ho
          all_goals first | rfl | exact ih o ho
      exact key q o ho
  | fromFp => exact h.elim
  | up _ => exact h.elim
  | popRecord _ => exact h.elim

/-- The saves' stores keep the ghost's count of the GP stores. -/
theorem runOps_saves_gps {α : Type} (l : List α) : ∀ g : ProGhost,
    (runOps (storeOps .saves l) g).gps = g.gps := by
  simp only [storeOps, runOps]
  induction pairs l with
  | nil => intro; rfl
  | cons x xs ih => intro g; simp only [List.map_cons, List.foldl_cons]; rw [ih]; rfl

theorem saveSlots_snd (cfg : FrameConfig) (j : Nat) (hj : j < (geometry cfg).saveSlots.length) :
    ((geometry cfg).saveSlots[j]).2 = cfg.G + cfg.Sv - 8 * j := by
  simp [geometry_saveSlots, FrameConfig.saveSlots]

theorem saves_pair (cfg : FrameConfig) (j : Nat)
    (hj : j + 1 < ((geometry cfg).saveSlots.map fun ((r, k) : CalleeSaved × Nat) =>
      (r.xreg, k, [CfiDirective.offset r.dwarf (-(k : Int))])).length) :
    16 ≤ (((geometry cfg).saveSlots.map fun ((r, k) : CalleeSaved × Nat) =>
      (r.xreg, k, [CfiDirective.offset r.dwarf (-(k : Int))]))[j]).2.1 := by
  simp only [List.length_map] at hj
  have hl := saveSlots_length' cfg
  have := saveSlots_snd cfg j (by omega)
  rw [List.getElem_map]
  revert this
  generalize (geometry cfg).saveSlots[j] = p
  obtain ⟨r, k⟩ := p
  intro h
  simp only at h ⊢
  omega

/-- **The prologue's ops run at its executed indices** (`proOps`, `proPcs`): one instruction
per op, each running it after the ops before it. -/
theorem fits_enter (cfg : FrameConfig) (lbl : Kraken.Label) :
    Fits (geometry cfg) ((geometry cfg).enterProg lbl) (geometry cfg).proOps
      (geometry cfg).proPcs {} := by
  obtain ⟨hsv, hgp⟩ := cfg.save_offsets_ok
  have hsv' : ∀ g₀ : ProGhost, g₀.saves = 0 → Fits (geometry cfg) (geometry cfg).saveProg.prog
      (storeOps .saves (geometry cfg).saveSlots)
      (List.range (geometry cfg).saveProg.prog.length) g₀ := by
    intro g₀ hg
    have hmk := ProOp.runs_saves (geometry cfg)
    have := fits_stores (G := geometry cfg) (mk := ProOp.saves) (cnt := ProGhost.saves) hmk
      (fun _ _ => rfl)
      ((geometry cfg).saveSlots.map fun (r, k) =>
        (r.xreg, k, [CfiDirective.offset r.dwarf (-(k : Int))])) 0
      (fun j hj => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj)])
      (by
        intro x hx
        obtain ⟨⟨r, k⟩, hp, rfl⟩ := List.mem_map.mp hx
        have := hsv (r, k) hp
        exact ⟨by simp only at this ⊢; omega, this.2.2.1⟩)
      (fun j hj => saves_pair cfg j hj) g₀ hg
    rwa [storeOps_map] at this
  have hgp' : ∀ g₀ : ProGhost, g₀.gps = 0 → Fits (geometry cfg) (geometry cfg).gpSaveProg.prog
      (storeOps .gps (geometry cfg).gpRegs)
      (List.range (geometry cfg).gpSaveProg.prog.length) g₀ := by
    intro g₀ hg
    have hmk := ProOp.runs_gps (geometry cfg)
    refine fits_stores (G := geometry cfg) (mk := ProOp.gps) (cnt := ProGhost.gps) hmk
      (fun _ _ => rfl) _ 0
      (fun j hj => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj])
      (fun x hx => ?_) (fun j hj => ?hp) g₀ hg
    case hp =>
      have hl := gpRegs_length' cfg
      simp only [Geometry.gpRegs, List.length_map, List.length_range] at hj hl ⊢
      simp only [List.getElem_map, List.getElem_range, geometry_gpSlot, FrameConfig.gpSlot]
      omega
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' : i < 8 - cfg.ngrn := by
      have := cfg.G_eq
      simp only [List.mem_range, geometry_gpCount] at hi
      omega
    have h8 := ((cfg.gpSave_end).2.1 i hi').2
    exact ⟨by simpa [geometry_gpSlot] using h8, by simpa [geometry_gpSlot] using (hgp i hi').1⟩
  have hpro := cfg.prologue_isPro
  rw [Geometry.proPcs, Geometry.enterSegs, Geometry.enterProg_eq, Geometry.proOps]
  simp only [geometry_prologue] at hpro ⊢
  cases hp : cfg.prologue with
  | nil =>
    have := (hsv' {} rfl).append ((hgp' _ (by rw [runOps_saves_gps])).append
      (Fits.nil _ ([] : Code) _))
    simpa [segPcs] using this
  | cons s rest =>
    rw [hp] at hpro
    have hc := runOps_counts (ofStep_noStore (geometry cfg).storeDepth (hpro s (by simp))) {}
    have h2 := hsv' (runOps (ProOp.ofStep (geometry cfg).storeDepth s) {}) hc.1
    have h3 := hgp' (runOps (storeOps .saves (geometry cfg).saveSlots)
      (runOps (ProOp.ofStep (geometry cfg).storeDepth s) {})) (by rw [runOps_saves_gps]; exact hc.2)
    have h4 := fits_steps (geometry cfg) lbl (geometry cfg).storeDepth rest
      (fun x hx => hpro x (by simp [hx])) (runOps (storeOps .gps (geometry cfg).gpRegs)
        (runOps (storeOps .saves (geometry cfg).saveSlots)
          (runOps (ProOp.ofStep (geometry cfg).storeDepth s) {})))
    have := (fits_ofStep (geometry cfg) lbl (geometry cfg).storeDepth (hpro s (by simp)) {}).append
      (h2.append (h3.append h4))
    simpa [segPcs, Step.seg, stepProg_length lbl defaultProbeLabel] using this

/-! ## What the prologue touches -/

theorem add_ofNat_toNat {x : BitVec 64} {n : Nat} (h : x.toNat + n < 2 ^ 64) :
    (x + BitVec.ofNat 64 n).toNat = x.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  exact Nat.mod_eq_of_lt h

theorem add_neg_ofNat_toNat {x : BitVec 64} {n : Nat} (h : n ≤ x.toNat) :
    (x + -BitVec.ofNat 64 n).toNat = x.toNat - n := by
  rw [← BitVec.sub_eq_add_neg]
  exact below_toNat h

section
variable {p : Code} [l : WellFormedLayout p] {R : SymbolResolver} {k : Nat} {u : MachineData}
  {ns : List Node} {st' : MachineState}

theorem touched_push {m : Nat} (hd : p[k]? = some (stpSp .X29 .X30 (-(m : Int)) (some .Pre)))
    (hm : m ≤ spN u) (h16 : 16 ≤ m)
    (hp : Path (effA (Executable.withResolver p.toExecutable R) ⟨u, p.toExecutable.addrOf k⟩) ns
      (.next st')) :
    touched ns = [spN u - m, spN u - m + 8] := by
  have h := path_at hd (size_pos_of_instr hd) hp
  have ha : (spAt u (.ofInt (-(m : Int))) (some .Pre)).toNat = spN u - m := by
    simp only [spAt, immAddr_pre, getRegOrSp64_sp, toBitVec_ofInt_neg]
    exact add_neg_ofNat_toNat hm
  have := u.regs.SP.toBitVec.isLt
  have hs : spN u = u.regs.SP.toBitVec.toNat := rfl
  have := stpSp_touches (s := u) (L := p.toExecutable.labels) (R := R) (a := xz .X29) (b := xz .X30)
    (c := .ofInt (-(m : Int))) (i := some .Pre) (by rw [ha]; unfold spN at *; omega) ns st' h
  rw [this, ha]

theorem touched_stp {a b : XReg} {off : Nat} (hd : p[k]? = some (stpSp a b (off : Int)))
    (hoff : spN u + off + 16 ≤ 2 ^ 64)
    (hp : Path (effA (Executable.withResolver p.toExecutable R) ⟨u, p.toExecutable.addrOf k⟩) ns
      (.next st')) :
    touched ns = [spN u + off, spN u + off + 8] := by
  have h := path_at hd (size_pos_of_instr hd) hp
  have ha : (spAt u (.ofInt (off : Int)) none).toNat = spN u + off := by
    simp only [spAt, immAddr_none, getRegOrSp64_sp, toBitVec_ofInt_nat]
    exact add_ofNat_toNat (by unfold spN at hoff; omega)
  have := stpSp_touches (s := u) (L := p.toExecutable.labels) (R := R) (a := xz a) (b := xz b)
    (c := .ofInt (off : Int)) (i := none) (by rw [ha]; omega) ns st' h
  rw [this, ha]

theorem touched_str {a : XReg} {off : Nat} (hd : p[k]? = some (strSp a off))
    (hoff : spN u + off + 8 ≤ 2 ^ 64)
    (hp : Path (effA (Executable.withResolver p.toExecutable R) ⟨u, p.toExecutable.addrOf k⟩) ns
      (.next st')) :
    touched ns = [spN u + off] := by
  have h := path_at hd (size_pos_of_instr hd) hp
  have ha : (spAt u (.ofInt (off : Int)) none).toNat = spN u + off := by
    simp only [spAt, immAddr_none, getRegOrSp64_sp, toBitVec_ofInt_nat]
    exact add_ofNat_toNat (by unfold spN at hoff; omega)
  have := strSp_touches (s := u) (L := p.toExecutable.labels) (R := R) (d := xz a) (w := .W64)
    (c := .ofInt (off : Int)) (i := none) (by rw [ha]; show spN u + off + 8 ≤ 2 ^ 64; exact hoff)
        ns st' h
  rw [this, ha]
end

/-- The body's `sp` is at least `E − N − realignMax`. -/
theorem bodySp_ge (cfg : FrameConfig) {E : BitVec 64} (hE : E.toNat % 16 = 0)
    (hN : cfg.N ≤ E.toNat) :
    E.toNat - cfg.N - cfg.realignMax ≤ ((geometry cfg).bodySp E).toNat := by
  have hlt := E.isLt
  have hg := cfg.realignGap_le hE hN
  have hb : cfg.bodyFromE E.toNat ≤ E.toNat - cfg.N := by
    unfold FrameConfig.bodyFromE alignDown; split <;> omega
  rw [Geometry.bodySp, geometry_bodyFromE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  revert hg
  unfold FrameConfig.bodyFromE FrameConfig.gap alignDown
  split <;> omega

/-- **What the prologue touches**: every raw prefix of the prologue's run, at index `i` of `W`
and linked against any resolver, from an entry `sp = E` with room for the frame and the caller's
reservation (`enter_states`' premises), touches only `[B, E)` (the frame, `B` the body's `sp`),
each touch at most a page below the lowest so far from `E` (`Stride 4096 E`). At the
prologue's end, in a frame with a record (any that may call) `sp` is less than 1 KiB below the
lowest touch, and in a dynamic or realigned frame at or above it. -/
theorem val_depth {G : Geometry} {E : BitVec 64} {d : Nat} (h : d ≤ E.toNat) :
    ((SpAt.depth d).value G E).toNat = E.toNat - d := below_toNat h

/-- **One step's touches keep the bounds**: the stride, the frame's range and the lowest
touch against the new `sp` and gap, from the touches `T` of the step. -/
theorem step_inv {E B sp' gap' : Nat} {log T : List Nat} (hS : Stride 4096 E log)
    (hb : ∀ a ∈ log, B ≤ a ∧ a < E) (hT : Stride 4096 (lowest E log) T)
    (hTb : ∀ a ∈ T, B ≤ a ∧ a < E) (hlow : lowest (lowest E log) T ≤ sp' + gap') :
    Stride 4096 E (log ++ T) ∧ (∀ a ∈ log ++ T, B ≤ a ∧ a < E) ∧
      lowest E (log ++ T) ≤ sp' + gap' := by
  refine ⟨hS.append hT, fun a ha => ?_, by rw [lowest_append]; exact hlow⟩
  rcases List.mem_append.mp ha with h | h
  · exact hb a h
  · exact hTb a h

theorem enter_touches (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog)
    {e : Nat} {R : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t) {log : List Nat} {u : MachineState}
    (hr : ReachT machine (Executable.withResolver W.toExecutable Rs)
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length))
      ⟨t, W.toExecutable.addrOf i⟩ log u) :
    Stride 4096 (spN t) log ∧
      (∀ a ∈ log, ((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat ≤ a ∧ a < spN t) ∧
      (u.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length) →
        (c.cfg.record = true → lowest (spN t) log < spN u.data + probeMin) ∧
        (c.cfg.dynamic = true ∨ c.cfg.realign = true → lowest (spN t) log ≤ spN u.data)) := by
  have hlt := t.regs.SP.toBitVec.isLt
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have hNr : c.cfg.N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat := by
    simp only [geometry_N] at hroom; omega
  have hB := bodySp_ge c.cfg hcall.1 hN
  have hB' := bodySp_le c.cfg hN
  obtain ⟨hsp0, hend1, hend2⟩ := proOps_spaced c
  have hfit := fits_enter c.cfg lbl
  have hlen := proOps_length c.cfg
  have hprog : (enter c lbl).prog = (geometry c.cfg).enterProg lbl := rfl
  let gp := fun (k : Nat) => gapRun (geometry c.cfg) c.cfg.realignMax
      ((geometry c.cfg).proOps.take k) {} 0
  let I := fun (tr : List (MachineState × List Bool)) (log : List Nat) (st : MachineState) =>
    Stride 4096 (spN t) log ∧
        (∀ a ∈ log, ((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat ≤ a ∧ a < spN t) ∧
      lowest (spN t) log ≤ spN st.data + gp tr.length
  have hst := fun {tr} {st} (h : VerifiedAsm.Reach machine
      (Executable.withResolver W.toExecutable Rs)
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length))
      ⟨t, W.toExecutable.addrOf i⟩ tr st) => enter_states c Rs hW hroom hcall (fun _ h => h) h
  have hE : spN t = t.regs.SP.toBitVec.toNat := rfl
  -- the instruction of each executed index
  have hat : ∀ k, k < (geometry c.cfg).enterSteps → ∃ o x ins, (geometry c.cfg).proOps[k]? = some o
      ∧ proPc c k = x ∧
      x < (enter c lbl).prog.length ∧ W[i + x]? = some (.instr ins) ∧
      o.Runs (geometry c.cfg) ((geometry c.cfg).proGhost k) ins := by
    intro k hk
    obtain ⟨o, ho⟩ : ∃ o, (geometry c.cfg).proOps[k]? = some o :=
      ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact hk)⟩
    obtain ⟨x, hx⟩ : ∃ x, (geometry c.cfg).proPcs[k]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
    obtain ⟨ins, hins, hrun⟩ := hfit.2 k o x ho hx
    have hxl : x < (enter c lbl).prog.length := (List.getElem?_eq_some_iff.mp hins).1
    refine ⟨o, x, ins, ho, ?_, hxl, ?_, hrun⟩
    · simp only [proPc, Geometry.proPc, List.getD_eq_getElem?_getD, hx]; rfl
    · rw [hW x hxl, ← List.getElem?_eq_getElem hxl]; exact hins
  have hend : ∀ k, (geometry c.cfg).enterSteps ≤ k → proPc c k = (enter c lbl).prog.length := by
    intro k hk
    simp only [proPc, Geometry.proPc]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk, Option.getD_none, hprog,
      (geometry c.cfg).enterProg_length lbl defaultProbeLabel]
  obtain ⟨tr, hreach, hI⟩ := ReachT.induct_reach (I := I) (by
      refine ⟨trivial, fun a h => by simp at h, ?_⟩
      simp [gp, gapRun]) (fun tr log st ns st' hreach hI hns hp => by
      obtain ⟨hk, hpc, -, hpro⟩ := hst hreach
      obtain ⟨-, -, -, hpro'⟩ := hst (hreach.step hns hp.resolvesTo)
      rw [List.length_append, List.length_singleton] at hpro'
      have hk' : tr.length < (geometry c.cfg).enterSteps := by
        rcases Nat.lt_or_ge tr.length (geometry c.cfg).enterSteps with h | h
        · exact h
        · exact absurd (by rw [hpc, hend _ h]) hns
      obtain ⟨o, x, ins, ho, hpcx, hxl, hWx, hrun⟩ := hat _ hk'
      obtain ⟨dt, pc⟩ := st
      simp only at hpc hpro
      rw [hpcx] at hpc
      subst hpc
      simp only [I] at hI ⊢
      rw [List.length_append, List.length_singleton]
      obtain ⟨hS, hb, hL⟩ := hI
      have hspu : dt.regs.SP.toBitVec =
          ((geometry c.cfg).proGhost tr.length).sp.value (geometry c.cfg) t.regs.SP.toBitVec :=
        hpro.2.2.2.2.2.1
      have hspu' : st'.data.regs.SP.toBitVec =
          ((geometry c.cfg).proGhost (tr.length + 1)).sp.value (geometry c.cfg)
            t.regs.SP.toBitVec := hpro'.2.2.2.2.2.1
      have hg' : (geometry c.cfg).proGhost (tr.length + 1) =
          o.apply ((geometry c.cfg).proGhost tr.length) := runOps_take_succ ho {}
      have hok : o.gapOk (geometry c.cfg) ((geometry c.cfg).proGhost tr.length) (gp tr.length) :=
        hsp0.get ho
      have hgap : gp (tr.length + 1) = o.gapAfter (geometry c.cfg) c.cfg.realignMax
          ((geometry c.cfg).proGhost tr.length) (gp tr.length) := gapRun_take_succ ho {} 0
      have hbd := hpro.sp_bounds hN
      have hbd' := hpro'.sp_bounds hN
      have hcl := proGhost_sp c tr.length
      have hcl' := proGhost_sp c (tr.length + 1)
      rw [hg'] at hspu' hcl'
      rw [hgap]
      generalize (geometry c.cfg).proGhost tr.length = g at *
      generalize gp tr.length = x0 at *
      have hV : spN dt = dt.regs.SP.toBitVec.toNat := rfl
      have hGN : (geometry c.cfg).N = c.cfg.N := rfl
      have hSD : (geometry c.cfg).storeDepth = c.cfg.storeDepth := rfl
      have hV' : spN st'.data = st'.data.regs.SP.toBitVec.toNat := rfl
      rw [hE] at hS hb hL ⊢
      rw [hV] at hL
      rw [hV']
      rw [hspu] at hbd hL
      rw [hspu'] at hbd' ⊢
      have hNpos : ∀ {d}, g.sp = .depth d → d ≤ c.cfg.N := fun h => by
        rcases hcl with h' | ⟨d', hd', h'⟩ <;> rw [h] at h' <;> cases h'; exact hd'
      cases o with
      | push m =>
        obtain ⟨hm, h16, hg0⟩ := hok
        simp only [ProOp.gapAfter]
        simp only [ProOp.apply, hg0, SpAt.down, Nat.zero_add] at hspu' hbd' hcl' ⊢
        have hmN : m ≤ c.cfg.N := by
          rcases hcl' with h' | ⟨d', hd', h'⟩ <;> cases h'; exact hd'
        rw [hg0, val_depth (by omega)] at hbd hL
        rw [val_depth (by omega)] at hbd' ⊢
        have hWx' : W[i + x]? = some (stpSp .X29 .X30 (-(m : Int)) (some .Pre)) := by
          rw [hWx, hrun]
        have ht := touched_push (R := Rs) hWx'
          (show m ≤ spN dt by rw [hV, hspu, hg0, val_depth (by omega)]; omega) h16 hp
        rw [hV, hspu, hg0, val_depth (by omega)] at ht
        rw [ht]
        refine step_inv hS hb ?_ ?_ ?_
        · simp only [stride_cons, stride_nil, and_true]; omega
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> omega
        · simp only [lowest_cons, lowest_nil]; omega
      | probe =>
        obtain ⟨hx4, hpos⟩ := hok
        have hWx' : W[i + x]? = some probeInstr := by rw [hWx, hrun]
        obtain ⟨ht, rfl⟩ := touched_probe (R := Rs) hWx' hp
        rw [ht, hspu]
        simp only [ProOp.gapAfter, ProOp.apply]
        refine step_inv hS hb ?_ ?_ ?_
        · simp only [stride_cons, stride_nil, and_true]; omega
        · intro a ha
          simp only [List.mem_singleton] at ha
          subst ha
          refine ⟨hbd.1, ?_⟩
          revert hpos
          rcases hcl with h' | ⟨d', hd', h'⟩ <;> rw [h'] <;> intro hpos
          · show ((geometry c.cfg).bodySp _).toNat < _; simp only [geometry_N] at hpos; omega
          · rw [val_depth (by omega)]; omega
        · simp only [lowest_cons, lowest_nil]; omega
      | saves m =>
        obtain ⟨hx4, hgD⟩ := hok
        have hD := hNpos hgD
        simp only [ProOp.apply] at hspu' hbd' ⊢
        rw [hgD, val_depth (by omega)] at hbd hL ⊢
        simp only [ProOp.gapAfter]
        rcases hrun with ⟨⟨a, b, hi⟩, hoff⟩ | ⟨⟨a, hi⟩, hoff⟩
        · have ht := touched_stp (R := Rs) (show W[i + x]? = some (stpSp a b _) by rw [hWx, hi])
            (show spN dt + _ + 16 ≤ 2 ^ 64 by
              rw [hV, hspu, hgD, val_depth (by omega)]
              omega) hp
          rw [hV, hspu, hgD, val_depth (by omega)] at ht
          rw [ht]
          refine step_inv hS hb ?_ ?_ ?_
          · simp only [stride_cons, stride_nil, and_true]; omega
          · intro a ha
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> omega
          · simp only [lowest_cons, lowest_nil]; omega
        · have ht := touched_str (R := Rs) (show W[i + x]? = some (strSp a _) by rw [hWx, hi])
            (show spN dt + _ + 8 ≤ 2 ^ 64 by
              rw [hV, hspu, hgD, val_depth (by omega)]
              omega) hp
          rw [hV, hspu, hgD, val_depth (by omega)] at ht
          rw [ht]
          refine step_inv hS hb ?_ ?_ ?_
          · simp only [stride_cons, stride_nil, and_true]; omega
          · intro a ha
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> omega
          · simp only [lowest_cons, lowest_nil]; omega
      | gps m =>
        obtain ⟨hx4, hgD⟩ := hok
        have hD := hNpos hgD
        simp only [ProOp.apply] at hspu' hbd' ⊢
        rw [hgD, val_depth (by omega)] at hbd hL ⊢
        simp only [ProOp.gapAfter]
        rcases hrun with ⟨⟨a, b, hi⟩, hoff⟩ | ⟨⟨a, hi⟩, hoff⟩
        · have ht := touched_stp (R := Rs) (show W[i + x]? = some (stpSp a b _) by rw [hWx, hi])
            (show spN dt + _ + 16 ≤ 2 ^ 64 by
              rw [hV, hspu, hgD, val_depth (by omega)]
              omega) hp
          rw [hV, hspu, hgD, val_depth (by omega)] at ht
          rw [ht]
          refine step_inv hS hb ?_ ?_ ?_
          · simp only [stride_cons, stride_nil, and_true]; omega
          · intro a ha
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> omega
          · simp only [lowest_cons, lowest_nil]; omega
        · have ht := touched_str (R := Rs) (show W[i + x]? = some (strSp a _) by rw [hWx, hi])
            (show spN dt + _ + 8 ≤ 2 ^ 64 by
              rw [hV, hspu, hgD, val_depth (by omega)]
              omega) hp
          rw [hV, hspu, hgD, val_depth (by omega)] at ht
          rw [ht]
          refine step_inv hS hb ?_ ?_ ?_
          · simp only [stride_cons, stride_nil, and_true]; omega
          · intro a ha
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> omega
          · simp only [lowest_cons, lowest_nil]; omega
      | down n =>
        rw [touched_free hWx hrun hp]
        refine step_inv hS hb trivial (fun a ha => by simp at ha) ?_
        simp only [lowest_nil, ProOp.gapAfter]
        simp only [ProOp.apply] at hspu' hcl' ⊢
        rcases hcl with h' | ⟨d, hd, h'⟩ <;> rw [h'] at hL hcl' ⊢
        · show _ ≤ ((geometry c.cfg).bodySp _).toNat + _
          exact Nat.le_trans hL (by show ((geometry c.cfg).bodySp _).toNat + x0 ≤ _; omega)
        · simp only [SpAt.down] at hcl' ⊢
          have : d + n ≤ c.cfg.N := by
            rcases hcl' with h'' | ⟨d', hd', h''⟩ <;> cases h''; exact hd'
          rw [val_depth (by omega)] at hL ⊢
          omega
      | realign =>
        rw [touched_free hWx hrun hp]
        refine step_inv hS hb trivial (fun a ha => by simp at ha) ?_
        simp only [lowest_nil, ProOp.gapAfter]
        simp only [ProOp.apply]
        show _ ≤ ((geometry c.cfg).bodySp _).toNat + _
        rcases hcl with h' | ⟨d, hd, h'⟩ <;> rw [h'] at hL ⊢
        · exact Nat.le_trans hL (by show ((geometry c.cfg).bodySp _).toNat + x0 ≤ _; omega)
        · rw [val_depth (by omega)] at hL
          simp only [geometry_N]
          omega
      | scratch v =>
        rw [touched_free hWx hrun hp]
        refine step_inv hS hb trivial (fun a ha => by simp at ha) ?_
        simpa [ProOp.gapAfter, ProOp.apply] using hL
      | setFp =>
        rw [touched_free hWx hrun hp]
        refine step_inv hS hb trivial (fun a ha => by simp at ha) ?_
        simpa [ProOp.gapAfter, ProOp.apply] using hL
      | branch =>
        rw [touched_free hWx hrun hp]
        refine step_inv hS hb trivial (fun a ha => by simp at ha) ?_
        simpa [ProOp.gapAfter, ProOp.apply] using hL) hr
  obtain ⟨hk, hpc, -, -⟩ := hst hreach
  refine ⟨hI.1, hI.2.1, fun hu => ?_⟩
  have hk' : tr.length = (geometry c.cfg).enterSteps := by
    rcases Nat.lt_or_ge tr.length (geometry c.cfg).enterSteps with h | h
    · exfalso
      obtain ⟨o, x, ins, -, hpcx, hxl, hWx, -⟩ := hat _ h
      rw [hpcx] at hpc
      exact addrOf_ne_of_lt hWx (size_pos_of_instr hWx) (show i + x < i + _ by omega)
        (hu.symm.trans hpc)
    · have : enterSteps c = (geometry c.cfg).enterSteps := rfl
      omega
  have hgp : gp tr.length = gapRun (geometry c.cfg) c.cfg.realignMax (geometry c.cfg).proOps {} 0
      := by
    simp only [gp, hk']; rw [← hlen, List.take_length]
  have h3 := hI.2.2
  rw [hgp] at h3
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hend1 h; omega
  · have := hend2 h; omega


/-- **The docs' bounds**: from any incoming touch `lo₀ ≤ E + 1024` (the caller convention), the
prologue's first new lowest is at most 1024 + 4096 below `lo₀`, and every later one at most a
page below the one before. -/
theorem enter_gaps (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog)
    {e : Nat} {R : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t) {log : List Nat} {u : MachineState}
    (hr : ReachT machine (Executable.withResolver W.toExecutable Rs)
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length))
      ⟨t, W.toExecutable.addrOf i⟩ log u)
    {lo₀ : Nat} (hlo : lo₀ ≤ spN t + probeMin) : Gaps (probeMin + 4096) 4096 lo₀ log :=
  have h := enter_touches c Rs hW hroom hcall hr
  h.1.gaps (fun a ha => (h.2.1 a ha).2) hlo

/-! ## The caller's guard at calls -/

/-- **The caller's guard** (1 KiB, Q5 a): `sp` is at most 1 KiB below the lowest address
touched, `lo`. It holds at every actual call (`bl`, `blr`) of a function with a frame record. -/
def CallGuard (lo sp : Nat) : Prop := lo ≤ sp + probeMin

/-- More touches keep the guard. -/
theorem CallGuard.touch {lo sp : Nat} (h : CallGuard lo sp) (l : List Nat) :
    CallGuard (lowest lo l) sp :=
  Nat.le_trans (lowest_le lo l) h

/-- A higher `sp` keeps the guard (a release, or the epilogue's moves up). -/
theorem CallGuard.up {lo sp sp' : Nat} (h : CallGuard lo sp) (hsp : sp ≤ sp') :
    CallGuard lo sp' := by
  unfold CallGuard at *; omega

theorem lowest_eq_or_mem : ∀ (lo : Nat) (l : List Nat), lowest lo l = lo ∨ lowest lo l ∈ l
  | _, [] => .inl rfl
  | lo, a :: l => by
    rcases lowest_eq_or_mem (min lo a) l with h | h
    · rw [lowest_cons, h]
      rcases Nat.le_total lo a with h' | h'
      · exact .inl (Nat.min_eq_left h')
      · exact .inr (by rw [Nat.min_eq_right h']; simp)
    · exact .inr (by rw [lowest_cons]; exact List.mem_cons_of_mem _ h)

/-- **The guard at a static call site**: in a frame with a record, after the prologue, with
any later touches (the body's, which does not move `sp`), `sp` is within the guard. -/
theorem callGuard_static (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog)
    {e : Nat} {R : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t) {log : List Nat} {u : MachineState}
    (hr : ReachT machine (Executable.withResolver W.toExecutable Rs)
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length))
      ⟨t, W.toExecutable.addrOf i⟩ log u)
    (hu : u.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length))
    (hrec : c.cfg.record = true) (l : List Nat) :
    CallGuard (lowest (lowest (spN t) log) l) (spN u.data) :=
  CallGuard.touch (Nat.le_of_lt (((enter_touches c Rs hW hroom hcall hr).2.2 hu).1 hrec)) l

/-- **The guard after a dynamic allocation**: from a guard at its start `sp = C`, a descent to
`T ≤ C` whose touches reach `T` (`dynAlloc_touches`) leaves the guard at `T`. -/
theorem CallGuard.alloc {lo C T : Nat} {log : List Nat} (h : CallGuard lo C) (hT : T ≤ C)
    (hl : lowest C log ≤ T) : CallGuard (lowest lo log) T := by
  unfold CallGuard at *
  rcases lowest_eq_or_mem C log with he | hm
  · have := lowest_le lo log; omega
  · have := lowest_le_of_mem (lo := lo) hm; omega

/-- **The guard at a dynamic call site**: a dynamic allocation's run to its end, from `sp = C`
within the guard of the lowest touch `lo`, leaves its new `sp` within the guard of the lowest
touch, its own touches included. -/
theorem callGuard_dynAlloc {lbl : String} [WellFormedLayout (dynDescent lbl)] {C T : Nat}
    (hT : T ≤ C)
    (hC : C < 2 ^ 64) {u : MachineData} (h0 : DescK C T 0 u) {log : List Nat} {st : MachineState}
    (hr : ReachT machine (descExe lbl)
      (fun st => st.pc = (dynDescent lbl).toExecutable.addrOf (dynDescent lbl).length)
      ⟨u, (dynDescent lbl).toExecutable.addrOf 0⟩ log st)
    (hend : st.pc = (dynDescent lbl).toExecutable.addrOf (dynDescent lbl).length)
    {lo : Nat} (hg : CallGuard lo C) :
    CallGuard (lowest lo log) (spN st.data) := by
  obtain ⟨-, -, h⟩ := dynAlloc_touches (lbl := lbl) hT hC h0 hr
  obtain ⟨hsp, hl⟩ := h hend
  rw [hsp]
  exact hg.alloc hT hl

end AArch64Asm.Frame
