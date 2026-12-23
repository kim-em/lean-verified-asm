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
* **The prologue's states with no memory premise** (`enter_sim`, `enter_states_free`): the
  prologue's run from any state whose `sp` is 16-aligned with room for the frame below it
  matches, register for register, the run of `enter_states` from the same state with owned
  memory (`noMem` erases memory, and no prologue op reads it). No `Reserve` premise is needed.
* **What each step touches** (`touches_push`, `touches_stp`, `touches_str`, `touches_probe`,
  `touches_free`), as `Touches` facts that bound every path of the step, including one that
  faults, from the instruction lemmas of `AArch64Asm.Frame.Proof.Touch`.
* **`enter_touches`**: every raw prefix of the prologue's run touches only `[B, E)`, each touch
  at most a page below the lowest so far from `E`; at the end the lowest touch is less than 1 KiB
  above `sp` in a frame with a record, and one of the prologue's own touches (its first op is
  the record's push, `proOps_push`, below `E`, `proGhost_one`), and at most `sp` in a dynamic or
  realigned frame; `sp` there is the body's `B` (`enter_end_sp`). The premises are alignment
  and no-wrap of the incoming `sp` only. The proof follows the gap model of
  `AArch64Asm.Frame.Proof.Spacing` (`proOps_spaced`) along the run.
* **`enter_attempts`**: the same bounds for the touches of a logged prefix plus one attempted
  step (`ReachA`), so a probe that faults on the guard page is covered too. `enter_gaps` is the
  docs' form over `ReachA`, from any incoming touch `lo₀ ≤ E + 1024`.
* **The caller's guard** (`CallerGuard`): after the prologue of a frame with a record
  (`callerGuard_static`) and after a dynamic allocation embedded in a function
  (`callerGuard_dynAlloc`), with any later touches and any higher `sp`.
* **The guard along a body's trace** (`guard_trace`): an invariant `Own` of the body's own
  states and own touches (`ReachO`), preserved by each own step, carries over calls by the
  callee's `Guarantee` (`InCallee`): while the callee runs, the caller's state is suspended and
  its touches are not the caller's, and its return gives back `sp` and the guard; every state is
  own or a callee's (`CalleeRun`). `tests/A64DynRecursionTests.lean` applies it to the
  recursive `rd` body (`rd_callerGuard_entry`).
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

theorem pairs_map_store {α β : Type} (f : α → β) : ∀ l : List α,
    pairs (l.map f) = (pairs l).map fun x => (f x.1, x.2.map f)
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: l => by simp [pairs, pairs_map_store f l]

theorem storeOps_map {α β : Type} (mk : Nat → ProOp) (f : α → β) (l : List α) :
    storeOps mk (l.map f) = storeOps mk l := by
  simp [storeOps, pairs_map_store, Function.comp_def]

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

/-! ## The prologue's states, with no premise on memory -/

/-- **A prologue instruction ignores memory**: from two states that differ only in memory
(`noMem`), its steps go to the same pc and to states that differ only in memory. Stores change
only memory and the writeback, the probe changes nothing, the rest is register-only. -/
theorem ProOp.Runs.noMem [PACFunction] {G : Geometry} {o : ProOp} {g : ProGhost} {ins : Instr}
    (hrun : o.Runs G g ins) {L : Kraken.Labels} {R : SymbolResolver} {q : Std.Rco Int64}
    {pc' : Int64} {s s₂ : MachineData} (hs : Touch.noMem s = Touch.noMem s₂) {ns ns₂ : List Node}
    {st st₂ : MachineState} (hp : Path (T L R (.instr ins) s q pc') ns (.next st))
    (hp₂ : Path (T L R (.instr ins) s₂ q pc') ns₂ (.next st₂)) :
    Touch.noMem st.data = Touch.noMem st₂.data ∧ st.pc = st₂.pc := by
  have store : ∀ (f : Reg64s → Reg64s),
      st.pc = pc' ∧ Touch.noMem st.data = Touch.noMem { s with regs := f s.regs } →
      st₂.pc = pc' ∧ Touch.noMem st₂.data = Touch.noMem { s₂ with regs := f s₂.regs } →
      Touch.noMem st.data = Touch.noMem st₂.data ∧ st.pc = st₂.pc :=
    fun f h h₂ => ⟨h.2.trans ((noMem_withRegs hs f).trans h₂.2.symm), h.1.trans h₂.1.symm⟩
  have spStore : ∀ {D off : Nat}, SpStore D off ins →
      Touch.noMem st.data = Touch.noMem st₂.data ∧ st.pc = st₂.pc := by
    rintro D off (⟨⟨a, b, hi⟩, -⟩ | ⟨⟨a, hi⟩, -⟩)
    · rw [hi] at hp hp₂
      exact store (fun r => immWb r .SP (.ofInt (off : Int)) none)
        (stpSp_next (a := xz a) (b := xz b) (c := .ofInt (off : Int)) (i := none) hp)
        (stpSp_next (a := xz a) (b := xz b) (c := .ofInt (off : Int)) (i := none) hp₂)
    · rw [hi] at hp hp₂
      exact store (fun r => immWb r .SP (.ofInt (off : Int)) none)
        (strSp_next (w := .W64) (d := xz a) (c := .ofInt (off : Int)) (i := none) hp)
        (strSp_next (w := .W64) (d := xz a) (c := .ofInt (off : Int)) (i := none) hp₂)
  cases o with
  | probe =>
    have hd : (.instr ins : Directive) = probeInstr := hrun
    rw [hd] at hp hp₂
    rw [probe_next_eq hp, probe_next_eq hp₂]
    exact ⟨hs, rfl⟩
  | push n =>
    have hd : (.instr ins : Directive) = stpSp .X29 .X30 (-(n : Int)) (some .Pre) := hrun
    rw [hd] at hp hp₂
    exact store (fun r => immWb r .SP (.ofInt (-(n : Int))) (some .Pre))
      (stpSp_next (a := xz .X29) (b := xz .X30) (c := .ofInt (-(n : Int))) (i := some .Pre) hp)
      (stpSp_next (a := xz .X29) (b := xz .X30) (c := .ofInt (-(n : Int))) (i := some .Pre) hp₂)
  | saves m => exact spStore hrun
  | gps m => exact spStore hrun
  | down n => exact touchFree_noMem hrun hs hp hp₂
  | realign => exact touchFree_noMem hrun hs hp hp₂
  | scratch v => exact touchFree_noMem hrun hs hp hp₂
  | setFp => exact touchFree_noMem hrun hs hp hp₂
  | branch => exact touchFree_noMem hrun hs hp hp₂

/-- A determined step has a resolution, to its state. -/
theorem path_of_stepToAt [PACFunction] {R : SymbolResolver} {p : Code} [Layout p] {k k' : Nat}
    {s s' : MachineData} (h : StepToAt R p k k' s s') :
    ∃ ns, Path (effA R p.toExecutable ⟨s, p.toExecutable.addrOf k⟩) ns
      (.next ⟨s', p.toExecutable.addrOf k'⟩) := by
  obtain ⟨ns, o, hp⟩ := path_exists
    (effA R p.toExecutable ⟨s, p.toExecutable.addrOf k⟩)
  cases o with
  | reject => exact (VerifiedAsm.step_not_reject (M := machine) h hp.resolvesTo).elim
  | next st =>
    have := VerifiedAsm.step_next (M := machine) (P := (· = ⟨s', p.toExecutable.addrOf k'⟩)) h
      hp.resolvesTo
    subst this
    exact ⟨ns, hp⟩

/-- **The instruction of each executed index** of the prologue at index `i` of `W`, and the op it
runs (`fits_enter`). -/
theorem enter_instr (c : CheckedFrameConfig) {W : Code} {lbl : Kraken.Label} {i : Nat}
    (hW : CodeAt W i (enter c lbl).prog) {k : Nat} (hk : k < (geometry c.cfg).enterSteps) :
    ∃ o x ins, (geometry c.cfg).proOps[k]? = some o ∧ proPc c k = x ∧
      x < (enter c lbl).prog.length ∧ W[i + x]? = some (.instr ins) ∧
      o.Runs (geometry c.cfg) ((geometry c.cfg).proGhost k) ins := by
  have hfit := fits_enter c.cfg lbl
  have hlen := proOps_length c.cfg
  obtain ⟨o, ho⟩ : ∃ o, (geometry c.cfg).proOps[k]? = some o :=
    ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact hk)⟩
  obtain ⟨x, hx⟩ : ∃ x, (geometry c.cfg).proPcs[k]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
  obtain ⟨ins, hins, hrun⟩ := hfit.2 k o x ho hx
  have hxl : x < (enter c lbl).prog.length := (List.getElem?_eq_some_iff.mp hins).1
  refine ⟨o, x, ins, ho, ?_, hxl, ?_, hrun⟩
  · simp only [proPc, Geometry.proPc, List.getD_eq_getElem?_getD, hx]; rfl
  · rw [hW x hxl, ← List.getElem?_eq_getElem hxl]; exact hins

/-- Past the executed instructions, the prologue's end. -/
theorem proPc_of_ge (c : CheckedFrameConfig) (lbl : Kraken.Label) {k : Nat}
    (hk : (geometry c.cfg).enterSteps ≤ k) : proPc c k = (enter c lbl).prog.length := by
  simp only [proPc, Geometry.proPc]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk, Option.getD_none,
    show (enter c lbl).prog = (geometry c.cfg).enterProg lbl from rfl,
    (geometry c.cfg).enterProg_length lbl defaultProbeLabel]

/-- **The simulation**: a run from `t` is matched, step for step, by one from a state `t'` that
differs only in memory and holds the frame's reservation, to states that differ only in memory,
at the same pc. -/
theorem enter_sim [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog)
    {t t' : MachineData} (hm0 : Touch.noMem t' = Touch.noMem t) {ra : Int64}
    (hroom' : (geometry c.cfg).N + c.cfg.realignMax + 0 ≤ t'.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg 0 t') Std.ExtHashMap.emp ra t')
    {tr₀ : List (MachineState × List Bool)} {u₀ : MachineState}
    (h₀ : VerifiedAsm.Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length))
      ⟨t, W.toExecutable.addrOf i⟩ tr₀ u₀) :
    ∃ tr' u', VerifiedAsm.Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length))
      ⟨t', W.toExecutable.addrOf i⟩ tr' u' ∧ tr'.length = tr₀.length ∧
      Touch.noMem u'.data = Touch.noMem u₀.data ∧ u'.pc = u₀.pc := by
  suffices H : ∀ {tr u}, VerifiedAsm.Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length))
      ⟨t, W.toExecutable.addrOf i⟩ tr u →
      ∃ tr' u', VerifiedAsm.Reach machine Rs W.toExecutable
        (fun st => st.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length))
        ⟨t', W.toExecutable.addrOf i⟩ tr' u' ∧ tr'.length = tr.length ∧
        Touch.noMem u'.data = Touch.noMem u.data ∧ u'.pc = u.pc from H h₀
  intro tr u hr
  induction hr with
  | refl => exact ⟨[], _, .refl, rfl, hm0, rfl⟩
  | @step tr st st₁ ls _ hns hres ih =>
    obtain ⟨tr', u', hr', hlen, hm, hpc⟩ := ih
    obtain ⟨-, hpcu, -, -⟩ := enter_states c Rs hW hroom' hcall (fun _ h => h) hr'
    have hk : tr'.length < enterSteps c := by
      rcases Nat.lt_or_ge tr'.length (enterSteps c) with h | h
      · exact h
      · exact absurd (by rw [← hpc, hpcu, proPc_of_ge c lbl h]) hns
    obtain ⟨s', hs'⟩ := enter_next c Rs hW hroom' hcall (fun _ h => h) hr' hk
    obtain ⟨ns', hp'⟩ := path_of_stepToAt hs'
    obtain ⟨o, x, ins, -, hpcx, -, hWx, hrun⟩ := enter_instr c hW hk
    obtain ⟨ns, -, hp⟩ := Writes.ResolvesTo.path hres
    obtain ⟨dt, pc⟩ := st
    simp only at hpc
    rw [hpcx] at hp' hpcu
    rw [← hpc, hpcu] at hp
    have h1 := path_at hWx (size_pos_of_instr hWx) hp'
    have h2 := path_at hWx (size_pos_of_instr hWx) hp
    obtain ⟨hm', hpc'⟩ := hrun.noMem hm h1 h2
    refine ⟨tr' ++ [(u', Writes.labelsOf ns')], _, hr'.step (by rw [hpc]; exact hns) ?_,
      by simp [hlen], hm', hpc'⟩
    have : u' = ⟨u'.data, W.toExecutable.addrOf (i + x)⟩ := by rw [← hpcu]
    rw [this]
    exact hp'.resolvesTo

/-- **The prologue's states, with no premise on memory**: every state of every raw prefix of the
prologue's run, from an aligned entry `sp = E` with room for the frame (no wrap), after `k`
executed instructions, is at the index `proPc k` with `sp` aligned and where the ghost says.
Memory may be anything, the stack unmapped included: a step that completes changes registers as
the step of a run over owned stack (`enter_states`) does (`ProOp.Runs.noMem`), so the run is
simulated by one from the same registers with exactly the frame's reservation in memory. -/
theorem enter_states_free [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog)
    {t : MachineData} (hal : t.regs.SP.toBitVec.toNat % 16 = 0)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat)
    {tr : List (MachineState × List Bool)} {u : MachineState}
    (hr : VerifiedAsm.Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length))
      ⟨t, W.toExecutable.addrOf i⟩ tr u) :
    tr.length ≤ enterSteps c ∧ u.pc = W.toExecutable.addrOf (i + proPc c tr.length) ∧
      SpAligned u.data ∧ u.data.regs.SP.toBitVec =
        ((geometry c.cfg).proGhost tr.length).sp.value (geometry c.cfg) t.regs.SP.toBitVec := by
  -- the shadow entry: the same registers, exactly the reservation in memory
  let d := stackNeed c.cfg 0 t
  let t' : MachineData :=
    { t with dmem := (List.replicate d 0).At (t.regs.SP.toBitVec - .ofNat 64 d) }
  have hcall : AAPCS64.Call (stackNeed c.cfg 0 t') Std.ExtHashMap.emp
      (Int64.ofBitVec t.regs.X30.toBitVec) t' := by
    refine ⟨hal, by simp [t'], ?_⟩
    show (Kraken.Stack.Reserve d t.regs.SP.toBitVec ⋆ Std.ExtHashMap.emp) t'.dmem
    rw [Std.ExtHashMap.sep_emp]
    exact ⟨List.replicate d 0, List.length_replicate .., rfl⟩
  have hroom' : (geometry c.cfg).N + c.cfg.realignMax + 0 ≤ t'.regs.SP.toBitVec.toNat := hroom
  obtain ⟨tr', u', hr', hlen, hm, hpc⟩ := enter_sim c Rs hW (t := t) (t' := t') rfl hroom' hcall hr
  obtain ⟨hk, hpc', hal', hpro⟩ := enter_states c Rs hW hroom' hcall (fun _ h => h) hr'
  rw [hlen] at hk hpc' hpro
  refine ⟨hk, hpc ▸ hpc', ?_, ?_⟩
  · show u.data.regs.SP.toBitVec.toNat % 16 = 0
    rw [← noMem_regs hm]; exact hal'
  · rw [← noMem_regs hm]; exact hpro.2.2.2.2.2.1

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
variable [PACFunction] {p : Code} [l : WellFormedLayout p] {R : SymbolResolver} {k : Nat}
  {u : MachineData}

/-- What a directive touches is what its step at its index touches. -/
theorem touches_at {d : Directive} (hd : p[k]? = some d) (hpos : 0 < l.size k) {as : List Nat}
    (h : Touches (T p.toExecutable.labels R d u
      ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
      (p.toExecutable.addrOf (k + 1))) as) :
    Touches (effA R p.toExecutable ⟨u, p.toExecutable.addrOf k⟩) as :=
  fun ns o hp => h ns o (path_at hd hpos hp)

/-- The record's push touches its two halves, `m` below `sp`. -/
theorem touches_push {m : Nat} (hd : p[k]? = some (stpSp .X29 .X30 (-(m : Int)) (some .Pre)))
    (hm : m ≤ spN u) (h16 : 16 ≤ m) :
    Touches (effA R p.toExecutable ⟨u, p.toExecutable.addrOf k⟩)
      [spN u - m, spN u - m + 8] := by
  have ha : (spAt u (.ofInt (-(m : Int))) (some .Pre)).toNat = spN u - m := by
    simp only [spAt, immAddr_pre, getRegOrSp64_sp, toBitVec_ofInt_neg]
    exact add_neg_ofNat_toNat hm
  have := u.regs.SP.toBitVec.isLt
  have hs : spN u = u.regs.SP.toBitVec.toNat := rfl
  have h := stpSp_touches (s := u) (L := p.toExecutable.labels) (R := R) (a := xz .X29)
    (b := xz .X30) (c := .ofInt (-(m : Int))) (i := some .Pre)
    (q := ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩)
    (pc' := p.toExecutable.addrOf (k + 1)) (by rw [ha]; unfold spN at *; omega)
  rw [ha] at h
  exact touches_at hd (size_pos_of_instr hd) h

/-- A save's `stp` at `[sp, #off]` touches its two halves. -/
theorem touches_stp {a b : XReg} {off : Nat} (hd : p[k]? = some (stpSp a b (off : Int)))
    (hoff : spN u + off + 16 ≤ 2 ^ 64) :
    Touches (effA R p.toExecutable ⟨u, p.toExecutable.addrOf k⟩)
      [spN u + off, spN u + off + 8] := by
  have ha : (spAt u (.ofInt (off : Int)) none).toNat = spN u + off := by
    simp only [spAt, immAddr_none, getRegOrSp64_sp, toBitVec_ofInt_nat]
    exact add_ofNat_toNat (by unfold spN at hoff; omega)
  have h := stpSp_touches (s := u) (L := p.toExecutable.labels) (R := R) (a := xz a) (b := xz b)
    (c := .ofInt (off : Int)) (i := none)
    (q := ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩)
    (pc' := p.toExecutable.addrOf (k + 1)) (by rw [ha]; omega)
  rw [ha] at h
  exact touches_at hd (size_pos_of_instr hd) h

/-- A save's `str` at `[sp, #off]` touches its address. -/
theorem touches_str {a : XReg} {off : Nat} (hd : p[k]? = some (strSp a off))
    (hoff : spN u + off + 8 ≤ 2 ^ 64) :
    Touches (effA R p.toExecutable ⟨u, p.toExecutable.addrOf k⟩)
      [spN u + off] := by
  have ha : (spAt u (.ofInt (off : Int)) none).toNat = spN u + off := by
    simp only [spAt, immAddr_none, getRegOrSp64_sp, toBitVec_ofInt_nat]
    exact add_ofNat_toNat (by unfold spN at hoff; omega)
  have h := strSp_touches (s := u) (L := p.toExecutable.labels) (R := R) (d := xz a) (w := .W64)
    (c := .ofInt (off : Int)) (i := none)
    (q := ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩)
    (pc' := p.toExecutable.addrOf (k + 1)) (by rw [ha]; show spN u + off + 8 ≤ 2 ^ 64; exact hoff)
  rw [ha] at h
  exact touches_at hd (size_pos_of_instr hd) h

/-- The probe touches `sp`. -/
theorem touches_probe (hd : p[k]? = some probeInstr) :
    Touches (effA R p.toExecutable ⟨u, p.toExecutable.addrOf k⟩)
      [spN u] :=
  touches_at hd (size_pos_of_instr hd) probe_touches

/-- A register-only instruction touches nothing. -/
theorem touches_free {i : Instr} (hd : p[k]? = some (.instr i))
    (hf : touchFree i.operation = true) :
    Touches (effA R p.toExecutable ⟨u, p.toExecutable.addrOf k⟩) [] :=
  touches_at hd (size_pos_of_instr hd) (touchFree_touches hf)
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

theorem val_depth {G : Geometry} {E : BitVec 64} {d : Nat} (h : d ≤ E.toNat) :
    ((SpAt.depth d).value G E).toNat = E.toNat - d := below_toNat h

/-- **The ghost's `sp` is between the body's `B` and the entry's `E`.** -/
theorem ghost_sp_bounds (c : CheckedFrameConfig) (k : Nat) {E : BitVec 64}
    (hN : c.cfg.N ≤ E.toNat) :
    ((geometry c.cfg).bodySp E).toNat ≤
        (((geometry c.cfg).proGhost k).sp.value (geometry c.cfg) E).toNat ∧
      (((geometry c.cfg).proGhost k).sp.value (geometry c.cfg) E).toNat ≤ E.toNat := by
  have hb := bodySp_le c.cfg hN
  rcases proGhost_sp c k with hg | ⟨d, hd, hg⟩
  · rw [hg, SpAt.value]; omega
  · rw [hg, val_depth (by omega)]; omega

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

/-- The gap after the prologue's first `k` ops. -/
abbrev proGap (c : CheckedFrameConfig) (k : Nat) : Nat :=
  gapRun (geometry c.cfg) c.cfg.realignMax ((geometry c.cfg).proOps.take k) {} 0

/-- **What the prologue's `k`-th executed instruction touches**, from a state where the ghost
says `sp` is, with the lowest touch so far `lo` within the gap model's gap of `sp`: its touches
`T` (along every resolution: a prefix of `T`, a rejected one included), with the stride from
the entry `E`, within `[B, E)`, and the lowest touch within the next gap of the next `sp`. -/
theorem step_touches [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog)
    {t : MachineData} (hal : t.regs.SP.toBitVec.toNat % 16 = 0)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat) {k : Nat}
    (hk : k < (geometry c.cfg).enterSteps) {u : MachineData}
    (hspu : u.regs.SP.toBitVec =
      ((geometry c.cfg).proGhost k).sp.value (geometry c.cfg) t.regs.SP.toBitVec)
    {log : List Nat} (hS : Stride 4096 (spN t) log)
    (hb : ∀ a ∈ log, ((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat ≤ a ∧ a < spN t)
    (hL : lowest (spN t) log ≤ spN u + proGap c k) :
    ∃ T, Touches (effA Rs W.toExecutable
        ⟨u, W.toExecutable.addrOf (i + proPc c k)⟩) T ∧
      Stride 4096 (spN t) (log ++ T) ∧
      (∀ a ∈ log ++ T, ((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat ≤ a ∧ a < spN t) ∧
      lowest (spN t) (log ++ T) ≤
        (((geometry c.cfg).proGhost (k + 1)).sp.value (geometry c.cfg)
          t.regs.SP.toBitVec).toNat + proGap c (k + 1) := by
  have hlt := t.regs.SP.toBitVec.isLt
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have hB := bodySp_ge c.cfg hal hN
  have hB' := bodySp_le c.cfg hN
  obtain ⟨hsp0, -, -⟩ := proOps_spaced c
  obtain ⟨o, x, ins, ho, hpcx, -, hWx, hrun⟩ := enter_instr c hW hk
  rw [hpcx]
  have hg' : (geometry c.cfg).proGhost (k + 1) = o.apply ((geometry c.cfg).proGhost k) :=
    runOps_take_succ ho {}
  have hok : o.gapOk (geometry c.cfg) ((geometry c.cfg).proGhost k) (proGap c k) :=
    hsp0.get ho
  have hgap : proGap c (k + 1) = o.gapAfter (geometry c.cfg) c.cfg.realignMax
      ((geometry c.cfg).proGhost k) (proGap c k) := gapRun_take_succ ho {} 0
  have hbd := ghost_sp_bounds c k hN
  have hbd' := ghost_sp_bounds c (k + 1) hN
  have hcl := proGhost_sp c k
  have hcl' := proGhost_sp c (k + 1)
  rw [hg'] at hbd' hcl' ⊢
  rw [hgap]
  generalize (geometry c.cfg).proGhost k = g at *
  generalize proGap c k = x0 at *
  have hV : spN u = u.regs.SP.toBitVec.toNat := rfl
  have hGN : (geometry c.cfg).N = c.cfg.N := rfl
  have hSD : (geometry c.cfg).storeDepth = c.cfg.storeDepth := rfl
  have hE : spN t = t.regs.SP.toBitVec.toNat := rfl
  rw [hE] at hS hb hL ⊢
  rw [hV, hspu] at hL
  have hNpos : ∀ {d}, g.sp = .depth d → d ≤ c.cfg.N := fun h => by
    rcases hcl with h' | ⟨d', hd', h'⟩ <;> rw [h] at h' <;> cases h'; exact hd'
  have hsu : ∀ {d}, g.sp = .depth d → spN u = t.regs.SP.toBitVec.toNat - d := fun h => by
    rw [hV, hspu, h, val_depth (by have := hNpos h; omega)]
  cases o with
  | push m =>
    obtain ⟨hm, h16, hg0⟩ := hok
    have hu := hsu hg0
    simp only [ProOp.gapAfter]
    simp only [ProOp.apply, hg0, SpAt.down, Nat.zero_add] at hbd' hcl' ⊢
    have hmN : m ≤ c.cfg.N := by
      rcases hcl' with h' | ⟨d', hd', h'⟩ <;> cases h'; exact hd'
    rw [hg0, val_depth (by omega)] at hbd hL
    rw [val_depth (by omega)] at hbd' ⊢
    have hWx' : W[i + x]? = some (stpSp .X29 .X30 (-(m : Int)) (some .Pre)) := by
      rw [hWx, hrun]
    refine ⟨_, touches_push (R := Rs) hWx' (by omega) h16, step_inv hS hb ?_ ?_ ?_⟩
    · simp only [stride_cons, stride_nil, and_true]; omega
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> omega
    · simp only [lowest_cons, lowest_nil]; omega
  | probe =>
    obtain ⟨hx4, hpos⟩ := hok
    have hWx' : W[i + x]? = some probeInstr := by rw [hWx, hrun]
    refine ⟨_, touches_probe (R := Rs) hWx', ?_⟩
    rw [hV, hspu]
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
    have hu := hsu hgD
    simp only [ProOp.apply] at hbd' ⊢
    rw [hgD, val_depth (by omega)] at hbd hL ⊢
    simp only [ProOp.gapAfter]
    rcases hrun with ⟨⟨a, b, hi⟩, hoff⟩ | ⟨⟨a, hi⟩, hoff⟩
    · refine ⟨_, touches_stp (R := Rs) (show W[i + x]? = some (stpSp a b _) by rw [hWx, hi])
        (by omega), step_inv hS hb ?_ ?_ ?_⟩
      · simp only [stride_cons, stride_nil, and_true]; omega
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> omega
      · simp only [lowest_cons, lowest_nil]; omega
    · refine ⟨_, touches_str (R := Rs) (show W[i + x]? = some (strSp a _) by rw [hWx, hi])
        (by omega), step_inv hS hb ?_ ?_ ?_⟩
      · simp only [stride_cons, stride_nil, and_true]; omega
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> omega
      · simp only [lowest_cons, lowest_nil]; omega
  | gps m =>
    obtain ⟨hx4, hgD⟩ := hok
    have hD := hNpos hgD
    have hu := hsu hgD
    simp only [ProOp.apply] at hbd' ⊢
    rw [hgD, val_depth (by omega)] at hbd hL ⊢
    simp only [ProOp.gapAfter]
    rcases hrun with ⟨⟨a, b, hi⟩, hoff⟩ | ⟨⟨a, hi⟩, hoff⟩
    · refine ⟨_, touches_stp (R := Rs) (show W[i + x]? = some (stpSp a b _) by rw [hWx, hi])
        (by omega), step_inv hS hb ?_ ?_ ?_⟩
      · simp only [stride_cons, stride_nil, and_true]; omega
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> omega
      · simp only [lowest_cons, lowest_nil]; omega
    · refine ⟨_, touches_str (R := Rs) (show W[i + x]? = some (strSp a _) by rw [hWx, hi])
        (by omega), step_inv hS hb ?_ ?_ ?_⟩
      · simp only [stride_cons, stride_nil, and_true]; omega
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> omega
      · simp only [lowest_cons, lowest_nil]; omega
  | down n =>
    refine ⟨_, touches_free (R := Rs) hWx hrun,
      step_inv hS hb trivial (fun a ha => by simp at ha) ?_⟩
    simp only [lowest_nil, ProOp.gapAfter]
    simp only [ProOp.apply] at hcl' ⊢
    rcases hcl with h' | ⟨d, hd, h'⟩ <;> rw [h'] at hL hcl' ⊢
    · show _ ≤ ((geometry c.cfg).bodySp _).toNat + _
      exact Nat.le_trans hL (by show ((geometry c.cfg).bodySp _).toNat + x0 ≤ _; omega)
    · simp only [SpAt.down] at hcl' ⊢
      have : d + n ≤ c.cfg.N := by
        rcases hcl' with h'' | ⟨d', hd', h''⟩ <;> cases h''; exact hd'
      rw [val_depth (by omega)] at hL ⊢
      omega
  | realign =>
    refine ⟨_, touches_free (R := Rs) hWx hrun,
      step_inv hS hb trivial (fun a ha => by simp at ha) ?_⟩
    simp only [lowest_nil, ProOp.gapAfter]
    simp only [ProOp.apply]
    show _ ≤ ((geometry c.cfg).bodySp _).toNat + _
    rcases hcl with h' | ⟨d, hd, h'⟩ <;> rw [h'] at hL ⊢
    · exact Nat.le_trans hL (by show ((geometry c.cfg).bodySp _).toNat + x0 ≤ _; omega)
    · rw [val_depth (by omega)] at hL
      simp only [geometry_N]
      omega
  | scratch v =>
    refine ⟨_, touches_free (R := Rs) hWx hrun,
      step_inv hS hb trivial (fun a ha => by simp at ha) ?_⟩
    simpa [ProOp.gapAfter, ProOp.apply] using hL
  | setFp =>
    refine ⟨_, touches_free (R := Rs) hWx hrun,
      step_inv hS hb trivial (fun a ha => by simp at ha) ?_⟩
    simpa [ProOp.gapAfter, ProOp.apply] using hL
  | branch =>
    refine ⟨_, touches_free (R := Rs) hWx hrun,
      step_inv hS hb trivial (fun a ha => by simp at ha) ?_⟩
    simpa [ProOp.gapAfter, ProOp.apply] using hL

/-- A frame with a record pushes it first. -/
theorem proOps_push (c : CheckedFrameConfig) (hrec : c.cfg.record = true) :
    ∃ n rest, (geometry c.cfg).proOps = .push n :: rest := by
  have h : ∃ n rest, (geometry c.cfg).prologue = .pushRecord n :: rest := by
    simp only [geometry_prologue, FrameConfig.prologue]
    cases hsh : c.cfg.shape with
    | empty => have := c.cfg.shape_spec; simp_all [FrameConfig.shape, shapeOf]
    | noRecord => exact absurd hrec (by simp [(c.cfg.shape_noRecord hsh).1])
    | onePush => exact ⟨_, _, rfl⟩
    | twoStep => exact ⟨_, _, rfl⟩
    | realigned => simp only [prologueOf]; split <;> exact ⟨_, _, rfl⟩
  obtain ⟨n, rest, h⟩ := h
  rw [geometry_prologue] at h
  simp only [Geometry.proOps, geometry_prologue, h, ProOp.ofStep, List.singleton_append]
  exact ⟨n, _, rfl⟩

/-- **After the record's push**, `sp` is below the entry's, with no gap. -/
theorem proGhost_one (c : CheckedFrameConfig) (hrec : c.cfg.record = true) {E : BitVec 64}
    (hE : (geometry c.cfg).N ≤ E.toNat) :
    (((geometry c.cfg).proGhost 1).sp.value (geometry c.cfg) E).toNat + proGap c 1 < E.toNat := by
  obtain ⟨n, rest, h⟩ := proOps_push c hrec
  have hsp := (proOps_spaced c).1
  rw [h] at hsp
  obtain ⟨⟨hm, h16, -⟩, -⟩ := hsp
  have hbd := ghost_sp_bounds c 1 hE
  simp only [Geometry.proGhost, h, proGap, List.take, gapRun, ProOp.gapAfter, List.foldl,
    ProOp.apply] at hbd ⊢
  simp only [SpAt.down, SpAt.value, Nat.zero_add, Nat.add_zero] at hbd ⊢
  by_cases hn : n ≤ E.toNat
  · rw [below_toNat hn]; omega
  · exfalso
    have h2 := hbd.2
    simp only [below, BitVec.toNat_sub, BitVec.toNat_ofNat] at h2
    have := E.isLt
    rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)] at h2
    rw [Nat.mod_eq_of_lt (show 2 ^ 64 - n + E.toNat < 2 ^ 64 by omega)] at h2
    omega

/-- **The prologue's run invariant**: along every raw prefix, the stride from `E`, the range
`[B, E)`, and the lowest touch within the gap model's gap of `sp` (`proOps_spaced`). -/
theorem enter_inv [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog)
    {t : MachineData} (hal : t.regs.SP.toBitVec.toNat % 16 = 0)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat)
    {log : List Nat} {u : MachineState}
    (hr : ReachT machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length))
      ⟨t, W.toExecutable.addrOf i⟩ log u) :
    ∃ tr, VerifiedAsm.Reach machine Rs W.toExecutable
        (fun st => st.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length))
        ⟨t, W.toExecutable.addrOf i⟩ tr u ∧
      Stride 4096 (spN t) log ∧
      (∀ a ∈ log, ((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat ≤ a ∧ a < spN t) ∧
      lowest (spN t) log ≤ spN u.data + proGap c tr.length ∧
      (c.cfg.record = true → 0 < tr.length → lowest (spN t) log < spN t) := by
  refine ReachT.induct_reach (I := fun tr log st => Stride 4096 (spN t) log ∧
      (∀ a ∈ log, ((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat ≤ a ∧ a < spN t) ∧
      lowest (spN t) log ≤ spN st.data + proGap c tr.length ∧
      (c.cfg.record = true → 0 < tr.length → lowest (spN t) log < spN t))
    ⟨trivial, fun a h => by simp at h, by simp [proGap, gapRun], fun _ h => by simp at h⟩
    (fun tr log st ns st' hreach hI hns hp => ?_) hr
  obtain ⟨hk, hpc, -, hspu⟩ := enter_states_free c Rs hW hal hroom hreach
  obtain ⟨-, -, -, hspu'⟩ := enter_states_free c Rs hW hal hroom (hreach.step hns hp.resolvesTo)
  rw [List.length_append, List.length_singleton] at hspu' ⊢
  have hk' : tr.length < (geometry c.cfg).enterSteps := by
    rcases Nat.lt_or_ge tr.length (geometry c.cfg).enterSteps with h | h
    · exact h
    · exact absurd (by rw [hpc, proPc_of_ge c lbl h]) hns
  obtain ⟨hS, hb, hL, hlt⟩ := hI
  obtain ⟨T, hT, hS', hb', hL'⟩ := step_touches c Rs hW hal hroom hk' hspu hS hb hL
  obtain ⟨dt, pc⟩ := st
  simp only at hpc
  subst hpc
  rw [(hT ns _ hp).2 st' rfl]
  refine ⟨hS', hb', ?_, fun hrec _ => ?_⟩
  · have hV' : spN st'.data = st'.data.regs.SP.toBitVec.toNat := rfl
    rw [hV', hspu']
    exact hL'
  · rcases Nat.eq_zero_or_pos tr.length with h0 | hpos
    · have := proGhost_one c hrec (E := t.regs.SP.toBitVec) (by omega)
      rw [h0] at hL'
      exact Nat.lt_of_le_of_lt hL' this
    · rw [lowest_append]
      exact Nat.lt_of_le_of_lt (lowest_le _ _) (hlt hrec hpos)

/-- **What the prologue touches** (milestone 21, step 21.6): every raw prefix of the prologue's
run, at index `i` of `W` and linked against any resolver, from an aligned entry `sp = E` with
room for the frame (no wrap), and any memory (the stack unmapped included), touches only
`[B, E)` (the frame, `B` the body's `sp`), each touch at most a page below the lowest so far
from `E` (`Stride 4096 E`). At the prologue's end, in a frame with a record (any that may call)
`sp` is less than 1 KiB below the lowest touch, and in a dynamic or realigned frame at or above
it. `enter_attempts` adds a last, rejected step. -/
theorem enter_touches [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog)
    {t : MachineData} (hal : t.regs.SP.toBitVec.toNat % 16 = 0)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat)
    {log : List Nat} {u : MachineState}
    (hr : ReachT machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length))
      ⟨t, W.toExecutable.addrOf i⟩ log u) :
    Stride 4096 (spN t) log ∧
      (∀ a ∈ log, ((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat ≤ a ∧ a < spN t) ∧
      (u.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length) →
        (c.cfg.record = true → lowest (spN t) log < spN u.data + probeMin ∧
          lowest (spN t) log ∈ log) ∧
        (c.cfg.dynamic = true ∨ c.cfg.realign = true → lowest (spN t) log ≤ spN u.data)) := by
  obtain ⟨-, hend1, hend2⟩ := proOps_spaced c
  have hlen := proOps_length c.cfg
  obtain ⟨tr, hreach, hS, hb, hL, hlt⟩ := enter_inv c Rs hW hal hroom hr
  obtain ⟨-, hpc, -, -⟩ := enter_states_free c Rs hW hal hroom hreach
  refine ⟨hS, hb, fun hu => ?_⟩
  have hk' : tr.length = (geometry c.cfg).enterSteps := by
    rcases Nat.lt_or_ge tr.length (geometry c.cfg).enterSteps with h | h
    · exfalso
      obtain ⟨o, x, ins, -, hpcx, hxl, hWx, -⟩ := enter_instr c hW h
      rw [hpcx] at hpc
      exact addrOf_ne_of_lt hWx (size_pos_of_instr hWx) (show i + x < i + _ by omega)
        (hu.symm.trans hpc)
    · have := (enter_states_free c Rs hW hal hroom hreach).1
      have : enterSteps c = (geometry c.cfg).enterSteps := rfl
      omega
  have hgp : proGap c tr.length =
      gapRun (geometry c.cfg) c.cfg.realignMax (geometry c.cfg).proOps {} 0 := by
    simp only [proGap, hk']; rw [← hlen, List.take_length]
  rw [hgp] at hL
  refine ⟨fun h => ⟨?_, lowest_mem_of_lt (hlt h ?_)⟩, fun h => ?_⟩
  · have := hend1 h; omega
  · obtain ⟨n, rest, hops⟩ := proOps_push c h
    have : (geometry c.cfg).proOps.length = (geometry c.cfg).enterSteps := hlen
    rw [hops] at this
    simp only [List.length_cons] at this
    omega
  · have := hend2 h; omega

/-- **`sp` at the prologue's end is the body's `B`**: a frame without realignment ends at
`E − N`, a realigned one at the realignment's `B`. -/
theorem proGhost_end_value (c : CheckedFrameConfig) {E : BitVec 64} (hN : c.cfg.N ≤ E.toNat) :
    ((geometry c.cfg).proGhost (geometry c.cfg).enterSteps).sp.value (geometry c.cfg) E =
      (geometry c.cfg).bodySp E := by
  unfold Geometry.proGhost
  rw [← proOps_length, List.take_length]
  cases hre : c.cfg.realign with
  | false =>
    rw [proGhost_end_sp c hre, SpAt.value, c.cfg.bodySp_static hre hN]
  | true =>
    obtain ⟨X, d, hX, -, -⟩ := proOps_realigned (c.cfg.realign_shape hre)
    rw [hX]
    simp [List.foldl_append, ProOp.apply, SpAt.value]

/-- **The prologue ends at the body's `sp`**: at the end of a raw prefix of the prologue's run
(from an aligned entry `sp = E` with room for the frame, any memory), `sp` is the body's `B`. -/
theorem enter_end_sp [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog)
    {t : MachineData} (hal : t.regs.SP.toBitVec.toNat % 16 = 0)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat)
    {log : List Nat} {u : MachineState}
    (hr : ReachT machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length))
      ⟨t, W.toExecutable.addrOf i⟩ log u)
    (hu : u.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length)) :
    u.data.regs.SP.toBitVec = (geometry c.cfg).bodySp t.regs.SP.toBitVec := by
  obtain ⟨tr, hreach, -⟩ := enter_inv c Rs hW hal hroom hr
  obtain ⟨hle, hpc, -, hsp⟩ := enter_states_free c Rs hW hal hroom hreach
  have hk' : tr.length = (geometry c.cfg).enterSteps := by
    rcases Nat.lt_or_ge tr.length (geometry c.cfg).enterSteps with h | h
    · exfalso
      obtain ⟨o, x, ins, -, hpcx, hxl, hWx, -⟩ := enter_instr c hW h
      rw [hpcx] at hpc
      exact addrOf_ne_of_lt hWx (size_pos_of_instr hWx) (show i + x < i + _ by omega)
        (hu.symm.trans hpc)
    · have : enterSteps c = (geometry c.cfg).enterSteps := rfl
      omega
  rw [hsp, hk']
  exact proGhost_end_value c (by simp only [geometry_N] at hroom; omega)

/-- **What the prologue attempts**: `enter_touches`' stride and range over every attempted
prefix (`ReachA`), whose last step may be rejected. A probe or a store that faults (on an
unmapped page: the guard page doing its job) has touched its address, within the bounds. -/
theorem enter_attempts [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog)
    {t : MachineData} (hal : t.regs.SP.toBitVec.toNat % 16 = 0)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat)
    {log : List Nat}
    (hr : ReachA machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length))
      ⟨t, W.toExecutable.addrOf i⟩ log) :
    Stride 4096 (spN t) log ∧
      ∀ a ∈ log, ((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat ≤ a ∧ a < spN t := by
  cases hr with
  | @mk log₀ st ns o hr hns hp =>
  obtain ⟨tr, hreach, hS, hb, hL, -⟩ := enter_inv c Rs hW hal hroom hr
  obtain ⟨hk, hpc, -, hspu⟩ := enter_states_free c Rs hW hal hroom hreach
  have hk' : tr.length < (geometry c.cfg).enterSteps := by
    rcases Nat.lt_or_ge tr.length (geometry c.cfg).enterSteps with h | h
    · exact h
    · exact absurd (by rw [hpc, proPc_of_ge c lbl h]) hns
  obtain ⟨T, hT, hS', hb', -⟩ := step_touches c Rs hW hal hroom hk' hspu hS hb hL
  obtain ⟨dt, pc⟩ := st
  simp only at hpc
  subst hpc
  have hpre := hT.prefix hp
  refine ⟨Stride.of_prefix hpre hS', fun a ha => hb' a ?_⟩
  rcases List.mem_append.mp ha with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (hpre.subset h)

/-- **The docs' bounds**: for the prologue `enter c lbl` laid out in the well-formed code `W`
from index `i` (`hW`), run from an entry `sp` that is 16-byte aligned (`hal`) with
`N + realignMax ≤ sp` (`hroom`: the frame's size and the realignment allowance), over an
attempted prefix `hr` (`ReachA`: a logged prefix and one more attempted step, which need not
complete the prologue) whose stop condition is the prologue's end, from any incoming touch
`lo₀ ≤ E + 1024` (the caller convention), the prologue's first new lowest is at most 1024 + 4096
below `lo₀`, and every later one at most a page below the one before, over every attempted
prefix, a rejected last step included. -/
theorem enter_gaps [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog)
    {t : MachineData} (hal : t.regs.SP.toBitVec.toNat % 16 = 0)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat)
    {log : List Nat}
    (hr : ReachA machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length))
      ⟨t, W.toExecutable.addrOf i⟩ log)
    {lo₀ : Nat} (hlo : lo₀ ≤ spN t + probeMin) : Gaps (probeMin + 4096) 4096 lo₀ log :=
  have h := enter_attempts c Rs hW hal hroom hr
  h.1.gaps (fun a ha => (h.2 a ha).2) hlo

/-! ## The caller's guard at calls -/

/-- **The caller's guard** (1 KiB, Q5 a): `sp` is at most 1 KiB below the lowest address
touched, `lo`. It holds at every actual call (`bl`, `blr`) of a function with a frame record. -/
def CallerGuard (lo sp : Nat) : Prop := lo ≤ sp + probeMin

/-- More touches keep the guard. -/
theorem CallerGuard.touch {lo sp : Nat} (h : CallerGuard lo sp) (l : List Nat) :
    CallerGuard (lowest lo l) sp :=
  Nat.le_trans (lowest_le lo l) h

/-- A higher `sp` keeps the guard (a release, or the epilogue's moves up). -/
theorem CallerGuard.up {lo sp sp' : Nat} (h : CallerGuard lo sp) (hsp : sp ≤ sp') :
    CallerGuard lo sp' := by
  unfold CallerGuard at *; omega

/-- **The guard at a static call site**: in a frame with a record, after the prologue, with
any later touches (the body's, which does not move `sp`), `sp` is within the guard. -/
theorem callerGuard_static [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog)
    {t : MachineData} (hal : t.regs.SP.toBitVec.toNat % 16 = 0)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat)
    {log : List Nat} {u : MachineState}
    (hr : ReachT machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length))
      ⟨t, W.toExecutable.addrOf i⟩ log u)
    (hu : u.pc = W.toExecutable.addrOf (i + (enter c lbl).prog.length))
    (hrec : c.cfg.record = true) (l : List Nat) :
    CallerGuard (lowest (lowest (spN t) log) l) (spN u.data) :=
  CallerGuard.touch (Nat.le_of_lt (((enter_touches c Rs hW hal hroom hr).2.2 hu).1 hrec).1) l

/-- **The guard after a dynamic allocation**: from a guard at its start `sp = C`, a descent to
`T ≤ C` whose touches reach `T` (`dynAlloc_touches`) leaves the guard at `T`. -/
theorem CallerGuard.alloc {lo C T : Nat} {log : List Nat} (h : CallerGuard lo C) (hT : T ≤ C)
    (hl : lowest C log ≤ T) : CallerGuard (lowest lo log) T := by
  unfold CallerGuard at *
  rcases lowest_eq_or_mem C log with he | hm
  · have := lowest_le lo log; omega
  · have := lowest_le_of_mem (lo := lo) hm; omega

/-- **The guard at a dynamic call site**: a dynamic allocation's run to its end, from `sp = C`
within the guard of the lowest touch `lo`, leaves its new `sp` within the guard of the lowest
touch, its own touches included. -/
theorem callerGuard_dynAlloc [PACFunction] {lbl : String} {W : Code} [WellFormedLayout W]
    [WellFormedLayout (dynDescent lbl)] {i : Nat} (hsub : Sub (dynDescent lbl) W i)
    (Rs : SymbolResolver) {C T : Nat} (hT : T ≤ C) (hC : C < 2 ^ 64) {u : MachineData}
    (h0 : DescK C T 0 u) {log : List Nat} {st : MachineState}
    (hr : ReachT machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (dynDescent lbl).length))
      ⟨u, W.toExecutable.addrOf i⟩ log st)
    (hend : st.pc = W.toExecutable.addrOf (i + (dynDescent lbl).length))
    {lo : Nat} (hg : CallerGuard lo C) :
    CallerGuard (lowest lo log) (spN st.data) := by
  obtain ⟨-, -, h⟩ := dynAlloc_touches hsub Rs hT hC h0 hr
  obtain ⟨hsp, hl, -⟩ := h hend
  rw [hsp]
  exact hg.alloc hT hl

/-! ## The guard along a body's trace -/

/-- **A callee's run in progress**, for the guard along its caller's trace (`guard_trace`): the
callee's guarantee from its entry `y` to its return to `ret` at the call site's `sp = C`, whose
invariant gives `Out ret C`, a run from `y` to `st` before that return, the guard at the call
site (`sp = C`) of the lowest of the caller's own touches from `lo`, and the caller's own
invariant `Own` at the return, from the guard there (`sp` is back at `C`), with the same own
touches: the callee's are not the caller's. -/
def InCallee [PACFunction] (Rs : SymbolResolver) (X : Executable) (lo : Nat)
    (Own : List Nat → MachineState → Prop)
    (Out : Int64 → BitVec 64 → MachineState → Prop) (log : List Nat) (st : MachineState) :
    Prop :=
  ∃ (ret : Int64) (C : BitVec 64) (K Q : MachineState → Prop) (y : MachineState)
    (tr : List (MachineState × List Bool)),
    Guarantee machine Rs X (Returned ret C) K Q y ∧
    VerifiedAsm.Reach machine Rs X (Returned ret C) y tr st ∧ ¬Returned ret C st ∧
    CallerGuard (lowest lo log) C.toNat ∧ (∀ u, K u → Out ret C u) ∧
    ∀ log' st', Returned ret C st' → K st' → Q st' → CallerGuard (lowest lo log') C.toNat →
      Own log' st'

/-- **A state of a callee's run before its return**: from an entry `y` with a guarantee whose
stop is the return to `ret` at `sp = C`. -/
def CalleeRun [PACFunction] (Rs : SymbolResolver) (X : Executable) (st : MachineState) : Prop :=
  ∃ (ret : Int64) (C : BitVec 64) (K Q : MachineState → Prop) (y : MachineState)
    (tr : List (MachineState × List Bool)),
    Guarantee machine Rs X (Returned ret C) K Q y ∧
    VerifiedAsm.Reach machine Rs X (Returned ret C) y tr st ∧ ¬Returned ret C st

theorem InCallee.calleeRun [PACFunction] {Rs : SymbolResolver} {X : Executable} {lo : Nat}
    {Own : List Nat → MachineState → Prop}
    {Out : Int64 → BitVec 64 → MachineState → Prop} {log : List Nat} {st : MachineState}
    (h : InCallee Rs X lo Own Out log st) : CalleeRun Rs X st := by
  obtain ⟨ret, C, K, Q, y, tr, hg, hr, hnr, -⟩ := h
  exact ⟨ret, C, K, Q, y, tr, hg, hr, hnr⟩

/-- A callee's state has `Out` and is before its return. -/
theorem InCallee.out [PACFunction] {Rs : SymbolResolver} {X : Executable} {lo : Nat}
    {Own : List Nat → MachineState → Prop}
    {Out : Int64 → BitVec 64 → MachineState → Prop} {log : List Nat} {st : MachineState}
    (h : InCallee Rs X lo Own Out log st) : ∃ ret C, Out ret C st ∧ ¬Returned ret C st := by
  obtain ⟨ret, C, K, Q, y, tr, hg, hr, hnr, -, hK, -⟩ := h
  exact ⟨ret, C, hK _ (hg.safe.inv _ _ hr), hnr⟩

/-- **The guard along a trace** (milestone 21, step 21.6): over every raw prefix of a run with a
guarantee, with the activation's own touches (`ReachO`, of the steps from the states `own`
holds at), each state is one of the activation's own (`Own`, which its code keeps step by step,
the guard at a call among it, and which has `own`) or a callee's (`InCallee`, which has `own`
only at its return, `hout`). A callee's steps add no own touch, and its return puts `sp` back
at the call site's, so the guard there holds at the return with the same own touches: the
activation's steps (`hstep`) need only keep `Own`, or enter a callee from the guard at the
call. -/
theorem guard_trace [PACFunction] {Rs : SymbolResolver} {X : Executable}
    {stop inv post : MachineState → Prop} {x : MachineState}
    (hG : Guarantee machine Rs X stop inv post x) {lo : Nat} (own : MachineState → Prop)
    (Own : List Nat → MachineState → Prop) (Out : Int64 → BitVec 64 → MachineState → Prop)
    (hown : ∀ olog st, Own olog st → own st)
    (hout : ∀ ret C st, Out ret C st → own st → Returned ret C st)
    (h0 : Own [] x)
    (hstep : ∀ tr olog st ns st', VerifiedAsm.Reach machine Rs X stop x tr st → inv st →
      Own olog st → ¬stop st → Path (effA Rs X st) ns (.next st') →
      Own (olog ++ touched ns) st' ∨ InCallee Rs X lo Own Out (olog ++ touched ns) st')
    {log olog : List Nat} {st : MachineState} (hr : ReachO machine Rs X stop own x log olog st) :
    Own olog st ∨ InCallee Rs X lo Own Out olog st := by
  have h := ReachO.induct_reach
    (I := fun _ olog st => Own olog st ∨ InCallee Rs X lo Own Out olog st) (.inl h0)
    (fun tr olog st ns st' hreach hI hns how hp => by
      rcases hI with hO | ⟨ret, C, K, Q, y, tr₁, hg, hr₁, hnr, -, hK, -⟩
      · exact hstep tr olog st ns st' hreach (hG.safe.inv tr st hreach) hO hns hp
      · exact absurd (hout ret C st (hK _ (hg.safe.inv _ _ hr₁)) how) hnr)
    (fun tr olog st ns st' hreach hI hns how hp => by
      rcases hI with hO | ⟨ret, C, K, Q, y, tr₁, hg, hr₁, hnr, hc, hK, hk⟩
      · exact absurd (hown _ _ hO) how
      · have hr₂ := hr₁.step hnr hp.resolvesTo
        by_cases hret : Returned ret C st'
        · exact .inl (hk _ _ hret (hg.safe.inv _ _ hr₂) (hg.safe.post _ _ hr₂ hret) hc)
        · exact .inr ⟨ret, C, K, Q, y, _, hg, hr₂, hret, hc, hK, hk⟩) hr
  obtain ⟨_, -, h⟩ := h
  exact h

end AArch64Asm.Frame
