/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.EnterStates

/-!
# The prologue's probe spacing, op by op

Milestone 21, step 21.6: a pure model of the prologue's touches over its ops (`proOps`) and
ghosts, with no machine state. The *gap* is how far `sp` may be below the lowest address touched
so far: a probe or the record's push resets it (each touches its `sp`), a store at `[sp, #off]`
lowers it to `off`, a `sub sp` adds its amount, and the realignment adds its descent and at most
`r` of gap (the frame's `realignMax`).

* `Spaced`: each touching op is within a page of the lowest touch (`ProOp.gapOk`): a push of `m`
  from a gap `x` has `x + m ≤ 4096`, and a probe or store has `x ≤ 4096`; a probe is below the
  entry `sp`, and the stores run at `sp = E − storeDepth`.
* `proOps_spaced`: every prologue's ops are spaced from the entry (gap 0), and leave a gap of
  at most 1 KiB in a frame with a record (`gapRun`), and none in a dynamic or realigned frame.
-/

@[expose] public section

namespace AArch64Asm.Frame

/-- The ghost after the ops `os` from `g`. -/
abbrev runOps (os : List ProOp) (g : ProGhost) : ProGhost := os.foldl (fun a o => o.apply a) g

theorem runOps_append (a b : List ProOp) (g : ProGhost) :
    runOps (a ++ b) g = runOps b (runOps a g) := List.foldl_append ..

/-- The offset above `sp = E − D` of the `j`-th of the slots `ks` (each at `E − k`). -/
def slotOff (D : Nat) (ks : List Nat) (j : Nat) : Nat := D - ks.getD j 0

section

variable (G : Geometry) (r : Nat)

/-- **The gap after an op**, from the gap `x` before it with the ghost `g`: `sp`'s distance
below the lowest touch, at most. -/
def ProOp.gapAfter : ProOp → ProGhost → Nat → Nat
  | .push _, _, _ => 0
  | .down n, _, x => x + n
  | .realign, g, x => x + (match g.sp with | .depth d => G.N - d | .body => 0) + r
  | .probe, _, _ => 0
  | .saves _, g, x => min x (slotOff G.storeDepth (G.saveSlots.map (·.2)) g.saves)
  | .gps _, g, x => min x (slotOff G.storeDepth (G.gpRegs.map (·.2.1)) g.gps)
  | .scratch _, _, x | .setFp, _, x | .branch, _, x => x

/-- **A touching op within a page** of the lowest touch, from the gap `x` with the ghost `g`. -/
def ProOp.gapOk : ProOp → ProGhost → Nat → Prop
  | .push m, g, x => x + m ≤ 4096 ∧ 16 ≤ m ∧ g.sp = .depth 0
  | .probe, g, x => x ≤ 4096 ∧
      (match g.sp with | .depth d => 0 < d | .body => 0 < G.N)
  | .saves _, g, x | .gps _, g, x => x ≤ 4096 ∧ g.sp = .depth G.storeDepth
  | _, _, _ => True

/-- The gap after the ops `os`. -/
def gapRun : List ProOp → ProGhost → Nat → Nat
  | [], _, x => x
  | o :: os, g, x => gapRun os (o.apply g) (o.gapAfter G r g x)

/-- **The ops `os` are spaced** from the ghost `g` and the gap `x`. -/
def Spaced : List ProOp → ProGhost → Nat → Prop
  | [], _, _ => True
  | o :: os, g, x => o.gapOk G g x ∧ Spaced os (o.apply g) (o.gapAfter G r g x)

end

variable {G : Geometry} {r : Nat}

theorem gapRun_append : ∀ (a b : List ProOp) (g : ProGhost) (x : Nat),
    gapRun G r (a ++ b) g x = gapRun G r b (runOps a g) (gapRun G r a g x)
  | [], _, _, _ => rfl
  | o :: a, b, g, x => gapRun_append a b (o.apply g) (o.gapAfter G r g x)

theorem spaced_append : ∀ (a b : List ProOp) (g : ProGhost) (x : Nat),
    Spaced G r (a ++ b) g x ↔ Spaced G r a g x ∧ Spaced G r b (runOps a g) (gapRun G r a g x)
  | [], _, _, _ => by simp [Spaced, gapRun]
  | o :: a, b, g, x => by
    simp only [List.cons_append, Spaced, spaced_append a b (o.apply g), and_assoc]
    rfl

/-- **Each op of spaced ops is within a page**, from the ghost and the gap the ops before it
leave. -/
theorem Spaced.get : ∀ {os : List ProOp} {g : ProGhost} {x : Nat}, Spaced G r os g x →
    ∀ {k : Nat} {o : ProOp}, os[k]? = some o →
      o.gapOk G (runOps (os.take k) g) (gapRun G r (os.take k) g x)
  | [], _, _, _, _, _, h => by simp at h
  | o' :: os, g, x, hs, 0, o, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact hs.1
  | o' :: os, g, x, hs, k + 1, o, h => by
    simp only [List.getElem?_cons_succ] at h
    exact Spaced.get hs.2 h

theorem take_succ_of_get {α : Type} {l : List α} {k : Nat} {a : α} (h : l[k]? = some a) :
    l.take (k + 1) = l.take k ++ [a] := by
  rw [List.take_add_one, h]; rfl

theorem gapRun_take_succ {os : List ProOp} {k : Nat} {o : ProOp} (h : os[k]? = some o)
    (g : ProGhost) (x : Nat) :
    gapRun G r (os.take (k + 1)) g x =
      o.gapAfter G r (runOps (os.take k) g) (gapRun G r (os.take k) g x) := by
  rw [take_succ_of_get h, gapRun_append]; rfl

theorem runOps_take_succ {os : List ProOp} {k : Nat} {o : ProOp} (h : os[k]? = some o)
    (g : ProGhost) : runOps (os.take (k + 1)) g = o.apply (runOps (os.take k) g) := by
  rw [take_succ_of_get h, runOps_append]; rfl

/-! ## Segments -/

/-- The ops that move `sp` down or touch no register the model tracks: no touch, and no
realignment. -/
def ProOp.quiet : ProOp → Bool
  | .down _ | .scratch _ | .setFp | .branch => true
  | _ => false

/-- **Quiet ops are spaced**, and add to the gap what they move `sp` down by. -/
theorem quiet_run : ∀ {os : List ProOp}, (∀ o ∈ os, o.quiet = true) → ∀ (g : ProGhost) (x d : Nat),
    g.sp = .depth d → Spaced G r os g x ∧
      ∃ d', (runOps os g).sp = .depth d' ∧ gapRun G r os g x + d = x + d'
  | [], _, g, x, d, h => ⟨trivial, d, h, rfl⟩
  | o :: os, hq, g, x, d, h => by
    have ho := hq o (by simp)
    have key : ∃ d₁, (o.apply g).sp = .depth d₁ ∧ o.gapAfter G r g x + d = x + d₁ ∧
        o.gapOk G g x := by
      cases o <;> simp_all [ProOp.quiet, ProOp.apply, ProOp.gapAfter, ProOp.gapOk, SpAt.down]
      omega
    obtain ⟨d₁, h1, h2, h3⟩ := key
    obtain ⟨hs, d', h4, h5⟩ := quiet_run (os := os) (fun o ho => hq o (by simp [ho])) _
      (o.gapAfter G r g x) d₁ h1
    refine ⟨⟨h3, hs⟩, d', h4, ?_⟩
    simp only [gapRun]
    omega

theorem subSpOps_quiet (a : Adjust) : ∀ o ∈ subSpOps a, o.quiet = true := by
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

theorem realignOps_quiet (d : Nat) (a : Adjust) : ∀ o ∈ realignOps d a, o.quiet = true := by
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

/-- **A `sub sp` of `n`**: spaced, adding `n` to the gap. -/
theorem sub_run {n : Nat} (hn : n < 2 ^ 64) {g : ProGhost} {d : Nat} (hg : g.sp = .depth d)
    (x : Nat) : Spaced G r (subSpOps (Adjust.of n)) g x ∧
      gapRun G r (subSpOps (Adjust.of n)) g x = x + n ∧
      (runOps (subSpOps (Adjust.of n)) g).sp = .depth (d + n) := by
  obtain ⟨hs, d', h1, h2⟩ := quiet_run (G := G) (r := r) (subSpOps_quiet _) g x d hg
  have h3 := (subSpOps_ghost hn g).1
  rw [hg] at h3
  simp only [SpAt.down] at h3
  rw [h1] at h3
  cases h3
  exact ⟨hs, by omega, h1⟩

/-- A step's ops at any depth: only the realignment's depend on it. -/
theorem quiet_steps : ∀ (l : List Step), (∀ s ∈ l, ∃ n, s = .down n ∨ s = .setFp) → ∀ d,
    ∀ o ∈ stepsOps d l, o.quiet = true
  | [], _, _, _, h => by simp [stepsOps] at h
  | s :: l, hl, d, o, h => by
    simp only [stepsOps, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨n, rfl | rfl⟩ := hl s (by simp)
      · exact subSpOps_quiet _ o h
      · simp only [ProOp.ofStep, List.mem_singleton] at h; subst h; rfl
    · exact quiet_steps l (fun s hs => hl s (by simp [hs])) _ o h

/-- **Pieces each followed by a probe**, from gap 0: spaced, back to gap 0. -/
theorem pieces_run : ∀ (L : List Nat), (∀ n ∈ L, 0 < n ∧ n ≤ 4096) → ∀ (d : Nat) (g : ProGhost)
    (e : Nat), g.sp = .depth e →
    Spaced G r (stepsOps d (L.flatMap fun n => [.down n, .probe])) g 0 ∧
      gapRun G r (stepsOps d (L.flatMap fun n => [.down n, .probe])) g 0 = 0 ∧
      (runOps (stepsOps d (L.flatMap fun n => [.down n, .probe])) g).sp = .depth (e + L.sum)
  | [], _, _, g, e, h => ⟨trivial, rfl, by simpa [stepsOps] using h⟩
  | n :: L, hL, d, g, e, h => by
    obtain ⟨hn0, hn⟩ := hL n (by simp)
    obtain ⟨h1, h2, h3⟩ := sub_run (G := G) (r := r) (n := n) (by omega) h 0
    have e1 : stepsOps d ((n :: L).flatMap fun n => [Step.down n, .probe]) =
        subSpOps (Adjust.of n) ++ ([ProOp.probe] ++
          stepsOps (d + n + 0) (L.flatMap fun n => [Step.down n, .probe])) := by
      simp [stepsOps, ProOp.ofStep, Step.amount]
    obtain ⟨h4, h5, h6⟩ := pieces_run L (fun m hm => hL m (by simp [hm])) (d + n + 0)
      (ProOp.probe.apply (runOps (subSpOps (Adjust.of n)) g)) (e + n) (by simpa [ProOp.apply])
    rw [e1, spaced_append, gapRun_append, runOps_append, spaced_append, gapRun_append,
      runOps_append, h2]
    refine ⟨⟨h1, ⟨⟨by omega, by rw [h3]; simp; omega⟩, trivial⟩, h4⟩, h5,
      h6.trans (by simp [Nat.add_assoc])⟩

/-- **The probe loop's iterations**, from gap 0: spaced, back to gap 0. -/
theorem iter_run : ∀ (q : Nat) (g : ProGhost) (e : Nat), g.sp = .depth e →
    Spaced G r (iterOps q) g 0 ∧ gapRun G r (iterOps q) g 0 = 0
  | 0, _, _, _ => ⟨trivial, rfl⟩
  | q + 1, g, e, h => by
    obtain ⟨h1, h2⟩ := iter_run q (ProOp.branch.apply ((ProOp.scratch (.const q)).apply
      (ProOp.probe.apply ((ProOp.down 4096).apply g)))) (e + 4096) (by simp [ProOp.apply, h,
          SpAt.down])
    refine ⟨⟨trivial, ⟨by simp [ProOp.gapAfter], by simp [ProOp.apply, h, SpAt.down]⟩, trivial,
      trivial, h1⟩, h2⟩

/-- **What a probed allocation touches** (`probedDescent`, the body descent of a dynamic frame
and of any body area of 1 KiB or more, and a realigned frame's descent before the alignment),
from gap 0: every `sub sp` is at most a page and is followed by a probe of the new `sp`, so its
ops are spaced and leave no gap. -/
theorem probedAlloc_touches (A d : Nat) {g : ProGhost} {e : Nat}
    (h : g.sp = .depth e) :
    Spaced G r (stepsOps d (probedDescent A)) g 0 ∧ gapRun G r (stepsOps d (probedDescent A)) g 0 =
        0 := by
  unfold probedDescent
  split
  · have hp : ∀ n ∈ probedPieces A, 0 < n ∧ n ≤ 4096 := by
      intro n hn
      unfold probedPieces at hn
      simp only [List.mem_append, List.mem_replicate] at hn
      rcases hn with ⟨-, rfl⟩ | hn
      · simp [probeInterval]
      · split at hn
        · simp at hn
        · simp only [List.mem_singleton] at hn; subst hn
          have := Nat.mod_lt A (show 0 < probeInterval by decide)
          simp only [probeInterval] at *; omega
    obtain ⟨h1, h2, -⟩ := pieces_run (G := G) (r := r) _ hp d g e h
    exact ⟨h1, h2⟩
  · have e1 : stepsOps d (.probeLoop (A / probeInterval) ::
        (if A % probeInterval = 0 then [] else [.down (A % probeInterval), .probe])) =
        (movScratch (A / probeInterval)).map ProOp.scratch ++ (iterOps (A / probeInterval) ++
          stepsOps (d + 4096 * (A / probeInterval))
            ((if A % probeInterval = 0 then [] else [A % probeInterval]).flatMap
              fun n => [.down n, .probe])) := by
      simp only [stepsOps, ProOp.ofStep, List.append_assoc, Step.amount, probeInterval]
      by_cases hm : A % 4096 = 0 <;> simp [hm, stepsOps, ProOp.ofStep, Nat.mul_comm]
    rw [e1]
    have hq : ∀ o ∈ (movScratch (A / probeInterval)).map ProOp.scratch, o.quiet = true := by
      intro o ho; obtain ⟨_, _, rfl⟩ := List.mem_map.mp ho; rfl
    obtain ⟨h1, d₁, h2, h3⟩ := quiet_run (G := G) (r := r) hq g 0 e h
    have h3' : gapRun G r ((movScratch (A / probeInterval)).map ProOp.scratch) g 0 = 0 := by
      have : d₁ = e := by
        have := movScratch_ghost (A / probeInterval) g
        simp only [runOps] at h2
        rw [this] at h2; simp only at h2; rw [h] at h2; cases h2; rfl
      omega
    obtain ⟨h4, h5⟩ := iter_run (G := G) (r := r) (A / probeInterval) _ d₁ h2
    have h6 := (iterOps_ghost (A / probeInterval)
      (runOps ((movScratch (A / probeInterval)).map ProOp.scratch) g)).1
    simp only [runOps] at h2
    rw [h2] at h6
    simp only [SpAt.down] at h6
    have hp : ∀ n ∈ (if A % probeInterval = 0 then [] else [A % probeInterval]), 0 < n ∧ n ≤ 4096
        := by
      intro n hn
      split at hn
      · simp at hn
      · simp only [List.mem_singleton] at hn; subst hn
        have := Nat.mod_lt A (show 0 < probeInterval by decide)
        simp only [probeInterval] at *; omega
    obtain ⟨h7, h8, -⟩ := pieces_run (G := G) (r := r) _ hp (d + 4096 * (A / probeInterval)) _ _ h6
    rw [spaced_append, gapRun_append, spaced_append, gapRun_append, h3']
    refine ⟨⟨h1, h4, ?_⟩, ?_⟩
    · rw [h5]; exact h7
    · rw [h5]; exact h8

/-- **A body descent**: below 1 KiB from any gap, adding its size; from 1 KiB, from gap 0, back
to gap 0. -/
theorem descentSteps_run {A : Nat} (hA : A < 2 ^ 64) (d : Nat) {g : ProGhost} {e : Nat}
    (h : g.sp = .depth e) (x : Nat) (hx : probeMin ≤ A → x = 0) :
    Spaced G r (stepsOps d (descentSteps A)) g x ∧
      gapRun G r (stepsOps d (descentSteps A)) g x = if A < probeMin then x + A else 0 := by
  unfold descentSteps
  split
  · rename_i hlt
    have hq := quiet_steps ((Adjust.of A).pieces.map Step.down)
      (fun s hs => by obtain ⟨n, -, rfl⟩ := List.mem_map.mp hs; exact ⟨n, .inl rfl⟩) d
    obtain ⟨h1, d', h2, h3⟩ := quiet_run (G := G) (r := r) hq g x e h
    have h4 := (stepsOps_descends_ghost ((Adjust.of A).pieces.map Step.down)
      (fun s hs => by obtain ⟨n, -, rfl⟩ := List.mem_map.mp hs; trivial)
      (by
        have : Step.total ((Adjust.of A).pieces.map Step.down) = A := by
          simp [Step.total, Function.comp_def, Step.amount, Adjust.pieces_sum]
        omega) d g).1
    have ht : Step.total ((Adjust.of A).pieces.map Step.down) = A := by
      simp [Step.total, Function.comp_def, Step.amount, Adjust.pieces_sum]
    simp only [runOps] at h2
    rw [h2, h, ht] at h4
    simp only [SpAt.down, SpAt.depth.injEq] at h4
    exact ⟨h1, by first | omega | (rw [if_pos hlt]; omega)⟩
  · rename_i hge
    rw [hx (by omega)]
    simpa [hge] using probedAlloc_touches (G := G) (r := r) A d h

/-- **Stores at `sp = E − storeDepth`** (the ops `mk m`), from a gap of at most a page: spaced,
the gap no larger, `sp` as it was. -/
theorem stores_run {mk : Nat → ProOp}
    (hok : ∀ m g x, (mk m).gapOk G g x ↔ x ≤ 4096 ∧ g.sp = .depth G.storeDepth)
    (hsp : ∀ m g, ((mk m).apply g).sp = g.sp) (hgap : ∀ m g x, (mk m).gapAfter G r g x ≤ x) :
    ∀ (os : List ProOp), (∀ o ∈ os, ∃ m, o = mk m) → ∀ (g : ProGhost) (x : Nat),
      g.sp = .depth G.storeDepth → x ≤ 4096 →
      Spaced G r os g x ∧ gapRun G r os g x ≤ x ∧ (runOps os g).sp = g.sp
  | [], _, _, _, _, _ => ⟨trivial, Nat.le_refl _, rfl⟩
  | o :: os, ho, g, x, hg, hx => by
    obtain ⟨m, rfl⟩ := ho o (by simp)
    have h1 := hgap m g x
    obtain ⟨h2, h3, h4⟩ := stores_run hok hsp hgap os (fun o' h => ho o' (by simp [h]))
      ((mk m).apply g) ((mk m).gapAfter G r g x) (by rw [hsp]; exact hg) (by omega)
    refine ⟨⟨(hok m g x).mpr ⟨hx, hg⟩, h2⟩, by simp only [gapRun]; omega, ?_⟩
    simp only [runOps, List.foldl_cons] at h4 ⊢
    rw [h4, hsp]

/-- **Stores from one at `sp`**: no gap after them. -/
theorem stores_zero {mk : Nat → ProOp}
    (hok : ∀ m g x, (mk m).gapOk G g x ↔ x ≤ 4096 ∧ g.sp = .depth G.storeDepth)
    (hsp : ∀ m g, ((mk m).apply g).sp = g.sp) (hgap : ∀ m g x, (mk m).gapAfter G r g x ≤ x)
    (os : List ProOp) (ho : ∀ o ∈ os, ∃ m, o = mk m) (g : ProGhost) (x : Nat)
    (hg : g.sp = .depth G.storeDepth) (hne : os ≠ [])
    (h0 : ∀ m, (mk m).gapAfter G r g x = 0) : gapRun G r os g x = 0 := by
  cases os with
  | nil => exact absurd rfl hne
  | cons o os =>
    obtain ⟨m, rfl⟩ := ho o (by simp)
    have := (stores_run hok hsp hgap os (fun o' h => ho o' (by simp [h])) ((mk m).apply g)
      ((mk m).gapAfter G r g x) (by rw [hsp]; exact hg) (by rw [h0]; omega)).2.1
    simp only [gapRun]
    rw [h0] at this ⊢
    omega

theorem storeOps_mem {α : Type} {mk : Nat → ProOp} {l : List α} :
    ∀ o ∈ storeOps mk l, ∃ m, o = mk m := by
  intro o ho
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp ho
  exact ⟨_, rfl⟩

theorem savesGap_run (os : List ProOp) (hos : ∀ o ∈ os, ∃ m, o = .saves m) (g : ProGhost) (x : Nat)
    (hg : g.sp = .depth G.storeDepth) (hx : x ≤ 4096) :
    Spaced G r os g x ∧ gapRun G r os g x ≤ x ∧ (runOps os g).sp = g.sp :=
  stores_run (mk := ProOp.saves) (fun _ _ _ => Iff.rfl) (fun _ _ => rfl)
    (fun _ _ _ => Nat.min_le_left _ _) os hos g x hg hx

theorem gpsGap_run (os : List ProOp) (hos : ∀ o ∈ os, ∃ m, o = .gps m) (g : ProGhost) (x : Nat)
    (hg : g.sp = .depth G.storeDepth) (hx : x ≤ 4096) :
    Spaced G r os g x ∧ gapRun G r os g x ≤ x ∧ (runOps os g).sp = g.sp :=
  stores_run (mk := ProOp.gps) (fun _ _ _ => Iff.rfl) (fun _ _ => rfl)
    (fun _ _ _ => Nat.min_le_left _ _) os hos g x hg hx

/-- The frame pointer's `add x29, sp, #0`, if any: spaced, the gap and `sp` as they were. -/
theorem fp_run (b : Bool) (d : Nat) (g : ProGhost) (x : Nat) :
    Spaced G r (stepsOps d (if b then [.setFp] else [])) g x ∧
      gapRun G r (stepsOps d (if b then [.setFp] else [])) g x = x ∧
      (runOps (stepsOps d (if b then [.setFp] else [])) g).sp = g.sp := by
  cases b <;> simp [stepsOps, ProOp.ofStep, Spaced, gapRun, ProOp.gapOk, ProOp.gapAfter,
    ProOp.apply]

/-! ## The prologue's ops -/

section

variable {cfg : FrameConfig}

/-- The lowest store is at `sp = E − storeDepth`: the first saved register's slot, or without
saved registers the first general-purpose one's. -/
def StoresAtSp (cfg : FrameConfig) : Prop :=
  ((geometry cfg).saveSlots.map (·.2)).head? = some cfg.storeDepth ∨
    ((geometry cfg).saveSlots = [] ∧
      ((geometry cfg).gpRegs.map (·.2.1)).head? = some cfg.storeDepth)

/-- **A prologue with a first step**, its ops spaced and leaving `sp` at `E − storeDepth`: the
stores are spaced, and leave a gap no larger, none if one is at `sp` (`StoresAtSp`); the rest
is from there. -/
theorem head_run {first : Step} {rest : List Step} (hpro : cfg.prologue = first :: rest)
    (h1 : Spaced (geometry cfg) r (ProOp.ofStep cfg.storeDepth first) {} 0)
    (hsp : (runOps (ProOp.ofStep cfg.storeDepth first) {}).sp = .depth cfg.storeDepth)
    (hc : (runOps (ProOp.ofStep cfg.storeDepth first) {}).saves = 0 ∧
      (runOps (ProOp.ofStep cfg.storeDepth first) {}).gps = 0)
    (hx : gapRun (geometry cfg) r (ProOp.ofStep cfg.storeDepth first) {} 0 ≤ 4096) :
    ∃ g₂ x₂, g₂.sp = .depth cfg.storeDepth ∧
      x₂ ≤ gapRun (geometry cfg) r (ProOp.ofStep cfg.storeDepth first) {} 0 ∧
      (StoresAtSp cfg → x₂ = 0) ∧
      (Spaced (geometry cfg) r (stepsOps cfg.storeDepth rest) g₂ x₂ →
        Spaced (geometry cfg) r (geometry cfg).proOps {} 0) ∧
      gapRun (geometry cfg) r (geometry cfg).proOps {} 0 =
        gapRun (geometry cfg) r (stepsOps cfg.storeDepth rest) g₂ x₂ := by
  have e : (geometry cfg).proOps = ProOp.ofStep cfg.storeDepth first ++
      (storeOps .saves (geometry cfg).saveSlots ++ (storeOps .gps (geometry cfg).gpRegs ++
        stepsOps cfg.storeDepth rest)) := by
    rw [Geometry.proOps, geometry_prologue, hpro]; rfl
  let g₁ := runOps (ProOp.ofStep cfg.storeDepth first) {}
  let x₁ := gapRun (geometry cfg) r (ProOp.ofStep cfg.storeDepth first) {} 0
  obtain ⟨s1, s2, s3⟩ := savesGap_run (G := geometry cfg) (r := r)
    (storeOps .saves (geometry cfg).saveSlots) storeOps_mem g₁ x₁ hsp hx
  let g' := runOps (storeOps .saves (geometry cfg).saveSlots) g₁
  let x' := gapRun (geometry cfg) r (storeOps .saves (geometry cfg).saveSlots) g₁ x₁
  have hg' : g'.sp = .depth cfg.storeDepth := by rw [s3]; exact hsp
  obtain ⟨t1, t2, t3⟩ := gpsGap_run (G := geometry cfg) (r := r)
    (storeOps .gps (geometry cfg).gpRegs) storeOps_mem g' x' hg' (by omega)
  refine ⟨runOps (storeOps .gps (geometry cfg).gpRegs) g',
    gapRun (geometry cfg) r (storeOps .gps (geometry cfg).gpRegs) g' x', by rw [t3]; exact hg',
    by omega, fun hz => ?_, fun hr => ?_, ?_⟩
  · -- the first store is at `sp`: the gap is 0 from it on
    have hd : ∀ {ks : List Nat}, ks.head? = some cfg.storeDepth →
        slotOff (geometry cfg).storeDepth ks 0 = 0 := by
      intro ks h
      cases ks with
      | nil => simp at h
      | cons k ks => simp at h; simp [slotOff, h]
    rcases hz with hz | ⟨hnil, hz⟩
    · have hne : storeOps .saves (geometry cfg).saveSlots ≠ [] := by
        intro h
        have := congrArg List.length h
        rw [storeOps_length] at this
        cases hl : (geometry cfg).saveSlots with
        | nil => rw [hl] at hz; simp at hz
        | cons _ _ => rw [hl] at this; simp at this; omega
      have hx' : x' = 0 := stores_zero (mk := ProOp.saves) (fun _ _ _ => Iff.rfl) (fun _ _ => rfl)
        (fun _ _ _ => Nat.min_le_left _ _) _ storeOps_mem g₁ x₁ hsp hne
        (fun m => by
          simp only [ProOp.gapAfter]; rw [show g₁.saves = 0 from hc.1, hd (by simpa using hz)];
              simp)
      omega
    · have hg1 : g' = g₁ := by
        show runOps (storeOps .saves (geometry cfg).saveSlots) g₁ = g₁
        rw [hnil]; rfl
      have hx1 : x' = x₁ := by
        show gapRun _ r (storeOps .saves (geometry cfg).saveSlots) g₁ x₁ = x₁
        rw [hnil]; rfl
      have hne : storeOps .gps (geometry cfg).gpRegs ≠ [] := by
        intro h
        have := congrArg List.length h
        rw [storeOps_length] at this
        cases hl : (geometry cfg).gpRegs with
        | nil => rw [hl] at hz; simp at hz
        | cons _ _ => rw [hl] at this; simp at this; omega
      exact stores_zero (mk := ProOp.gps) (fun _ _ _ => Iff.rfl) (fun _ _ => rfl)
        (fun _ _ _ => Nat.min_le_left _ _) _ storeOps_mem g' x' hg' hne
        (fun m => by
          simp only [ProOp.gapAfter, hg1]; rw [show g₁.gps = 0 from hc.2, hd (by simpa using hz)]
          simp)
  · rw [e, spaced_append, spaced_append, spaced_append]
    exact ⟨h1, s1, t1, hr⟩
  · rw [e, gapRun_append, gapRun_append, gapRun_append]

end

/-- **What the realignment touches**: from `sp = E − d`, the `and` to the body's `B` and its
probe of `B` are spaced when the gap, the descent to `E − N` and the realignment's at most `r`
stay within a page, and leave no gap. -/
theorem realign_touches {g : ProGhost} {d : Nat} (hg : g.sp = .depth d) (a : Adjust) (k : Nat)
    (x : Nat) (hx : x + (G.N - d) + r ≤ 4096) (hN : 0 < G.N) :
    Spaced G r (stepsOps d [.realign a k, .probe]) g x ∧
      gapRun G r (stepsOps d [.realign a k, .probe]) g x = 0 := by
  have e : stepsOps d [.realign a k, .probe] = realignOps d a ++ [ProOp.realign, ProOp.probe] := by
    simp [stepsOps, ProOp.ofStep]
  rw [e, spaced_append, gapRun_append]
  obtain ⟨h1, d', h2, h3⟩ := quiet_run (G := G) (r := r) (realignOps_quiet d a) g x d hg
  have h4 := (realignOps_ghost d a g).1
  simp only [runOps] at h2
  rw [h2, hg] at h4
  cases h4
  simp only [runOps] at *
  refine ⟨⟨h1, trivial, ⟨?_, ?_⟩, trivial⟩, rfl⟩
  · simp only [ProOp.gapAfter, h2]; omega
  · simpa [ProOp.apply] using hN

theorem realignMax_le (c : CheckedFrameConfig) : c.cfg.realignMax ≤ 4080 := by
  have h12 := (c.cfg.check_spec.mp c.valid).2.1
  unfold FrameConfig.realignMax
  split
  · have : 2 ^ c.cfg.maxLog2Align ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) h12
    omega
  · omega

/-- A recordless frame whose save area has no padding stores at `sp = E − P`. -/
theorem storesAtSp_of_pad {cfg : FrameConfig} (hrs : cfg.recordSize = 0) (hP : cfg.P ≠ 0)
    (hpad : cfg.P - cfg.recordSize - cfg.Sv - cfg.G = 0) (hD : cfg.storeDepth = cfg.P) :
    StoresAtSp cfg := by
  have hge := cfg.P_ge
  unfold StoresAtSp
  cases hs : cfg.saves with
  | cons s l =>
    left
    simp [geometry_saveSlots, FrameConfig.saveSlots, hs, List.zipIdx_cons, hD]
    omega
  | nil =>
    right
    have hSv : cfg.Sv = 0 := by simp [FrameConfig.Sv, hs]
    have hgl := gpRegs_length' cfg
    refine ⟨by simp [geometry_saveSlots, FrameConfig.saveSlots, hs], ?_⟩
    cases hg : (geometry cfg).gpRegs with
    | nil => rw [hg] at hgl; simp at hgl; omega
    | cons y ys =>
      have h0 : (geometry cfg).gpRegs[0]? = some y := by rw [hg]; rfl
      simp only [Geometry.gpRegs, List.getElem?_map, List.getElem?_range (show 0 <
        (geometry cfg).gpCount by rw [geometry_gpCount]; omega), Option.map_some,
        Option.some.injEq] at h0
      simp only [List.map_cons, List.head?_cons, Option.some.injEq, ← h0, geometry_gpSlot,
        FrameConfig.gpSlot, hD]
      omega

/-- **Every prologue's ops are spaced** from the entry, and leave a gap under 1 KiB in a frame
with a record (one that may call), and none in a dynamic or realigned frame. -/
theorem proOps_spaced (c : CheckedFrameConfig) :
    Spaced (geometry c.cfg) c.cfg.realignMax (geometry c.cfg).proOps {} 0 ∧
      (c.cfg.record = true →
        gapRun (geometry c.cfg) c.cfg.realignMax (geometry c.cfg).proOps {} 0 < probeMin) ∧
      (c.cfg.dynamic = true ∨ c.cfg.realign = true →
        gapRun (geometry c.cfg) c.cfg.realignMax (geometry c.cfg).proOps {} 0 = 0) := by
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hNlt := c.cfg.valid_N c.valid
  have hPle := c.cfg.P_le
  have hrm := realignMax_le c
  cases hsh : c.cfg.shape with
  | twoStep =>
    obtain ⟨hrec, hre, -⟩ := c.cfg.shape_twoStep hsh
    obtain ⟨-, -, -, hdepth, -, -⟩ := (c.cfg.geometry_spec 0).2.2.2.1 hsh
    simp only [geometry_storeDepth, geometry_P] at hdepth
    have h16 := c.cfg.record_P hrec
    obtain ⟨g₂, x₂, hg₂, hx₂, -, hS, hR⟩ := head_run (r := c.cfg.realignMax)
      (c.cfg.prologue_twoStep hsh)
      ⟨⟨by omega, h16, rfl⟩, trivial⟩ (by simp [ProOp.ofStep, ProOp.apply, SpAt.down, hdepth])
      ⟨rfl, rfl⟩ (by simp [ProOp.ofStep, gapRun, ProOp.gapAfter])
    have hx0 : x₂ = 0 := by simp [ProOp.ofStep, gapRun, ProOp.gapAfter] at hx₂; omega
    subst hx0
    rw [stepsOps_append] at hS hR
    obtain ⟨f1, f2, f3⟩ := fp_run (G := geometry c.cfg) (r := c.cfg.realignMax) c.cfg.fp
      c.cfg.storeDepth g₂ 0
    have hsp : (runOps (stepsOps c.cfg.storeDepth (if c.cfg.fp then [.setFp] else [])) g₂).sp =
        .depth c.cfg.storeDepth := by rw [f3, hg₂]
    rw [spaced_append] at hS
    rw [gapRun_append, f2] at hR
    rw [f2] at hS
    unfold bodyDescent at hS hR
    cases hdyn : c.cfg.dynamic
    · obtain ⟨b1, b2⟩ := descentSteps_run (G := geometry c.cfg) (r := c.cfg.realignMax)
        (A := c.cfg.A_b) (by omega) (c.cfg.storeDepth + Step.total
          (if c.cfg.fp then [Step.setFp] else [])) hsp 0 (fun _ => rfl)
      simp only [hdyn, Bool.false_eq_true, ↓reduceIte] at hS hR
      refine ⟨hS ⟨f1, b1⟩, fun _ => ?_, fun h => ?_⟩
      · rw [hR, b2]; split <;> simp_all [probeMin]
      · simp [hre] at h
    · obtain ⟨b1, b2⟩ := probedAlloc_touches (G := geometry c.cfg) (r := c.cfg.realignMax)
        c.cfg.A_b (c.cfg.storeDepth + Step.total (if c.cfg.fp then [Step.setFp] else [])) hsp
      simp only [hdyn, ↓reduceIte] at hS hR
      exact ⟨hS ⟨f1, b1⟩, fun _ => by rw [hR, b2]; decide, fun _ => by rw [hR, b2]⟩
  | onePush =>
    obtain ⟨hrec, hre, -, -, hN504⟩ := c.cfg.shape_onePush hsh
    obtain ⟨-, -, -, hdepth, -, -⟩ := (c.cfg.geometry_spec 0).2.2.1 hsh
    simp only [geometry_storeDepth, geometry_N] at hdepth
    have h16 := c.cfg.record_P hrec
    obtain ⟨g₂, x₂, hg₂, hx₂, -, hS, hR⟩ := head_run (r := c.cfg.realignMax)
      (c.cfg.prologue_onePush hsh)
      ⟨⟨by omega, by omega, rfl⟩, trivial⟩ (by simp [ProOp.ofStep, ProOp.apply, SpAt.down, hdepth])
      ⟨rfl, rfl⟩ (by simp [ProOp.ofStep, gapRun, ProOp.gapAfter])
    have hx0 : x₂ = 0 := by simp [ProOp.ofStep, gapRun, ProOp.gapAfter] at hx₂; omega
    subst hx0
    simp only [List.append_nil] at hS hR
    obtain ⟨f1, f2, -⟩ := fp_run (G := geometry c.cfg) (r := c.cfg.realignMax) c.cfg.fp
      c.cfg.storeDepth g₂ 0
    refine ⟨hS f1, fun _ => by rw [hR, f2]; decide, fun _ => by rw [hR, f2]⟩
  | realigned =>
    have hre := c.cfg.shape_realigned hsh
    have hrec := c.cfg.fp_record (c.cfg.realign_fp hre)
    obtain ⟨-, -, -, hdepth, -, -⟩ := (c.cfg.geometry_spec 0).2.2.2.2 hsh
    simp only [geometry_storeDepth, geometry_P] at hdepth
    have h16 := c.cfg.record_P hrec
    have key : ∀ {Dl : List Step} {A : Nat} {a : Adjust}, c.cfg.prologue =
        [.pushRecord c.cfg.P, .setFp] ++ Dl ++ [.realign a c.cfg.maxLog2Align, .probe] →
        (∀ g e, g.sp = .depth e → Spaced (geometry c.cfg) c.cfg.realignMax
          (stepsOps (c.cfg.storeDepth + 0) Dl) g 0 ∧
          gapRun (geometry c.cfg) c.cfg.realignMax (stepsOps (c.cfg.storeDepth + 0) Dl) g 0 = 0 ∧
          (runOps (stepsOps (c.cfg.storeDepth + 0) Dl) g).sp = .depth (e + A)) →
        Step.total Dl = A → (c.cfg.N - (c.cfg.P + A)) + c.cfg.realignMax ≤ 4096 →
        Spaced (geometry c.cfg) c.cfg.realignMax (geometry c.cfg).proOps {} 0 ∧
          gapRun (geometry c.cfg) c.cfg.realignMax (geometry c.cfg).proOps {} 0 = 0 := by
      intro Dl A a hpro hD hA hfit
      have hpro' : c.cfg.prologue = .pushRecord c.cfg.P :: ([Step.setFp] ++
          (Dl ++ [Step.realign a c.cfg.maxLog2Align, Step.probe])) := by
        rw [hpro]; simp
      obtain ⟨g₂, x₂, hg₂, hx₂, -, hS, hR⟩ := head_run (r := c.cfg.realignMax) hpro'
        ⟨⟨by omega, h16, rfl⟩, trivial⟩ (by simp [ProOp.ofStep, ProOp.apply, SpAt.down, hdepth])
        ⟨rfl, rfl⟩ (by simp [ProOp.ofStep, gapRun, ProOp.gapAfter])
      have hx0 : x₂ = 0 := by simp [ProOp.ofStep, gapRun, ProOp.gapAfter] at hx₂; omega
      subst hx0
      rw [stepsOps_append, stepsOps_append] at hS hR
      have e1 : stepsOps c.cfg.storeDepth [Step.setFp] = [ProOp.setFp] := rfl
      have e2 : c.cfg.storeDepth + Step.total [Step.setFp] = c.cfg.storeDepth + 0 := rfl
      rw [e1, e2] at hS hR
      have hg₃ : ((ProOp.setFp).apply g₂).sp = .depth c.cfg.storeDepth := by
        simp [ProOp.apply, hg₂]
      obtain ⟨d1, d2, d3⟩ := hD _ _ hg₃
      obtain ⟨t1, t2⟩ := realign_touches (G := geometry c.cfg) (r := c.cfg.realignMax) d3 a
        c.cfg.maxLog2Align 0 (by simp only [geometry_N]; rw [hdepth]; omega)
        (by simp only [geometry_N]; omega)
      rw [spaced_append, spaced_append] at hS
      rw [gapRun_append, gapRun_append] at hR
      have hA' : c.cfg.storeDepth + 0 + Step.total Dl = c.cfg.storeDepth + A := by omega
      refine ⟨hS ⟨⟨trivial, trivial⟩, ?_, ?_⟩, ?_⟩
      · exact d1
      · have d2' : gapRun (geometry c.cfg) c.cfg.realignMax (stepsOps (c.cfg.storeDepth + 0) Dl)
            (runOps [ProOp.setFp] g₂) 0 = 0 := d2
        rw [show gapRun (geometry c.cfg) c.cfg.realignMax [ProOp.setFp] g₂ 0 = 0 from rfl, d2',
          hA']
        exact t1
      · have d2' : gapRun (geometry c.cfg) c.cfg.realignMax (stepsOps (c.cfg.storeDepth + 0) Dl)
            (runOps [ProOp.setFp] g₂) 0 = 0 := d2
        rw [hR, show gapRun (geometry c.cfg) c.cfg.realignMax [ProOp.setFp] g₂ 0 = 0 from rfl,
          d2', hA']
        exact t2
    have hend : ∀ (h : Spaced (geometry c.cfg) c.cfg.realignMax (geometry c.cfg).proOps {} 0 ∧
        gapRun (geometry c.cfg) c.cfg.realignMax (geometry c.cfg).proOps {} 0 = 0),
        Spaced (geometry c.cfg) c.cfg.realignMax (geometry c.cfg).proOps {} 0 ∧
        (c.cfg.record = true →
          gapRun (geometry c.cfg) c.cfg.realignMax (geometry c.cfg).proOps {} 0 < probeMin) ∧
        (c.cfg.dynamic = true ∨ c.cfg.realign = true →
          gapRun (geometry c.cfg) c.cfg.realignMax (geometry c.cfg).proOps {} 0 = 0) :=
      fun h => ⟨h.1, fun _ => by rw [h.2]; decide, fun _ => h.2⟩
    cases hp : realignProbed c.cfg.A_b c.cfg.maxLog2Align
    · obtain ⟨hpro, -⟩ := c.cfg.realign_step hsh hp
      have hrm' : c.cfg.realignMax = 2 ^ c.cfg.maxLog2Align - 16 := by
        simp [FrameConfig.realignMax, hre]
      have hp' : ¬ (1024 ≤ c.cfg.A_b + (2 ^ c.cfg.maxLog2Align - 16)) := by
        intro h
        simp only [realignProbed] at hp
        rw [decide_eq_true (show probeMin ≤ _ from h)] at hp
        cases hp
      exact hend (key (Dl := []) (A := 0) (by simpa using hpro)
        (fun g e h => ⟨trivial, rfl, by simpa [stepsOps] using h⟩) rfl (by omega))
    · exact hend (key (A := c.cfg.A_b) (c.cfg.realignProbed_step hsh hp)
        (fun g e h => by
          obtain ⟨p1, p2⟩ := probedAlloc_touches (G := geometry c.cfg) (r := c.cfg.realignMax)
            c.cfg.A_b (c.cfg.storeDepth + 0) h
          refine ⟨p1, p2, ?_⟩
          have := (stepsOps_descends_ghost (probedDescent c.cfg.A_b) (probedDescent_descends _)
            (by rw [probedDescent_total]; omega) (c.cfg.storeDepth + 0) g).1
          rw [this, h, probedDescent_total]; rfl)
        (probedDescent_total _) (by omega))
  | noRecord =>
    obtain ⟨hrec, -⟩ := c.cfg.shape_noRecord hsh
    have hre : c.cfg.realign = false := by
      cases hr : c.cfg.realign
      · rfl
      · rw [c.cfg.fp_record (c.cfg.realign_fp hr)] at hrec; cases hrec
    have hdyn : c.cfg.dynamic = false := by
      cases hd : c.cfg.dynamic
      · rfl
      · rw [c.cfg.dynamic_record hd] at hrec; cases hrec
    have hvac : ∀ (h : Spaced (geometry c.cfg) c.cfg.realignMax (geometry c.cfg).proOps {} 0),
        Spaced (geometry c.cfg) c.cfg.realignMax (geometry c.cfg).proOps {} 0 ∧
        (c.cfg.record = true →
          gapRun (geometry c.cfg) c.cfg.realignMax (geometry c.cfg).proOps {} 0 < probeMin) ∧
        (c.cfg.dynamic = true ∨ c.cfg.realign = true →
          gapRun (geometry c.cfg) c.cfg.realignMax (geometry c.cfg).proOps {} 0 = 0) :=
      fun h => ⟨h, fun h' => (by rw [hrec] at h'; cases h'), fun h' => (by simp [hdyn, hre] at h')⟩
    refine hvac ?_
    obtain ⟨-, -, -, -, hdepth, -⟩ := (c.cfg.geometry_spec 0).2.1 hsh
    simp only [geometry_storeDepth, geometry_P] at hdepth
    have hrs : c.cfg.recordSize = 0 := by simp [FrameConfig.recordSize, hrec]
    have hpro := c.cfg.prologue_noRecord hsh
    by_cases hP : c.cfg.P = 0
    · have hPge := c.cfg.P_ge
      have hsv : (geometry c.cfg).saveSlots = [] := by
        have := saveSlots_length' c.cfg
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hgp : (geometry c.cfg).gpRegs = [] := by
        have := gpRegs_length' c.cfg
        exact List.eq_nil_of_length_eq_zero (by omega)
      simp only [hP, ↓reduceIte, List.nil_append] at hpro
      rw [proOps_noSave hsv hgp (by rw [hpro]; exact descentSteps_descends _), hpro]
      exact (descentSteps_run (A := c.cfg.A_b) (by omega) c.cfg.storeDepth
        (show ({} : ProGhost).sp = .depth 0 from rfl) 0 (fun _ => rfl)).1
    · simp only [hP, ↓reduceIte, List.cons_append] at hpro
      obtain ⟨hs1, -, -, hs4, hs5⟩ := subSpOps_ghost (n := c.cfg.P) (by omega) {}
      obtain ⟨u1, u2, u3⟩ := sub_run (G := geometry c.cfg) (r := c.cfg.realignMax)
        (n := c.cfg.P) (by omega) (show ({} : ProGhost).sp = .depth 0 from rfl) 0
      obtain ⟨g₂, x₂, hg₂, hx₂, hz, hS, -⟩ := head_run (r := c.cfg.realignMax) hpro u1
        (by rw [ProOp.ofStep, u3, hdepth]; simp) ⟨hs4, hs5⟩
        (by rw [ProOp.ofStep, u2]; omega)
      rw [ProOp.ofStep, u2] at hx₂
      refine hS ?_
      rw [stepsOps_append, spaced_append, headerProbe_total]
      unfold headerProbe
      split
      · rename_i hh
        have e1 : stepsOps c.cfg.storeDepth [Step.probe] = [ProOp.probe] := rfl
        rw [e1]
        refine ⟨⟨⟨by omega, by rw [hg₂, hdepth]; show 0 < c.cfg.P; omega⟩, trivial⟩, ?_⟩
        exact (descentSteps_run (A := c.cfg.A_b) (by omega) (c.cfg.storeDepth + 0)
          (show (ProOp.probe.apply g₂).sp = _ from hg₂) 0 (fun _ => rfl)).1
      · rename_i hh
        refine ⟨trivial, ?_⟩
        exact (descentSteps_run (A := c.cfg.A_b) (by omega) (c.cfg.storeDepth + 0) hg₂ x₂
          (fun hA => hz (storesAtSp_of_pad hrs hP (by omega) (by rw [hdepth])))).1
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
    have hdyn : c.cfg.dynamic = false := by
      cases hd : c.cfg.dynamic
      · rfl
      · rw [c.cfg.dynamic_record hd] at hrec; cases hrec
    have hPge := c.cfg.P_ge
    have hsv : (geometry c.cfg).saveSlots = [] := by
      have := saveSlots_length' c.cfg
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hgp : (geometry c.cfg).gpRegs = [] := by
      have := gpRegs_length' c.cfg
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [proOps_noSave hsv hgp (by rw [c.cfg.prologue_empty hsh]; simp), c.cfg.prologue_empty hsh]
    exact ⟨trivial, fun h => (by rw [hrec] at h; cases h), fun h => (by simp [hdyn, hre] at h)⟩

end AArch64Asm.Frame
