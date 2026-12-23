/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.PacSeg

/-!
# The PAC check's states in a generated function's body

Milestone 21, step 21.10b. In the body of a function `Frame.functionWith` emits with `pacRet`,
every state the PAC check computes satisfies `Body g` for the frame's geometry `g`: `sp` at the
body's depth `N` (unknown in a realigned frame; in a dynamic one unknown or at least `N`), `x29`
at the record when there is a frame pointer, `x30` the signed return address or (with a record,
after a call) anything, the save cell the record's `x30`, no copy, in the signed phase. `Body g`
is closed under joins (`body_join`, so it types the body's labels), under the probe loops' exits
in a dynamic frame (`body_counted`), and under every instruction the body may hold
(`body_next`): one that writes neither `sp` nor a register the frame keeps (`Frame.FnPart.keeps`,
what `Frame.function` checks), and that meets `PacOkAt` at the state before it, the premise on
the user's body code: no signing or authentication, no write of `x29` the check places from that
state (`add`/`sub x29, sp` by an amount it knows, which would let it read the record through
`x29`), and, at the address the check places from that state, no store into the record's `x30`
cell and none of `x30` while it is signed (`StoreOkAt`; a store it cannot place, as one through
`sp` after a dynamic allocation, leaves its save cell as it is).
The premise is on the state, not on every body state: it is asked of the states of a typing of
the body that refines `Body g` and is closed under the check's transfers (`Gen.Closed`,
`Gen.codeSeg_ok`), which covers every state of every pass of the check's solver
(`Pac.certOf_typed`). After a call such a typing may know `x30` unsigned, and after a dynamic
allocation `sp` unknown, across labels and parts. A store must miss the record's `x30` cell at
every state of the typing, so on every edge the check follows: a store into a dynamic area after
an allocation that may be empty does not meet it, since the allocation's `cbz x17` edge skips
its `sub sp` and reaches its end with `sp` at the fixed depth. The frame's own instructions meet
the premise from every body state (`PacOk`, with `StoreOk`).
-/

@[expose] public section

open VerifiedAsm
open Kraken.AArch64

namespace AArch64Asm.Pac.Gen

open Frame

/-! ## The invariant -/

/-- `E − sp` in the body: `N`; unknown in a realigned frame; unknown or at least `N` in a
dynamic one (whose body moves `sp` down, and back up only to an unknown mark). -/
def SpOk (g : Geometry) (sp : Option Int) : Prop :=
  if g.dynamic then sp = none ∨ ∃ d, sp = some d ∧ (g.N : Int) ≤ d
  else sp = if g.shape = .realigned then none else some (g.N : Int)

/-- **The body's states** for the geometry `g` (see the module documentation). -/
structure Body (g : Geometry) (σ : St) : Prop where
  sp : SpOk g σ.sp
  fp : σ.fp = g.fpToCfa.map (Int.ofNat ·)
  lr : σ.lr = .signed .A ∨ (g.record = true ∧ σ.lr = .other)
  slot : σ.slot = g.recordFromE.map fun r => ((r : Int) - 8, .A)
  copy : σ.copy = none
  ph : σ.ph = some .body

/-- A base register's value in the body, as a depth below `E`: `sp`'s (`SpOk`), and `x29`'s
with a frame pointer. -/
def BaseDepth (g : Geometry) : XRegOrSp → Int → Prop
  | .SP, d => SpOk g (some d)
  | .reg .X29, d => g.fpToCfa.map (Int.ofNat ·) = some d
  | _, _ => False

/-- **A store the body may make** from the state `σ`: where the check places it from `σ`
(`depthOf σ`, `E − sp` or `E − x29` less the offset), missing the record's `x30` cell, and of
`x30` only when `x30` is not signed in `σ` (`mov x30, x0; str x30, [sp]`: the check places the
save cell only at a store of the signed value). A store the check cannot place (through another
base, or from a base whose depth it has lost, as after a dynamic allocation) is unrestricted: it
leaves the check's save cell. -/
def StoreOkAt (g : Geometry) (σ : St) (i : Instr) : Prop :=
  ∀ st, store i = some st → ∀ a, depthOf σ st.addr = some a →
    (st.lr = none ∨ ∀ k', σ.lr ≠ .signed k') ∧
      ∀ r, g.recordFromE = some r → overlaps a st.bytes ((r : Int) - 8) = false

/-- **A store the frame may make** from any body state: at every address the check could place
it (from `sp` or `x29` at any of their body depths), missing the record's `x30` cell, and never
of `x30`. It gives `StoreOkAt` from every body state (`StoreOk.at`). -/
def StoreOk (g : Geometry) (i : Instr) : Prop :=
  ∀ st, store i = some st → ∀ b k, st.addr = some (b, k) → ∀ d, BaseDepth g b d →
    st.lr = none ∧ ∀ r, g.recordFromE = some r → overlaps (d - k) st.bytes ((r : Int) - 8) = false

/-- `add x29, sp, …` or `sub x29, sp, …`: `x29` moved to a place the check knows. -/
def fpFromSp : Instr → Bool
  | ⟨.W64, .ADD_e (.low d _) (.low .SP _) _⟩
  | ⟨.W64, .SUB_e (.low d _) (.low .SP _) _⟩ => decide (d = .reg .X29)
  | _ => false

/-- **What the PAC check needs of a body instruction** at the state `σ` before it, beyond
`Frame.function`'s checks: no signing or authentication, no write of `x29` the check places from
`σ` (`fpAfter`: an `add`/`sub x29, sp` by an amount it knows, which `mov x16, x0;
add x29, sp, x16` is not; `Frame.function` allows writing `x29` only without a frame pointer),
and its stores `StoreOkAt`. -/
structure PacOkAt (g : Geometry) (σ : St) (i : Instr) : Prop where
  sign : isSign i = false
  auth : authKey i = none
  fp : fpAfter σ i = none
  store : StoreOkAt g σ i

/-- `retaa`/`retab`: an authenticated return. -/
def isRetA : Instr → Bool
  | ⟨_, .RETA _⟩ => true
  | _ => false

/-- **The body predicate on one instruction**, the scope of milestone 21's completeness claim
(the plan's step 21.10b), at a state `σ` of the body's typing before it (every state the
check's solver may compute there, in any pass): no signing or
authentication (`autiasp`/`autibsp`, `retaa`/`retab`), no write of `x29` at all, `x30` written only by a call (`bl`, `blr`), and its
stores `StoreOkAt`. Bodies that use `x29` as scratch without a frame pointer, or move a value
into `x30`, may still pass the check, but the completeness theorem does not cover them. -/
structure PacBodyAt (g : Geometry) (σ : St) (i : Instr) : Prop where
  sign : isSign i = false
  auth : authKey i = none
  reta : isRetA i = false
  x29 : (Writes.ofInstr i).xregs.contains .X29 = false
  x30 : (Writes.ofInstr i).xregs.contains .X30 = true → isCallI i = true
  store : StoreOkAt g σ i

/-- **`PacOkAt` from every body state**, the premise on the frame's own instructions. -/
structure PacOk (g : Geometry) (i : Instr) : Prop where
  sign : isSign i = false
  auth : authKey i = none
  ok : ∀ σ, Body g σ → PacOkAt g σ i

/-! ## Closure -/

theorem fpAfter_none {σ : St} {i : Instr} (h : fpFromSp i = false) : fpAfter σ i = none := by
  unfold fpAfter
  split <;> simp_all [fpFromSp]

theorem PacBodyAt.ok {g : Geometry} {σ : St} {i : Instr} (h : PacBodyAt g σ i) :
    PacOkAt g σ i := by
  refine ⟨h.sign, h.auth, ?_, h.store⟩
  have h29 := h.x29
  unfold fpAfter
  split
  · exact absurd h29 (by simp only [Writes.ofInstr, Writes.ofOp, Writes.ofSp]; decide)
  · exact absurd h29 (by simp only [Writes.ofInstr, Writes.ofOp, Writes.ofSp]; decide)
  · rfl

theorem lrAfter_cases {σ : St} {i : Instr} (hs : isSign i = false) (ha : authKey i = none)
    (hc : σ.copy = none) :
    lrAfter σ i = .other ∨ ∃ s k, σ.slot = some (s, k) ∧ lrAfter σ i = .signed k := by
  unfold lrAfter
  split
  · simp [isSign] at hs
  · simp [authKey] at ha
  · split
    · split
      · rename_i a s k hd hsl
        split
        · exact .inr ⟨s, k, hsl, rfl⟩
        · exact .inl rfl
      · exact .inl rfl
    · split
      · rename_i r c _ hcp
        rw [hc] at hcp; cases hcp
      · exact .inl rfl

theorem copyAfter_none {σ : St} {i : Instr} {w : Writes} (hc : σ.copy = none)
    (hl : σ.lr ≠ .authed) : copyAfter σ i w = none := by
  unfold copyAfter copyAfter.kept
  split
  · rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hl), hc]
  · rw [hc]

theorem spOk_some {g : Geometry} {sp : Option Int} {d : Int} (h : SpOk g sp) (hd : sp = some d) :
    BaseDepth g .SP d := by
  subst hd; exact h

/-- A store the check places is at a base the body's depths allow. -/
theorem depthOf_body {g : Geometry} {σ : St} (hb : Body g σ) {o : Option (XRegOrSp × Int)}
    {a : Int} (h : depthOf σ o = some a) :
    ∃ b k d, o = some (b, k) ∧ BaseDepth g b d ∧ a = d - k := by
  unfold depthOf at h
  split at h
  · rename_i k
    rcases hsp : σ.sp with _ | d
    · rw [hsp] at h; cases h
    · rw [hsp] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨_, k, d, rfl, spOk_some hb.sp hsp, h.symm⟩
  · rename_i k
    rcases hfp : σ.fp with _ | f
    · rw [hfp] at h; cases h
    · rw [hfp] at h
      simp only [Option.map_some, Option.some.injEq] at h
      refine ⟨_, k, f, rfl, ?_, h.symm⟩
      show g.fpToCfa.map (Int.ofNat ·) = some f
      rw [← hb.fp, hfp]
  · cases h

theorem StoreOk.at {g : Geometry} {σ : St} {i : Instr} (h : StoreOk g i) (hb : Body g σ) :
    StoreOkAt g σ i := fun st hs a hd => by
  obtain ⟨b, k, d, ha, hbd, rfl⟩ := depthOf_body hb hd
  exact ⟨.inl (h st hs b k ha d hbd).1, (h st hs b k ha d hbd).2⟩

/-- `PacOk` with no `add`/`sub x29, sp` at all. -/
theorem pacOk_mk {g : Geometry} {i : Instr} (hs : isSign i = false) (ha : authKey i = none)
    (hf : fpFromSp i = false) (hst : StoreOk g i) : PacOk g i :=
  ⟨hs, ha, fun _ hb => ⟨hs, ha, fpAfter_none hf, hst.at hb⟩⟩

theorem storeSlot_body {g : Geometry} {σ : St} {i : Instr} {st : Store} (hb : Body g σ)
    (hst : StoreOkAt g σ i) (hs : store i = some st) : storeSlot σ st = σ.slot := by
  unfold storeSlot
  split
  · rfl
  · rename_i a hdep
    obtain ⟨hlr, hno⟩ := hst st hs a hdep
    split
    · rename_i o k' hl hσ
      exfalso
      rcases hlr with h | h
      · rw [h] at hl; cases hl
      · exact h k' hσ
    rcases hsl : σ.slot with _ | ⟨s, k'⟩
    · rfl
    · simp only
      have hr := hb.slot
      rw [hsl] at hr
      rcases hrec : g.recordFromE with _ | r
      · rw [hrec] at hr; cases hr
      · rw [hrec] at hr
        simp only [Option.map] at hr
        obtain ⟨rfl, rfl⟩ := hr
        rw [hno r hrec]; rfl

/-- **An instruction keeps the body's states** when the `sp` it leaves is one of the body's, it
writes `x29` only without a frame pointer and `x30` only with a record, and it meets `PacOk`. -/
theorem body_next' {g : Geometry} {σ : St} {i : Instr} (hb : Body g σ)
    (hsp : SpOk g (next σ i).sp)
    (h29 : (Writes.ofInstr i).xregs.contains .X29 = true → g.fpToCfa = none)
    (h30 : (Writes.ofInstr i).xregs.contains .X30 = true → g.record = true)
    (hok : PacOkAt g σ i) : Body g (next σ i) := by
  have hla : σ.lr ≠ .authed := by
    rcases hb.lr with h | ⟨-, h⟩ <;> rw [h] <;> simp
  refine ⟨hsp, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [next]
    split
    · rename_i h; rw [hok.fp, h29 h]; rfl
    · exact hb.fp
  · simp only [next]
    split
    · rename_i h
      rcases lrAfter_cases hok.sign hok.auth hb.copy with h' | ⟨s, k, hsl, h'⟩
      · exact .inr ⟨h30 h, h'⟩
      · rw [h']
        have := hb.slot
        rw [hsl] at this
        rcases hr : g.recordFromE with _ | r <;> rw [hr] at this <;> simp at this
        rw [← this.2]; exact .inl rfl
    · exact hb.lr
  · simp only [next]
    split
    · rename_i st hs; rw [storeSlot_body hb hok.store hs]; exact hb.slot
    · exact hb.slot
  · exact copyAfter_none hb.copy hla
  · simp only [next]; rw [phaseAfter_of hok.sign hok.auth]; exact hb.ph

/-- **The body's instructions keep its states**: one that does not write `sp`, writes `x29` only
without a frame pointer and `x30` only with a record (what `Frame.function`'s `keeps` check
allows), and meets `PacOk`. -/
theorem body_next {g : Geometry} {σ : St} {i : Instr} (hb : Body g σ)
    (hsp : (Writes.ofInstr i).sp = false)
    (h29 : (Writes.ofInstr i).xregs.contains .X29 = true → g.fpToCfa = none)
    (h30 : (Writes.ofInstr i).xregs.contains .X30 = true → g.record = true)
    (hok : PacOkAt g σ i) : Body g (next σ i) :=
  body_next' hb (by simp only [next, hsp, Bool.false_eq_true, ite_false]; exact hb.sp) h29 h30 hok

/-- An instruction of `plainB` keeps the body's states. -/
theorem body_plain {g : Geometry} {σ : St} {i : Instr} (hb : Body g σ)
    (hp : plainB (.instr i) = true) : Body g (next σ i) := by
  simp only [plainB, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hp
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hp
  have hf : fpFromSp i = false := by
    rcases i with ⟨w, op⟩
    unfold fpFromSp
    split
    all_goals (try rfl)
    all_goals (rename_i hm; cases hm; simp only [decide_eq_false_iff_not]; intro hd; subst hd
               simp [Writes.ofInstr, Writes.ofOp, Writes.ofSp, xreg_beq] at h2)
  exact body_next hb h1 (fun h => by rw [h2] at h; cases h) (fun h => by rw [h3] at h; cases h)
    ((pacOk_mk h5 h6 hf fun st hs => by rw [h4] at hs; cases hs).ok σ hb)

/-- **The body's states are closed under joins.** -/
theorem body_join {g : Geometry} {a b : Option St} (ha : Ok (Body g) a) (hb : Ok (Body g) b) :
    Ok (Body g) (join a b) := by
  rcases a with _ | a
  · exact hb
  rcases b with _ | b
  · exact ha
  have hsp : SpOk g (flatJoin a.sp b.sp) := by
    have h1 := ha.sp; have h2 := hb.sp
    unfold flatJoin
    split
    · exact h1
    · rename_i hne
      unfold SpOk at h1 h2 ⊢
      cases hd : g.dynamic
      · simp only [hd, Bool.false_eq_true, ite_false] at h1 h2
        exact absurd (h1.trans h2.symm) hne
      · exact .inl rfl
  refine ⟨hsp, ?_, ?_, ?_, ?_, ?_⟩
  · show flatJoin a.fp b.fp = _
    rw [ha.fp, hb.fp]; simp [flatJoin]
  · show (St.join a b).lr = .signed .A ∨ (g.record = true ∧ (St.join a b).lr = .other)
    simp only [St.join]
    unfold Val.join
    split
    · exact ha.lr
    · rename_i hne
      refine .inr ⟨?_, rfl⟩
      rcases ha.lr with h1 | ⟨h1, -⟩
      · rcases hb.lr with h2 | ⟨h2, -⟩
        · exact absurd (h1.trans h2.symm) hne
        · exact h2
      · exact h1
  · show flatJoin a.slot b.slot = _
    rw [ha.slot, hb.slot]; simp [flatJoin]
  · show flatJoin a.copy b.copy = _
    rw [ha.copy, hb.copy]; simp [flatJoin]
  · show flatJoin a.ph b.ph = _
    rw [ha.ph, hb.ph]; simp [flatJoin]

/-- **A probe loop's exit keeps a dynamic frame's body states**: `sp` only moves down. -/
theorem body_counted {g : Geometry} (hd : g.dynamic = true) {σ : St} (hb : Body g σ) :
    Body g (counted σ) := by
  refine ⟨?_, hb.fp, hb.lr, hb.slot, hb.copy, hb.ph⟩
  have h := hb.sp
  simp only [SpOk, hd, ite_true] at h ⊢
  simp only [counted]
  split
  · rename_i d q hs hq
    split
    · rcases h with h | ⟨d', h, hle⟩
      · rw [h] at hs; cases hs
      · rw [h] at hs; cases hs
        exact .inr ⟨_, rfl, by omega⟩
    · exact .inl rfl
  · exact .inl rfl

end AArch64Asm.Pac.Gen
