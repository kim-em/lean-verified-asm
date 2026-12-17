/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Call.Classify

/-!
# Properties of the AAPCS64 `Call.classify`

For every signature and every list of unnamed arguments that `classify` accepts:

* the general-purpose registers used are among `x0`–`x<ngrn - 1>`, in increasing order, with
  `ngrn ≤ 8`, so no register is assigned twice (`classify_gpRegs`, `gpRegs_nodup`);
* an argument marshalled at alignment 16 starts at an even register (`even_of_align16`, C.10);
* an argument is never split: in registers it has all its doublewords, in consecutive
  registers, and on the stack all of them, in one slot (`whole`);
* once an argument is on the stack, no later one is in a register, and NGRN is 8
  (`exhausted`, C.13);
* a size-0 argument is passed nowhere and moves neither NGRN nor NSAA (`zeroSize_nowhere`);
* every stack slot is aligned to its argument's marshalled alignment and to 8, the slots are
  in increasing order and disjoint, lie within `[0, stackSize)`, and `stackSize` is a multiple
  of 8 (`stack_aligned`, `stackSlots_disjoint`, `stackSlots_bounded`, `stackSize_mod8`);
* an argument is passed by reference exactly when it is a composite of more than 16 bytes
  (`byRef_iff`, B.4), and the result is returned through `x8` exactly when it is one
  (`ret_indirect_iff`);
* unnamed arguments are placed as named ones would be (`unnamed_eq`).
-/

@[expose] public section
open VerifiedAsm VerifiedAsm.Call

namespace AArch64Asm.Call

/-! ## Rounding up -/

theorem alignUp_mod (n a : Nat) (h : 0 < a) : Layout.alignUp n a % a = 0 := by
  simp [Layout.alignUp, Nat.pos_iff_ne_zero.mp h, Nat.mul_mod_left]

theorem le_alignUp (n a : Nat) (h : 0 < a) : n ≤ Layout.alignUp n a := by
  simp only [Layout.alignUp, Nat.pos_iff_ne_zero.mp h, ite_false]
  have h1 := Nat.div_add_mod (n + a - 1) a
  have h2 := Nat.mod_lt (n + a - 1) h
  rw [Nat.mul_comm] at h1
  omega

theorem stackAlign_pos (m : Marshalled) : 0 < m.stackAlign := by
  unfold Marshalled.stackAlign; split <;> decide

theorem stackAlign_mod8 (m : Marshalled) : m.stackAlign % 8 = 0 := by
  unfold Marshalled.stackAlign; split <;> decide

theorem range'_sublist (a g n : Nat) (h : a ≤ g) :
    (List.range' g n).Sublist (List.range' a (g + n - a)) := by
  have := @List.range'_append_1 a (g - a) n
  rw [show a + (g - a) = g by omega, show g - a + n = g + n - a by omega] at this
  rw [← this]
  exact List.sublist_append_right _ _

theorem range'_split (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) :
    List.range' a (b - a) ++ List.range' b (c - b) = List.range' a (c - a) := by
  have := @List.range'_append_1 a (b - a) (c - b)
  rwa [show a + (b - a) = b by omega, show b - a + (c - b) = c - a by omega] at this

/-! ## Stage B -/

theorem marshalAll_ok {ts : List CType} {ms : List (CType × Marshalled)}
    (h : marshalAll ts = .ok ms) : ms.map Prod.fst = ts ∧ ∀ p ∈ ms, marshal p.1 = .ok p.2 := by
  induction ts generalizing ms with
  | nil => simp only [marshalAll, Except.ok.injEq] at h; subst h; simp
  | cons t ts ih =>
    unfold marshalAll at h
    split at h
    · rename_i m ms' h1 h2
      simp only [Except.ok.injEq] at h; subst h
      obtain ⟨e, f⟩ := ih h2
      exact ⟨by simp [e], by
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact h1
        · exact f p hp⟩
    · cases h
    · cases h

theorem marshal_byRef {t : CType} {m : Marshalled} (h : marshal t = .ok m) :
    m = .byRef ↔ isComposite t = true ∧ 16 < t.size := by
  unfold marshal at h
  split at h
  · cases h
  · split at h
    · rename_i hs
      simp only [Except.ok.injEq] at h; subst h
      simp [hs]
    · cases t with
      | scalar s =>
        simp only at h
        split at h
        · cases h
        · simp only [Except.ok.injEq] at h; subst h; simp [isComposite]
      | array e n ea =>
        simp only at h
        split at h
        · cases h
        · split at h
          · simp only [Except.ok.injEq] at h; subst h; simp_all [isComposite]
          · simp only [Except.ok.injEq] at h; subst h; simp_all [isComposite]
      | agg k sz al ms n =>
        simp only at h
        split at h
        · cases h
        · split at h
          · simp only [Except.ok.injEq] at h; subst h; simp_all [isComposite]
          · simp only [Except.ok.injEq] at h; subst h; simp_all [isComposite]

/-- A size-0 type is marshalled as `none`, which `placeArg` passes nowhere, leaving the state
(NGRN and NSAA) unchanged. -/
theorem zeroSize_nowhere {t : CType} {m : Marshalled} (h : marshal t = .ok m) (h0 : t.size = 0) :
    m = .none ∧ ∀ st, placeArg st t m = (⟨t, m, .regs []⟩, st) := by
  unfold marshal at h
  by_cases hx : hasX87 t = true
  · simp [hx] at h
  · simp only [hx, h0, ite_true, Bool.false_eq_true, ite_false, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun _ => rfl⟩

theorem marshal_words {t : CType} {m : Marshalled} (h : marshal t = .ok m) :
    m.words = (t.size + 7) / 8 ∨ m = .byRef := by
  unfold marshal at h
  split at h
  · cases h
  · split at h
    · rename_i hs
      simp only [Except.ok.injEq] at h; subst h
      left; simp [Marshalled.words, hs]
    · cases t with
      | scalar s =>
        simp only at h
        split at h
        · cases h
        · simp only [Except.ok.injEq] at h; subst h; simp [Marshalled.words, CType.size]
      | array e n ea =>
        simp only at h
        split at h
        · cases h
        · split at h
          · simp only [Except.ok.injEq] at h; subst h; simp
          · simp only [Except.ok.injEq] at h; subst h; simp [Marshalled.words]
      | agg k sz al ms n =>
        simp only at h
        split at h
        · cases h
        · split at h
          · simp only [Except.ok.injEq] at h; subst h; simp
          · simp only [Except.ok.injEq] at h; subst h; simp [Marshalled.words]

/-! ## One argument -/

/-- The state invariant: NGRN at most 8, NSAA a multiple of 8. -/
def PlaceState.ok (st : PlaceState) : Prop := st.ngrn ≤ 8 ∧ st.nsaa % 8 = 0

theorem placeArg_ty (st : PlaceState) (t : CType) (m : Marshalled) :
    (placeArg st t m).1.ty = t ∧ (placeArg st t m).1.marshalled = m := by
  cases m <;> simp only [placeArg] <;> (try split) <;> simp

theorem placeArg_regs (st : PlaceState) (t : CType) (m : Marshalled) (hs : st.ok) :
    let r := placeArg st t m
    r.1.gpRegs.Sublist (List.range' st.ngrn (r.2.ngrn - st.ngrn)) ∧
    st.ngrn ≤ r.2.ngrn ∧ r.2.ok ∧ st.nsaa ≤ r.2.nsaa ∧
    (r.1.onStack = true → r.2.ngrn = 8) ∧
    (st.ngrn = 8 → r.1.gpRegs = [] ∧ r.2.ngrn = 8) ∧
    (∀ rs, r.1.loc = .regs rs → ∃ g, rs = List.range' g m.words) ∧
    (∀ n r0 rs, m = .gp n true → r.1.loc = .regs (r0 :: rs) → r0 % 2 = 0) ∧
    ((∃ s, r.1.loc = .ref s) ↔ m = .byRef) ∧
    (∀ p, r.1.stackSlot = some p →
      p.1 % m.stackAlign = 0 ∧ st.nsaa ≤ p.1 ∧ p.1 + p.2 ≤ r.2.nsaa) := by
  obtain ⟨hg, hn⟩ := hs
  unfold placeArg
  split
  · simp [ArgInfo.gpRegs, ArgInfo.onStack, ArgInfo.stackSlot, PlaceState.ok, hg, hn,
      Marshalled.words]
  · rename_i n a16
    dsimp only
    have hle : st.ngrn ≤ startReg st.ngrn a16 := by
      unfold startReg; split
      · exact le_alignUp _ _ (by decide)
      · exact Nat.le_refl _
    split
    · rename_i hfit
      dsimp only
      refine ⟨?_, by (try dsimp only); omega, ⟨by (try dsimp only); omega, hn⟩, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [ArgInfo.gpRegs]
        exact range'_sublist _ _ _ hle
      · simp [ArgInfo.onStack, ArgInfo.stackSlot]
      · intro h8
        simp only [ArgInfo.gpRegs]
        have : n = 0 := by (try dsimp only); omega
        subst this
        simp only [List.range'_zero, true_and]
        omega
      · intro rs h; simp only [ArgLoc.regs.injEq] at h
        exact ⟨_, by rw [← h]; rfl⟩
      · intro n' r0 rs hm h
        simp only [ArgLoc.regs.injEq, Marshalled.gp.injEq] at h hm
        obtain ⟨-, rfl⟩ := hm
        simp only [startReg, ite_true] at h
        cases n with
        | zero => simp at h
        | succ k =>
          rw [List.range'_succ] at h
          simp only [List.cons.injEq] at h
          rw [← h.1]; exact alignUp_mod _ _ (by decide)
      · simp
      · simp [ArgInfo.stackSlot]
    · rename_i hfit
      dsimp only
      have hp := stackAlign_pos (.gp n a16)
      have hm := alignUp_mod st.nsaa _ hp
      have hl := le_alignUp st.nsaa _ hp
      have h8 := stackAlign_mod8 (.gp n a16)
      have : Layout.alignUp st.nsaa (Marshalled.gp n a16).stackAlign % 8 = 0 := by
        rw [← Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h8), hm]
      refine ⟨by simp [ArgInfo.gpRegs], by (try dsimp only); omega, ⟨Nat.le_refl _, by (try dsimp only); omega⟩, by (try dsimp only); omega, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · intro; rfl
      · intro; simp [ArgInfo.gpRegs]
      · intro rs h; cases h
      · intro _ _ _ _ h; cases h
      · simp
      · intro p h
        simp only [ArgInfo.stackSlot, Option.some.injEq, Marshalled.words] at h
        subst h
        exact ⟨hm, hl, by (try dsimp only); omega⟩
  · split
    · rename_i hlt
      dsimp only
      refine ⟨?_, by (try dsimp only); omega, ⟨by (try dsimp only); omega, hn⟩, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [ArgInfo.gpRegs, show st.ngrn + 1 - st.ngrn = 1 by omega]
        simp
      · simp [ArgInfo.onStack, ArgInfo.stackSlot]
      · intro h8; omega
      · intro rs h; cases h
      · intro _ _ _ h; cases h
      · simp
      · simp [ArgInfo.stackSlot]
    · rename_i hlt
      dsimp only
      refine ⟨by simp [ArgInfo.gpRegs], by (try dsimp only); omega, ⟨Nat.le_refl _, by (try dsimp only); omega⟩, by (try dsimp only); omega, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      · intro; rfl
      · intro; simp [ArgInfo.gpRegs]
      · intro rs h; cases h
      · intro _ _ _ h; cases h
      · simp
      · intro p h
        simp only [ArgInfo.stackSlot, Option.some.injEq] at h
        subst h
        exact ⟨by simp [Marshalled.stackAlign, hn], Nat.le_refl _, by (try dsimp only); omega⟩

/-! ## The assignment fold -/

def gpRegsOf (as : List ArgInfo) : List Nat := as.flatMap ArgInfo.gpRegs
def slotsOf (as : List ArgInfo) : List (Nat × Nat) := as.filterMap ArgInfo.stackSlot

theorem placeArgs_ty (st : PlaceState) (ms : List (CType × Marshalled)) :
    (placeArgs st ms).1.map (fun a => (a.ty, a.marshalled)) = ms := by
  induction ms generalizing st with
  | nil => rfl
  | cons p ms ih =>
    obtain ⟨t, m⟩ := p
    obtain ⟨h1, h2⟩ := placeArg_ty st t m
    simp only [placeArgs, List.map_cons, h1, h2, ih]

theorem placeArgs_props (st : PlaceState) (ms : List (CType × Marshalled)) (hs : st.ok) :
    let r := placeArgs st ms
    (gpRegsOf r.1).Sublist (List.range' st.ngrn (r.2.ngrn - st.ngrn)) ∧
    st.ngrn ≤ r.2.ngrn ∧ r.2.ok ∧ st.nsaa ≤ r.2.nsaa ∧
    r.1.Pairwise (fun a b => a.onStack = true → b.gpRegs = []) ∧
    (∀ a ∈ r.1, a.onStack = true → r.2.ngrn = 8) ∧
    (st.ngrn = 8 → (∀ a ∈ r.1, a.gpRegs = []) ∧ r.2.ngrn = 8) ∧
    (∀ a ∈ r.1, ∀ rs, a.loc = .regs rs → ∃ g, rs = List.range' g a.marshalled.words) ∧
    (∀ a ∈ r.1, ∀ n r0 rs, a.marshalled = .gp n true → a.loc = .regs (r0 :: rs) → r0 % 2 = 0) ∧
    (∀ a ∈ r.1, (∃ s, a.loc = .ref s) ↔ a.marshalled = .byRef) ∧
    (∀ a ∈ r.1, ∀ p, a.stackSlot = some p → p.1 % a.marshalled.stackAlign = 0) ∧
    (∀ p ∈ slotsOf r.1, st.nsaa ≤ p.1 ∧ p.1 + p.2 ≤ r.2.nsaa) ∧
    (slotsOf r.1).Pairwise (fun p q => p.1 + p.2 ≤ q.1) := by
  induction ms generalizing st with
  | nil => simp [placeArgs, gpRegsOf, slotsOf, hs]
  | cons p ms ih =>
    obtain ⟨t, m⟩ := p
    obtain ⟨ty1, mr1⟩ := placeArg_ty st t m
    obtain ⟨g1, l1, ok1, s1, st1, e1, w1, ev1, rf1, sl1⟩ := placeArg_regs st t m hs
    obtain ⟨g2, l2, ok2, s2, pw2, st2, e2, w2, ev2, rf2, al2, b2, d2⟩ :=
      ih (placeArg st t m).2 ok1
    generalize ha : (placeArg st t m).1 = a at *
    generalize hst : (placeArg st t m).2 = st' at *
    generalize hr : placeArgs st' ms = r at *
    have hpa : placeArg st t m = (a, st') := by rw [← ha, ← hst]
    simp only [placeArgs, hpa, hr, gpRegsOf, slotsOf, List.flatMap_cons, List.filterMap_cons,
      List.mem_cons, forall_eq_or_imp, List.pairwise_cons] at *
    subst ty1 mr1
    refine ⟨?_, by omega, ok2, by omega, ⟨fun b hb h => (e2 (st1 h)).1 b hb, pw2⟩,
      ⟨fun h => (e2 (st1 h)).2, st2⟩, ?_, ⟨w1, w2⟩, ⟨ev1, ev2⟩, ⟨rf1, rf2⟩,
      ⟨fun q hq => (sl1 q hq).1, al2⟩, ?_⟩
    · rw [← range'_split _ _ _ l1 l2]
      exact List.Sublist.append g1 g2
    · intro h8
      obtain ⟨e1a, e1b⟩ := e1 h8
      obtain ⟨e2a, e2b⟩ := e2 e1b
      exact ⟨⟨e1a, e2a⟩, e2b⟩
    · rcases hq : a.stackSlot with _ | q
      · simp only
        exact ⟨fun p hp => by have := b2 p hp; omega, d2⟩
      · obtain ⟨-, hlo, hhi⟩ := sl1 q hq
        simp only [List.mem_cons, forall_eq_or_imp, List.pairwise_cons]
        exact ⟨⟨⟨hlo, by omega⟩, fun p hp => by have := b2 p hp; omega⟩,
          fun p hp => by have := b2 p hp; omega, d2⟩

/-! ## The layout of a call -/

theorem init_ok : (⟨0, 0⟩ : PlaceState).ok := ⟨Nat.zero_le _, rfl⟩

section
variable {sig : Signature} {varArgs : List CType} {l : CallLayout}

theorem classify_ok (h : classify sig varArgs = .ok l) :
    ∃ ms, marshalAll (sig.params ++ varArgs) = .ok ms ∧ retLocOf sig.ret = .ok l.ret ∧
      l.args = (placeArgs ⟨0, 0⟩ ms).1 ∧ l.ngrn = (placeArgs ⟨0, 0⟩ ms).2.ngrn ∧
      l.stackSize = (placeArgs ⟨0, 0⟩ ms).2.nsaa := by
  unfold classify at h
  split at h
  · rename_i ret ms h1 h2
    simp only [Except.ok.injEq] at h; subst h
    exact ⟨ms, h2, h1, rfl, rfl, rfl⟩
  · cases h
  · cases h

/-- Every argument's marshalling is stage B's for its type. -/
theorem classify_marshal (h : classify sig varArgs = .ok l) :
    l.args.map ArgInfo.ty = sig.params ++ varArgs ∧
    ∀ a ∈ l.args, marshal a.ty = .ok a.marshalled := by
  obtain ⟨ms, hm, -, ha, -, -⟩ := classify_ok h
  obtain ⟨e, f⟩ := marshalAll_ok hm
  have hty := placeArgs_ty ⟨0, 0⟩ ms
  rw [← ha] at hty
  refine ⟨?_, fun a hmem => ?_⟩
  · rw [← e, ← hty]; simp
  · have : (a.ty, a.marshalled) ∈ ms := by rw [← hty]; exact List.mem_map_of_mem hmem
    exact f _ this


/-- The general-purpose argument registers are among `x0`–`x<ngrn - 1>`, in increasing order,
and `ngrn ≤ 8`. -/
theorem classify_gpRegs (h : classify sig varArgs = .ok l) :
    l.gpRegs.Sublist (List.range l.ngrn) ∧ l.ngrn ≤ 8 := by
  obtain ⟨ms, -, -, ha, hn, -⟩ := classify_ok h
  obtain ⟨g, -, ⟨b, -⟩, -⟩ := placeArgs_props _ ms init_ok
  simp only [CallLayout.gpRegs, ha, hn, List.range_eq_range']
  exact ⟨by simpa [gpRegsOf] using g, b⟩

/-- No general-purpose argument register is assigned twice. -/
theorem gpRegs_nodup (h : classify sig varArgs = .ok l) : l.gpRegs.Nodup :=
  (classify_gpRegs h).1.nodup List.nodup_range

/-- An argument marshalled at alignment 16 (`__int128`, or a composite of natural alignment
16) starts at an even register (C.10). -/
theorem even_of_align16 (h : classify sig varArgs = .ok l) :
    ∀ a ∈ l.args, ∀ n r rs, a.marshalled = .gp n true → a.loc = .regs (r :: rs) → r % 2 = 0 := by
  obtain ⟨ms, -, -, ha, -, -⟩ := classify_ok h
  obtain ⟨-, -, -, -, -, -, -, -, ev, -⟩ := placeArgs_props _ ms init_ok
  rw [ha]; exact ev

/-- An argument is never split between registers and the stack: in registers it has all its
doublewords, in consecutive registers, and on the stack all of them, in one slot. -/
theorem whole (h : classify sig varArgs = .ok l) : ∀ a ∈ l.args,
    (∀ rs, a.loc = .regs rs → ∃ g, rs = List.range' g ((a.ty.size + 7) / 8)) ∧
    (∀ off, a.loc = .stack off → a.stackSlot = some (off, 8 * ((a.ty.size + 7) / 8))) := by
  obtain ⟨ms, -, -, ha, -, -⟩ := classify_ok h
  obtain ⟨-, -, -, -, -, -, -, w, -, rf, -⟩ := placeArgs_props _ ms init_ok
  have hm := (classify_marshal h).2
  rw [ha] at hm ⊢
  intro a hmem
  rcases marshal_words (hm a hmem) with e | e
  · refine ⟨fun rs hr => ?_, fun off ho => ?_⟩
    · rw [← e]; exact w a hmem rs hr
    · simp [ArgInfo.stackSlot, ho, e]
  · refine ⟨fun rs hr => ?_, fun off ho => ?_⟩
    · have := ((rf a hmem).2 e); rw [hr] at this; simp at this
    · have := ((rf a hmem).2 e); rw [ho] at this; simp at this

/-- Once an argument is on the stack, no later argument is in a register, and NGRN is 8
(C.13). -/
theorem exhausted (h : classify sig varArgs = .ok l) :
    l.args.Pairwise (fun a b => a.onStack = true → b.gpRegs = []) ∧
    ∀ a ∈ l.args, a.onStack = true → l.ngrn = 8 := by
  obtain ⟨ms, -, -, ha, hn, -⟩ := classify_ok h
  obtain ⟨-, -, -, -, pw, st, -⟩ := placeArgs_props _ ms init_ok
  rw [ha, hn]; exact ⟨pw, st⟩

/-- Stack slots are aligned to their argument's marshalled alignment (C.14), hence to 8. -/
theorem stack_aligned (h : classify sig varArgs = .ok l) : ∀ a ∈ l.args, ∀ p,
    a.stackSlot = some p → p.1 % a.marshalled.stackAlign = 0 ∧ p.1 % 8 = 0 := by
  obtain ⟨ms, -, -, ha, -, -⟩ := classify_ok h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, al, -⟩ := placeArgs_props _ ms init_ok
  rw [ha]
  intro a hmem p hp
  have h1 := al a hmem p hp
  exact ⟨h1, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans
    (Nat.dvd_of_mod_eq_zero (stackAlign_mod8 a.marshalled)) (Nat.dvd_of_mod_eq_zero h1))⟩

/-- Stack slots are in increasing order and don't overlap. -/
theorem stackSlots_disjoint (h : classify sig varArgs = .ok l) :
    l.stackSlots.Pairwise (fun p q => p.1 + p.2 ≤ q.1) := by
  obtain ⟨ms, -, -, ha, -, -⟩ := classify_ok h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, d⟩ := placeArgs_props _ ms init_ok
  simp only [CallLayout.stackSlots, ha]; exact d

/-- Stack slots lie within the stack-argument area. -/
theorem stackSlots_bounded (h : classify sig varArgs = .ok l) :
    ∀ p ∈ l.stackSlots, p.1 + p.2 ≤ l.stackSize := by
  obtain ⟨ms, -, -, ha, -, hs⟩ := classify_ok h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, b, -⟩ := placeArgs_props _ ms init_ok
  simp only [CallLayout.stackSlots, ha, hs]
  exact fun p hp => (b p hp).2

/-- The stack-argument area is a whole number of doublewords. -/
theorem stackSize_mod8 (h : classify sig varArgs = .ok l) : l.stackSize % 8 = 0 := by
  obtain ⟨ms, -, -, -, -, hs⟩ := classify_ok h
  obtain ⟨-, -, ⟨-, m⟩, -⟩ := placeArgs_props _ ms init_ok
  rw [hs]; exact m

/-- An argument is passed by reference exactly when it is a composite of more than 16 bytes
(B.4). -/
theorem byRef_iff (h : classify sig varArgs = .ok l) : ∀ a ∈ l.args,
    (∃ s, a.loc = .ref s) ↔ isComposite a.ty = true ∧ 16 < a.ty.size := by
  obtain ⟨ms, -, -, ha, -, -⟩ := classify_ok h
  obtain ⟨-, -, -, -, -, -, -, -, -, rf, -⟩ := placeArgs_props _ ms init_ok
  have hm := (classify_marshal h).2
  rw [ha] at hm ⊢
  intro a hmem
  rw [rf a hmem]
  exact marshal_byRef (hm a hmem)

/-- The result is returned through `x8` exactly when it is a composite of more than 16
bytes. -/
theorem ret_indirect_iff (h : classify sig varArgs = .ok l) :
    l.ret = .indirect ↔ ∃ t, sig.ret = some t ∧ isComposite t = true ∧ 16 < t.size := by
  obtain ⟨-, -, hr, -⟩ := classify_ok h
  cases hs : sig.ret with
  | none => simp only [hs, retLocOf, Except.ok.injEq] at hr; simp [← hr]
  | some t =>
    simp only [hs, retLocOf, retLoc] at hr
    simp only [Option.some.injEq, exists_eq_left']
    split at hr
    · rename_i hm
      simp only [Except.ok.injEq] at hr
      rw [← hr, ← marshal_byRef hm]; simp
    · rename_i n a hm
      simp only [Except.ok.injEq] at hr
      rw [← hr, ← marshal_byRef hm]; simp
    · rename_i hm
      simp only [Except.ok.injEq] at hr
      rw [← hr, ← marshal_byRef hm]; simp
    · cases hr

end

/-- Unnamed arguments are classified and placed exactly as named ones would be. -/
theorem unnamed_eq (sig : Signature) (varArgs : List CType) :
    classify sig varArgs = classify { sig with params := sig.params ++ varArgs } [] := by
  simp [classify]

end AArch64Asm.Call
