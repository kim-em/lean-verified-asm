/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Decode.Inverse.Parse

/-!
# The inverse theorem: fields and r/m operands

* `symField_ok`, `disp32_ok`, `immZ_ok`, `imm8s_ok`, `immU8_ok`, `relField_ok'`: what each
  field constructor produces, for decoding and for resolution;
* `encodeMem_ok`: a memory operand (SDM Vol. 2A, Tables 2-2 and 2-3) is read back by `readMem`,
  whatever its base, index, scale and displacement;
* `rmGpr_reg`, `rmGpr_mem`, `rmXmm_xmm`, ...: the r/m operand as a register or memory.
-/

@[expose] public section

namespace X86Asm.Decode

open X86Asm.Encode

/-! ## Fields -/

theorem withModifier_spec (k : RelocKind) (hk : k.modifier? = none) (m : Option SymModifier)
    (kind : RelocKind) (h : k.withModifier m = some kind) :
    kind.modifier? = m ∧ kind.pcrel = k.pcrel ∧ kind.bytes = k.bytes ∧
      (k.range = some (-2 ^ 31, 2 ^ 31 - 1) → kind.range = some (-2 ^ 31, 2 ^ 31 - 1)) := by
  cases m with
  | none => simp only [RelocKind.withModifier, Option.some.injEq] at h; subst h; simp [hk]
  | some m =>
    cases m <;> cases k <;> simp [RelocKind.withModifier] at h <;> subst h <;>
      simp_all [RelocKind.modifier?, RelocKind.pcrel, RelocKind.bytes, RelocKind.range]

theorem ofField_modifier (b : Nat) (p sx : Bool) : (RelocKind.ofField b p sx).modifier? = none := by
  unfold RelocKind.ofField; split <;> (try split) <;> rfl

theorem ofField_pcrel (b : Nat) (p sx : Bool) : (RelocKind.ofField b p sx).pcrel = p := by
  unfold RelocKind.ofField; split <;> (try split) <;> simp_all [RelocKind.pcrel]

/-- What `symField` produces: a symbolic field of the kind `ofField` and the modifier select,
holding the symbol. -/
theorem symField_ok {bytes sx s k a m f} (h : symField bytes sx s k a m = .ok f) :
    ∃ kind, f = .sym kind s k a ∧ kind.modifier? = m ∧ kind.pcrel = a.isSome ∧
      kind.bytes = (RelocKind.ofField bytes a.isSome sx).bytes ∧
      ((RelocKind.ofField bytes a.isSome sx).range = some (-2 ^ 31, 2 ^ 31 - 1) →
        kind.range = some (-2 ^ 31, 2 ^ 31 - 1)) := by
  unfold symField at h
  dsimp only at h
  split at h
  · rename_i kind hk
    simp only [Except.ok.injEq] at h; subst h
    obtain ⟨h1, h2, h3, h4⟩ := withModifier_spec _ (ofField_modifier _ _ _) _ kind hk
    exact ⟨kind, rfl, h1, by rw [h2, ofField_pcrel], h3, h4⟩
  · cases h
  · rename_i hk
    simp only [Except.ok.injEq] at h; subst h
    refine ⟨_, rfl, ofField_modifier _ _ _, ofField_pcrel _ _ _, rfl, id⟩

theorem symIn_symField {bytes sx s k a m f} (h : symField bytes sx s k a m = .ok f) :
    SymIn (.sym s k a m) f := by
  obtain ⟨kind, rfl, hm, hp, -⟩ := symField_ok h
  exact ⟨kind, s, k, a, by rw [hm], rfl, hp⟩

theorem symField_size {bytes sx s k a m f} (h : symField bytes sx s k a m = .ok f)
    (hb : bytes = 1 ∨ bytes = 2 ∨ bytes = 4 ∨ bytes = 8) : f.size = bytes := by
  obtain ⟨kind, rfl, -, -, hb', -⟩ := symField_ok h
  simp only [Field.size, hb']
  rcases hb with rfl | rfl | rfl | rfl <;> cases a.isSome <;> cases sx <;> rfl

theorem disp32_ok {sx v f} (h : disp32 sx v = .ok f) :
    (∀ c, v = .const c → f = .const 4 c ∧ -2 ^ 31 ≤ c ∧ c < 2 ^ 31) ∧
      (v.isSym → SymIn v f) ∧ f.size = 4 := by
  cases v with
  | const c =>
    simp only [disp32] at h
    split at h
    · rename_i hc; simp only [Except.ok.injEq] at h; subst h
      refine ⟨?_, by simp [Value.isSym], rfl⟩
      intro c' hc'; cases hc'; exact ⟨rfl, hc⟩
    · cases h
  | sym s k a m =>
    simp only [disp32] at h
    exact ⟨by simp, fun _ => symIn_symField h, symField_size h (by simp)⟩

/-! ## Displacements of based operands -/

theorem baseDisp_ok {sx b v md f} (h : baseDisp sx b v = .ok (md, f)) :
    (md = 0 ∧ f = .none ∧ v = .const 0 ∧ b.num % 8 ≠ 5) ∨
    (md = 1 ∧ ∃ c, f = .const 1 c ∧ v = .const c ∧ -128 ≤ c ∧ c ≤ 127) ∨
    (md = 2 ∧ disp32 sx v = .ok f) := by
  unfold baseDisp at h
  split at h
  · split at h <;> simp only [pure_eq_ok, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact Or.inr (Or.inl ⟨rfl, 0, rfl, rfl, by decide, by decide⟩)
    · exact Or.inl ⟨rfl, rfl, rfl, by assumption⟩
  · rename_i c hc
    split at h
    · simp only [pure_eq_ok, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inl ⟨rfl, c, rfl, rfl, by omega, by omega⟩)
    · simp only [bind_eq_ok, pure_eq_ok, Prod.mk.injEq] at h
      obtain ⟨f', hf, rfl, rfl⟩ := h
      exact Or.inr (Or.inr ⟨rfl, hf⟩)
  · simp only [bind_eq_ok, pure_eq_ok, Prod.mk.injEq] at h
    obtain ⟨f', hf, rfl, rfl⟩ := h
    exact Or.inr (Or.inr ⟨rfl, hf⟩)

/-- The displacement of a based operand is read back by `readMem`. -/
theorem baseDisp_read {sx b v md f} (h : baseDisp sx b v = .ok (md, f)) (dx : Int)
    (hd : f.Holds dx) (rest : List UInt8) :
    (match md with
      | 0 => (pure 0 : D Int)
      | 1 => leInt 1
      | _ => leInt 4).run (leBytes f.size dx ++ rest) = .ok (dispVal f dx v, rest) := by
  rcases baseDisp_ok h with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, c, rfl, rfl, h1, h2⟩ | ⟨rfl, hf⟩
  · rfl
  · have := hd 1 c rfl; subst this
    simp only [Field.size, leInt_run]
    show Except.ok _ = _
    rw [signed_of_range 8 (by omega) dx (by simpa using h1) (by simp; omega)]
    rfl
  · obtain ⟨hc, hs, h4⟩ := disp32_ok hf
    show (leInt 4).run _ = _
    rw [h4, leInt_run]
    cases v with
    | const c =>
      obtain ⟨rfl, h1, h2⟩ := hc c rfl
      have := hd 4 c rfl; subst this
      rw [signed_of_range 32 (by omega) dx (by simpa using h1) (by simpa using h2)]
      rfl
    | sym s k a m => simp [dispVal, h4]

/-! ## Memory operands -/

/-- What `encodeMem` produces, and that `readMem` reads it back. -/
structure MemOK (m : Mem Value) (r : RmEnc) : Prop where
  md : r.md < 3
  rm : r.rm < 8
  seg : r.seg = m.seg
  noRex : r.needsRex = false ∧ r.highByte = false
  sib : ∀ s ∈ r.sib, s.scale < 4 ∧ s.index < 8 ∧ s.base < 8
  disp : m.disp.isSym → SymIn m.disp r.disp ∧ r.disp.size = 4
  read : ∀ (c : Ctx) (reg : Nat) (dx : Int) (rest : List UInt8),
    c.b = (if r.rexB then 8 else 0) → c.x = (if r.rexX then 8 else 0) → c.pfx.seg = m.seg →
    r.disp.Holds dx →
    (readMem c ⟨r.md, reg, r.rm⟩).run ((r.sib.map Sib.byte).toList ++ (leBytes r.disp.size dx ++ rest)) =
      .ok (m.map (dispVal r.disp dx), rest)

theorem disp32_read {sx v f} (h : disp32 sx v = .ok f) {dx : Int} (hd : f.Holds dx) :
    signed 32 dx = dispVal f dx v := by
  obtain ⟨hc, -, h4⟩ := disp32_ok h
  cases v with
  | const c =>
    obtain ⟨rfl, h1, h2⟩ := hc c rfl
    have := hd 4 c rfl; subst this
    exact signed_of_range 32 (by omega) dx (by simpa using h1) (by simpa using h2)
  | sym s k a m => simp [dispVal, h4]

theorem sib_facts (sc idx bs : Nat) (h1 : sc < 4) (h2 : idx < 8) (h3 : bs < 8) :
    (Sib.byte ⟨sc, idx, bs⟩).toNat / 64 = sc ∧ (Sib.byte ⟨sc, idx, bs⟩).toNat / 8 % 8 = idx ∧
      (Sib.byte ⟨sc, idx, bs⟩).toNat % 8 = bs := by
  have e := Sib.byte_toNat ⟨sc, idx, bs⟩ h1 h2 h3
  simp only at e
  rw [e]; omega

theorem Mem.map_mk {V W} (f : V → W) (base index disp seg) :
    Mem.map f ({ base, index, disp, seg } : Mem V) = { base, index, disp := f disp, seg } := rfl

/-- The displacement read by `readMem`, by `mod`. -/
theorem disp_read (md : Nat) (hmd : md < 3) (f : Field) (dx : Int) (v : Value)
    (h0 : md = 0 → f.size = 0 ∧ dispVal f dx v = 0)
    (h1 : md = 1 → f.size = 1 ∧ dispVal f dx v = signed 8 dx)
    (h2 : md = 2 → f.size = 4 ∧ dispVal f dx v = signed 32 dx) (rest : List UInt8) :
    (match md with
      | 0 => (pure 0 : D Int)
      | 1 => leInt 1
      | _ => leInt 4).run (leBytes f.size dx ++ rest) = .ok (dispVal f dx v, rest) := by
  rcases (by omega : md = 0 ∨ md = 1 ∨ md = 2) with rfl | rfl | rfl
  · obtain ⟨hs, hv⟩ := h0 rfl; rw [hs, hv]; rfl
  · obtain ⟨hs, hv⟩ := h1 rfl; rw [hs, hv]; exact leInt_run 1 dx rest
  · obtain ⟨hs, hv⟩ := h2 rfl; rw [hs, hv]; exact leInt_run 4 dx rest

theorem baseDisp_md {sx b v md f} (h : baseDisp sx b v = .ok (md, f)) :
    md < 3 ∧ (b.num % 8 = 5 → md ≠ 0) := by
  rcases baseDisp_ok h with ⟨rfl, -, -, h5⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨by decide, fun h => absurd h h5⟩
  · exact ⟨by decide, by simp⟩
  · exact ⟨by decide, by simp⟩

theorem baseDisp_sym {sx b v md f} (h : baseDisp sx b v = .ok (md, f)) :
    v.isSym → SymIn v f ∧ f.size = 4 := by
  intro hsym
  rcases baseDisp_ok h with ⟨-, -, rfl, -⟩ | ⟨-, c, -, rfl, -⟩ | ⟨-, hf⟩
  · simp [Value.isSym] at hsym
  · simp [Value.isSym] at hsym
  · obtain ⟨-, hs, h4⟩ := disp32_ok hf; exact ⟨hs hsym, h4⟩

theorem baseDisp_facts {sx b v md f} (h : baseDisp sx b v = .ok (md, f)) (dx : Int)
    (hd : f.Holds dx) :
      (md = 0 → f.size = 0 ∧ dispVal f dx v = 0) ∧
      (md = 1 → f.size = 1 ∧ dispVal f dx v = signed 8 dx) ∧
      (md = 2 → f.size = 4 ∧ dispVal f dx v = signed 32 dx) := by
  rcases baseDisp_ok h with ⟨rfl, rfl, rfl, h5⟩ | ⟨rfl, c, rfl, rfl, h1, h2⟩ | ⟨rfl, hf⟩
  · exact ⟨fun _ => ⟨rfl, rfl⟩, by simp, by simp⟩
  · have := hd 1 c rfl; subst this
    refine ⟨by simp, fun _ => ⟨rfl, ?_⟩, by simp⟩
    rw [signed_of_range 8 (by omega) dx (by simpa using h1) (by simp; omega)]; rfl
  · refine ⟨by simp, by simp, fun _ => ⟨(disp32_ok hf).2.2, ?_⟩⟩
    exact (disp32_read hf hd).symm

macro "mem_read" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [readMem, StateT.run_bind, StateT.run_pure, byte_run, except_bind_ok,
    Option.map_some, Option.toList_some, Option.map_none, Option.toList_none, List.cons_append,
    List.nil_append, ite_true, ite_false, and_true, and_false, true_and, Bool.false_eq_true,
    false_and, Mem.map_mk, ↓reduceIte, Nat.add_zero, leInt_run, pure_bind,
    show ¬((1 : Nat) = 0) by decide, show ¬((2 : Nat) = 0) by decide,
    show ¬((5 : Nat) = 4) by decide, show ¬((4 : Nat) = 5) by decide, $args,*]))

/-- An accepted memory operand is `encodeMemBody`'s (the segment/`@GOTPCREL` check passed). -/
theorem encodeMem_body {sx} {m : Mem Value} {r : RmEnc} (h : encodeMem sx m = .ok r) :
    encodeMemBody sx m = .ok r := by
  unfold encodeMem at h
  cases hg : m.segGot <;> simp only [hg] at h
  · exact h
  · cases h

theorem encodeMem_ok {sx} {m : Mem Value} {r : RmEnc} (h : encodeMem sx m = .ok r) : MemOK m r := by
  obtain ⟨base, index, disp, seg⟩ := m
  replace h := encodeMem_body h
  unfold encodeMemBody at h
  rcases base with _ | ⟨b | _⟩ <;> rcases index with _ | ⟨ir, sc⟩ <;> simp only at h
  · -- absolute
    simp only [bind_eq_ok, pure_eq_ok] at h
    obtain ⟨f, hf, rfl⟩ := h
    obtain ⟨-, hs, h4⟩ := disp32_ok hf
    refine ⟨by simp, by simp, rfl, ⟨rfl, rfl⟩, ?_, fun h => ⟨hs h, h4⟩, ?_⟩
    · intro s hs; simp at hs; subst hs; decide
    · intro c reg dx rest hb hx hseg hd
      simp only [decide_eq_true_eq] at hb hx hseg hd ⊢
      obtain ⟨e1, e2, e3⟩ := sib_facts 0 4 5 (by decide) (by decide) (by decide)
      mem_read [e1, e2, e3, hx, hseg, h4, disp32_read hf hd]
      rfl
  · -- index, no base
    split at h
    · cases h
    · rename_i hrsp
      simp only [bind_eq_ok, pure_eq_ok] at h
      obtain ⟨f, hf, rfl⟩ := h
      obtain ⟨-, hs, h4⟩ := disp32_ok hf
      refine ⟨by simp, by simp, rfl, ⟨rfl, rfl⟩, ?_, fun h => ⟨hs h, h4⟩, ?_⟩
      · intro s hs; simp at hs; subst hs
        exact ⟨Width.scaleBits_lt _, Nat.mod_lt _ (by decide), by simp⟩
      · intro c reg dx rest hb hx hseg hd
        simp only [decide_eq_true_eq] at hb hx hseg hd ⊢
        obtain ⟨e1, e2, e3⟩ := sib_facts sc.scaleBits (ir.num % 8) 5 (Width.scaleBits_lt _)
          (Nat.mod_lt _ (by decide)) (by decide)
        have hidx : ir.num % 8 + c.x = ir.num := by rw [hx]; exact num_split _ ir.num_lt
        mem_read [e1, e2, e3, hidx, Reg64.num_ne_four ir hrsp, hseg, h4, disp32_read hf hd,
          Reg64.ofNum_num, scaleOf_scaleBits]
        rfl
  · -- base, no index
    simp only [bind_eq_ok] at h
    obtain ⟨⟨md, f⟩, hbd, h⟩ := h
    have hbsplit : b.num % 8 + (if 8 ≤ b.num then 8 else 0) = b.num := num_split _ b.num_lt
    have hmd := baseDisp_md hbd
    have hdisp := baseDisp_sym hbd
    split at h <;> simp only [pure_eq_ok] at h <;> subst h
    · rename_i h4
      refine ⟨hmd.1, by simp, rfl, ⟨rfl, rfl⟩, ?_, hdisp, ?_⟩
      · intro s hs; simp at hs; subst hs; decide
      · intro c reg dx rest hb hx hseg hd
        simp only [decide_eq_true_eq] at hb hx hseg hd ⊢
        obtain ⟨e1, e2, e3⟩ := sib_facts 0 4 4 (by decide) (by decide) (by decide)
        have hbase : 4 + c.b = b.num := by rw [hb, ← h4]; exact hbsplit
        obtain ⟨f0, f1, f2⟩ := baseDisp_facts hbd dx hd
        rcases (by omega : md = 0 ∨ md = 1 ∨ md = 2) with rfl | rfl | rfl
        · obtain ⟨hs, hv⟩ := f0 rfl
          mem_read [e1, e2, e3, hx, hseg, hs, hbase, Reg64.ofNum_num]
          rw [hv]; rfl
        · obtain ⟨hs, hv⟩ := f1 rfl
          mem_read [e1, e2, e3, hx, hseg, hs, hbase, Reg64.ofNum_num]
          rw [hv]; rfl
        · obtain ⟨hs, hv⟩ := f2 rfl
          mem_read [e1, e2, e3, hx, hseg, hs, hbase, Reg64.ofNum_num]
          rw [hv]; rfl
    · rename_i h4
      refine ⟨hmd.1, Nat.mod_lt _ (by decide), rfl, ⟨rfl, rfl⟩, by simp, hdisp, ?_⟩
      intro c reg dx rest hb hx hseg hd
      simp only [decide_eq_true_eq] at hb hx hseg hd ⊢
      have hbase : b.num % 8 + c.b = b.num := by rw [hb]; exact hbsplit
      obtain ⟨f0, f1, f2⟩ := baseDisp_facts hbd dx hd
      rcases (by omega : md = 0 ∨ md = 1 ∨ md = 2) with rfl | rfl | rfl
      · obtain ⟨hs, hv⟩ := f0 rfl
        have h5 : b.num % 8 ≠ 5 := fun h5 => hmd.2 h5 rfl
        mem_read [h4, h5, hseg, hs, hbase, Reg64.ofNum_num]
        rw [hv]; rfl
      · obtain ⟨hs, hv⟩ := f1 rfl
        mem_read [h4, hseg, hs, hbase, Reg64.ofNum_num]
        rw [hv]; rfl
      · obtain ⟨hs, hv⟩ := f2 rfl
        mem_read [h4, hseg, hs, hbase, Reg64.ofNum_num]
        rw [hv]; rfl
  · -- base and index
    simp only [bind_eq_ok] at h
    obtain ⟨⟨md, f⟩, hbd, h⟩ := h
    have hbsplit : b.num % 8 + (if 8 ≤ b.num then 8 else 0) = b.num := num_split _ b.num_lt
    have hmd := baseDisp_md hbd
    have hdisp := baseDisp_sym hbd
    split at h
    · cases h
    · rename_i hrsp
      simp only [pure_eq_ok] at h; subst h
      refine ⟨hmd.1, by simp, rfl, ⟨rfl, rfl⟩, ?_, hdisp, ?_⟩
      · intro s hs; simp at hs; subst hs
        exact ⟨Width.scaleBits_lt _, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
      · intro c reg dx rest hb hx hseg hd
        simp only [decide_eq_true_eq] at hb hx hseg hd ⊢
        obtain ⟨e1, e2, e3⟩ := sib_facts sc.scaleBits (ir.num % 8) (b.num % 8)
          (Width.scaleBits_lt _) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        have hidx : ir.num % 8 + c.x = ir.num := by rw [hx]; exact num_split _ ir.num_lt
        have hbase : b.num % 8 + c.b = b.num := by rw [hb]; exact hbsplit
        obtain ⟨f0, f1, f2⟩ := baseDisp_facts hbd dx hd
        rcases (by omega : md = 0 ∨ md = 1 ∨ md = 2) with rfl | rfl | rfl
        · obtain ⟨hs, hv⟩ := f0 rfl
          have h5 : b.num % 8 ≠ 5 := fun h5 => hmd.2 h5 rfl
          mem_read [e1, e2, e3, hidx, Reg64.num_ne_four ir hrsp, h5, hseg, hs, hbase,
            Reg64.ofNum_num, scaleOf_scaleBits]
          rw [hv]; rfl
        · obtain ⟨hs, hv⟩ := f1 rfl
          mem_read [e1, e2, e3, hidx, Reg64.num_ne_four ir hrsp, hseg, hs, hbase,
            Reg64.ofNum_num, scaleOf_scaleBits]
          rw [hv]; rfl
        · obtain ⟨hs, hv⟩ := f2 rfl
          mem_read [e1, e2, e3, hidx, Reg64.num_ne_four ir hrsp, hseg, hs, hbase,
            Reg64.ofNum_num, scaleOf_scaleBits]
          rw [hv]; rfl
  · -- `%rip`
    simp only [bind_eq_ok, pure_eq_ok] at h
    obtain ⟨f, hf, rfl⟩ := h
    obtain ⟨-, hs, h4⟩ := disp32_ok hf
    refine ⟨by simp, by simp, rfl, ⟨rfl, rfl⟩, by simp, fun h => ⟨hs h, h4⟩, ?_⟩
    intro c reg dx rest hb hx hseg hd
    simp only [decide_eq_true_eq] at hb hx hseg hd ⊢
    mem_read [hseg, h4, disp32_read hf hd]
    rfl
  · cases h


theorem encodeMem_dsize {sx} {m : Mem Value} {r : RmEnc} (h : encodeMem sx m = .ok r) :
    r.disp.size ≤ 4 := by
  obtain ⟨base, index, disp, seg⟩ := m
  replace h := encodeMem_body h
  unfold encodeMemBody at h
  rcases base with _ | ⟨b | _⟩ <;> rcases index with _ | ⟨ir, sc⟩ <;> simp only at h
  · simp only [bind_eq_ok, pure_eq_ok] at h
    obtain ⟨f, hf, rfl⟩ := h
    simp [(disp32_ok hf).2.2]
  · split at h
    · cases h
    · simp only [bind_eq_ok, pure_eq_ok] at h
      obtain ⟨f, hf, rfl⟩ := h
      simp [(disp32_ok hf).2.2]
  all_goals first
    | cases h
    | skip
  · simp only [bind_eq_ok] at h
    obtain ⟨⟨md, f⟩, hbd, h⟩ := h
    have : f.size ≤ 4 := by
      rcases baseDisp_ok hbd with ⟨-, rfl, -⟩ | ⟨-, c, rfl, -⟩ | ⟨-, hf⟩
      · simp [Field.size]
      · simp [Field.size]
      · simp [(disp32_ok hf).2.2]
    split at h <;> simp only [pure_eq_ok] at h <;> subst h <;> exact this
  · simp only [bind_eq_ok] at h
    obtain ⟨⟨md, f⟩, hbd, h⟩ := h
    have : f.size ≤ 4 := by
      rcases baseDisp_ok hbd with ⟨-, rfl, -⟩ | ⟨-, c, rfl, -⟩ | ⟨-, hf⟩
      · simp [Field.size]
      · simp [Field.size]
      · simp [(disp32_ok hf).2.2]
    split at h
    · cases h
    · simp only [pure_eq_ok] at h; subst h; exact this
  · simp only [bind_eq_ok, pure_eq_ok] at h
    obtain ⟨f, hf, rfl⟩ := h
    simp [(disp32_ok hf).2.2]

/-! ## r/m operands -/

/-- The segment of a memory operand. -/
def _root_.X86Asm.Encode.Arg.seg? {V} : Arg V → Option Segment
  | .mem m => m.seg
  | _ => none

/-- The r/m encoding of a register. -/
def rmOfReg (x : RegW) : RmEnc :=
  { md := 3, rm := (regInfo x.reg).num % 8, rexB := 8 ≤ (regInfo x.reg).num,
    needsRex := (regInfo x.reg).needsRex, highByte := (regInfo x.reg).highByte }

/-- The r/m encoding of an xmm register. -/
def rmOfXmm (n : Nat) : RmEnc := { md := 3, rm := n % 8, rexB := 8 ≤ n }

/-- What `encodeRm` produces. -/
structure RmOK (a : Arg Value) (r : RmEnc) : Prop where
  md : r.md < 4
  rm : r.rm < 8
  seg : r.seg = a.seg?
  disp : ∀ m, a = .mem m → m.disp.isSym → SymIn m.disp r.disp ∧ r.disp.size = 4
  reg : ∀ x, a = .reg x → r = rmOfReg x
  xmm : ∀ n, a = .xmm n → r = rmOfXmm n
  mem : ∀ m, a = .mem m → MemOK m r
  dsize : r.disp.size ≤ 4

theorem encodeRm_ok {aw a sx r} (h : encodeRm aw a sx = .ok r) : RmOK a r := by
  cases a with
  | reg x =>
    simp only [encodeRm, Except.ok.injEq] at h; subst h
    exact ⟨by simp, Nat.mod_lt _ (by decide), rfl, by simp, by intro x' h; cases h; rfl, by simp,
      by simp, by simp [Field.size]⟩
  | xmm n =>
    simp only [encodeRm, Except.ok.injEq] at h; subst h
    exact ⟨by simp, Nat.mod_lt _ (by decide), rfl, by simp, by simp, by intro x' h; cases h; rfl,
      by simp, by simp [Field.size]⟩
  | mem m =>
    simp only [encodeRm] at h
    have hm := encodeMem_ok h
    refine ⟨by have := hm.md; omega, hm.rm, hm.seg, ?_, by simp, by simp, ?_, encodeMem_dsize h⟩
    · intro m' he; cases he; exact hm.disp
    · intro m' he; cases he; exact hm
  | imm v => cases h

/-- The context facts that reading an r/m operand needs. -/
structure RmCtx (c : Ctx) (r : RmEnc) : Prop where
  b : c.b = if r.rexB then 8 else 0
  x : c.x = if r.rexX then 8 else 0
  seg : c.pfx.seg = r.seg
  needs : r.needsRex → c.hasRex
  high : r.highByte → c.hasRex = false

theorem rmOf_ok {w} {a b : Arg Value} (h : rmOf w a = .ok b) :
    b = a ∧ ((∃ x, a = .reg x ∧ x.w = w) ∨ ∃ m, a = .mem m) := by
  cases a with
  | reg x =>
    simp only [rmOf] at h
    split at h
    · cases h; exact ⟨rfl, Or.inl ⟨x, rfl, by assumption⟩⟩
    · cases h
  | mem m => simp only [rmOf, Except.ok.injEq] at h; exact ⟨h.symm, Or.inr ⟨m, rfl⟩⟩
  | xmm _ => cases h
  | imm _ => cases h

theorem xmmRmOf_ok {a b : Arg Value} (h : xmmRmOf a = .ok b) :
    b = a ∧ ((∃ n, a = .xmm n ∧ n < 16) ∨ ∃ m, a = .mem m) := by
  cases a with
  | xmm n =>
    simp only [xmmRmOf] at h
    split at h
    · cases h; exact ⟨rfl, Or.inl ⟨n, rfl, by assumption⟩⟩
    · cases h
  | mem m => simp only [xmmRmOf, Except.ok.injEq] at h; exact ⟨h.symm, Or.inr ⟨m, rfl⟩⟩
  | reg _ => cases h
  | imm _ => cases h

theorem xmmOf_ok {a : Arg Value} {n : Nat} (h : xmmOf a = .ok n) : a = .xmm n ∧ n < 16 := by
  cases a with
  | xmm m =>
    simp only [xmmOf] at h
    split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h
  | _ => cases h

theorem gprOf_ok {w} {a : Arg Value} {r : RegW} (h : gprOf w a = .ok r) : a = .reg r ∧ r.w = w := by
  cases a with
  | reg x =>
    simp only [gprOf] at h
    split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h
  | _ => cases h

/-- The bytes after the ModRM byte. -/
def _root_.X86Asm.Encode.RmEnc.tail (r : RmEnc) (dx : Int) : List UInt8 :=
  (r.sib.map Sib.byte).toList ++ leBytes r.disp.size dx

theorem rmGpr_read {w} {a : Arg Value} {r : RmEnc} (hr : RmOK a r)
    (ha : (∃ x, a = .reg x ∧ x.w = w) ∨ ∃ m, a = .mem m) {c : Ctx} (hc : RmCtx c r)
    (reg : Nat) (dx : Int) (hd : r.disp.Holds dx) (dv iv : Value → Int) (hdv : dv = dispVal r.disp dx)
    (rest : List UInt8) :
    (rmGpr c w ⟨r.md, reg, r.rm⟩).run (r.tail dx ++ rest) = .ok (a.fill dv iv, rest) := by
  subst hdv
  rcases ha with ⟨x, rfl, hw⟩ | ⟨m, rfl⟩
  · have := hr.reg x rfl; subst this
    obtain ⟨cb, -, -, cn, ch⟩ := hc
    simp only [rmOfReg, decide_eq_true_eq] at cb cn ch
    simp only [rmGpr, RmEnc.tail, rmOfReg, Option.map_none, Option.toList_none, Field.size,
      leBytes_zero, List.nil_append, ite_true]
    show Except.ok _ = _
    rw [cb, num_split _ (regInfo_num_lt _), ← hw, regOfNum_info x c.hasRex cn ch]
    rfl
  · have hm := hr.mem m rfl
    have h3 : r.md ≠ 3 := by have := hm.md; omega
    obtain ⟨cb, cx, cs, -, -⟩ := hc
    simp only [rmGpr, h3, ite_false, RmEnc.tail, List.append_assoc]
    rw [StateT.run_map, hm.read c reg dx rest cb cx (by rw [cs, hm.seg]) hd]
    rfl

theorem rmXmm_read {a : Arg Value} {r : RmEnc} (hr : RmOK a r)
    (ha : (∃ n, a = .xmm n ∧ n < 16) ∨ ∃ m, a = .mem m) {c : Ctx} (hc : RmCtx c r)
    (reg : Nat) (dx : Int) (hd : r.disp.Holds dx) (dv iv : Value → Int) (hdv : dv = dispVal r.disp dx)
    (rest : List UInt8) :
    (rmXmm c ⟨r.md, reg, r.rm⟩).run (r.tail dx ++ rest) = .ok (a.fill dv iv, rest) := by
  subst hdv
  rcases ha with ⟨n, rfl, hn⟩ | ⟨m, rfl⟩
  · have := hr.xmm n rfl; subst this
    obtain ⟨cb, -, -, -, -⟩ := hc
    simp only [rmOfXmm, decide_eq_true_eq] at cb
    simp only [rmXmm, RmEnc.tail, rmOfXmm, Option.map_none, Option.toList_none, Field.size,
      leBytes_zero, List.nil_append, ite_true]
    show Except.ok _ = _
    rw [cb, num_split _ hn]
    rfl
  · have hm := hr.mem m rfl
    have h3 : r.md ≠ 3 := by have := hm.md; omega
    obtain ⟨cb, cx, cs, -, -⟩ := hc
    simp only [rmXmm, h3, ite_false, RmEnc.tail, List.append_assoc]
    rw [StateT.run_map, hm.read c reg dx rest cb cx (by rw [cs, hm.seg]) hd]
    rfl

theorem rmMem_read {m : Mem Value} {r : RmEnc} (hr : RmOK (.mem m) r) {c : Ctx} (hc : RmCtx c r)
    (reg : Nat) (dx : Int) (hd : r.disp.Holds dx) (dv iv : Value → Int) (hdv : dv = dispVal r.disp dx)
    (rest : List UInt8) :
    (rmMem c ⟨r.md, reg, r.rm⟩).run (r.tail dx ++ rest) = .ok ((Arg.mem m).fill dv iv, rest) := by
  subst hdv
  have hm := hr.mem m rfl
  have h3 : r.md ≠ 3 := by have := hm.md; omega
  obtain ⟨cb, cx, cs, -, -⟩ := hc
  simp only [rmMem, h3, ite_false, RmEnc.tail, List.append_assoc]
  rw [StateT.run_map, hm.read c reg dx rest cb cx (by rw [cs, hm.seg]) hd]
  rfl

theorem regGpr_ofReg {w} (c : Ctx) (x : RegW) (hw : x.w = w) (md rm : Nat)
    (hr : c.r = if 8 ≤ (regInfo x.reg).num then 8 else 0)
    (h1 : (regInfo x.reg).needsRex → c.hasRex) (h2 : (regInfo x.reg).highByte → c.hasRex = false) :
    regGpr c w ⟨md, (RegField.ofReg x).num % 8, rm⟩ = .reg x := by
  simp only [regGpr, RegField.ofReg]
  rw [hr, num_split _ (regInfo_num_lt _), ← hw, regOfNum_info x c.hasRex h1 h2]

theorem regXmm_num (c : Ctx) (n : Nat) (hn : n < 16) (md rm : Nat)
    (hr : c.r = if 8 ≤ n then 8 else 0) : regXmm c ⟨md, n % 8, rm⟩ = .xmm n := by
  simp only [regXmm]
  rw [hr, num_split _ hn]

end X86Asm.Decode
