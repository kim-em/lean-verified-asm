/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Decode.Inverse.Frame

/-!
# The inverse theorem: immediate fields

What each immediate encoder (`immZ`, `imm8s`, `immU8`, `relField`) guarantees: the decoder's
reader of the field gives the value `immVal` assigns, and a symbolic immediate is in a field wide
enough for its canonical value.
-/

@[expose] public section

namespace X86Asm.Decode

open X86Asm.Encode

/-- An immediate `v` of kind `K` encoded as field `f`, read back by `rd`. -/
structure ImmOK (K : ImmKind) (v : Value) (f : Field) (rd : D Int) : Prop where
  read : ∀ ix, f.Holds ix → ∀ rest, rd.run (leBytes f.size ix ++ rest) = .ok (immVal K f ix v, rest)
  sym : v.isSym = true → SymIn v f ∧ ImmWide K f
  size : f.size ≤ 4

theorem Field.holds_const {n c x} (h : (Field.const n c).Holds x) : x = c := h n c rfl

theorem checkImm_ok {lo hi c u} (h : checkImm lo hi (.const c) = .ok u) : lo ≤ c ∧ c ≤ hi := by
  simp only [checkImm] at h
  split at h
  · assumption
  · cases h

theorem immZ_ok {w : Width} {v : Value} {f : Field} (h : Encode.immZ w v = .ok f) :
    ImmOK (.opsize w) v f (Decode.immZ w) ∧ f.size = immBytes w := by
  cases v with
  | const c =>
    have hr : -2 ^ (8 * immBytes w - 1) ≤ c ∧ c < 2 ^ (8 * immBytes w - 1) ∧
        f = .const (immBytes w) c := by
      cases w <;> simp only [Encode.immZ, immRange, Width.bits, bind_eq_ok] at h <;>
        obtain ⟨_, h1, h⟩ := h <;> have h1 := checkImm_ok h1 <;>
        simp only [pure_eq_ok] at h <;> subst h <;>
        simp only [immBytes, Nat.reduceMul, Nat.reduceSub] <;> exact ⟨by omega, by omega, by first | trivial | rfl⟩
    obtain ⟨h1, h2, rfl⟩ := hr
    refine ⟨⟨?_, by simp [Value.isSym], ?_⟩, rfl⟩
    · intro ix hx rest
      rw [Field.holds_const hx]
      simp only [Field.size]
      rw [immZ_run]
      simp only [immVal, ImmKind.canon]
      congr 2
      rw [signed_of_range _ (by cases w <;> decide) _ h1 h2]
      cases w <;> simp only [immBytes, Width.bits] at h1 h2 ⊢ <;>
        (rw [signed_of_range _ (by decide)] <;> omega)
    · cases w <;> simp [Field.size, immBytes]
  | sym s k a m =>
    have hs : symField (immBytes w) (w == .W64) s k a m = .ok f := by
      cases w <;> simpa [Encode.immZ, checkImm, bind_eq_ok, immBytes] using h
    have hsz : f.size = immBytes w := symField_size hs (by cases w <;> simp [immBytes])
    refine ⟨⟨?_, ?_, by rw [hsz]; cases w <;> decide⟩, hsz⟩
    · intro ix _ rest
      rw [hsz, immZ_run]
      simp [immVal, hsz]
    · intro _
      refine ⟨symIn_symField hs, ?_⟩
      obtain ⟨kind, rfl, -, -, -, hrg⟩ := symField_ok hs
      have hk : kind.bytes = immBytes w := hsz
      cases w
      · left; simp [hk, immBytes, Width.bits]
      · left; simp [hk, immBytes, Width.bits]
      · left; simp [hk, immBytes, Width.bits]
      · right
        refine ⟨rfl, hk, hrg ?_⟩
        cases a.isSome <;> rfl

theorem imm8s_ok {w : Width} {v : Value} {f : Field} (hv : v.fitsI8 = true)
    (hw : w ≠ .W8) (h : imm8s v = .ok f) :
    ImmOK (.opsize w) v f (leInt 1) ∧ f.size = 1 := by
  cases v with
  | const c =>
    simp only [Value.fitsI8, Value.constIn, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [imm8s, Except.ok.injEq] at h; subst h
    refine ⟨⟨?_, by simp [Value.isSym], by simp [Field.size]⟩, rfl⟩
    intro ix hx rest
    rw [Field.holds_const hx]
    simp only [Field.size]
    rw [leInt_run]
    simp only [immVal, ImmKind.canon]
    congr 2
    rw [signed_of_range _ (by decide) _ (by omega) (by omega)]
    cases w <;> simp only [Width.bits] <;> first | exact absurd rfl hw |
      (rw [signed_of_range _ (by decide)] <;> omega)
  | sym => simp [Value.fitsI8, Value.constIn] at hv

theorem immU8_ok {v : Value} {f : Field} (h : immU8 v = .ok f) :
    ImmOK .u8 v f (leU 1) ∧ f.size = 1 := by
  cases v with
  | const c =>
    simp only [immU8, bind_eq_ok] at h
    obtain ⟨_, -, h⟩ := h
    simp only [pure_eq_ok] at h; subst h
    refine ⟨⟨?_, by simp [Value.isSym], by simp [Field.size]⟩, rfl⟩
    intro ix hx rest
    rw [Field.holds_const hx]
    simp only [Field.size]
    rw [leU_run]
    rfl
  | sym s k a m =>
    have hs : symField 1 false s k a m = .ok f := by simpa [immU8, checkImm, bind_eq_ok] using h
    have hsz : f.size = 1 := symField_size hs (by simp)
    refine ⟨⟨?_, ?_, by rw [hsz]; decide⟩, hsz⟩
    · intro ix _ rest
      rw [hsz, leU_run]
      rfl
    · intro _
      refine ⟨symIn_symField hs, ?_⟩
      obtain ⟨kind, rfl, -, -, hb, -⟩ := symField_ok hs
      simp only [ImmWide, hb]
      cases a.isSome <;> rfl

theorem relField_imm {b : Nat} {v : Value} {f : Field} {g : Bool} (hb : b = 1 ∨ b = 4)
    (h : relField b v g = .ok f) : ImmOK .rel v f (leInt b) ∧ f.size = b := by
  cases v with
  | const c =>
    simp only [relField] at h
    split at h
    · rename_i hc
      simp only [Except.ok.injEq] at h; subst h
      refine ⟨⟨?_, by simp [Value.isSym], by rcases hb with rfl | rfl <;> simp [Field.size]⟩, rfl⟩
      intro ix hx rest
      rw [Field.holds_const hx]
      simp only [Field.size]
      rw [leInt_run]
      simp only [immVal, ImmKind.canon]
      rcases hb with rfl | rfl <;> simp only [Nat.reduceMul, Nat.reduceSub] at hc <;>
        rw [signed_of_range _ (by decide) _ (by omega) (by omega),
          signed_of_range _ (by decide) _ (by omega) (by omega)]
    · cases h
  | sym s k a m =>
    rcases a with _ | a
    · rcases m with _ | m
      · simp only [relField] at h
        split at h
        · rename_i h4; subst h4
          simp only [Except.ok.injEq] at h; subst h
          refine ⟨⟨?_, ?_, by simp [Field.size, RelocKind.bytes]⟩, rfl⟩
          · intro ix _ rest
            simp only [Field.size, RelocKind.bytes]
            rw [leInt_run]; rfl
          · intro _
            exact ⟨⟨.abs32s, s, k, none, rfl, rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
        · cases h
      · simp only [relField] at h
        split at h <;> cases h
    · have hs : symField b false s k (some a) m = .ok f := by
        rcases m with _ | m
        · exact h
        · cases m <;> first
            | exact h
            | (simp only [relField] at h; split at h <;> (try split at h) <;> cases h)
      have hsz : f.size = b := symField_size hs (by omega)
      refine ⟨⟨?_, ?_, by rw [hsz]; omega⟩, hsz⟩
      · intro ix _ rest
        rw [hsz, leInt_run]
        simp [immVal, hsz]
      · intro _
        refine ⟨symIn_symField hs, ?_⟩
        obtain ⟨kind, rfl, -, hp, hb', hrg⟩ := symField_ok hs
        simp only [ImmWide]
        rcases hb with rfl | rfl
        · left
          refine ⟨hb', ?_⟩
          simp only [Option.isSome_some, RelocKind.ofField, RelocKind.bytes] at hb' hp
          cases kind <;> simp_all [RelocKind.pcrel, RelocKind.range]
        · right
          exact ⟨hb', hrg (by simp [RelocKind.ofField, RelocKind.range])⟩

end X86Asm.Decode
