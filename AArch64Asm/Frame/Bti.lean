/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Bti
public import AArch64Asm.Frame.Function

/-!
# The function's BTI entry pad: `Frame.functionWith`

Milestone 21, step 21.9. Under `--bti` every address other code may reach by `blr` or
`br x16`/`br x17` must land on an entry pad (`AArch64Asm.Bti.isEntryPad`), and a function's
entry is such an address. `Frame.functionWith cfg name parts { bti := true }` (defined in
`AArch64Asm.Frame.Function`, with `Frame.function` its default options) starts the function with
a pad: with `pacRet` it is already one, the signing `paciasp` (compatible with `01` and `10`
under Linux's `BT0 = 1`, `AArch64Asm.Bti.compat_pacisp`), and nothing is added; without it
`bti c` is added after `.cfi_startproc`, before the prologue (`entryPad`). `bti c` executes as a
`nop` (it changes no register, memory or flag, and Kraken runs it as `next s`), and the CFA rule
at the entry is the CIE's. This module states what `functionWith` emits (`functionWith_eq`,
`function_eq`) and the pad (`functionWith_entry_compat`);
`AArch64Asm.Frame.Proof.Bti.btiIssues_functionWith` that generated programs pass the BTI check,
and `AArch64Asm.Frame.Proof.BtiFunction` that the frame contracts hold for the padded code.
-/

@[expose] public section

namespace AArch64Asm.Frame

open Kraken.AArch64 VerifiedAsm

/-- With the default options (no entry pad), `functionWith` is `Frame.function`. -/
theorem functionWith_default (cfg : FrameConfig) (name : String) (parts : List FnPart) :
    functionWith cfg name parts {} = function cfg name parts := rfl

/-- A loop each of whose steps fails or continues, and continues only at elements satisfying
`P`, succeeds only when every element satisfies `P`. -/
theorem forIn_ok {α ε : Type} {P : α → Prop} {g : α → PUnit → Except ε (ForInStep PUnit)}
    (hg : ∀ a s, (g a s = .ok (.yield s) ∧ P a) ∨ ∃ e, g a s = .error e) :
    ∀ (xs : List α) {u : PUnit}, forIn xs PUnit.unit g = .ok u → ∀ a ∈ xs, P a
  | [], _, _, a, ha => by cases ha
  | x :: xs, u, h, a, ha => by
    rw [List.forIn_cons] at h
    rcases hg x PUnit.unit with ⟨hx, hp⟩ | ⟨e, he⟩
    · rw [hx] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hp
      · exact forIn_ok hg xs h a ha
    · rw [he] at h; cases h

/-- One part of `Frame.function`'s body fold: the items so far and the number of early exits. -/
def bodyStep (g : Geometry) (name : String) : Array Item × Nat → FnPart → Array Item × Nat :=
  fun (acc, n) p => match p with
    | .code f | .dispatch f _ | .dynAlloc _ _ _ _ f | .alloca _ _ _ _ f | .mark _ f
    | .release _ _ f => (f.items.foldl Array.push acc, n)
    | .earlyReturn =>
      ((g.exitFrag (okLabel name n) (last := false)).items.foldl Array.push acc, n + 1)

/-- `Frame.function`'s body items and its number of early exits. -/
def bodyItems (g : Geometry) (name : String) (parts : List FnPart) : Array Item × Nat :=
  parts.foldl (bodyStep g name) (#[], 0)

/-- **What `Frame.functionWith` emits**: the checks passed (the configuration, every part's
`problem?` in the body's context), and the items: `name:`, `.cfi_startproc`, the entry pad, the
signing, the prologue, the canary store, the body (`bodyItems`: each part's items, `exitFrag` for
an `earlyReturn`), the final exit and `.cfi_endproc`. -/
theorem functionWith_eq {cfg : FrameConfig} {name : String} {parts : List FnPart}
    {opts : FnOptions} {items : List Item} (hf : functionWith cfg name parts opts = .ok items) :
    ∃ c : CheckedFrameConfig, cfg.checked = .ok c ∧
      (∀ p ∈ parts, p.problem? (FnPart.Ctx.of cfg name parts) = none) ∧
      items = [Item.kraken (A := aarch64) (.label name), .cfi .startproc] ++
        entryPad opts cfg.pacRet ++ (signFrag cfg.pacRet).items ++
        ((FnPart.Ctx.of cfg name parts).dyn.g.enter (probeLabel name)).items ++
        (FnPart.Ctx.of cfg name parts).dyn.g.canaryStore.items ++
        (bodyItems (FnPart.Ctx.of cfg name parts).dyn.g name parts).1.toList ++
        ((FnPart.Ctx.of cfg name parts).dyn.g.exitFrag
          (okLabel name (bodyItems (FnPart.Ctx.of cfg name parts).dyn.g name parts).2)).items ++
          [.cfi .endproc] := by
  unfold functionWith at hf
  cases hc : cfg.checked with
  | error e => simp [hc, bind, Except.bind] at hf
  | ok c =>
    refine ⟨c, rfl, ?_⟩
    simp only [hc, bind, Except.bind] at hf
    generalize hL : (forIn parts PUnit.unit _ : Except String PUnit) = L at hf
    rcases L with e | u
    · cases hf
    refine ⟨forIn_ok (fun p s => ?_) parts hL, ?_⟩
    · cases h : FnPart.problem? (FnPart.Ctx.of cfg name parts) p
      · exact .inl ⟨by simp [pure, Except.pure], rfl⟩
      · exact .inr ⟨_, rfl⟩
    cases hp : isProbeName name <;> cases ho : isOkName name <;>
      cases hg : guardCheck c name parts <;>
      cases hb : ((geometry c.cfg).N == 0 || c.cfg.stackProtector || boundaryRows c parts) <;>
      simp only [hp, ho, hg, hb, throw, throwThe, MonadExceptOf.throw, pure, Except.pure,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        Except.ok.injEq] at hf
    exact hf.symm

/-- **What `Frame.function` emits**: `functionWith_eq` with no entry pad. -/
theorem function_eq {cfg : FrameConfig} {name : String} {parts : List FnPart} {items : List Item}
    (hf : function cfg name parts = .ok items) :
    ∃ c : CheckedFrameConfig, cfg.checked = .ok c ∧
      (∀ p ∈ parts, p.problem? (FnPart.Ctx.of cfg name parts) = none) ∧
      items = [Item.kraken (A := aarch64) (.label name), .cfi .startproc] ++
        (signFrag cfg.pacRet).items ++
        ((FnPart.Ctx.of cfg name parts).dyn.g.enter (probeLabel name)).items ++
        (FnPart.Ctx.of cfg name parts).dyn.g.canaryStore.items ++
        (bodyItems (FnPart.Ctx.of cfg name parts).dyn.g name parts).1.toList ++
        ((FnPart.Ctx.of cfg name parts).dyn.g.exitFrag
          (okLabel name (bodyItems (FnPart.Ctx.of cfg name parts).dyn.g name parts).2)).items ++
          [.cfi .endproc] := by
  simpa only [entryPad_default, List.append_nil] using functionWith_eq hf

theorem signFrag_items (p : PacRet) :
    (signFrag (some p)).items = [.kraken paciaspInstr, .cfi .negateRaState] := by
  simp [signFrag, signProg, Fragment.items, Fragment.cfiBuckets, Fragment.tlsdescCallBuckets,
    Array.getElem_modify]

/-- **The entry pad**: with `bti`, the function's first instruction, right after its label and
`.cfi_startproc`, is an entry pad (`Bti.isEntryPad`, compatible with `BTYPE` `01` and `10`, so
with `blr` and `br x16`/`br x17`: `Bti.isEntryPad_compat`): `paciasp` with `pacRet`, `bti c`
without. -/
theorem functionWith_entry_compat {cfg : FrameConfig} {name : String} {parts : List FnPart}
    {opts : FnOptions} {items : List Item} (hf : functionWith cfg name parts opts = .ok items)
    (hb : opts.bti = true) :
    ∃ i rest, items = .kraken (.label name) :: .cfi .startproc :: .kraken (.instr i) :: rest ∧
      Bti.isEntryPad i = true := by
  obtain ⟨c, -, -, rfl⟩ := functionWith_eq hf
  cases hp : cfg.pacRet with
  | none =>
    refine ⟨Bti.btiC, ?r₁, ?h₁, Bti.isEntryPad_btiC⟩
    case h₁ =>
      simp only [entryPad, hb, Option.isNone_none, Bool.and_self, ite_true, List.cons_append,
        List.nil_append, List.append_assoc]
      rfl
  | some p =>
    refine ⟨⟨.W64, .PACISP .A⟩, ?r₂, ?h₂, Bti.isEntryPad_pacisp .A⟩
    case h₂ =>
      simp only [entryPad, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ite_false,
        signFrag_items, List.cons_append, List.nil_append, List.append_assoc, List.append_nil,
        paciaspInstr, Emit.ins]
      rfl

end AArch64Asm.Frame
