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
entry is such an address. `Frame.functionWith cfg name parts { bti := true }` is
`Frame.function`'s items with the function's first instruction a pad: with `pacRet` it is
already one, the signing `paciasp` (compatible with `01` and `10` under Linux's `BT0 = 1`,
`AArch64Asm.Bti.compat_pacisp`), and nothing is added; without it `bti c` is added after
`.cfi_startproc`, before the prologue (`entryPad`). `bti c` executes as a `nop` (it changes no
register, memory or flag, and Kraken runs it as `next s`), and the CFA rule at the entry is the
CIE's, so the unwind rows are unchanged. `functionWith_entry_compat` states the pad;
`AArch64Asm.Frame.Proof.Bti.btiIssues_functionWith` that generated programs pass the BTI check.

With the default options `functionWith` is `Frame.function` (`functionWith_default`).
-/

@[expose] public section

namespace AArch64Asm.Frame

open Kraken.AArch64 VerifiedAsm

/-- How `Frame.functionWith` emits a function besides its frame. -/
structure FnOptions where
  /-- Start the function with a BTI entry pad (`--bti`): `bti c`, unless the signing `paciasp`
  is already the first instruction (`pacRet`). -/
  bti : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The entry pad `Frame.functionWith` adds: `bti c` with `bti` and without `pacRet` (whose
`paciasp` is a pad already), nothing otherwise. -/
def entryPad (opts : FnOptions) (pacRet : Option PacRet) : List Item :=
  if opts.bti && pacRet.isNone then [.kraken (.instr Bti.btiC)] else []

/-- **A whole function, with options**: `Frame.function`'s items, with `entryPad` after the
function's label and `.cfi_startproc`. -/
def functionWith (cfg : FrameConfig) (name : String) (parts : List FnPart) (opts : FnOptions) :
    Except String (List Item) := do
  let items ← function cfg name parts
  return items.take 2 ++ entryPad opts cfg.pacRet ++ items.drop 2

/-- With the default options (no entry pad), `functionWith` is `Frame.function`. -/
theorem functionWith_default (cfg : FrameConfig) (name : String) (parts : List FnPart) :
    functionWith cfg name parts {} = function cfg name parts := by
  simp only [functionWith, entryPad, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    List.append_nil, List.take_append_drop]
  cases function cfg name parts <;> rfl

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

/-- **What `Frame.function` emits**: the checks passed (the configuration, every part's
`problem?` in the body's context), and the items: `name:`, `.cfi_startproc`, the signing, the
prologue, the canary store, the body (`bodyItems`: each part's items, `exitFrag` for an
`earlyReturn`), the final exit and `.cfi_endproc`. -/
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
  unfold function at hf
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
      simp only [hp, ho, hg, throw, throwThe, MonadExceptOf.throw, pure, Except.pure,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        Except.ok.injEq] at hf
    exact hf.symm

theorem signFrag_items (p : PacRet) :
    (signFrag (some p)).items = [.kraken paciaspInstr, .cfi .negateRaState] := by
  simp [signFrag, signProg, Fragment.items, Fragment.cfiBuckets, Fragment.tlsdescCallBuckets,
    Array.getElem_modify]

theorem functionWith_ok {cfg : FrameConfig} {name : String} {parts : List FnPart}
    {opts : FnOptions} {items : List Item} (hf : functionWith cfg name parts opts = .ok items) :
    ∃ items₀, function cfg name parts = .ok items₀ ∧
      items = items₀.take 2 ++ entryPad opts cfg.pacRet ++ items₀.drop 2 := by
  unfold functionWith at hf
  cases h : function cfg name parts with
  | error e => rw [h] at hf; cases hf
  | ok i₀ =>
    rw [h] at hf
    exact ⟨i₀, rfl, (Except.ok.inj hf).symm⟩

/-- **The entry pad**: with `bti`, the function's first instruction, right after its label and
`.cfi_startproc`, is an entry pad (`Bti.isEntryPad`, compatible with `BTYPE` `01` and `10`, so
with `blr` and `br x16`/`br x17`: `Bti.isEntryPad_compat`): `paciasp` with `pacRet`, `bti c`
without. -/
theorem functionWith_entry_compat {cfg : FrameConfig} {name : String} {parts : List FnPart}
    {opts : FnOptions} {items : List Item} (hf : functionWith cfg name parts opts = .ok items)
    (hb : opts.bti = true) :
    ∃ i rest, items = .kraken (.label name) :: .cfi .startproc :: .kraken (.instr i) :: rest ∧
      Bti.isEntryPad i = true := by
  obtain ⟨i₀, h₀, rfl⟩ := functionWith_ok hf
  obtain ⟨c, -, -, rfl⟩ := function_eq h₀
  cases hp : cfg.pacRet with
  | none =>
    refine ⟨Bti.btiC, ?r₁, ?h₁, Bti.isEntryPad_btiC⟩
    case h₁ =>
      simp only [entryPad, hb, Option.isNone_none, Bool.and_self, ite_true, List.cons_append,
        List.nil_append, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.append_assoc]
      rfl
  | some p =>
    refine ⟨⟨.W64, .PACISP .A⟩, ?r₂, ?h₂, Bti.isEntryPad_pacisp .A⟩
    case h₂ =>
      simp only [entryPad, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ite_false,
        signFrag_items, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, List.append_assoc, List.append_nil, paciaspInstr,
        Emit.ins]
      rfl

end AArch64Asm.Frame
