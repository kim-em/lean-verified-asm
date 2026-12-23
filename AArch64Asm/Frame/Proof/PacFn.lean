/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.PacReach

/-!
# The body predicate of a generated function

Milestone 21, step 21.10b. The premise of milestone 21's completeness claim on the user's code
of a function `Frame.functionWith` emits with `pacRet` (`GeneratedPac`) is the **body
predicate** (`PacBody`), on the instructions of its code and dispatch parts, as they lie in the
function's directives (`fnDirs`, at `partStart`):
* at every state of the body's typing before it (`Reach`, `Gen.BodyReach`, from the
  prologue's actual stack depth, `Gen.Start`), it meets
  `Gen.PacBodyAt`: no signing or authentication, no write of `x29`, `x30` written only by a call,
  and its stores missing the record's `x30` cell where the check places them;
* an `adrp` is completed by the next directive, and its operands are references the check
  accepts (`Pac.adrpPaired`, `Pac.itemRefsOk`);
* a `br` of a dispatch part that the typing reaches ends the dispatch of a declared
  bounds-checked table, whose cases are among the part's declared targets (`Frame.function`
  sees the declared targets, not the target's tables);
* no label the parts define is a callable entry or names a symbol with no callable binding.

The other premises of the claim are `Frame.function`'s checks, which `Frame.functionWith`
makes (`Frame.FnPart.problem?`). Under them, and the body predicate, **the body's typing holds
body states** (`reach_fnBody`): a code or dispatch part's instructions keep them (`codeIns`), as do
the dynamic-area parts' and the canary checks' (the frame's code, `FrameI`), and a probe loop's
exit, which only a dynamic-area part holds in the region (`body_counted`).
-/

@[expose] public section

open VerifiedAsm
open Kraken.AArch64

namespace AArch64Asm.Pac.Gen

open Frame BtiGen

/-! ## What `Frame.functionWith` emits -/

/-- **The directives of a function `Frame.functionWith` emits** with `pacRet` are `fnDirs`. -/
theorem dirsOf_functionWith {cfg : FrameConfig} {name : String} {parts : List FnPart}
    {opts : FnOptions} {items : List Item} (hp : cfg.pacRet.isSome = true)
    (hf : functionWith cfg name parts opts = .ok items) :
    dirsOf items = fnDirs cfg name parts := by
  obtain ⟨-, -, -, rfl⟩ := functionWith_eq hf
  have hpad : entryPad opts cfg.pacRet = [] := by
    simp [entryPad, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none.mp hp]
  obtain ⟨h1, h2⟩ := bodyItems_fold (geometry cfg) name parts #[] 0
  simp only [DynCtx.of_g, FnPart.Ctx.of, hpad, dirsOf_append, dirsOf_kraken, dirsOf_cfi,
    dirsOf_nil, dirsOf_items, bodyItems, h1, h2, List.append_nil, List.nil_append]
  simp only [fnDirs, headDirs, exitProg, exitFrag_prog', signFrag, Geometry.enter,
    List.cons_append, List.append_assoc, List.nil_append]

/-! ## Where a function's directives are -/

section
variable (cfg : FrameConfig) (name : String) (parts : List FnPart)

/-- Where the part after `A` starts in the function's directives (`fnDirs`). -/
def partStart (A : List FnPart) : Nat :=
  bodyStart cfg name + (bodyDirs (geometry cfg) name 0 A).length

/-- **The body's typing of a function** (`BodyReach` over `fnDirs`, from the body's start, in
its region `Reg`), for the check's context `cx`. -/
abbrev Reach (cx : Ctx) : Pt → St → Prop :=
  BodyReach (geometry cfg) cx (fnDirs cfg name parts) (Reg cfg name parts) (bodyStart cfg name)

end

/-- A part of the user's code: a code or dispatch part, with its fragment. -/
def UserPart (q : FnPart) (f : Fragment) : Prop := q = .code f ∨ ∃ ts, q = .dispatch f ts

section
variable {cfg : FrameConfig} {name : String} {parts : List FnPart}

theorem fnDirs_body {j : Nat} (hj : j < (bodyDirs (geometry cfg) name 0 parts).length) :
    (fnDirs cfg name parts)[bodyStart cfg name + j]? =
      (bodyDirs (geometry cfg) name 0 parts)[j]? := by
  show (fnDirs cfg name parts)[(headDirs cfg name).length + j]? = _
  rw [fnDirs, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

theorem fnDirs_exit {k : Nat} :
    (fnDirs cfg name parts)[bodyStart cfg name + (bodyDirs (geometry cfg) name 0 parts).length +
      k]? = (exitProg (geometry cfg) name (exitsOf 0 parts))[k]? := by
  show (fnDirs cfg name parts)[(headDirs cfg name).length +
    (bodyDirs (geometry cfg) name 0 parts).length + k]? = _
  rw [fnDirs, List.getElem?_append_right (by omega), Nat.add_assoc, Nat.add_sub_cancel_left,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem bodyDirs_part {A B : List FnPart} {q : FnPart} {f : Fragment}
    (hq : partFrag? q = some f) {k : Nat} (hk : k < f.prog.length) :
    (bodyDirs (geometry cfg) name 0 (A ++ q :: B))[
      (bodyDirs (geometry cfg) name 0 A).length + k]? = f.prog[k]? := by
  rw [bodyDirs_append, bodyDirs_cons_some _ _ hq, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hk]

theorem bodyDirs_early {A B : List FnPart} {k : Nat}
    (hk : k < (exitProg (geometry cfg) name (exitsOf 0 A)).length) :
    (bodyDirs (geometry cfg) name 0 (A ++ .earlyReturn :: B))[
      (bodyDirs (geometry cfg) name 0 A).length + k]? =
        (exitProg (geometry cfg) name (exitsOf 0 A))[k]? := by
  rw [bodyDirs_append, bodyDirs, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hk]

/-- **The function's directive at a part's position** is the part's. -/
theorem fnDirs_part {A B : List FnPart} {q : FnPart} {f : Fragment}
    (he : parts = A ++ q :: B) (hq : partFrag? q = some f) {k : Nat} (hk : k < f.prog.length) :
    (fnDirs cfg name parts)[partStart cfg name A + k]? = f.prog[k]? := by
  have hl : (bodyDirs (geometry cfg) name 0 A).length + k <
      (bodyDirs (geometry cfg) name 0 parts).length := by
    rw [he, bodyDirs_append, bodyDirs_cons_some _ _ hq]; simp; omega
  rw [partStart, Nat.add_assoc, fnDirs_body hl, he, bodyDirs_part hq hk]

/-- **A directive of the body's region** is a part's, or one of an exit's canary check. -/
theorem reg_cases {i : Nat} (hr : Reg cfg name parts i) {d : Directive}
    (hd : (fnDirs cfg name parts)[i]? = some d) :
    (∃ A q B f k, parts = A ++ q :: B ∧ partFrag? q = some f ∧ i = partStart cfg name A + k ∧
      f.prog[k]? = some d) ∨ ∃ n, d ∈ checkProg (geometry cfg) name n := by
  obtain ⟨hs, hb⟩ := hr
  have hbs : bodyStart cfg name = (headDirs cfg name).length := rfl
  obtain ⟨j, rfl⟩ : ∃ j, i = bodyStart cfg name + j := ⟨i - bodyStart cfg name, by omega⟩
  rw [Nat.add_sub_cancel_left] at hb
  rcases hb with ⟨A, q, B, f, he, hq, h1, h2⟩ | ⟨A, B, he, h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨k, rfl⟩ : ∃ k, j = (bodyDirs (geometry cfg) name 0 A).length + k :=
      ⟨j - (bodyDirs (geometry cfg) name 0 A).length, by omega⟩
    refine .inl ⟨A, q, B, f, k, he, hq, by rw [partStart, Nat.add_assoc], ?_⟩
    rw [← hd, ← Nat.add_assoc, ← partStart, fnDirs_part he hq (by omega)]
  · obtain ⟨k, rfl⟩ : ∃ k, j = (bodyDirs (geometry cfg) name 0 A).length + k :=
      ⟨j - (bodyDirs (geometry cfg) name 0 A).length, by omega⟩
    have hk : k < (exitProg (geometry cfg) name (exitsOf 0 A)).length := by
      rw [exitProg_eq, List.length_append]; omega
    have hl : (bodyDirs (geometry cfg) name 0 A).length + k <
        (bodyDirs (geometry cfg) name 0 parts).length := by
      rw [he, bodyDirs_append, bodyDirs]; simp only [List.length_append]; omega
    rw [fnDirs_body hl, he, bodyDirs_early hk, exitProg_eq,
      List.getElem?_append_left (by omega)] at hd
    exact .inr ⟨_, List.mem_of_getElem? hd⟩
  · obtain ⟨k, rfl⟩ : ∃ k, j = (bodyDirs (geometry cfg) name 0 parts).length + k :=
      ⟨j - (bodyDirs (geometry cfg) name 0 parts).length, by omega⟩
    rw [← Nat.add_assoc, fnDirs_exit, exitProg_eq, List.getElem?_append_left (by omega)] at hd
    exact .inr ⟨_, List.mem_of_getElem? hd⟩

end

/-! ## The body predicate -/

section
variable (cfg : FrameConfig) (name : String) (parts : List FnPart)

/-- **The body predicate** of a function `Frame.functionWith` emits with `pacRet`, for the check's
context `cx`: the premise of milestone 21's completeness claim on the user's code (see the module
documentation). At each instruction of a code or dispatch part, in the function's directives
`fnDirs`:
* `ins`: `PacBodyAt` at every state of the body's typing before it (`Reach`): no signing or
  authentication, no write of `x29`, `x30` written only by a call, its stores missing the
  record's `x30` cell;
* `adrp`: an `adrp` is completed by the next directive (`Pac.adrpPaired`);
* `refs`: its operands are references the check accepts (`Pac.itemRefsOk`);
* `dispatch`: a `br` of a dispatch part that the typing reaches ends the dispatch of a declared
  bounds-checked table (`Pac.dispatchCases` is not empty), and every case it may go to is one of
  the part's declared targets;

and `labels`: no label the parts define is a callable entry or names a symbol with no callable
binding (no `adr` of a body label, no symbol at one). -/
structure PacBody (cx : Ctx) : Prop where
  ins : ∀ A q B f, parts = A ++ q :: B → UserPart q f → ∀ (i : Nat) (x : Instr),
    f.prog[i]? = some (.instr x) →
      ∀ σ, Reach cfg name parts cx (.inl (partStart cfg name A + i)) σ →
        PacBodyAt (geometry cfg) σ x
  adrp : ∀ A q B f, parts = A ++ q :: B → UserPart q f → ∀ (i : Nat) (x : Instr),
    f.prog[i]? = some (.instr x) →
      adrpPaired (fnDirs cfg name parts).toArray (partStart cfg name A + i) x = true
  refs : ∀ A q B f, parts = A ++ q :: B → UserPart q f → ∀ (i : Nat) (x : Instr),
    f.prog[i]? = some (Kraken.Directive.instr x) →
      itemRefsOk cx.code (.kraken (Kraken.Directive.instr x)) = true
  dispatch : ∀ A f ts B, parts = A ++ .dispatch f ts :: B → ∀ (i : Nat) (x : Instr),
    f.prog[i]? = some (.instr x) → FnPart.isBr x = true →
      (∃ σ, Reach cfg name parts cx (.inl (partStart cfg name A + i)) σ) →
      dispatchCases cx (fnDirs cfg name parts).toArray (partStart cfg name A + i) ≠ [] ∧
        ∀ c ∈ dispatchCases cx (fnDirs cfg name parts).toArray (partStart cfg name A + i), c ∈ ts
  labels : ∀ q ∈ parts, ∀ l ∈ q.labels ++ q.dynLabels,
    cx.entry l = false ∧ cx.uncallable l = false

end

/-- **A function `Frame.functionWith` emits with `pacRet`**, whose body meets the body predicate
in the check's context `cx`. -/
def GeneratedPac (cx : Ctx) (items : List Item) : Prop :=
  ∃ cfg name parts opts, cfg.pacRet.isSome = true ∧
    functionWith cfg name parts opts = .ok items ∧ PacBody cfg name parts cx

/-! ## The body's typing holds body states -/

section
variable {cfg : FrameConfig} {name : String} {parts : List FnPart}

/-- An exit's canary check is the frame's code. -/
theorem check_keep {n : Nat} {x : Instr}
    (hx : Kraken.Directive.instr x ∈ checkProg (geometry cfg) name n) {σ : St}
    (hb : Body (geometry cfg) σ) : Body (geometry cfg) (next σ x) := by
  unfold checkProg Geometry.canaryCheck at hx
  split at hx
  · rename_i o ho
    have hp : cfg.stackProtector = true := by
      rw [geometry_canaryOff] at ho; split at ho
      · assumption
      · cases ho
    exact ((check_in (by rw [geometry_record]; exact cfg.protector_record hp) x hx).1.keep σ hb)
  · cases hx

theorem check_notSub {n : Nat} : subsp1 ∉ checkProg (geometry cfg) name n := by
  unfold checkProg Geometry.canaryCheck
  split
  · exact notSub_mem (canaryCheckProg_notSub _ _)
  · exact List.not_mem_nil

theorem part_keep {q : FnPart} {f : Fragment} (hq : partFrag? q = some f) {x : Instr}
    (hx : Kraken.Directive.instr x ∈ f.prog)
    (hn : q.problem? (FnPart.Ctx.of cfg name parts) = none) {σ : St}
    (hu : UserPart q f → PacBodyAt (geometry cfg) σ x) (hb : Body (geometry cfg) σ) :
    Body (geometry cfg) (next σ x) := by
  cases q with
  | code f₀ =>
    cases hq
    simp only [FnPart.problem?, Option.or_eq_none_iff, List.findSome?_eq_none_iff] at hn
    exact codeIns (hn.1 _ hx) rfl hb (hu (.inl rfl)).ok
  | dispatch f₀ ts =>
    cases hq
    simp only [FnPart.problem?] at hn
    split at hn
    · cases hn
    simp only [Option.or_eq_none_iff, List.findSome?_eq_none_iff] at hn
    exact codeIns (hn.2.1 _ hx) rfl hb (hu (.inr ⟨ts, rfl⟩)).ok
  | earlyReturn => cases hq
  | _ =>
    exact ((dynPart_in hn hq (fun _ h => by cases h) (fun _ _ h => by cases h)).2 x hx).1.keep σ hb

theorem part_counted {q : FnPart} {f : Fragment} (hq : partFrag? q = some f)
    (hx : subsp1 ∈ f.prog) (hn : q.problem? (FnPart.Ctx.of cfg name parts) = none) {σ : St}
    (hb : Body (geometry cfg) σ) : Body (geometry cfg) (counted σ) := by
  have hsp : ∀ {br}, FnPart.directiveProblem (FnPart.Ctx.of cfg name parts) br subsp1 ≠ none :=
    fun h => by
      have := (problem_instr h).2.1
      simp [Writes.ofInstr, Frame.spReg, Writes.ofOp, Writes.ofSp] at this
  cases q with
  | code f₀ =>
    cases hq
    simp only [FnPart.problem?, Option.or_eq_none_iff, List.findSome?_eq_none_iff] at hn
    exact absurd (hn.1 _ hx) hsp
  | dispatch f₀ ts =>
    cases hq
    simp only [FnPart.problem?] at hn
    split at hn
    · cases hn
    simp only [Option.or_eq_none_iff, List.findSome?_eq_none_iff] at hn
    exact absurd (hn.2.1 _ hx) hsp
  | earlyReturn => cases hq
  | _ =>
    exact body_counted (by
      rw [geometry_dynamic]
      exact (dynPart_in hn hq (fun _ h => by cases h) (fun _ _ h => by cases h)).1) hb

/-- **The body's typing holds body states**, in a function whose parts pass `Frame.function`'s
checks (`Frame.functionWith_eq`) and whose body meets the body predicate. -/
theorem reach_fnBody {cx : Ctx}
    (hok : ∀ p ∈ parts, p.problem? (FnPart.Ctx.of cfg name parts) = none)
    (hpac : PacBody cfg name parts cx) {k : Pt} {σ : St} (h : Reach cfg name parts cx k σ) :
    Body (geometry cfg) σ := by
  refine reach_body (fun i x hr hx σ hσ hb => ?_) (fun i hr hx σ hb => ?_) h
  · rcases reg_cases hr hx with ⟨A, q, B, f, k, he, hq, rfl, hk⟩ | ⟨n, hn⟩
    · exact part_keep hq (List.mem_of_getElem? hk) (hok q (by rw [he]; simp))
        (fun hu => hpac.ins A q B f he hu k x hk σ hσ) hb
    · exact check_keep hn hb
  · rcases reg_cases hr hx with ⟨A, q, B, f, k, he, hq, rfl, hk⟩ | ⟨n, hn⟩
    · exact part_counted hq (List.mem_of_getElem? hk) (hok q (by rw [he]; simp)) hb
    · exact absurd hn check_notSub

end

end AArch64Asm.Pac.Gen
