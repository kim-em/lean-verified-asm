/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.PacForms

/-!
# The body's typing of a generated function

Milestone 21, step 21.10b. A generated function's directives (`fnDirs`, what
`Frame.functionWith` emits: `Gen.dirsOf_functionWith`) are its head (its label, the signing, the
prologue and the canary store), its body (`bodyDirs`: each part's code, and each early exit's
canary check, epilogue and return) and its final exit. The body's **region** (`Reg`) is the
parts' code and the exits' canary checks: where the states are the body's (`Body`).

The states the check computes there are typed by **the body's typing** (`BodyReach`): the least
family of states over the function's own directives that holds the body's start states at the
body's start (`Start`: body states with the prologue's actual stack depth and the return address
signed) and follows every transfer the check follows from the region, as the check classifies
the function's instructions (`Pac.kind` and `Pac.edgeLabels` on the function's directives, every
label counted as the function's). The typing does not depend on the rest of the section: placed
in it (`Placed`), the function's instructions have the kinds the section gives them, and their
edges in the section are among their edges in the function (`kind_placed`: probe loops, `br`
targets and dispatches are read within the function, after its first directive, a label).
Counting every label as the function's only adds flows, so the typing covers the section's
states. So each piece of the region is closed under the typing as its section places it, when
the edges its states take go to the region's labels (`piece_closed`, `Gen.Closed`), and the
typing holds body states when the region's instructions keep them (`reach_body`).
-/

@[expose] public section

open VerifiedAsm
open Kraken.AArch64

namespace AArch64Asm.Pac.Gen

open Frame BtiGen

/-! ## A function's directives -/

/-- The directives of items. -/
def dirsOf (items : List Item) : List Directive := (codeDirs items).toList

@[simp] theorem dirsOf_nil : dirsOf [] = [] := rfl
theorem dirsOf_append (a b : List Item) : dirsOf (a ++ b) = dirsOf a ++ dirsOf b := by
  simp [dirsOf, codeDirs, List.filterMap_append]
@[simp] theorem dirsOf_kraken (d : Directive) (r : List Item) :
    dirsOf (.kraken d :: r) = d :: dirsOf r := by
  simp [dirsOf, codeDirs]
@[simp] theorem dirsOf_cfi (c : CfiDirective) (r : List Item) :
    dirsOf (.cfi c :: r) = dirsOf r := by
  simp [dirsOf, codeDirs]

theorem dirsOf_notes {M : List Item} (h : ∀ it ∈ M, note it = true) : dirsOf M = [] := by
  induction M with
  | nil => rfl
  | cons it M ih =>
    have := h it List.mem_cons_self
    cases it <;> simp_all [note, dirsOf, codeDirs]

theorem dirsOf_itemsFrom (f : Fragment) :
    ∀ (ds : List Directive) (k : Nat), dirsOf (itemsFrom f ds k) = ds
  | [], k => dirsOf_notes (atItems_notes f k)
  | d :: ds, k => by
    rw [itemsFrom, dirsOf_append, dirsOf_notes (atItems_notes f k), dirsOf_kraken,
      dirsOf_itemsFrom f ds]
    rfl

@[simp] theorem dirsOf_items (f : Fragment) : dirsOf f.items = f.prog := by
  rw [items_eq]; exact dirsOf_itemsFrom f f.prog 0

/-- The canary check of the `n`-th exit (nothing without a stack protector). -/
def checkProg (g : Geometry) (name : String) (n : Nat) : List Directive :=
  (g.canaryCheck (okLabel name n)).prog

/-- The code of the `n`-th exit: its canary check, the epilogue and the return. -/
def exitProg (g : Geometry) (name : String) (n : Nat) : List Directive :=
  (g.exitFrag (okLabel name n) false).prog

theorem exitFrag_prog' (g : Geometry) (name : String) (n : Nat) (last : Bool) :
    (g.exitFrag (okLabel name n) last).prog =
      checkProg g name n ++ (g.leaveProg ++ retProg g.pacRet) := by
  show (g.canaryCheck _).prog ++ (g.epilogueFrag last).prog = _
  rw [Geometry.epilogueFrag_prog]; rfl

theorem exitProg_eq (g : Geometry) (name : String) (n : Nat) :
    exitProg g name n = checkProg g name n ++ (g.leaveProg ++ retProg g.pacRet) :=
  exitFrag_prog' g name n false

/-- The body's directives, its early exits numbered from `n`: each part's code, and each early
exit's (`Frame.bodyItems`). -/
def bodyDirs (g : Geometry) (name : String) : Nat → List FnPart → List Directive
  | _, [] => []
  | n, .code f :: ps | n, .dispatch f _ :: ps | n, .dynAlloc _ _ _ _ f :: ps
  | n, .alloca _ _ _ _ f :: ps | n, .mark _ f :: ps | n, .release _ _ f :: ps =>
    f.prog ++ bodyDirs g name n ps
  | n, .earlyReturn :: ps => exitProg g name n ++ bodyDirs g name (n + 1) ps

/-- The number of the final exit: `n` and the early exits. -/
def exitsOf : Nat → List FnPart → Nat
  | n, [] => n
  | n, .earlyReturn :: ps => exitsOf (n + 1) ps
  | n, _ :: ps => exitsOf n ps

theorem bodyItems_fold (g : Geometry) (name : String) :
    ∀ (ps : List FnPart) (acc : Array Item) (n : Nat),
      dirsOf (ps.foldl (bodyStep g name) (acc, n)).1.toList =
          dirsOf acc.toList ++ bodyDirs g name n ps ∧
        (ps.foldl (bodyStep g name) (acc, n)).2 = exitsOf n ps
  | [], acc, n => by simp [bodyDirs, exitsOf]
  | p :: ps, acc, n => by
    rw [List.foldl_cons]
    cases p <;> simp only [bodyStep] <;>
      refine ⟨?_, (bodyItems_fold g name ps _ _).2⟩ <;>
      rw [(bodyItems_fold g name ps _ _).1, foldl_push_toList, dirsOf_append, dirsOf_items,
        List.append_assoc] <;> rfl


theorem bodyDirs_cons_some (g : Geometry) (name : String) {p : FnPart} {f : Fragment}
    (h : partFrag? p = some f) (n : Nat) (ps : List FnPart) :
    bodyDirs g name n (p :: ps) = f.prog ++ bodyDirs g name n ps := by
  cases p <;> simp_all [partFrag?, bodyDirs]

theorem exitsOf_cons_some {p : FnPart} {f : Fragment} (h : partFrag? p = some f) (n : Nat)
    (ps : List FnPart) : exitsOf n (p :: ps) = exitsOf n ps := by
  cases p <;> simp_all [partFrag?, exitsOf]

theorem partFrag_none {p : FnPart} (h : partFrag? p = none) : p = .earlyReturn := by
  cases p <;> simp_all [partFrag?]

theorem partFrag_some_of {p : FnPart} (h : p ≠ .earlyReturn) : ∃ f, partFrag? p = some f := by
  cases p <;> simp_all [partFrag?]

theorem bodyDirs_append (g : Geometry) (name : String) :
    ∀ (n : Nat) (A B : List FnPart),
      bodyDirs g name n (A ++ B) = bodyDirs g name n A ++ bodyDirs g name (exitsOf n A) B
  | n, [], B => rfl
  | n, p :: A, B => by
    cases h : partFrag? p with
    | some f =>
      rw [List.cons_append, bodyDirs_cons_some g name h, bodyDirs_cons_some g name h,
        exitsOf_cons_some h, bodyDirs_append g name n A B, List.append_assoc]
    | none =>
      obtain rfl := partFrag_none h
      simp only [List.cons_append, bodyDirs, exitsOf, bodyDirs_append g name (n + 1) A B,
        List.append_assoc]

theorem exitsOf_append : ∀ (n : Nat) (A B : List FnPart),
    exitsOf n (A ++ B) = exitsOf (exitsOf n A) B
  | n, [], B => rfl
  | n, p :: A, B => by
    cases h : partFrag? p with
    | some f =>
      rw [List.cons_append, exitsOf_cons_some h, exitsOf_cons_some h, exitsOf_append n A B]
    | none =>
      obtain rfl := partFrag_none h
      simp only [List.cons_append, exitsOf, exitsOf_append (n + 1) A B]

section
variable (cfg : FrameConfig) (name : String)

/-- The function's directives before its body: its label, the signing, the prologue and the
canary store. -/
def headDirs : List Directive :=
  .label name :: (signProg cfg.pacRet ++ ((geometry cfg).enterProg (probeLabel name) ++
    (geometry cfg).canaryStore.prog))

/-- **The function's directives** (`Frame.functionWith`'s, `dirsOf_functionWith`): the head,
the body and the final exit. -/
def fnDirs (parts : List FnPart) : List Directive :=
  headDirs cfg name ++ (bodyDirs (geometry cfg) name 0 parts ++
    exitProg (geometry cfg) name (exitsOf 0 parts))

/-- The body's start in the function's directives. -/
abbrev bodyStart : Nat := (headDirs cfg name).length

/-- **The body's region**, at `j` from the body's start: a part's code, or an exit's canary
check (the epilogues and returns are not in it). -/
def InBody (parts : List FnPart) (j : Nat) : Prop :=
  (∃ A p B f, parts = A ++ p :: B ∧ partFrag? p = some f ∧
    (bodyDirs (geometry cfg) name 0 A).length ≤ j ∧
    j < (bodyDirs (geometry cfg) name 0 A).length + f.prog.length) ∨
  (∃ A B, parts = A ++ .earlyReturn :: B ∧ (bodyDirs (geometry cfg) name 0 A).length ≤ j ∧
    j < (bodyDirs (geometry cfg) name 0 A).length +
      (checkProg (geometry cfg) name (exitsOf 0 A)).length) ∨
  ((bodyDirs (geometry cfg) name 0 parts).length ≤ j ∧
    j < (bodyDirs (geometry cfg) name 0 parts).length +
      (checkProg (geometry cfg) name (exitsOf 0 parts)).length)

/-- **The region** in the function's directives. -/
def Reg (parts : List FnPart) (i : Nat) : Prop :=
  bodyStart cfg name ≤ i ∧ InBody cfg name parts (i - bodyStart cfg name)

end

/-! ## The check's transfers, in the function and in the section -/

theorem kind_cls {cx : Ctx} {h h' : Kraken.Label → Bool} {ds ds' : Array Directive} {j j' : Nat}
    (hl : ∀ l, loopAt ds j l = loopAt ds' j' l) (x : Instr) :
    ((kind cx h ds j x).Falls ↔ (kind cx h' ds' j' x).Falls) ∧
      (kind cx h ds j x = .loop ↔ kind cx h' ds' j' x = .loop) := by
  rcases x with ⟨w, op⟩
  cases op <;> simp only [kind, hl] <;> (repeat' split) <;> simp_all [Kind.Falls]

theorem dest_true {cx : Ctx} {h : Kraken.Label → Bool} {c : ConstExpr} {l : Kraken.Label}
    (hd : dest cx h c = .edge l) : dest cx (fun _ => true) c = .edge l := by
  cases c with
  | label l' =>
    simp only [dest] at hd ⊢
    split at hd
    · cases hd
    rename_i h1
    split at hd
    · cases hd
    rename_i h2
    simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true]
    split at hd
    · exact hd
    · split at hd <;> cases hd
  | _ => simp [dest] at hd

/-- The labels of a kind's edges. -/
def kEdges (cx : Ctx) (h : Kraken.Label → Bool) : Kind → List Kraken.Label
  | .jump (.edge l) | .cond (.edge l) => [l]
  | .dispatch cs => cs.filterMap fun c => match dest cx h (.label c) with
    | .edge l => some l
    | _ => none
  | _ => []

theorem edgeLabels_kEdges (cx : Ctx) (h : Kraken.Label → Bool) (ds : Array Directive) (j : Nat)
    (x : Instr) : edgeLabels cx h ds j x = kEdges cx h (kind cx h ds j x) := by
  simp only [edgeLabels, edgeFlows]
  generalize kind cx h ds j x = k
  rcases k with _ | _ | _ | _ | _ | d | d | _ | cs | _ <;> try rfl
  · cases d <;> rfl
  · cases d <;> rfl
  · simp only [kEdges, List.map_filterMap]
    congr 1; funext c; split <;> simp_all

theorem kEdges_jump {cx : Ctx} {h : Kraken.Label → Bool} {t : ConstExpr} {l : Kraken.Label}
    (hm : l ∈ kEdges cx h (.jump (dest cx h t))) :
    l ∈ kEdges cx (fun _ => true) (.jump (dest cx (fun _ => true) t)) := by
  cases hd : dest cx h t with
  | edge l' => rw [hd] at hm; rw [dest_true hd]; exact hm
  | _ => rw [hd] at hm; cases hm

theorem kEdges_cond {cx : Ctx} {h : Kraken.Label → Bool} {t : ConstExpr} {l : Kraken.Label}
    (hm : l ∈ kEdges cx h (.cond (dest cx h t))) :
    l ∈ kEdges cx (fun _ => true) (.cond (dest cx (fun _ => true) t)) := by
  cases hd : dest cx h t with
  | edge l' => rw [hd] at hm; rw [dest_true hd]; exact hm
  | _ => rw [hd] at hm; cases hm

theorem kEdges_dispatch {cx : Ctx} {h : Kraken.Label → Bool} {cs : List Kraken.Label}
    {l : Kraken.Label} (hm : l ∈ kEdges cx h (.dispatch cs)) :
    l ∈ kEdges cx (fun _ => true) (.dispatch cs) := by
  simp only [kEdges, List.mem_filterMap] at hm ⊢
  obtain ⟨c, hc, he⟩ := hm
  refine ⟨c, hc, ?_⟩
  split at he
  · rename_i hd; rw [dest_true hd]; exact he
  · cases he

/-- **The section's edges from an instruction are the function's**, counting every label as
the function's, where the probe loops, dispatches and `br` targets agree. -/
theorem edgeLabels_true {cx : Ctx} {h : Kraken.Label → Bool} {ds ds' : Array Directive}
    {j j' : Nat} (hl : ∀ l, loopAt ds j l = loopAt ds' j' l)
    (hdc : dispatchCases cx ds j = dispatchCases cx ds' j')
    (hbt : ∀ r, brTarget ds j r = brTarget ds' j' r) (x : Instr) {l : Kraken.Label}
    (hm : l ∈ edgeLabels cx h ds j x) : l ∈ edgeLabels cx (fun _ => true) ds' j' x := by
  rw [edgeLabels_kEdges] at hm ⊢
  cases hb : isBranchy x
  · rw [kind_plain hb] at hm; cases hm
  rcases x with ⟨w, op⟩
  cases op <;> simp only [isBranchy, Bool.false_eq_true] at hb
  case BR t =>
    simp only [kind, hdc, hbt] at hm ⊢
    split at hm
    · split at hm
      · split at hm
        · exact kEdges_jump hm
        · cases hm
      · cases hm
    · exact kEdges_dispatch hm
  case CBNZ r t =>
    cases w
    · exact kEdges_cond hm
    · revert hm
      cases r with
      | label l' =>
        intro hm
        simp only [kind, hl] at hm ⊢
        split
        · rename_i hc; simp only [hc, ↓reduceIte] at hm; cases hm
        · rename_i hc; simp only [hc, Bool.false_eq_true, ↓reduceIte] at hm
          exact kEdges_cond hm
      | _ => exact kEdges_cond
  case BL t =>
    simp only [kind] at hm
    split at hm
    · split at hm <;> cases hm
    · cases hm
  all_goals first
    | exact kEdges_jump hm
    | exact kEdges_cond hm
    | (simp only [kind, kEdges] at hm; cases hm)

/-! ## A function placed in its section -/

theorem placed_get {ds : Array Directive} {fo : Nat} {F : List Directive} (hF : Placed ds fo F)
    {k : Nat} (hk : k < F.length) : ds[fo + k]? = F[k]? := by
  rw [hF k hk, List.getElem?_eq_getElem hk]

theorem placed_size {ds : Array Directive} {fo : Nat} {F : List Directive} (hF : Placed ds fo F)
    (hne : F ≠ []) : fo + F.length ≤ ds.size := by
  rcases F with _ | ⟨d, F⟩
  · exact absurd rfl hne
  · have := hF F.length (by simp)
    have := (Array.getElem?_eq_some_iff.mp this).1
    simp; omega

theorem extract_placed {ds : Array Directive} {fo : Nat} {F : List Directive}
    (hF : Placed ds fo F) {a b : Nat} (hab : a ≤ b) (hb : b ≤ F.length) (hne : F ≠ []) :
    ds.extract (fo + a) (fo + b) = F.toArray.extract a b := by
  have hs := placed_size hF hne
  apply Array.ext_getElem?
  intro k
  rw [Array.getElem?_extract, Array.getElem?_extract,
    show min (fo + b) ds.size = fo + b by omega,
    show min b F.toArray.size = b by simp; omega, show fo + b - (fo + a) = b - a by omega]
  split
  · rw [show fo + a + k = fo + (a + k) by omega, placed_get hF (by omega), List.getElem?_toArray]
  · rfl

/-- **The probe loops a section sees in a function are the function's**, at a directive after
its first (a label). -/
theorem loopAt_placed {ds : Array Directive} {fo : Nat} {F : List Directive}
    (hF : Placed ds fo F) {l₀ : Kraken.Label} (h0 : F[0]? = some (.label l₀)) {j : Nat}
    (hj1 : 1 ≤ j) (hj : j < F.length) (l : Kraken.Label) :
    loopAt ds (fo + j) l = loopAt F.toArray j l := by
  have hg : ∀ k, k ≤ j → ds[fo + j - k]? = F.toArray[j - k]? := fun k hk => by
    rw [show fo + j - k = fo + (j - k) by omega, placed_get hF (by omega), List.getElem?_toArray]
  by_cases h4 : 4 ≤ j
  · simp only [loopAt, show 4 ≤ fo + j by omega, h4, decide_true, Bool.true_and,
      hg 4 h4, hg 3 (by omega), hg 2 (by omega), hg 1 (by omega)]
  · have hF4 : loopAt F.toArray j l = false := by simp [loopAt, h4]
    rw [hF4]
    have h0' : ds[fo]? = some (.label l₀) := by
      have := placed_get hF (k := 0) (by omega); rw [Nat.add_zero] at this; rw [this, h0]
    simp only [loopAt, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl
    · right; rw [show fo + 1 - 1 = fo by omega, h0']; simp [Frame.subImm, Emit.ins]
    · left; right; rw [show fo + 2 - 2 = fo by omega, h0']; simp [Frame.probeInstr, Emit.ins]
    · left; left; right; rw [show fo + 3 - 3 = fo by omega, h0']; simp [Frame.subImm, Emit.ins]

/-- A `br`'s target, where a section sees it in a function: the function's. -/
theorem brTarget_placed {ds : Array Directive} {fo : Nat} {F : List Directive}
    (hF : Placed ds fo F) {l₀ : Kraken.Label} (h0 : F[0]? = some (.label l₀)) {j : Nat}
    (hj1 : 1 ≤ j) (hj : j < F.length) (r : XReg) :
    brTarget ds (fo + j) r = brTarget F.toArray j r := by
  have hg1 : ds[fo + j - 1]? = F.toArray[j - 1]? := by
    rw [show fo + j - 1 = fo + (j - 1) by omega, placed_get hF (by omega), List.getElem?_toArray]
  by_cases h2 : 2 ≤ j
  · have hg2 : ds[fo + j - 2]? = F.toArray[j - 2]? := by
      rw [show fo + j - 2 = fo + (j - 2) by omega, placed_get hF (by omega),
        List.getElem?_toArray]
    simp only [brTarget, hg1, hg2, show 1 ≤ fo + j by omega, hj1, show 2 ≤ fo + j by omega, h2]
  · obtain rfl : j = 1 := by omega
    have e : F.toArray[1 - 1]? = some (.label l₀) := by simpa using h0
    simp only [brTarget, hg1, e]

/-- A dispatch is instructions. -/
theorem dispatch_noLabel (d : JumpTableDecl) (l : Kraken.Label) :
    Kraken.Directive.label l ∉ d.dispatch := by
  rw [dispatch_tail]
  simp only [dispatchPre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨?_, by simp, by simp, by simp [Jump.loadEntry, Emit.ins],
    by simp [Jump.addBase, Emit.ins],
    by simp [Jump.brDir, Emit.ins]⟩
  split
  · simp only [Jump.checkCode, Jump.bound, List.mem_append, List.mem_singleton, not_or]
    split
    · simp [Jump.cmpImm, Jump.bhs, Emit.ins]
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨⟨movInto_label, by simp [Jump.cmpReg, Emit.ins]⟩, by simp [Jump.bhs, Emit.ins]⟩
  · simp

/-- Directives without a label end at a directive of a function, as a section sees it, only
within the function, after its first directive (a label). -/
theorem endsWith_placed {ds : Array Directive} {fo : Nat} {F : List Directive}
    (hF : Placed ds fo F) {l₀ : Kraken.Label} (h0 : F[0]? = some (.label l₀)) {j : Nat}
    (hj : j < F.length) {c : List Directive} (hc : ∀ l, Kraken.Directive.label l ∉ c) :
    endsWith ds (fo + j) c = endsWith F.toArray j c := by
  have hne : F ≠ [] := by rintro rfl; cases h0
  have hsz := placed_size hF hne
  by_cases hl : c.length ≤ j + 1
  · simp only [endsWith, hl, show c.length ≤ fo + j + 1 by omega, decide_true, Bool.true_and]
    rw [show fo + j + 1 - c.length = fo + (j + 1 - c.length) by omega,
      show fo + j + 1 = fo + (j + 1) by omega, extract_placed hF (by omega) (by omega) hne]
  · have hF' : endsWith F.toArray j c = false := by simp [endsWith, hl]
    rw [hF']
    simp only [endsWith, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hl' : c.length ≤ fo + j + 1
    · right
      intro h
      have := congrArg (·[c.length - (j + 1)]?) h
      rw [Array.getElem?_extract, show min (fo + j + 1) ds.size = fo + j + 1 by omega] at this
      simp only [show c.length - (j + 1) < fo + j + 1 - (fo + j + 1 - c.length) by omega,
        ↓reduceIte] at this
      rw [show fo + j + 1 - c.length + (c.length - (j + 1)) = fo + 0 by omega,
        placed_get hF (by omega), h0, List.getElem?_toArray] at this
      exact hc l₀ (List.mem_of_getElem? this.symm)
    · left; exact hl'

theorem dispatchCases_placed {cx : Ctx} {ds : Array Directive} {fo : Nat} {F : List Directive}
    (hF : Placed ds fo F) {l₀ : Kraken.Label} (h0 : F[0]? = some (.label l₀)) {j : Nat}
    (hj : j < F.length) : dispatchCases cx ds (fo + j) = dispatchCases cx F.toArray j := by
  simp only [dispatchCases, endsWith_placed hF h0 hj (dispatch_noLabel _)]

/-- **The check's transfers from a function's instruction**, as its section sees it and as the
function does (every label counted as its own): the same kinds, and the section's edges among
the function's. -/
theorem kind_placed {cx : Ctx} {h : Kraken.Label → Bool} {ds : Array Directive} {fo : Nat}
    {F : List Directive} (hF : Placed ds fo F) {l₀ : Kraken.Label}
    (h0 : F[0]? = some (.label l₀)) {j : Nat} (hj1 : 1 ≤ j) (hj : j < F.length) (x : Instr) :
    ((kind cx h ds (fo + j) x).Falls ↔ (kind cx (fun _ => true) F.toArray j x).Falls) ∧
      (kind cx h ds (fo + j) x = .loop ↔ kind cx (fun _ => true) F.toArray j x = .loop) ∧
      ∀ l ∈ edgeLabels cx h ds (fo + j) x, l ∈ edgeLabels cx (fun _ => true) F.toArray j x := by
  have hl := loopAt_placed hF h0 hj1 hj
  exact ⟨(kind_cls hl x).1, (kind_cls hl x).2, fun l hm =>
    edgeLabels_true hl (dispatchCases_placed hF h0 hj) (brTarget_placed hF h0 hj1 hj) x hm⟩

/-! ## The body's typing -/

/-- A point of a function: before its `i`-th directive, or at a label. -/
abbrev Pt := Nat ⊕ Kraken.Label

/-- The depth below `E` of `sp` at the body's start: `N`, unknown in a realigned frame. -/
def startSp (g : Geometry) : Option Int := if g.shape = .realigned then none else some (g.N : Int)

/-- **The body's states at its start**, after the prologue (and the canary store): body states
with `sp` at the prologue's actual depth (`startSp`, not the deeper ones `Body` allows in a
dynamic frame), and the return address signed. -/
structure Start (g : Geometry) (σ : St) : Prop where
  body : Body g σ
  sp : σ.sp = startSp g
  lr : σ.lr = .signed .A

/-- **The body's typing** (see the module documentation): the least family of states over the
function's directives `F` (`.inl i` before `F[i]`) and labels (`.inr l`) that holds the body's
start states (`Start`) at the body's start `s₀`, is closed under joins at labels, and follows
every transfer the check follows from the region `R`, as the function's own directives give it
(`Pac.kind` and `Pac.edgeFlows` on `F`, every label counted as `F`'s): to the next directive
(`Kind.Falls`), along each edge (`edgeLabels`), out of a probe loop through its exit
(`counted`, from the states three directives before), into a label from the directive before
and out of it, and past data. -/
inductive BodyReach (g : Geometry) (cx : Ctx) (F : List Directive) (R : Nat → Prop) (s₀ : Nat) :
    Pt → St → Prop where
  | start {σ : St} : Start g σ → BodyReach g cx F R s₀ (.inl s₀) σ
  | fall {i : Nat} {x : Instr} {σ : St} : R i → F[i]? = some (.instr x) →
      (kind cx (fun _ => true) F.toArray i x).Falls → BodyReach g cx F R s₀ (.inl i) σ →
      BodyReach g cx F R s₀ (.inl (i + 1)) (next σ x)
  | edge {i : Nat} {x : Instr} {l : Kraken.Label} {σ : St} : R i → F[i]? = some (.instr x) →
      l ∈ edgeLabels cx (fun _ => true) F.toArray i x → BodyReach g cx F R s₀ (.inl i) σ →
      BodyReach g cx F R s₀ (.inr l) (next σ x)
  | loop {i : Nat} {x : Instr} {σ : St} : R i → F[i]? = some (.instr x) →
      kind cx (fun _ => true) F.toArray i x = .loop → R (i - 3) →
      BodyReach g cx F R s₀ (.inl (i - 3)) σ → BodyReach g cx F R s₀ (.inl (i + 1)) (counted σ)
  | labIn {i : Nat} {l : Kraken.Label} {σ : St} : R i → F[i]? = some (.label l) →
      BodyReach g cx F R s₀ (.inl i) σ → BodyReach g cx F R s₀ (.inr l) σ
  | labOut {i : Nat} {l : Kraken.Label} {σ : St} : R i → F[i]? = some (.label l) →
      BodyReach g cx F R s₀ (.inr l) σ → BodyReach g cx F R s₀ (.inl (i + 1)) σ
  | data {i : Nat} {d : Directive} {σ : St} : R i → F[i]? = some d → (∀ x, d ≠ .instr x) →
      (∀ l, d ≠ .label l) → BodyReach g cx F R s₀ (.inl i) σ →
      BodyReach g cx F R s₀ (.inl (i + 1)) σ
  | join {l : Kraken.Label} {a b : St} : BodyReach g cx F R s₀ (.inr l) a →
      BodyReach g cx F R s₀ (.inr l) b → BodyReach g cx F R s₀ (.inr l) (a.join b)

section
variable {g : Geometry} {cx : Ctx} {F : List Directive} {R : Nat → Prop} {s₀ : Nat}

/-- **The body's typing holds body states**, when the region's instructions keep them from
its states, and its probe loops' exits keep them. -/
theorem reach_body
    (hkeep : ∀ i x, R i → F[i]? = some (.instr x) → ∀ σ,
      BodyReach g cx F R s₀ (.inl i) σ → Body g σ → Body g (next σ x))
    (hcnt : ∀ i, R i → F[i]? = some subsp1 → ∀ σ, Body g σ → Body g (counted σ)) :
    ∀ {k : Pt} {σ : St}, BodyReach g cx F R s₀ k σ → Body g σ := by
  intro k σ h
  induction h with
  | start hb => exact hb.body
  | fall hr hx _ h ih => exact hkeep _ _ hr hx _ h ih
  | edge hr hx _ h ih => exact hkeep _ _ hr hx _ h ih
  | loop _ _ hk hr3 _ ih =>
    obtain ⟨-, l, -, hl⟩ := kind_loop' hk
    obtain ⟨-, -, h3⟩ := loopAt_spec hl
    rw [List.getElem?_toArray] at h3
    exact hcnt _ hr3 h3 _ ih
  | labIn _ _ _ ih => exact ih
  | labOut _ _ _ ih => exact ih
  | data _ _ _ _ _ ih => exact ih
  | join _ _ iha ihb => exact body_join (a := some _) (b := some _) iha ihb

theorem reach_join {l : Kraken.Label} (a b : Option St)
    (ha : Ok (BodyReach g cx F R s₀ (.inr l)) a) (hb : Ok (BodyReach g cx F R s₀ (.inr l)) b) :
    Ok (BodyReach g cx F R s₀ (.inr l)) (join a b) := by
  rcases a with _ | a
  · exact hb
  rcases b with _ | b
  · exact ha
  exact BodyReach.join ha hb

/-- A label the region defines. -/
def RegDef (F : List Directive) (R : Nat → Prop) (l : Kraken.Label) : Prop :=
  ∃ i, R i ∧ F[i]? = some (.label l)

/-- **A piece of the region is closed** under the body's typing, as the section places it: its
states before `D[i]` those of `F[o + i]`, its labels' those of the typing (the label typing `L`
is the typing's at the region's labels), and the states after it those after `F[o + D.length]`,
when its edges from the typing's states go to the region's labels (an instruction no state
reaches may branch anywhere). -/
theorem piece_closed {ds : Array Directive} {fo : Nat} (hF : Placed ds fo F)
    {l₀ : Kraken.Label} (h0 : F[0]? = some (.label l₀)) {D : List Directive} {o : Nat}
    (hD : ∀ k (h : k < D.length), F[o + k]? = some D[k]) (hR : ∀ k, k < D.length → R (o + k))
    {L : Kraken.Label → St → Prop}
    (hL : ∀ l σ, RegDef F R l → (L l σ ↔ BodyReach g cx F R s₀ (.inr l) σ))
    (hE : ∀ i x l, D[i]? = some (.instr x) →
      l ∈ edgeLabels cx (fun _ => true) F.toArray (o + i) x →
      (∃ σ, BodyReach g cx F R s₀ (.inl (o + i)) σ) → RegDef F R l)
    {Tn : St → Prop} (hTn : ∀ σ, BodyReach g cx F R s₀ (.inl (o + D.length)) σ → Tn σ) :
    Closed D (fun i => BodyReach g cx F R s₀ (.inl (o + i))) L Tn
      (fun i x => kind cx (hereOf ds) ds (fo + o + i) x)
      (fun i x => edgeLabels cx (hereOf ds) ds (fo + o + i) x) := by
  have hget : ∀ {i d}, D[i]? = some d → F[o + i]? = some d ∧ i < D.length := fun {i d} h => by
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨by rw [hD i hi, he], hi⟩
  have hafter : ∀ {i σ}, i < D.length → BodyReach g cx F R s₀ (.inl (o + i + 1)) σ →
      Seg.after ⟨D, fun i => BodyReach g cx F R s₀ (.inl (o + i))⟩ Tn (i + 1) σ := by
    intro i σ hi h
    simp only [Seg.after]
    split
    · exact h
    · rw [show o + i + 1 = o + D.length by omega] at h; exact hTn σ h
  have hpos : ∀ {i x}, D[i]? = some (.instr x) → 1 ≤ o + i := by
    intro i x h
    rcases Nat.eq_zero_or_pos (o + i) with he | he
    · have := (hget h).1; rw [he, h0] at this; cases this
    · exact he
  have hlen : ∀ {i d}, D[i]? = some d → o + i < F.length := fun {i d} h => by
    have := (hget h).1
    exact (List.getElem?_eq_some_iff.mp this).1
  have hkp : ∀ {i x}, D[i]? = some (.instr x) →
      ((kind cx (hereOf ds) ds (fo + o + i) x).Falls ↔
        (kind cx (fun _ => true) F.toArray (o + i) x).Falls) ∧
      (kind cx (hereOf ds) ds (fo + o + i) x = .loop ↔
        kind cx (fun _ => true) F.toArray (o + i) x = .loop) ∧
      ∀ l ∈ edgeLabels cx (hereOf ds) ds (fo + o + i) x,
        l ∈ edgeLabels cx (fun _ => true) F.toArray (o + i) x := fun {i x} h => by
    rw [Nat.add_assoc]; exact kind_placed hF h0 (hpos h) (hlen h) x
  refine ⟨fun i l h => ?_, fun i x h hf σ hσ => ?_, fun i x l h hl σ hσ => ?_,
    fun i x h hk h4 h3 σ hσ => ?_, fun i d h hx hl σ hσ => ?_⟩
  · obtain ⟨hF', hi⟩ := hget h
    have hd : RegDef F R l := ⟨_, hR i hi, hF'⟩
    exact ⟨fun σ hσ => (hL l σ hd).2 (.labIn (hR i hi) hF' hσ),
      fun σ hσ => hafter hi (.labOut (hR i hi) hF' ((hL l σ hd).1 hσ))⟩
  · obtain ⟨hF', hi⟩ := hget h
    exact hafter hi (.fall (hR i hi) hF' ((hkp h).1.1 hf) hσ)
  · obtain ⟨hF', hi⟩ := hget h
    have hl' := (hkp h).2.2 l hl
    exact (hL l _ (hE i x l h hl' ⟨σ, hσ⟩)).2 (.edge (hR i hi) hF' hl' hσ)
  · obtain ⟨hF', hi⟩ := hget h
    have e : o + (i - 3) = o + i - 3 := by omega
    simp only [e] at hσ
    have hr3 := hR (i - 3) (by omega)
    rw [e] at hr3
    exact hafter hi (.loop (hR i hi) hF' ((hkp h).2.1.1 hk) hr3 hσ)
  · obtain ⟨hF', hi⟩ := hget h
    exact hafter hi (.data (hR i hi) hF' hx hl hσ)
end

end AArch64Asm.Pac.Gen
