/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Program.Bti
public import AArch64Asm.Frame.Bti
public import AArch64Asm.Frame.Proof.Step
public import AArch64Asm.Frame.Proof.Dynamic
public import AArch64Asm.Frame.Proof.Protector

/-!
# Generated programs pass the BTI check: `btiIssues_functionWith`

Milestone 21, step 21.9. A program whose code sections are functions emitted by
`Frame.functionWith … { bti := true }` passes `Bti.btiIssues` (so it meets `Bti.BtiSpec`), given
what the emitter cannot see (`btiIssues_functionWith`'s premises): the bodies' dispatches are
declared bounds-checked tables (`PartsOk`), the cases are labels of the bodies followed by
`bti j`, and every escaping code label is a function's entry, with addend 0. For a program
`check` accepts, the cases' premises (each case defined in code, none with a reserved prefix) are
`check`'s, and `btiIssues_checked` drops them: what remains is the escaping labels' condition,
which is the user's.

The proof reads the emitted items as **blocks** (`Blocks`): each item is a marker, an instruction
other than `br`, or a label that, if a checked table's case, lands on a jump pad; or a whole
dispatch of a declared bounds-checked table, item for item, whose only `br` is its last
instruction (`dispatch_split`). The frame's own code (the signing, the prologue, the canary
store and check, the epilogues, the dynamic-area sequences) has no `br`, no data and only its
reserved labels (`dirOk`, by the code generators' definitions); a code part has neither, by
`FnPart.directiveProblem`.
-/

@[expose] public section

namespace AArch64Asm.Frame

open Kraken.AArch64 VerifiedAsm AArch64Asm.Bti

namespace BtiGen

/-! ## Directives without `br` or data -/

/-- A directive of generated code: an instruction other than `br`, or a label satisfying `L`. -/
def dirOk (L : Kraken.Label → Bool) : Directive → Bool
  | .instr i => !isBr i
  | .label l => L l
  | _ => false

theorem dirOk_mono {L L' : Kraken.Label → Bool} (h : ∀ l, L l = true → L' l = true)
    {p : Code} (hp : p.all (dirOk L) = true) : p.all (dirOk L') = true := by
  rw [List.all_eq_true] at hp ⊢
  intro d hd
  have := hp d hd
  cases d <;> simp only [dirOk] at this ⊢
  · exact this
  · exact h _ this
  all_goals exact this

section
variable {L : Kraken.Label → Bool} {a b : XReg} {n off : Nat} {i : Int} {hi : Bool}
  {idx : Option Index} {d src : RegOrSp .W64}

@[simp] theorem dirOk_stpSp : dirOk L (stpSp a b i idx) = true := rfl
@[simp] theorem dirOk_ldpSp : dirOk L (ldpSp a b i idx) = true := rfl
@[simp] theorem dirOk_strSp : dirOk L (strSp a off) = true := rfl
@[simp] theorem dirOk_ldrSp : dirOk L (ldrSp a off) = true := rfl
@[simp] theorem dirOk_subImm : dirOk L (subImm d src n hi) = true := rfl
@[simp] theorem dirOk_addImm : dirOk L (addImm d src n hi) = true := rfl
theorem dirOk_label (l : Kraken.Label) : dirOk L (.label l) = L l := rfl
end

variable {L : Kraken.Label → Bool}

theorem signProg_ok (p : Option PacRet) : (signProg p).all (dirOk L) = true := by
  rcases p with _ | _ | _ <;> rfl

theorem retProg_ok (p : Option PacRet) : (retProg p).all (dirOk L) = true := by
  rcases p with _ | _ | _ <;> rfl

theorem movInto_ok (r : XReg) (n : Nat) : (movInto r n).all (dirOk L) = true := by
  unfold movInto
  split
  · rfl
  · simp only [List.all_cons, List.all_map, Bool.and_eq_true]
    exact ⟨rfl, List.all_eq_true.mpr fun _ _ => rfl⟩

theorem subSp_ok (a : Adjust) : (subSp a).all (dirOk L) = true := by
  cases a <;> simp only [subSp, List.all_cons, List.all_nil, List.all_append, movInto_ok,
    dirOk_subImm, Bool.true_and, Bool.and_true]
  · split <;> rfl
  · rfl

theorem addSp_ok (a : Adjust) : (addSp a).all (dirOk L) = true := by
  cases a <;> simp only [addSp, List.all_cons, List.all_nil, List.all_append, movInto_ok,
    dirOk_addImm, Bool.true_and, Bool.and_true]
  · split <;> rfl
  · rfl

theorem stepProg_ok {lbl : Kraken.Label} (hl : L lbl = true) (st : Step) :
    (stepProg lbl st).all (dirOk L) = true := by
  cases st with
  | pushRecord n => rfl
  | popRecord n => rfl
  | down n => exact subSp_ok _
  | up n => exact addSp_ok _
  | setFp => rfl
  | fromFp => rfl
  | probe => rfl
  | probeLoop q =>
    simp only [stepProg, loopProg, List.all_append, movInto_ok, Bool.true_and, List.all_cons,
      List.all_nil, dirOk_subImm, Bool.and_true]
    exact Bool.and_eq_true_iff.mpr ⟨hl, rfl⟩
  | realign a k =>
    simp only [stepProg, realignProg, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true]
    refine Bool.and_eq_true_iff.mpr ⟨?_, rfl⟩
    cases a <;> simp only [List.all_cons, List.all_nil, List.all_append, movInto_ok,
      dirOk_subImm, Bool.true_and, Bool.and_true]
    · split <;> rfl
    · rfl

theorem flatMap_stepProg_ok {lbl : Kraken.Label} (hl : L lbl = true) (l : List Step) :
    (l.flatMap (stepProg lbl)).all (dirOk L) = true := by
  simp only [List.all_flatMap, List.all_eq_true]
  exact fun st _ => List.all_eq_true.mp (stepProg_ok hl st)

theorem storesProg_ok (depth : Nat) :
    ∀ (regs : List (XReg × Nat × List CfiDirective)), (storesProg depth regs).prog.all (dirOk L)
  | [] => rfl
  | [y] => by simp [storesProg_one]
  | y :: z :: rest => by
    rw [storesProg_cons₂, List.all_cons, storesProg_ok depth rest]
    rfl

theorem reloadsProg_ok (depth : Nat) :
    ∀ (regs : List (XReg × Nat × List CfiDirective)), (reloadsProg depth regs).prog.all (dirOk L)
  | [] => rfl
  | [y] => by simp [reloadsProg_one]
  | y :: z :: rest => by
    rw [reloadsProg_cons₂, List.all_append, reloadsProg_ok depth rest]
    rfl

namespace Geometry

variable (g : Geometry)

theorem enterProg_ok {lbl : Kraken.Label} (hl : L lbl = true) :
    (g.enterProg lbl).all (dirOk L) = true := by
  rw [Geometry.enterProg_eq]
  split <;> simp only [List.all_append, stepProg_ok hl, flatMap_stepProg_ok hl,
    Geometry.saveProg, Geometry.gpSaveProg] <;> rw [storesProg_ok, storesProg_ok] <;> rfl

theorem leaveProg_ok (hl : L defaultProbeLabel = true) : g.leaveProg.all (dirOk L) = true := by
  rcases List.eq_nil_or_concat g.epilogue with h | ⟨init, last, h⟩
  · rw [Geometry.leaveProg_eq_nil g h]; exact reloadsProg_ok _ _
  · rw [List.concat_eq_append] at h
    rw [Geometry.leaveProg_eq_snoc g h]
    simp only [List.all_append, stepProg_ok hl, flatMap_stepProg_ok hl, Geometry.reloadProg]
    rw [reloadsProg_ok]; rfl

theorem epilogueFrag_ok (hl : L defaultProbeLabel = true) (last : Bool) :
    (g.epilogueFrag last).prog.all (dirOk L) = true := by
  rw [Geometry.epilogueFrag_prog, List.all_append, leaveProg_ok g hl, retProg_ok]
  rfl

omit g in
theorem slotAddrProg_ok (sl : CanarySlot) : (slotAddrProg sl).all (dirOk L) = true := by
  cases sl with
  | sp co =>
    simp only [slotAddrProg, canaryAddrProg]
    split
    · rfl
    · simp only [List.all_append, movInto_ok, Bool.true_and]; rfl
  | fp => rfl

omit g in
theorem canaryStr_ok (sl : CanarySlot) : dirOk L (canaryStr sl) = true := by
  cases sl with
  | sp co => unfold canaryStr canaryMem; split <;> rfl
  | fp => rfl

omit g in
theorem canaryLdr_ok (sl : CanarySlot) : dirOk L (canaryLdr sl) = true := by
  cases sl with
  | sp co => unfold canaryLdr canaryMem; split <;> rfl
  | fp => rfl

theorem canaryStore_ok : g.canaryStore.prog.all (dirOk L) = true := by
  unfold Geometry.canaryStore
  split
  · simp only [canaryStoreProg, guardAddrProg, Emit.gotLoad, List.all_append, slotAddrProg_ok,
      List.all_cons, List.all_nil, canaryStr_ok, Bool.and_true]
    rfl
  · rfl

theorem canaryCheck_ok {ok : Kraken.Label} (hl : L ok = true) :
    (g.canaryCheck ok).prog.all (dirOk L) = true := by
  unfold Geometry.canaryCheck
  split
  · simp only [canaryCheckProg, canaryCmpProg, guardAddrProg, Emit.gotLoad, List.all_append,
      slotAddrProg_ok, List.all_cons, List.all_nil, canaryLdr_ok, dirOk_label, hl, Bool.true_and,
      Bool.and_true]
    rfl
  · rfl

theorem exitFrag_ok {ok : Kraken.Label} (hl : L ok = true) (hp : L defaultProbeLabel = true)
    (last : Bool) : (g.exitFrag ok last).prog.all (dirOk L) = true := by
  show ((g.canaryCheck ok).prog ++ (g.epilogueFrag last).prog).all (dirOk L) = true
  rw [List.all_append, canaryCheck_ok g hl, epilogueFrag_ok g hp]
  rfl

end Geometry

/-! ### The dynamic area's code -/

theorem prep_ok (size : DynSize) : size.prep.all (dirOk L) = true := by
  cases size
  · rfl
  · exact movInto_ok _ _

theorem subsOut_ok (O : Nat) : (subsOut O).all (dirOk L) = true := by
  unfold subsOut
  split
  · rfl
  · rw [List.all_append, movInto_ok]; rfl

theorem dynResult_ok (O : Nat) (dst : XReg) : (dynResult O dst).all (dirOk L) = true := by
  unfold dynResult
  split
  · rfl
  · rw [List.all_append, movInto_ok]; rfl

theorem dynAllocProg_ok (size : DynSize) (k O : Nat) (lbl : String) (dst : XReg) :
    (dynAllocProg size k O lbl ++ dynResult O dst).all (dirOk fun _ => true) = true := by
  simp only [dynAllocProg, dynCheck, List.all_append, prep_ok, subsOut_ok, dynResult_ok,
    Bool.true_and, Bool.and_true]
  rfl

theorem markProg_ok (m : Nat) : (markProg m).all (dirOk fun _ => true) = true := by
  simp only [markProg, storeMark, fpBelowX17, List.all_cons, dirOk_addImm, Bool.true_and]
  split
  · rfl
  · simp only [List.all_append, movInto_ok, Bool.true_and]; rfl

theorem releaseProg_ok (m : Nat) (lbl : String) :
    (releaseProg m lbl).all (dirOk fun _ => true) = true := by
  simp only [releaseProg, loadMark, fpBelowX17, List.all_append]
  split
  · rfl
  · simp only [List.all_append, movInto_ok, Bool.true_and]; rfl

/-! ## A declared dispatch -/

/-- **A declared dispatch ends with its only `br`**: its other directives are instructions other
than `br` (`dirOk` refusing every label). -/
theorem dispatch_split (d : JumpTableDecl) :
    ∃ pre, d.dispatch = pre ++ [Jump.brDir d.regs.tmp] ∧ pre.all (dirOk fun _ => false) = true := by
  rcases d with ⟨base, cases, regs, dflt⟩
  unfold JumpTableDecl.dispatch Jump.code
  cases dflt with
  | none => exact ⟨Link.Seq.pageAddr base regs.tmp ++
      [Jump.loadEntry regs.idx regs.tmp, Jump.addBase regs.idx regs.tmp], by simp, rfl⟩
  | some dflt =>
    refine ⟨Jump.checkCode regs cases.length dflt ++ (Link.Seq.pageAddr base regs.tmp ++
      [Jump.loadEntry regs.idx regs.tmp, Jump.addBase regs.idx regs.tmp]), by simp, ?_⟩
    simp only [Jump.checkCode, Jump.bound, List.all_append]
    split
    · rfl
    · rw [List.all_append, movInto_ok]; rfl

theorem dispatch_instr {d : JumpTableDecl} {x : Directive} (hx : x ∈ d.dispatch) :
    ∃ i, x = .instr i := by
  obtain ⟨pre, he, hp⟩ := dispatch_split d
  rw [he, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · have := List.all_eq_true.mp hp x hx
    cases x <;> simp only [dirOk, Bool.false_eq_true] at this
    exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The `br` of a declared dispatch is its last directive. -/
theorem dispatch_br {d : JumpTableDecl} {j : Nat} {i : Instr}
    (hj : d.dispatch[j]? = some (.instr i)) (hb : isBr i = true) : j + 1 = d.dispatch.length := by
  obtain ⟨pre, he, hp⟩ := dispatch_split d
  rw [he] at hj ⊢
  rw [List.length_append, List.length_singleton]
  rcases Nat.lt_or_ge j pre.length with h | h
  · rw [List.getElem?_append_left h] at hj
    have := List.all_eq_true.mp hp _ (List.mem_of_getElem? hj)
    simp [dirOk, hb] at this
  · rw [List.getElem?_append_right h] at hj
    cases hk : j - pre.length with
    | zero => omega
    | succ k => rw [hk] at hj; simp at hj

/-! ## Landing -/

theorem landing_append {L : List Item} {x : Item} (B : List Item) (h : landing L = some x) :
    landing (L ++ B) = some x := by
  induction L with
  | nil => cases h
  | cons it L ih =>
    simp only [landing, List.cons_append] at h ⊢
    by_cases hm : marker it = true
    · simp only [hm, ↓reduceIte] at h ⊢; exact ih h
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h

theorem landsOn_append {P : Instr → Bool} {L : List Item} (B : List Item)
    (h : landsOn P L = true) : landsOn P (L ++ B) = true := by
  unfold landsOn at h ⊢
  split at h
  · rename_i i hi; rw [landing_append B hi]; exact h
  · cases h

/-- An item that is neither a directive nor anything that occupies bytes: CFI or a
TLS-descriptor call marker. -/
def note : Item → Bool
  | .cfi _ | .tlsdescCall _ => true
  | _ => false

theorem landing_notes {M : List Item} (B : List Item) (h : ∀ it ∈ M, note it = true) :
    landing (M ++ B) = landing B := by
  induction M with
  | nil => rfl
  | cons it M ih =>
    have hit := h it List.mem_cons_self
    have hm : marker it = true := by cases it <;> simp_all [note, marker]
    simp only [List.cons_append, landing, hm, ↓reduceIte]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

/-! ## Blocks -/

/-- **Items in blocks**: each item is a marker or a `dirOk` directive (no `br`, no data), and
when it is a label of a checked table's case, what follows lands on a jump pad; or a whole
declared bounds-checked dispatch, item for item. -/
inductive Blocks (t : Target) : List Item → Prop
  | nil : Blocks t []
  | item {it : Item} {rest : List Item} :
      (marker it = true ∨ ∃ d, it = .kraken d ∧ dirOk (fun _ => true) d = true) →
      (∀ c, it = .kraken (.label c) → c ∈ checkedCases t → landsOn isJumpPad rest = true) →
      Blocks t rest → Blocks t (it :: rest)
  | window {d : JumpTableDecl} {rest : List Item} : d ∈ t.jumpTables → d.dflt.isSome = true →
      Blocks t rest → Blocks t (d.dispatch.map (Item.kraken (A := aarch64)) ++ rest)

variable {t : Target}

theorem Blocks.append {A B : List Item} (hA : Blocks t A) (hB : Blocks t B) :
    Blocks t (A ++ B) := by
  induction hA with
  | nil => exact hB
  | item h1 h2 _ ih =>
    rw [List.cons_append]
    exact .item h1 (fun c hc hcs => landsOn_append B (h2 c hc hcs)) ih
  | window hd hs _ ih => rw [List.append_assoc]; exact .window hd hs ih

theorem Blocks.flatten : ∀ {Ls : List (List Item)}, (∀ L ∈ Ls, Blocks t L) → Blocks t Ls.flatten
  | [], _ => .nil
  | L :: Ls, h => by
    rw [List.flatten_cons]
    exact (h L List.mem_cons_self).append
      (Blocks.flatten fun L' hL => h L' (List.mem_cons_of_mem _ hL))

theorem Blocks.notes {M B : List Item} (hM : ∀ it ∈ M, note it = true) (hB : Blocks t B) :
    Blocks t (M ++ B) := by
  induction M with
  | nil => exact hB
  | cons it M ih =>
    have hit := hM it List.mem_cons_self
    refine .item (.inl (by cases it <;> simp_all [note, marker])) (fun c hc => ?_)
      (ih fun x hx => hM x (List.mem_cons_of_mem _ hx))
    subst hc; simp [note] at hit

/-- No data in blocks. -/
theorem Blocks.noData {L : List Item} (h : Blocks t L) : ∀ it ∈ L, execData it = false := by
  induction h with
  | nil => intro it hit; cases hit
  | item h1 _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases h1 with h1 | ⟨d, rfl, hd⟩
      · unfold marker at h1; unfold execData; split <;> simp_all
      · cases d <;> simp_all [dirOk, execData]
    · exact ih x hx
  | window _ _ _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, rfl⟩ := dispatch_instr hy
      rfl
    · exact ih x hx

theorem DispatchEnd.cons {L : List Item} (it : Item) (h : DispatchEnd t L) :
    DispatchEnd t (it :: L) := by
  obtain ⟨d, hd, hs, hsuf⟩ := h
  exact ⟨d, hd, hs, hsuf.trans (by simp)⟩

/-- Every `br` in blocks ends an exact checked dispatch. -/
theorem Blocks.brs {L : List Item} (h : Blocks t L) : ∀ (ii : Nat) (i : Instr),
    L[ii]? = some (.kraken (.instr i)) → isBr i = true → DispatchEnd t (L.take (ii + 1)) := by
  induction h with
  | nil => intro ii i hi; simp at hi
  | @item it rest h1 _ _ ih =>
    intro ii i hi hb
    cases ii with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rcases h1 with h1 | ⟨d, hd, h1⟩
      · simp [marker] at h1
      · cases hd; simp [dirOk, hb] at h1
    | succ ii =>
      rw [List.getElem?_cons_succ] at hi
      rw [List.take_succ_cons]
      exact DispatchEnd.cons it (ih ii i hi hb)
  | @window d rest hd hs _ ih =>
    intro ii i hi hb
    rcases Nat.lt_or_ge ii (d.dispatch.map (Item.kraken (A := aarch64))).length with hl | hl
    · rw [List.getElem?_append_left hl, List.getElem?_map] at hi
      have hj : d.dispatch[ii]? = some (.instr i) := by
        cases h : d.dispatch[ii]? <;> simp_all
      have := dispatch_br hj hb
      rw [List.length_map] at hl
      rw [List.take_append_of_le_length (by simp; omega),
        List.take_of_length_le (by simp; omega)]
      exact ⟨d, hd, hs, by simp [List.map_map, Function.comp_def, Interface.itemDirective]⟩
    · rw [List.getElem?_append_right hl] at hi
      have := ih _ i hi hb
      rw [List.take_append, List.take_of_length_le (by omega)]
      obtain ⟨d', hd', hs', hsuf⟩ := this
      refine ⟨d', hd', hs', hsuf.trans ?_⟩
      rw [List.map_append, show ii + 1 - (d.dispatch.map (Item.kraken (A := aarch64))).length =
          ii - (d.dispatch.map (Item.kraken (A := aarch64))).length + 1 by omega]
      exact List.suffix_append _ _

/-- Every label of a checked case in blocks lands on a jump pad. -/
theorem Blocks.cases {L : List Item} (h : Blocks t L) : ∀ (ii : Nat) (c : Kraken.Label),
    L[ii]? = some (.kraken (.label c)) → c ∈ checkedCases t →
      landsOn isJumpPad (L.drop (ii + 1)) = true := by
  induction h with
  | nil => intro ii c hi; simp at hi
  | @item it rest _ h2 _ ih =>
    intro ii c hi hc
    cases ii with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      exact h2 c hi hc
    | succ ii =>
      rw [List.getElem?_cons_succ] at hi
      exact ih ii c hi hc
  | @window d rest hd hs _ ih =>
    intro ii c hi hc
    rcases Nat.lt_or_ge ii (d.dispatch.map (Item.kraken (A := aarch64))).length with hl | hl
    · rw [List.getElem?_append_left hl, List.getElem?_map] at hi
      cases h : d.dispatch[ii]? with
      | none => simp [h] at hi
      | some x =>
        simp only [h, Option.map_some, Option.some.injEq, Item.kraken.injEq] at hi
        obtain ⟨i, hx⟩ := dispatch_instr (List.mem_of_getElem? h)
        rw [hi] at hx; cases hx
    · rw [List.getElem?_append_right hl] at hi
      have := ih _ c hi hc
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        show ii + 1 - (d.dispatch.map (Item.kraken (A := aarch64))).length =
          ii - (d.dispatch.map (Item.kraken (A := aarch64))).length + 1 by omega]
      exact this

/-! ## A fragment's items -/

/-- The notes `Fragment.items` puts before the directive at `k` (after the last one, at the
length): its CFI, then its TLS-descriptor call markers. -/
def atItems (f : Fragment) (k : Nat) : List Item :=
  (f.cfiBuckets[k]?.getD []).map .cfi ++ (f.tlsdescCallBuckets[k]?.getD []).map .tlsdescCall

/-- `Fragment.items` from the directives `ds`, the first at index `k`. -/
def itemsFrom (f : Fragment) : List Directive → Nat → List Item
  | [], k => atItems f k
  | d :: ds, k => atItems f k ++ .kraken d :: itemsFrom f ds (k + 1)

theorem itemsFrom_eq (f : Fragment) : ∀ (ds : List Directive) (k : Nat),
    (ds.zipIdx k).flatMap (fun (d, j) => atItems f j ++ [.kraken d]) ++
      atItems f (k + ds.length) = itemsFrom f ds k
  | [], k => by simp [itemsFrom]
  | d :: ds, k => by
    rw [List.zipIdx_cons, List.flatMap_cons, List.append_assoc, List.length_cons,
      show k + (ds.length + 1) = k + 1 + ds.length by omega, itemsFrom_eq f ds (k + 1)]
    simp [itemsFrom]

theorem items_eq (f : Fragment) : f.items = itemsFrom f f.prog 0 := by
  rw [← itemsFrom_eq]
  simp [Fragment.items, atItems]

theorem atItems_notes (f : Fragment) (k : Nat) : ∀ it ∈ atItems f k, note it = true := by
  intro it h
  simp only [atItems, List.mem_append, List.mem_map] at h
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem atItems_nil {f : Fragment} (hc : f.cfi = []) (ht : f.tlsdescCalls = []) (k : Nat) :
    atItems f k = [] := by
  simp only [atItems, Fragment.cfiBuckets, Fragment.tlsdescCallBuckets, hc, ht, List.foldl_nil,
    Array.getElem?_map, Array.getElem?_replicate]
  split <;> rfl

theorem itemsFrom_noMarks {f : Fragment} (hc : f.cfi = []) (ht : f.tlsdescCalls = []) :
    ∀ (ds : List Directive) (k : Nat), itemsFrom f ds k = ds.map (Item.kraken (A := aarch64))
  | [], k => by simp [itemsFrom, atItems_nil hc ht]
  | d :: ds, k => by simp [itemsFrom, atItems_nil hc ht, itemsFrom_noMarks hc ht ds]

/-- A fragment without CFI or markers is its directives. -/
theorem items_noMarks {f : Fragment} (hc : f.cfi = []) (ht : f.tlsdescCalls = []) :
    f.items = f.prog.map (Item.kraken (A := aarch64)) := by
  rw [items_eq, itemsFrom_noMarks hc ht]

/-- What a fragment's directives must satisfy for its items to be blocks: no `br` and no data,
and a label of a checked table's case followed by `bti j`. -/
def DirsOk (t : Target) (ds : List Directive) : Prop :=
  ∀ j d, ds[j]? = some d → dirOk (fun _ => true) d = true ∧
    ∀ c, d = .label c → c ∈ checkedCases t → ds[j + 1]? = some (.instr btiJ)

theorem blocks_itemsFrom (f : Fragment) :
    ∀ (ds : List Directive) (k : Nat), DirsOk t ds → Blocks t (itemsFrom f ds k)
  | [], k, _ => by
    simpa [itemsFrom] using Blocks.notes (atItems_notes f k) (Blocks.nil (t := t))
  | d :: ds, k, h => by
    have h0 := h 0 d rfl
    have hs : DirsOk t ds := fun j e he => h (j + 1) e he
    refine Blocks.notes (atItems_notes f k) (.item (.inr ⟨d, rfl, h0.1⟩) (fun c hc hcs => ?_)
      (blocks_itemsFrom f ds (k + 1) hs))
    cases hc
    have h1 := h0.2 c rfl hcs
    cases ds with
    | nil => cases h1
    | cons e ds =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
      subst h1
      simp only [itemsFrom, landsOn, landing_notes _ (atItems_notes f (k + 1))]
      rfl

theorem blocks_fragment {f : Fragment} (h : DirsOk t f.prog) : Blocks t f.items := by
  rw [items_eq]; exact blocks_itemsFrom f _ 0 h

theorem dirOk_mono₁ {L L' : Kraken.Label → Bool} (h : ∀ l, L l = true → L' l = true)
    {d : Directive} (hd : dirOk L d = true) : dirOk L' d = true := by
  have := dirOk_mono h (p := [d]) (by simpa using hd)
  simpa using this

theorem dirsOk_of_all {L : Kraken.Label → Bool} (hL : ∀ l, L l = true → l ∉ checkedCases t)
    {ds : List Directive} (h : ds.all (dirOk L) = true) : DirsOk t ds := by
  intro j d hd
  have hm := List.all_eq_true.mp h d (List.mem_of_getElem? hd)
  refine ⟨dirOk_mono₁ (fun _ _ => rfl) hm, fun c hc hcs => ?_⟩
  subst hc
  exact absurd hcs (hL c hm)

/-! ## The parts -/

/-- A part's fragment; none for an `earlyReturn`. -/
def partFrag? : FnPart → Option Fragment
  | .code f | .dispatch f _ | .dynAlloc _ _ _ _ f | .alloca _ _ _ _ f | .mark _ f
  | .release _ _ f => some f
  | .earlyReturn => none

end BtiGen

open BtiGen

/-- **What the body must satisfy for BTI**, beyond `Frame.function`'s checks: the function's
name is no checked table's case; in a code part, every label of a checked table's case is
followed by `bti j` (`Jump.caseEntry .on`); every `dispatch` part is a declared bounds-checked
dispatch, exactly (as `Jump.tableCheckedPart` makes one for `Jump.checkedDecl`, registered in
the target); and no dynamic-area part's label is a checked table's case. -/
structure PartsOk (t : Target) (name : String) (parts : List FnPart) : Prop where
  name : name ∉ checkedCases t
  code : ∀ f, FnPart.code f ∈ parts → ∀ j c, f.prog[j]? = some (.label c) →
    c ∈ checkedCases t → f.prog[j + 1]? = some (.instr btiJ)
  dispatch : ∀ f ts, FnPart.dispatch f ts ∈ parts → ∃ d ∈ t.jumpTables, d.dflt.isSome = true ∧
    f.prog = d.dispatch ∧ f.cfi = [] ∧ f.tlsdescCalls = []
  dyn : ∀ p ∈ parts, ∀ l ∈ p.dynLabels, l ∉ checkedCases t

namespace BtiGen

variable {t : Target}

theorem isReturn_of_isBr {i : Instr} (h : isBr i = true) : FnPart.isReturn i = true := by
  rcases i with ⟨w, op⟩
  cases op <;> first | rfl | cases h

theorem dirOk_of_problem {cx : FnPart.Ctx} {d : Directive}
    (h : FnPart.directiveProblem cx false d = none) : dirOk (fun _ => true) d = true := by
  cases d with
  | instr i =>
    simp only [dirOk]
    cases hb : isBr i
    · rfl
    · exfalso
      have hr := isReturn_of_isBr hb
      simp only [FnPart.directiveProblem, hr, Bool.false_and, Bool.not_false, Bool.and_self,
        ↓reduceIte] at h
      split at h <;> cases h
  | label l => rfl
  | byteArray _ => simp [FnPart.directiveProblem] at h
  | word _ _ => simp [FnPart.directiveProblem] at h

theorem prog_of_dynProblem {cx : FnPart.Ctx} {what : String} {lbl : Option String}
    {built : Except String Fragment} {f : Fragment}
    (h : FnPart.dynProblem cx what lbl built f = none) :
    ∃ f', built = .ok f' ∧ f'.prog = f.prog := by
  cases built with
  | error e => simp [FnPart.dynProblem] at h
  | ok f' =>
    refine ⟨f', rfl, ?_⟩
    by_cases hne : f'.prog = f.prog
    · exact hne
    · simp [FnPart.dynProblem, hne] at h

theorem dyn_blocks {f : Fragment} (hall : f.prog.all (dirOk fun _ => true) = true)
    (hl : ∀ l ∈ FnPart.fragLabels f, l ∉ checkedCases t) : Blocks t f.items := by
  apply blocks_fragment
  intro j d hd
  have hm := List.mem_of_getElem? hd
  refine ⟨List.all_eq_true.mp hall d hm, fun c hc hcs => ?_⟩
  subst hc
  exact absurd hcs (hl c (List.mem_filterMap.mpr ⟨_, hm, rfl⟩))

/-- **Each part's items are blocks.** -/
theorem part_blocks {cfg : FrameConfig} {name : String} {parts : List FnPart}
    (hok : PartsOk t name parts) {p : FnPart} (hp : p ∈ parts)
    (hn : p.problem? (FnPart.Ctx.of cfg name parts) = none) {f : Fragment}
    (hf : partFrag? p = some f) : Blocks t f.items := by
  cases p with
  | code f₀ =>
    cases hf
    apply blocks_fragment
    intro j d hd
    have hall : f.prog.findSome? (FnPart.directiveProblem (FnPart.Ctx.of cfg name parts)) =
        none := by
      simp only [FnPart.problem?] at hn
      cases h : f.prog.findSome? (FnPart.directiveProblem (FnPart.Ctx.of cfg name parts)) <;>
        simp_all
    have := List.findSome?_eq_none_iff.mp hall d (List.mem_of_getElem? hd)
    exact ⟨dirOk_of_problem this, fun c hc hcs => hok.code f hp j c (hc ▸ hd) hcs⟩
  | dispatch f₀ ts =>
    cases hf
    obtain ⟨d, hd, hs, hprog, hc, ht⟩ := hok.dispatch f ts hp
    rw [items_noMarks hc ht, hprog]
    simpa using Blocks.window hd hs (Blocks.nil (t := t))
  | dynAlloc size dst lbl la f₀ =>
    cases hf
    obtain ⟨f', hb, he⟩ := prog_of_dynProblem hn
    have h1 := (dynAlloc_ok (cfg := cfg) hb).1
    exact dyn_blocks (by rw [← he, h1]; exact dynAllocProg_ok ..) (hok.dyn _ hp)
  | alloca size dst lbl la f₀ =>
    cases hf
    obtain ⟨f', hb, he⟩ := prog_of_dynProblem hn
    have h1 := (dynAlloc_ok (alloca_ok (cfg := cfg) hb).2).1
    exact dyn_blocks (by rw [← he, h1]; exact dynAllocProg_ok ..) (hok.dyn _ hp)
  | mark i f₀ =>
    cases hf
    unfold FnPart.problem? at hn
    obtain ⟨f', hb, he⟩ := prog_of_dynProblem hn
    have h1 := (mark_ok (cfg := cfg) hb).1
    exact dyn_blocks (by rw [← he, h1]; exact markProg_ok _) (hok.dyn _ hp)
  | release i lbl f₀ =>
    cases hf
    unfold FnPart.problem? at hn
    obtain ⟨f', hb, he⟩ := prog_of_dynProblem hn
    have h1 := (release_ok (cfg := cfg) hb).1
    exact dyn_blocks (by rw [← he, h1]; exact releaseProg_ok _ _) (hok.dyn _ hp)
  | earlyReturn => cases hf

/-- **The body's items are blocks**, given each part's and each early exit's. -/
theorem bodyItems_blocks (g : Geometry) (name : String) (parts : List FnPart)
    (hpart : ∀ p ∈ parts, ∀ f, partFrag? p = some f → Blocks t f.items)
    (hex : ∀ n, Blocks t (g.exitFrag (okLabel name n) false).items) :
    Blocks t (bodyItems g name parts).1.toList := by
  suffices h : ∀ (ps : List FnPart) (acc : Array Item) (n : Nat),
      (∀ p ∈ ps, ∀ f, partFrag? p = some f → Blocks t f.items) → Blocks t acc.toList →
        Blocks t (ps.foldl (bodyStep g name) (acc, n)).1.toList from
    h parts #[] 0 hpart .nil
  intro ps
  induction ps with
  | nil => intro acc n _ h; exact h
  | cons p ps ih =>
    intro acc n hp hacc
    have hp' := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    rw [List.foldl_cons]
    cases p <;> simp only [bodyStep] <;> refine ih _ _ hp' ?_ <;> rw [foldl_push_toList] <;>
      first
      | exact hacc.append (hex n)
      | exact hacc.append (hp _ List.mem_cons_self _ rfl)

/-! ## The frame's code -/

/-- The frame code's own labels: the reserved prefixes'. -/
def reserved (l : Kraken.Label) : Bool := isProbeName l || isOkName l

theorem prefix_frameLabel (pre name : String) : pre.toList <+: (frameLabel pre name).toList := by
  simp only [frameLabel]
  split <;> simp only [String.toList_append, List.append_assoc] <;> exact List.prefix_append _ _

theorem isProbeName_probeLabel (name : String) : isProbeName (probeLabel name) = true :=
  List.isPrefixOf_iff_prefix.mpr (prefix_frameLabel _ _)

theorem isOkName_okLabel (name : String) (k : Nat) : isOkName (okLabel name k) = true := by
  refine List.isPrefixOf_iff_prefix.mpr ((?_ : okPrefix.toList <+: _).trans
    (prefix_frameLabel _ _))
  rw [String.toList_append]; exact List.prefix_append _ _

theorem reserved_default : reserved defaultProbeLabel = true := by decide

theorem frame_blocks (hres : ∀ c ∈ checkedCases t, isProbeName c = false ∧ isOkName c = false)
    {f : Fragment} (h : f.prog.all (dirOk reserved) = true) : Blocks t f.items :=
  blocks_fragment (dirsOk_of_all (fun l hl hc => by
    have := hres l hc
    simp [reserved, this.1, this.2] at hl) h)

/-- **A generated function's items are blocks.** -/
theorem blocks_functionWith
    (hres : ∀ c ∈ checkedCases t, isProbeName c = false ∧ isOkName c = false)
    {cfg : FrameConfig} {name : String} {parts : List FnPart} {items : List Item}
    (hf : functionWith cfg name parts { bti := true } = .ok items) (hok : PartsOk t name parts) :
    Blocks t items := by
  obtain ⟨c, -, hprob, rfl⟩ := functionWith_eq hf
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine .item (.inl rfl) (fun c hc hcs => ?_) (.item (.inl rfl) (fun c hc => by cases hc) ?_)
  · cases hc; exact absurd hcs hok.name
  have hpad : Blocks t (entryPad { bti := true } cfg.pacRet) := by
    unfold entryPad
    split
    · exact .item (.inr ⟨_, rfl, rfl⟩) (fun c hc => by cases hc) .nil
    · exact .nil
  have hsign : Blocks t (signFrag cfg.pacRet).items := frame_blocks hres (signProg_ok _)
  have henter : Blocks t ((FnPart.Ctx.of cfg name parts).dyn.g.enter (probeLabel name)).items :=
    frame_blocks hres (Geometry.enterProg_ok _ (by simp [reserved, isProbeName_probeLabel]))
  have hcan : Blocks t (FnPart.Ctx.of cfg name parts).dyn.g.canaryStore.items :=
    frame_blocks hres (Geometry.canaryStore_ok _)
  have hexit : ∀ k last,
      Blocks t ((FnPart.Ctx.of cfg name parts).dyn.g.exitFrag (okLabel name k) last).items :=
    fun k last => frame_blocks hres
      (Geometry.exitFrag_ok _ (by simp [reserved, isOkName_okLabel]) reserved_default last)
  have hbody := bodyItems_blocks (t := t) (FnPart.Ctx.of cfg name parts).dyn.g name parts
    (fun p hp f hf => part_blocks hok hp (hprob p hp) hf) (fun n => hexit n false)
  have hend : Blocks t [Item.cfi .endproc] :=
    Blocks.notes (M := [.cfi .endproc]) (fun it hit => by simp at hit; subst hit; rfl) .nil
  exact hpad.append (hsign.append (henter.append (hcan.append (hbody.append
    ((hexit _ true).append hend)))))

end BtiGen

open BtiGen

/-! ## The function's code: every case is followed by `bti j`

The same facts at the level of code, for the runs (`Jump.dispatch_lands_compatible_entries`):
in the function's code (`fnProg`, `fnProgSP`), every definition of a checked table's case is
followed by `bti j`. -/

/-- **Every case definition in `W` is followed by `bti j`.** -/
def CaseEntries (t : Target) (W : Code) : Prop :=
  ∀ j c, W[j]? = some (.label c) → c ∈ checkedCases t → W[j + 1]? = some (.instr btiJ)

namespace BtiGen

variable {t : Target}

theorem CaseEntries.append {A B : Code} (hA : CaseEntries t A) (hB : CaseEntries t B) :
    CaseEntries t (A ++ B) := by
  intro j c hj hc
  rcases Nat.lt_or_ge j A.length with h | h
  · rw [List.getElem?_append_left h] at hj
    have h1 := hA j c hj hc
    have h2 : j + 1 < A.length := by
      rcases Nat.lt_or_ge (j + 1) A.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at h1; cases h1
    rw [List.getElem?_append_left h2]; exact h1
  · rw [List.getElem?_append_right h] at hj
    rw [List.getElem?_append_right (by omega), show j + 1 - A.length = j - A.length + 1 by omega]
    exact hB _ c hj hc

theorem caseEntries_of_labels {W : Code}
    (h : ∀ l, (.label l : Directive) ∈ W → l ∉ checkedCases t) : CaseEntries t W :=
  fun _ c hj hc => absurd hc (h c (List.mem_of_getElem? hj))

theorem caseEntries_of_dirOk
    (hres : ∀ c ∈ checkedCases t, isProbeName c = false ∧ isOkName c = false) {W : Code}
    (h : W.all (dirOk reserved) = true) : CaseEntries t W :=
  caseEntries_of_labels fun l hl hc => by
    have h1 := List.all_eq_true.mp h _ hl
    have h2 := hres l hc
    simp [dirOk, reserved, h2.1, h2.2] at h1

theorem part_caseEntries {name : String} {parts : List FnPart} (hok : PartsOk t name parts)
    {p : FnPart} (hp : p ∈ parts) {f : Fragment} (hf : partFrag? p = some f) :
    CaseEntries t f.prog := by
  cases p with
  | code f₀ => cases hf; exact hok.code f hp
  | dispatch f₀ ts =>
    cases hf
    obtain ⟨d, -, -, hprog, -⟩ := hok.dispatch f ts hp
    refine caseEntries_of_labels fun l hl => ?_
    rw [hprog] at hl
    obtain ⟨i, hi⟩ := dispatch_instr hl
    cases hi
  | earlyReturn => cases hf
  | dynAlloc _ _ _ _ f₀ | alloca _ _ _ _ f₀ | mark _ f₀ | release _ _ f₀ =>
    cases hf
    exact caseEntries_of_labels fun l hl =>
      hok.dyn _ hp l (List.mem_filterMap.mpr ⟨_, hl, rfl⟩)

theorem bodyProg_caseEntries
    (hres : ∀ c ∈ checkedCases t, isProbeName c = false ∧ isOkName c = false)
    {name : String} {parts : List FnPart} (hok : PartsOk t name parts) (c : CheckedFrameConfig) :
    ∀ ps : List FnPart, (∀ p ∈ ps, p ∈ parts) → CaseEntries t (bodyProg c ps)
  | [], _ => fun j _ hj => by simp [bodyProg] at hj
  | p :: ps, h => by
    have ih := bodyProg_caseEntries hres hok c ps fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    cases p with
    | earlyReturn =>
      exact CaseEntries.append (caseEntries_of_dirOk hres
        (Geometry.epilogueFrag_ok _ reserved_default false)) ih
    | _ => exact CaseEntries.append (part_caseEntries hok hp rfl) ih

theorem protExit_ok (c : CheckedFrameConfig) (ok : Kraken.Label) (hl : reserved ok = true) :
    (protExit c ok).all (dirOk reserved) = true := by
  rw [protExit, List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨Geometry.canaryCheck_ok _ hl,
    Geometry.epilogueFrag_ok _ reserved_default _⟩

theorem bodyProgSP_caseEntries
    (hres : ∀ c ∈ checkedCases t, isProbeName c = false ∧ isOkName c = false)
    {name : String} {parts : List FnPart} (hok : PartsOk t name parts) (c : CheckedFrameConfig) :
    ∀ (n : Nat) (ps : List FnPart), (∀ p ∈ ps, p ∈ parts) → CaseEntries t (bodyProgSP c name n ps)
  | _, [], _ => fun j _ hj => by simp [bodyProgSP] at hj
  | n, p :: ps, h => by
    have hp := h p List.mem_cons_self
    have h' : ∀ q ∈ ps, q ∈ parts := fun q hq => h q (List.mem_cons_of_mem _ hq)
    cases p with
    | earlyReturn =>
      have hx : CaseEntries t (protExit c (okLabel name n)) :=
        caseEntries_of_dirOk hres (protExit_ok c _ (by simp [reserved, isOkName_okLabel]))
      exact CaseEntries.append hx (bodyProgSP_caseEntries hres hok c (n + 1) ps h')
    | _ =>
      exact CaseEntries.append (part_caseEntries hok hp rfl)
        (bodyProgSP_caseEntries hres hok c n ps h')

end BtiGen

open BtiGen

/-- **In a function's code every case is followed by `bti j`** (`fnProg`, without a stack
protector), for a body that meets `PartsOk`. -/
theorem fnProg_caseEntries {t : Target}
    (hres : ∀ c ∈ checkedCases t, isProbeName c = false ∧ isOkName c = false)
    {name : String} {parts : List FnPart} (hok : PartsOk t name parts) (c : CheckedFrameConfig) :
    CaseEntries t (fnProg c name parts) :=
  CaseEntries.append (caseEntries_of_dirOk hres (signProg_ok _)) <|
    CaseEntries.append (caseEntries_of_dirOk hres (Geometry.enterProg_ok _
      (by simp [reserved, isProbeName_probeLabel]))) <|
    CaseEntries.append (bodyProg_caseEntries hres hok c parts fun _ h => h)
      (caseEntries_of_dirOk hres (Geometry.epilogueFrag_ok _ reserved_default true))

/-- **In a protected function's code every case is followed by `bti j`** (`fnProgSP`). -/
theorem fnProgSP_caseEntries {t : Target}
    (hres : ∀ c ∈ checkedCases t, isProbeName c = false ∧ isOkName c = false)
    {name : String} {parts : List FnPart} (hok : PartsOk t name parts) (c : CheckedFrameConfig) :
    CaseEntries t (fnProgSP c name parts) :=
  CaseEntries.append (caseEntries_of_dirOk hres (signProg_ok _)) <|
    CaseEntries.append (caseEntries_of_dirOk hres (Geometry.enterProg_ok _
      (by simp [reserved, isProbeName_probeLabel]))) <|
    CaseEntries.append (caseEntries_of_dirOk hres (Geometry.canaryStore_ok _)) <|
    CaseEntries.append (bodyProgSP_caseEntries hres hok c 0 parts fun _ h => h)
      (caseEntries_of_dirOk hres (protExit_ok c _ (by simp [reserved, isOkName_okLabel])))

/-- **A generated function**: `Frame.functionWith … { bti := true }`'s items, for a body that
meets `PartsOk`. -/
def Generated (t : Target) (items : List Item) : Prop :=
  ∃ cfg name parts, functionWith cfg name parts { bti := true } = .ok items ∧ PartsOk t name parts

/-- **Generated programs meet the BTI spec.** A program each of whose code section entries is a
sequence of generated functions (`Generated`) meets `Bti.BtiSpec`, given:
* `hesc`: every escaping code label (`Bti.EscRef`) has addend 0 and is defined only at the start
  of a generated function (its entry; BT1 is the caller's, as is not taking a body label's
  address);
* `hdef`: every case of a declared bounds-checked table is defined in code;
* `hres`: no case has a frame code's reserved prefix (`.Lprobe`, `.Lssp_ok`).

`check` establishes `hdef` and `hres` (`btiIssues_checked`). -/
theorem btiSpec_functionWith (t : Target) (p : Program)
    (hcode : ∀ s ∈ p.sections, s.name.isCode = true →
      ∃ fns : List (List Item), s.items = fns.flatten ∧ ∀ f ∈ fns, Generated t f)
    (hesc : ∀ s ∈ p.sections, s.name.isCode = true → ∀ (ii : Nat) (l : Kraken.Label),
      s.items[ii]? = some (.kraken (.label l)) → ∀ z, EscRef t p l z →
        z = true ∧ ∃ pre f post, s.items = pre ++ f ++ post ∧ pre.length = ii ∧ Generated t f)
    (hdef : ∀ c ∈ checkedCases t,
      ∃ s ∈ p.sections, s.name.isCode = true ∧ Item.kraken (.label c) ∈ s.items)
    (hres : ∀ c ∈ checkedCases t, isProbeName c = false ∧ isOkName c = false) :
    BtiSpec t p := by
  have hB : ∀ s ∈ p.sections, s.name.isCode = true → Blocks t s.items := by
    intro s hs hc
    obtain ⟨fns, he, hg⟩ := hcode s hs hc
    rw [he]
    exact Blocks.flatten fun f hf => by
      obtain ⟨cfg, name, parts, hw, hok⟩ := hg f hf
      exact blocks_functionWith hres hw hok
  refine ⟨?_, hdef, ?_, ?_, ?_⟩
  · intro s hs hc ii l hl z hz
    obtain ⟨hz1, pre, f, post, he, hlen, cfg, name, parts, hw, -⟩ := hesc s hs hc ii l hl z hz
    obtain ⟨i, rest, hfe, hpad⟩ := functionWith_entry_compat hw rfl
    refine ⟨hz1, ?_⟩
    rw [he, hfe, ← hlen, List.append_assoc, List.drop_append,
      List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
    simp [landsOn, landing, marker, hpad]
  · intro s hs hc ii c hii hcs
    exact (hB s hs hc).cases ii c hii hcs
  · intro si s hsi hc ii i hii hb
    exact .inl ((hB s (List.mem_of_getElem? hsi) hc).brs ii i hii hb)
  · intro s hs hc
    exact (hB s hs hc).noData

/-- **Generated programs pass the BTI check** (`Bti.btiIssues`), under `btiSpec_functionWith`'s
premises: code sections of `Generated` functions (BTI-padded, with `PartsOk` bodies), `hesc`,
`hdef` and `hres`. -/
theorem btiIssues_functionWith (t : Target) (p : Program)
    (hcode : ∀ s ∈ p.sections, s.name.isCode = true →
      ∃ fns : List (List Item), s.items = fns.flatten ∧ ∀ f ∈ fns, Generated t f)
    (hesc : ∀ s ∈ p.sections, s.name.isCode = true → ∀ (ii : Nat) (l : Kraken.Label),
      s.items[ii]? = some (.kraken (.label l)) → ∀ z, EscRef t p l z →
        z = true ∧ ∃ pre f post, s.items = pre ++ f ++ post ∧ pre.length = ii ∧ Generated t f)
    (hdef : ∀ c ∈ checkedCases t,
      ∃ s ∈ p.sections, s.name.isCode = true ∧ Item.kraken (.label c) ∈ s.items)
    (hres : ∀ c ∈ checkedCases t, isProbeName c = false ∧ isOkName c = false) :
    btiIssues t p = [] :=
  (btiIssues_eq_nil_iff t p).mpr (btiSpec_functionWith t p hcode hesc hdef hres)

/-- **Generated programs that `check` accepts pass the BTI check.** For a `CheckedProgram`, the
cases' premises of `btiIssues_functionWith` are `check`'s: every case of a declared table is
defined in code, and none has a prefix the frame code reserves (`Interface.branchTargetErrors`,
`Bti.cases_of_branchTargetErrors`). What remains is the program's own shape (`hcode`) and its
escaping labels (`hesc`: each a generated function's entry, with addend 0). `hesc` is a
sufficient premise, not one the check diagnoses in full: clause 1 of `Bti.BtiSpec` asks only that
an escaping label land on an entry pad with addend 0, so an internal label followed by `bti c`
breaks `hesc` and still passes. -/
theorem btiIssues_checked (c : CheckedProgram)
    (hcode : ∀ s ∈ c.program.sections, s.name.isCode = true →
      ∃ fns : List (List Item), s.items = fns.flatten ∧ ∀ f ∈ fns, Generated c.target f)
    (hesc : ∀ s ∈ c.program.sections, s.name.isCode = true → ∀ (ii : Nat) (l : Kraken.Label),
      s.items[ii]? = some (.kraken (.label l)) → ∀ z, EscRef c.target c.program l z →
        z = true ∧ ∃ pre f post, s.items = pre ++ f ++ post ∧ pre.length = ii ∧
          Generated c.target f) :
    btiIssues c.target c.program = [] := by
  have h := cases_of_branchTargetErrors (CheckedProgram.tables_ok c).2
  exact btiIssues_functionWith c.target c.program hcode hesc (fun x hx => (h x hx).1)
    fun x hx => (h x hx).2

end AArch64Asm.Frame
