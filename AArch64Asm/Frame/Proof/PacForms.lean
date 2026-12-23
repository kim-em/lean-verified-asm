/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.PacChain

/-!
# The frame code's operand forms and names

Milestone 21, step 21.10b. Besides the section entries' certificates, the PAC check reads every
item's operand forms (`Pac.itemRefsOk`) and the callable entries (`Pac.entryLabels`, from the
names instructions other than jumps refer to). For a generated function:
* **the frame's own code** (the signing, the prologue, the canary store and checks, the
  epilogues and returns, the dynamic-area parts) is `frB`: every instruction has the operand
  forms for any set of code labels, naming no label but exactly (the guard's GOT entry, the
  failure call), and every name an instruction but a jump refers to is no reserved one
  (`frB_refs`, `frB_names`);
* **a body part's** names are its directives' `FnPart.namedLabels` (`instrRefs_named`), which
  `Frame.functionWith` refuses to be reserved (`FnPart.reservedMention`);
* none holds data (`frB_data`).

The frame code without the dynamic-area parts and the probe loop also holds no
`sub sp, sp, #1, lsl #12` (`notSub`), which keeps the probe loops' seams to the prologue.
-/

@[expose] public section

open VerifiedAsm
open Kraken.AArch64

namespace AArch64Asm.Pac.Gen

open Frame

/-! ## The names an instruction refers to -/

/-- A constant's names are its labels and its relocation operators' symbols. -/
theorem constRefs_sub : ∀ (c : ConstExpr) (l : Kraken.Label), l ∈ AArch64.constRefs c →
    l ∈ c.usedLabels ∨ l ∈ c.usedSymbols.map (·.2)
  | .label _, l, h => by simp_all [AArch64.constRefs, ConstExpr.usedLabels]
  | .got_entry _ _, l, h => by simp_all [AArch64.constRefs, ConstExpr.usedSymbols]
  | .got_entry_lo12 _ _, l, h => by simp_all [AArch64.constRefs, ConstExpr.usedSymbols]
  | .tprel_hi12 _ _, l, h => by simp_all [AArch64.constRefs, ConstExpr.usedSymbols]
  | .tprel_lo12_nc _ _, l, h => by simp_all [AArch64.constRefs, ConstExpr.usedSymbols]
  | .int64 _, l, h => by simp [AArch64.constRefs] at h
  | .before_current_instruction, l, h => by simp [AArch64.constRefs] at h
  | .after_current_instruction, l, h => by simp [AArch64.constRefs] at h
  | .add a b, l, h => by
    simp only [AArch64.constRefs, List.mem_append] at h
    simp only [ConstExpr.usedLabels, ConstExpr.usedSymbols, List.map_append, List.mem_append]
    rcases h with h | h
    · rcases constRefs_sub a l h with h | h <;> simp [h]
    · rcases constRefs_sub b l h with h | h <;> simp [h]
  | .sub a b, l, h => by
    simp only [AArch64.constRefs, List.mem_append] at h
    simp only [ConstExpr.usedLabels, ConstExpr.usedSymbols, List.map_append, List.mem_append]
    rcases h with h | h
    · rcases constRefs_sub a l h with h | h <;> simp [h]
    · rcases constRefs_sub b l h with h | h <;> simp [h]
  | .pg_hi21 e, l, h => by
    simp only [AArch64.constRefs] at h
    simpa [ConstExpr.usedLabels, ConstExpr.usedSymbols] using constRefs_sub e l h
  | .lo12 e, l, h => by
    simp only [AArch64.constRefs] at h
    simpa [ConstExpr.usedLabels, ConstExpr.usedSymbols] using constRefs_sub e l h

/-- The names of `c` are among `L` and the symbols of `S`. -/
def Covers (c : ConstExpr) (L : List Kraken.Label) (S : List (SymModifier × Kraken.Label)) : Prop :=
  ∀ l ∈ AArch64.constRefs c, l ∈ L ∨ ∃ a, (a, l) ∈ S

theorem covers_self (c : ConstExpr) : Covers c c.usedLabels c.usedSymbols := fun l h => by
  simpa using constRefs_sub c l h

theorem addr_cov {k : AArch64.Ctx} {a : AddrExpr} {cx : AArch64.Ctx} {c : ConstExpr}
    (h : (cx, c) ∈ AArch64.addr k a) : Covers c a.usedLabels a.usedSymbols := by
  rcases a with ⟨b, off⟩
  rcases off with ⟨imm, _ | _⟩ | r <;> simp_all [AArch64.addr, AddrExpr.usedLabels,
    AddrExpr.usedSymbols, AddrOff.usedLabels, ImmAddrExpr.usedLabels, covers_self]

theorem addrOrLit_cov {k : AArch64.Ctx} {a : AddrOrLit} {cx : AArch64.Ctx} {c : ConstExpr}
    (h : (cx, c) ∈ AArch64.addrOrLit k a) : Covers c a.usedLabels a.usedSymbols := by
  rcases a with a | (_ | ⟨e⟩ | _)
  · exact addr_cov h
  · simp [AArch64.addrOrLit] at h
  · simp_all [AArch64.addrOrLit, AddrOrLit.usedLabels, AddrOrLit.usedSymbols, Literal.usedLabels,
      Literal.usedSymbols, covers_self]
  · simp [AArch64.addrOrLit] at h

theorem extOrImm_cov {b : Bool} {s : ExtOrImmReg} {cx : AArch64.Ctx} {c : ConstExpr}
    (h : (cx, c) ∈ AArch64.extOrImm b s) : Covers c s.usedLabels s.usedSymbols := by
  rcases s with e | ⟨imm, _ | _⟩ <;> simp_all [AArch64.extOrImm, ExtOrImmReg.usedLabels,
    ExtOrImmReg.usedSymbols, ImmExpr.usedLabels, covers_self]

theorem unscaled_cov {a : UnscaledAddrExpr} {cx : AArch64.Ctx} {c : ConstExpr}
    (h : (cx, c) ∈ AArch64.unscaled a) : Covers c a.usedLabels a.usedSymbols := by
  simp_all [AArch64.unscaled, UnscaledAddrExpr.usedLabels, UnscaledAddrExpr.usedSymbols,
    covers_self]

theorem single_cov {cx' cx : AArch64.Ctx} {c c' : ConstExpr} (h : (cx, c) ∈ [(cx', c')]) :
    Covers c c'.usedLabels c'.usedSymbols := by
  simp only [List.mem_singleton, Prod.mk.injEq] at h
  rw [h.2]; exact covers_self _

theorem instrConsts_cov (i : Instr) {cx : AArch64.Ctx} {c : ConstExpr}
    (h : (cx, c) ∈ AArch64.instrConsts i) :
    Covers c i.usedLabels i.operation.usedSymbols := by
  rcases i with ⟨w, op⟩
  cases op <;> simp only [AArch64.instrConsts, AArch64.operation] at h <;>
    simp only [Instr.usedLabels, Operation.usedLabels, Operation.usedSymbols] <;>
    first
    | exact addr_cov h
    | exact addrOrLit_cov h
    | exact extOrImm_cov h
    | exact unscaled_cov h
    | exact single_cov h
    | (simp at h; done)


/-- **An instruction refers only to names it mentions** (`FnPart.namedLabels`). -/
theorem instrRefs_named (i : Instr) (l : Kraken.Label) (h : l ∈ AArch64.instrRefs i) :
    l ∈ FnPart.namedLabels (.instr i) := by
  simp only [FnPart.namedLabels, Directive.usedLabels, Directive.usedSymbols, List.mem_append,
    List.mem_map]
  simp only [AArch64.instrRefs, List.mem_append, List.mem_flatMap, List.mem_map] at h
  rcases h with (⟨⟨cx, c⟩, hc, hl⟩ | h) | ⟨⟨l', b⟩, h, rfl⟩
  · rcases instrConsts_cov i hc l hl with h | ⟨a, h⟩
    · exact .inl h
    · exact .inr ⟨_, h, rfl⟩
  · rcases i with ⟨w, op⟩
    cases op with
    | LDR d s =>
      rcases s with a | (a | p | ⟨e, l''⟩) <;> simp_all [AArch64.litLabels, Instr.usedLabels,
        Operation.usedLabels, AddrOrLit.usedLabels, Literal.usedLabels]
    | LDRSW d s =>
      rcases s with a | (a | p | ⟨e, l''⟩) <;> simp_all [AArch64.litLabels, Instr.usedLabels,
        Operation.usedLabels, AddrOrLit.usedLabels, Literal.usedLabels]
    | _ => simp [AArch64.litLabels] at h
  · rcases i with ⟨w, op⟩
    cases op with
    | LDR d s =>
      rcases s with a | (a | p | ⟨e, l''⟩) <;> simp_all [AArch64.litEntries,
        Operation.usedSymbols, AddrOrLit.usedSymbols, Literal.usedSymbols]
    | LDRSW d s =>
      rcases s with a | (a | p | ⟨e, l''⟩) <;> simp_all [AArch64.litEntries,
        Operation.usedSymbols, AddrOrLit.usedSymbols, Literal.usedSymbols]
    | _ => simp [AArch64.litEntries] at h

/-! ## The frame's directives -/

/-- **A directive of the frame's own code**: an instruction of the operand forms for any set of
code labels (`itemRefsOk`, naming a label only exactly), referring, unless it is a jump, to no
name with a reserved prefix; or a label. -/
def frB : Directive → Bool
  | .instr x => itemRefsOk (fun _ => true) (.kraken (.instr x)) &&
      (isJump x || (AArch64.instrRefs x).all (!FnPart.isReservedName ·))
  | .label _ => true
  | _ => false

section
variable {a b : XReg} {n off : Nat} {i : Int} {hi : Bool} {idx : Option Index}
  {d src : RegOrSp .W64}

@[simp] theorem frB_stpSp : frB (stpSp a b i idx) = true := by
  rcases idx with _ | ⟨_⟩ <;> rfl
@[simp] theorem frB_ldpSp : frB (ldpSp a b i idx) = true := by
  rcases idx with _ | ⟨_⟩ <;> rfl
@[simp] theorem frB_strSp : frB (strSp a off) = true := rfl
@[simp] theorem frB_ldrSp : frB (ldrSp a off) = true := rfl
@[simp] theorem frB_subImm : frB (subImm d src n hi) = true := by cases hi <;> rfl
@[simp] theorem frB_addImm : frB (addImm d src n hi) = true := by cases hi <;> rfl
@[simp] theorem frB_label (l : Kraken.Label) : frB (.label l) = true := rfl
end

theorem signProg_frB (p : Option PacRet) : (signProg p).all frB = true := by
  rcases p with _ | _ | _ <;> rfl

theorem retProg_frB (p : Option PacRet) : (retProg p).all frB = true := by
  rcases p with _ | _ | _ <;> rfl

theorem movInto_frB (r : XReg) (n : Nat) : (movInto r n).all frB = true := by
  unfold movInto
  split
  · rfl
  · simp only [List.all_cons, List.all_map, Bool.and_eq_true]
    exact ⟨rfl, List.all_eq_true.mpr fun _ _ => rfl⟩

theorem subSp_frB (a : Adjust) : (subSp a).all frB = true := by
  cases a <;> simp only [subSp, List.all_cons, List.all_nil, List.all_append, movInto_frB,
    frB_subImm, Bool.true_and, Bool.and_true]
  · split <;> rfl
  · rfl

theorem addSp_frB (a : Adjust) : (addSp a).all frB = true := by
  cases a <;> simp only [addSp, List.all_cons, List.all_nil, List.all_append, movInto_frB,
    frB_addImm, Bool.true_and, Bool.and_true]
  · split <;> rfl
  · rfl

theorem stepProg_frB (lbl : Kraken.Label) (st : Step) : (stepProg lbl st).all frB = true := by
  cases st with
  | pushRecord n => rfl
  | popRecord n => rfl
  | down n => exact subSp_frB _
  | up n => exact addSp_frB _
  | setFp => rfl
  | fromFp => rfl
  | probe => rfl
  | probeLoop q =>
    simp only [stepProg, loopProg, List.all_append, movInto_frB, Bool.true_and]
    rfl
  | realign a k =>
    simp only [stepProg, realignProg, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true]
    refine Bool.and_eq_true_iff.mpr ⟨?_, rfl⟩
    cases a <;> simp only [List.all_cons, List.all_nil, List.all_append, movInto_frB,
      frB_subImm, Bool.true_and, Bool.and_true]
    · split <;> rfl
    · rfl

theorem flatMap_stepProg_frB (lbl : Kraken.Label) (l : List Step) :
    (l.flatMap (stepProg lbl)).all frB = true := by
  simp only [List.all_flatMap, List.all_eq_true]
  exact fun st _ => List.all_eq_true.mp (stepProg_frB lbl st)

theorem storesProg_frB (depth : Nat) :
    ∀ (regs : List (XReg × Nat × List CfiDirective)), (storesProg depth regs).prog.all frB
  | [] => rfl
  | [y] => by simp [storesProg_one]
  | y :: z :: rest => by
    rw [storesProg_cons₂, List.all_cons, storesProg_frB depth rest]
    rfl

theorem reloadsProg_frB (depth : Nat) :
    ∀ (regs : List (XReg × Nat × List CfiDirective)), (reloadsProg depth regs).prog.all frB
  | [] => rfl
  | [y] => by simp [reloadsProg_one]
  | y :: z :: rest => by
    rw [reloadsProg_cons₂, List.all_append, reloadsProg_frB depth rest]
    rfl

theorem guardAddrProg_frB : guardAddrProg.all frB = true := by
  simp only [guardAddrProg, Emit.gotLoad]
  decide

theorem canaryAddrProg_frB (co : Nat) : (canaryAddrProg co).all frB = true := by
  unfold canaryAddrProg
  split
  · rfl
  · rw [List.all_append, movInto_frB]; rfl

theorem slotAddrProg_frB (sl : CanarySlot) : (slotAddrProg sl).all frB = true := by
  cases sl
  · exact canaryAddrProg_frB _
  · rfl

theorem canaryAccess_frB (sl : CanarySlot) :
    frB (canaryStr sl) = true ∧ frB (canaryLdr sl) = true := by
  cases sl
  · refine ⟨?_, ?_⟩ <;> simp only [canaryStr, canaryLdr] <;> unfold canaryMem <;> split <;> rfl
  · exact ⟨rfl, rfl⟩

namespace Geometry

variable (g : Geometry)

theorem enterProg_frB (lbl : Kraken.Label) : (g.enterProg lbl).all frB = true := by
  rw [Geometry.enterProg_eq]
  split <;> simp only [List.all_append, stepProg_frB, flatMap_stepProg_frB,
    Geometry.saveProg, Geometry.gpSaveProg] <;> rw [storesProg_frB, storesProg_frB] <;> rfl

theorem leaveProg_frB : g.leaveProg.all frB = true := by
  rcases List.eq_nil_or_concat g.epilogue with h | ⟨init, last, h⟩
  · rw [Geometry.leaveProg_eq_nil g h]; exact reloadsProg_frB _ _
  · rw [List.concat_eq_append] at h
    rw [Geometry.leaveProg_eq_snoc g h]
    simp only [List.all_append, stepProg_frB, flatMap_stepProg_frB, Geometry.reloadProg]
    rw [reloadsProg_frB]; rfl

theorem canaryStore_frB : g.canaryStore.prog.all frB = true := by
  unfold Geometry.canaryStore
  split
  · simp only [canaryStoreProg, List.all_append, guardAddrProg_frB, slotAddrProg_frB,
      List.all_cons, List.all_nil, (canaryAccess_frB _).1, Bool.true_and, Bool.and_true]
    rfl
  · rfl

theorem canaryCheck_frB (ok : Kraken.Label) : (g.canaryCheck ok).prog.all frB = true := by
  unfold Geometry.canaryCheck
  split
  · simp only [canaryCheckProg, canaryCmpProg, List.all_append, guardAddrProg_frB,
      slotAddrProg_frB, Bool.true_and]
    refine Bool.and_eq_true_iff.mpr ⟨by
      simp only [List.all_cons, List.all_nil, (canaryAccess_frB _).2, Bool.true_and]; rfl, ?_⟩
    simp only [failCall, beqOk, Emit.bl, Emit.ins, List.all_cons, List.all_nil, Bool.and_true]
    refine Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨?_, rfl⟩⟩
    decide
  · rfl

theorem exitFrag_frB (ok : Kraken.Label) (last : Bool) :
    (g.exitFrag ok last).prog.all frB = true := by
  show ((g.canaryCheck ok).prog ++ (g.epilogueFrag last).prog).all frB = true
  rw [List.all_append, canaryCheck_frB g ok, Geometry.epilogueFrag_prog, List.all_append,
    leaveProg_frB, retProg_frB]
  rfl

end Geometry

theorem prep_frB (size : DynSize) : size.prep.all frB = true := by
  cases size
  · rfl
  · exact movInto_frB _ _

theorem subsOut_frB (O : Nat) : (subsOut O).all frB = true := by
  unfold subsOut
  split
  · rfl
  · rw [List.all_append, movInto_frB]; rfl

theorem dynResult_frB (O : Nat) (dst : XReg) : (dynResult O dst).all frB = true := by
  unfold dynResult
  split
  · rfl
  · rw [List.all_append, movInto_frB]; rfl

theorem dynAllocProg_frB (size : DynSize) (k O : Nat) (lbl : String) (dst : XReg) :
    (dynAllocProg size k O lbl ++ dynResult O dst).all frB = true := by
  simp only [dynAllocProg, dynCheck, List.all_append, prep_frB, subsOut_frB, dynResult_frB,
    Bool.true_and, Bool.and_true]
  rfl

theorem markProg_frB (m : Nat) : (markProg m).all frB = true := by
  simp only [markProg, storeMark, fpBelowX17, List.all_cons, frB_addImm, Bool.true_and]
  split
  · rfl
  · simp only [List.all_append, movInto_frB, Bool.true_and]; rfl

theorem releaseProg_frB (m : Nat) (lbl : String) : (releaseProg m lbl).all frB = true := by
  simp only [releaseProg, loadMark, fpBelowX17, List.all_append]
  split
  · rfl
  · simp only [List.all_append, movInto_frB, Bool.true_and]; rfl

/-! ## What the frame's directives give -/

theorem frB_data {d : Directive} (h : frB d = true) : execData (.kraken d) = false := by
  cases d <;> simp_all [frB, execData]

theorem constOk_true {code : Kraken.Label → Bool} {c : ConstExpr}
    (h : constOk (fun _ => true) c = true) : constOk code c = true := by
  simp only [constOk, Bool.or_eq_true, List.all_eq_true, Bool.not_true] at h ⊢
  rcases h with h | h
  · exact .inl h
  · refine .inr fun l hl => ?_
    have := h l hl; cases this

/-- **The operand forms for any set of code labels.** -/
theorem itemRefsOk_true {code : Kraken.Label → Bool} {it : Item}
    (h : itemRefsOk (fun _ => true) it = true) : itemRefsOk code it = true := by
  unfold itemRefsOk at h ⊢
  split
  · rename_i i
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h ⊢
    rcases h with h | ⟨h1, h2⟩
    · exact .inl h
    · refine .inr ⟨h1, fun c hc => ?_⟩
      obtain ⟨t1, t2⟩ := h2 c hc
      exact ⟨t1, constOk_true t2⟩
  · exact constOk_true h
  · rfl

theorem frB_refs {x : Instr} (h : frB (.instr x) = true) (code : Kraken.Label → Bool) :
    itemRefsOk code (.kraken (.instr x)) = true := by
  simp only [frB, Bool.and_eq_true] at h
  exact itemRefsOk_true h.1

theorem frB_names {x : Instr} (h : frB (.instr x) = true) (hj : isJump x = false) :
    ∀ l ∈ AArch64.instrRefs x, FnPart.isReservedName l = false := by
  simp only [frB, Bool.and_eq_true, hj, Bool.false_or, List.all_eq_true, Bool.not_eq_true'] at h
  exact h.2

/-! ## No page subtraction -/

/-- A directive other than `sub sp, sp, #…, lsl #12` (so other than `Gen.subsp1`). -/
def notSub : Directive → Bool
  | .instr ⟨.W64, .SUB_e (.low .SP _) (.low .SP _) (.imm ⟨_, .S12⟩)⟩ => false
  | _ => true

theorem notSub_mem {D : List Directive} (h : D.all notSub = true) : subsp1 ∉ D := fun hm => by
  have := List.all_eq_true.mp h _ hm
  simp [subsp1, subImm, imm12, notSub, Emit.ins, spReg] at this

theorem movInto_notSub (r : XReg) (n : Nat) : (movInto r n).all notSub = true := by
  unfold movInto
  split
  · rfl
  · simp only [List.all_cons, List.all_map, Bool.and_eq_true]
    exact ⟨rfl, List.all_eq_true.mpr fun _ _ => rfl⟩

theorem addSp_notSub (a : Adjust) : (addSp a).all notSub = true := by
  cases a <;> simp only [addSp, List.all_cons, List.all_nil, List.all_append, movInto_notSub,
    Bool.true_and, Bool.and_true]
  · rfl
  · split <;> rfl
  · rfl

theorem reloadsProg_notSub (depth : Nat) :
    ∀ (regs : List (XReg × Nat × List CfiDirective)), (reloadsProg depth regs).prog.all notSub
  | [] => rfl
  | [y] => by simp [reloadsProg_one]; rfl
  | y :: z :: rest => by
    rw [reloadsProg_cons₂, List.all_append, reloadsProg_notSub depth rest]
    rfl

theorem epilogue_steps (cfg : FrameConfig) :
    ∀ s ∈ cfg.epilogue, (∃ n, s = .up n) ∨ (∃ n, s = .popRecord n) ∨ s = .fromFp := by
  unfold FrameConfig.epilogue epilogueOf
  split
  all_goals (try split)
  all_goals simp
  all_goals (try (rintro s (⟨a, -, rfl⟩ | rfl) <;> simp))
  all_goals (try (rintro s (⟨a, -, rfl⟩ | ⟨rfl⟩) <;> simp))

theorem upStep_notSub {s : Step} (h : (∃ n, s = .up n) ∨ (∃ n, s = .popRecord n) ∨ s = .fromFp) :
    (stepProg defaultProbeLabel s).all notSub = true := by
  rcases h with ⟨n, rfl⟩ | ⟨n, rfl⟩ | rfl
  · exact addSp_notSub _
  · rfl
  · rfl

theorem leaveProg_notSub (cfg : FrameConfig) : (geometry cfg).leaveProg.all notSub = true := by
  have hs := epilogue_steps cfg
  rcases List.eq_nil_or_concat (geometry cfg).epilogue with h | ⟨init, last, h⟩
  · rw [Geometry.leaveProg_eq_nil _ h]; exact reloadsProg_notSub _ _
  · rw [List.concat_eq_append] at h
    have hs' : ∀ s ∈ init ++ [last], _ := fun s hm =>
      hs s (by rw [← geometry_epilogue, h]; exact hm)
    rw [Geometry.leaveProg_eq_snoc _ h]
    simp only [List.all_append, Geometry.reloadProg,
      upStep_notSub (hs' last (by simp)), Bool.and_true, List.all_flatMap, Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr fun s hm => ?_, reloadsProg_notSub _ _⟩
    exact upStep_notSub (hs' s (List.mem_append_left _ hm))

theorem guardAddrProg_notSub : guardAddrProg.all notSub = true := by
  simp only [guardAddrProg, Emit.gotLoad]; rfl

theorem canaryAddrProg_notSub (co : Nat) : (canaryAddrProg co).all notSub = true := by
  unfold canaryAddrProg
  split
  · rfl
  · rw [List.all_append, movInto_notSub]; rfl

theorem slotAddrProg_notSub (sl : CanarySlot) : (slotAddrProg sl).all notSub = true := by
  cases sl
  · exact canaryAddrProg_notSub _
  · rfl

theorem canaryAccess_notSub (sl : CanarySlot) :
    notSub (canaryStr sl) = true ∧ notSub (canaryLdr sl) = true := by
  cases sl
  · refine ⟨?_, ?_⟩ <;> simp only [canaryStr, canaryLdr] <;> unfold canaryMem <;> split <;> rfl
  · exact ⟨rfl, rfl⟩

theorem canaryStoreProg_notSub (sl : CanarySlot) : (canaryStoreProg sl).all notSub = true := by
  simp only [canaryStoreProg, List.all_append, guardAddrProg_notSub, slotAddrProg_notSub,
    List.all_cons, List.all_nil, (canaryAccess_notSub _).1, Bool.true_and, Bool.and_true]
  rfl

theorem canaryCheckProg_notSub (sl : CanarySlot) (ok : Kraken.Label) :
    (canaryCheckProg sl ok).all notSub = true := by
  simp only [canaryCheckProg, canaryCmpProg, List.all_append, guardAddrProg_notSub,
    slotAddrProg_notSub, List.all_cons, List.all_nil, (canaryAccess_notSub _).2, Bool.true_and,
    Bool.and_true]
  rfl

theorem retProg_notSub (p : Option PacRet) : (retProg p).all notSub = true := by
  rcases p with _ | _ | _ <;> rfl

theorem markProg_notSub (m : Nat) : (markProg m).all notSub = true := by
  simp only [markProg, storeMark, fpBelowX17, List.all_cons]
  split
  · rfl
  · simp only [List.all_append, movInto_notSub, Bool.true_and]; rfl

theorem releaseProg_notSub (m : Nat) (lbl : String) : (releaseProg m lbl).all notSub = true := by
  simp only [releaseProg, loadMark, fpBelowX17, List.all_append]
  split
  · rfl
  · simp only [List.all_append, movInto_notSub, Bool.true_and]; rfl

theorem dynCheck_notSub (size : DynSize) (k O : Nat) (lbl : String) :
    (dynCheck size k O lbl).all notSub = true := by
  simp only [dynCheck, List.all_append]
  have h1 : size.prep.all notSub = true := by
    cases size
    · rfl
    · exact movInto_notSub _ _
  have h2 : (subsOut O).all notSub = true := by
    unfold subsOut; split
    · rfl
    · rw [List.all_append, movInto_notSub]; rfl
  rw [h1, h2]; rfl

theorem dynResult_notSub (O : Nat) (dst : XReg) : (dynResult O dst).all notSub = true := by
  unfold dynResult; split
  · rfl
  · rw [List.all_append, movInto_notSub]; rfl

/-! ## Loop-free code -/

theorem loopFree_append {A B : List Directive} (hA : LoopFree A) (hB : LoopFree B)
    (hs : ∀ l, A.getLast? = some (.label l) → B[0]? ≠ some subsp1) : LoopFree (A ++ B) := by
  intro i l h1 h0
  simp only [List.length_append]
  by_cases hi : i + 1 < A.length
  · rw [List.getElem?_append_left hi] at h1
    rw [List.getElem?_append_left (by omega)] at h0
    have := hA i l h1 h0; omega
  · by_cases hi' : i < A.length
    · have he : i = A.length - 1 := by omega
      rw [List.getElem?_append_left hi'] at h0
      rw [List.getElem?_append_right (by omega), show i + 1 - A.length = 0 by omega] at h1
      exact absurd h1 (hs l (by rw [List.getLast?_eq_getElem?, ← he]; exact h0))
    · rw [List.getElem?_append_right (by omega)] at h0
      rw [List.getElem?_append_right (by omega), show i + 1 - A.length = i - A.length + 1 by
        omega] at h1
      have := hB (i - A.length) l h1 h0; omega

theorem loopFree_notSub {D : List Directive} (h : D.all notSub = true) : LoopFree D :=
  loopFree_of (notSub_mem h)

theorem loopFree_loopTail (lbl : Kraken.Label) : LoopFree (loopTail lbl) := by
  intro i l h1 h0
  match i, h1, h0 with
  | 0, _, _ => simp [loopTail]
  | 1, _, h0 => simp [loopTail, subsp1, subImm, Emit.ins] at h0
  | 2, _, h0 => simp [loopTail, probeInstr, Emit.ins] at h0
  | 3, _, h0 => simp [loopTail, subImm, Emit.ins] at h0
  | 4, h1, _ => simp [loopTail] at h1
  | _ + 5, h1, _ => simp [loopTail] at h1

/-- The dynamic allocation's code: the checks, the descent's head, its probe loop, the rest. -/
theorem dynAllocProg_split (size : DynSize) (k O : Nat) (lbl : String) (dst : XReg) :
    dynAllocProg size k O lbl ++ dynResult O dst =
      (dynCheck size k O lbl ++ [Emit.ins (.SUB_e (xs .X17) spReg x16uxtx),
        Emit.ins (.UBFM (xz .X16) (xz .X17) 12 63),
        Emit.ins (.AND_i (xs .X17) (xz .X17) (.int64 (.ofNat 4095))),
        Emit.ins (.CBZ (xz .X16) (.label (dynRest lbl)))]) ++
      (loopTail (dynLoopLabel lbl) ++
        ([.label (dynRest lbl), Emit.ins (.CBZ (xz .X17) (.label (dynDone lbl))),
          Emit.ins (.SUB_e spReg spReg (extX .X17)), probeInstr, .label (dynDone lbl)] ++
          dynResult O dst)) := by
  simp [dynAllocProg, dynDescent, loopTail, subsp1]

theorem dynAlloc_loopFree (size : DynSize) (k O : Nat) (lbl : String) (dst : XReg) :
    LoopFree (dynAllocProg size k O lbl ++ dynResult O dst) := by
  rw [dynAllocProg_split]
  have hA : (dynCheck size k O lbl ++ [Emit.ins (.SUB_e (xs .X17) spReg x16uxtx),
        Emit.ins (.UBFM (xz .X16) (xz .X17) 12 63),
        Emit.ins (.AND_i (xs .X17) (xz .X17) (.int64 (.ofNat 4095))),
        Emit.ins (.CBZ (xz .X16) (.label (dynRest lbl)))]).all notSub = true := by
    rw [List.all_append, dynCheck_notSub]; rfl
  have hC : ([.label (dynRest lbl), Emit.ins (.CBZ (xz .X17) (.label (dynDone lbl))),
          Emit.ins (.SUB_e spReg spReg (extX .X17)), probeInstr, .label (dynDone lbl)] ++
          dynResult O dst).all notSub = true := by
    rw [List.all_append, dynResult_notSub]; rfl
  refine loopFree_append (loopFree_notSub hA)
    (loopFree_append (loopFree_loopTail _) (loopFree_notSub hC) fun l h => ?_) fun l h => ?_
  · simp [loopTail, Emit.ins] at h
  · simp [Emit.ins] at h

theorem dynAlloc_head (size : DynSize) (k O : Nat) (lbl : String) (dst : XReg) :
    (dynAllocProg size k O lbl ++ dynResult O dst)[0]? ≠ some subsp1 := by
  intro h
  have hm : subsp1 ∈ dynCheck size k O lbl := by
    have hne : dynCheck size k O lbl ≠ [] := by simp [dynCheck]
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    simp only [dynAllocProg, hx, List.cons_append, List.getElem?_cons_zero,
      Option.some.injEq] at h
    rw [hx, h]; exact List.mem_cons_self
  exact notSub_mem (dynCheck_notSub size k O lbl) hm

end AArch64Asm.Pac.Gen
