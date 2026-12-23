/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.DynBody
import all Kraken.Separation
import all Kraken.Mem

/-!
# Example: two scopes of a dynamic area, end to end

Milestone 21, step 21.5b: a function with a dynamic area, its body proved part by part
(`AArch64Asm.Frame.Proof.DynBody`), through both function contracts.

The function `exs_fn` has the frame `{ dynamic := true, slots := [{ size := 8 }] }` (the slot
is the mark's) and the body

    mark 0; dynAlloc 16 into x9; release 0; mark 0; dynAlloc x0 into x9; release 0

two sequential scopes, the second of a size from a register. `exs_body`, for any invariant and
stop that `BodyFrame` allows: the first scope runs to its end, back in the body's starting
frame; the second runs to the function's exit when `x0` fits the reservation `e`, and stops at
its allocation's `brk` when `x0` is above the body's `sp`.

* `exs_correct` (`function_correct_dyn`): every aligned run returns to `ra` with
  `AAPCS64.Ret` and `x0` as on entry, or stops at a trap of the body;
* `exs_returns` and `exs_traps`: when `x0` fits, the run returns; when it is above `sp`, it
  traps, at the second allocation's `brk` (body index 40, `exs_trapAt`) with `sp` the body's
  `B` and `x0` as on entry;
* `exs_correctP` (`functionP_correct_dyn`): for a return address out of the prologue and the
  epilogue's tail (anywhere in the body will do, as for a recursive call's), `FnSegInvD` at every
  state of the run, `BodyInvPD` in the body throughout both scopes, with `sp` within the
  reservation at every state of the descents.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open VerifiedAsm
open AArch64Asm.Link

@[expose] public section

namespace AArch64Asm.Frame.DynScopeExample

/-! ## The function -/

/-- The frame: dynamic, with one 8-byte local, the mark slot. -/
def exsCfg : CheckedFrameConfig := ⟨{ dynamic := true, slots := [{ size := 8 }] }, by decide⟩

/-- `mark 0`: `mov x16, sp; stur x16, [x29, #-16]`. -/
def exsMark : Fragment := { prog := markProg 16, clobbers := markClobbers }

/-- `dynAlloc 16` into `x9`. -/
def exsA1 : Fragment :=
  { prog := dynAllocProg (.imm 16) 4 0 ".La" ++ dynResult 0 .X9, clobbers := dynClobbers .X9 }

/-- `release 0`. -/
def exsR1 : Fragment := { prog := releaseProg 16 ".Lr", clobbers := releaseClobbers }

/-- `dynAlloc x0` into `x9`. -/
def exsA2 : Fragment :=
  { prog := dynAllocProg (.reg .X0) 4 0 ".Lb" ++ dynResult 0 .X9, clobbers := dynClobbers .X9 }

/-- `release 0`, a second time. -/
def exsR2 : Fragment := { prog := releaseProg 16 ".Ls", clobbers := releaseClobbers }

/-- The body: two scopes in a row, `mark 0; dynAlloc 16; release 0`, then
`mark 0; dynAlloc x0; release 0`. -/
def exsParts : List FnPart :=
  [.mark 0 exsMark, .dynAlloc (.imm 16) .X9 ".La" 4 exsA1, .release 0 ".Lr" exsR1,
   .mark 0 exsMark, .dynAlloc (.reg .X0) .X9 ".Lb" 4 exsA2, .release 0 ".Ls" exsR2]

/-- The first scope's parts. -/
def exsScope1 : List FnPart :=
  [.mark 0 exsMark, .dynAlloc (.imm 16) .X9 ".La" 4 exsA1, .release 0 ".Lr" exsR1]

theorem exs_parts : exsParts = exsScope1 ++
    [.mark 0 exsMark, .dynAlloc (.reg .X0) .X9 ".Lb" 4 exsA2, .release 0 ".Ls" exsR2] := rfl

theorem exs_dynamic : exsCfg.cfg.dynamic = true := rfl

theorem exs_mark : mark exsCfg.cfg 0 = .ok exsMark := rfl
theorem exs_a1 : dynAlloc exsCfg.cfg (.imm 16) .X9 ".La" 4 = .ok exsA1 := rfl
theorem exs_r1 : release exsCfg.cfg 0 ".Lr" = .ok exsR1 := rfl
theorem exs_a2 : dynAlloc exsCfg.cfg (.reg .X0) .X9 ".Lb" 4 = .ok exsA2 := rfl
theorem exs_r2 : release exsCfg.cfg 0 ".Ls" = .ok exsR2 := rfl

/-- Counting a label's definitions, one insertion at a time. -/
theorem foldl_count (a : Kraken.Label) : ∀ (ls : List Kraken.Label)
    (m : Std.HashMap Kraken.Label Nat),
    (ls.foldl (fun m l => m.insert l (m.getD l 0 + 1)) m).getD a 0 = m.getD a 0 + ls.count a
  | [], m => by simp
  | l :: ls, m => by
    rw [List.foldl_cons, foldl_count a ls, Std.HashMap.getD_insert, List.count_cons]
    by_cases h : l = a
    · subst h; simp; omega
    · have : (l == a) = false := by simpa using h
      simp [this]

theorem foldl_parts_count (a : Kraken.Label) : ∀ (ps : List FnPart)
    (m : Std.HashMap Kraken.Label Nat),
    (ps.foldl (fun m p => p.dynLabels.foldl (fun m l => m.insert l (m.getD l 0 + 1)) m) m).getD
      a 0 = m.getD a 0 + (ps.flatMap FnPart.dynLabels).count a
  | [], m => by simp
  | p :: ps, m => by
    rw [List.foldl_cons, foldl_parts_count a ps, foldl_count, List.flatMap_cons, List.count_append]
    omega

/-- **How many times the body defines a label**: once for each of the dynamic-area parts' labels
(`Frame.function`'s check). -/
theorem exs_dynCount (a : Kraken.Label) :
    (FnPart.bodyDynCount exsParts).getD a 0 = (exsParts.flatMap FnPart.dynLabels).count a := by
  rw [FnPart.bodyDynCount, foldl_parts_count, Std.HashMap.getD_empty, Nat.zero_add]

theorem exs_once : ∀ p ∈ exsParts, ∀ l ∈ FnPart.dynLabels p,
    (exsParts.flatMap FnPart.dynLabels).count l = 1 := by
  decide +kernel

theorem exs_problem : ∀ p ∈ exsParts,
    p.problem? (FnPart.Ctx.of exsCfg.cfg "exs_fn" exsParts) = none := by
  intro p hp
  have hone := exs_once p hp
  have hdefs : FnPart.bodyLabels exsParts = ∅ := rfl
  have hLa : Names.isLocalLabel ".La" = true := by simp [Names.isLocalLabel]
  have hLr : Names.isLocalLabel ".Lr" = true := by simp [Names.isLocalLabel]
  have hLb : Names.isLocalLabel ".Lb" = true := by simp [Names.isLocalLabel]
  have hLs : Names.isLocalLabel ".Ls" = true := by simp [Names.isLocalLabel]
  have hempty : (∅ : Std.HashSet Kraken.Label).contains = fun _ => false :=
    funext fun _ => Std.HashSet.contains_empty
  have hnone : ∀ ls : List Kraken.Label,
      (∀ l ∈ ls, (exsParts.flatMap FnPart.dynLabels).count l = 1) →
      ls.find? (fun l => decide ¬(exsParts.flatMap FnPart.dynLabels).count l = 1) = none :=
    fun _ h => List.find?_eq_none.mpr fun l hl => by simp [h l hl]
  simp only [exsParts, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [FnPart.problem?, FnPart.dynProblem, FnPart.Ctx.of, hdefs,
      show markIn (DynCtx.of exsCfg.cfg) 0 = .ok exsMark from rfl,
      show dynAllocIn (DynCtx.of exsCfg.cfg) (.imm 16) .X9 ".La" 4 = .ok exsA1 from rfl,
      show dynAllocIn (DynCtx.of exsCfg.cfg) (.reg .X0) .X9 ".Lb" 4 = .ok exsA2 from rfl,
      show releaseIn (DynCtx.of exsCfg.cfg) 0 ".Lr" = .ok exsR1 from rfl,
      show releaseIn (DynCtx.of exsCfg.cfg) 0 ".Ls" = .ok exsR2 from rfl,
      exs_dynCount, ne_eq, not_true_eq_false, ↓reduceIte, hempty]
    rw [hnone (FnPart.fragLabels _) hone]
    simp only [Option.filter_some, hLa, hLr, hLb, hLs, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    decide +kernel

theorem exs_guard : guardCheck exsCfg "exs_fn" exsParts = true := by decide +kernel

/-- The emission's boundary-rows check accepts the function (`boundaryRows`, evaluated). -/
theorem exs_rows : boundaryRows exsCfg exsParts = true := by decide +kernel

theorem exs_function : ∃ items, Frame.function exsCfg.cfg "exs_fn" exsParts = .ok items := by
  have h := exs_problem
  simp only [Frame.function, Frame.functionWith, FrameConfig.checked_cfg, bind, Except.bind,
    exs_guard, exs_rows, Bool.or_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  generalize FnPart.Ctx.of exsCfg.cfg "exs_fn" exsParts = cx at h ⊢
  simp only [exsParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨h0, h1, h2, -, h4, h5⟩ := h
  simp only [exsParts, List.forIn_cons, List.forIn_nil, h0, h1, h2, h4, h5]
  exact ⟨_, rfl⟩

theorem exs_exits : exits exsCfg exsParts = [63] := rfl

/-! ## The body -/

/-- What the function returns: `x0` as on entry, when the second block fits the reservation. -/
def exsQ (e : Nat) (t s : MachineData) : Prop :=
  s.regs.X0 = t.regs.X0 ∧ t.regs.X0.toBitVec.toNat + 16 ≤ e

/-- **The body's one trap that a run reaches**: the second allocation's `brk`, at body index
`|bodyProg (exsScope1 ++ [mark 0])| + dynTrapIdx (.reg .X0) 0 = 40`. -/
theorem exs_trapAt : DynTrapAt exsCfg exsParts 40 := by
  have h := DynTrapAt.of_dynAlloc (c := exsCfg) (pre := exsScope1 ++ [FnPart.mark 0 exsMark])
    (post := [FnPart.release 0 ".Ls" exsR2]) exs_a2
  exact h

/-- What a trap shows: it is the second allocation's `brk` (index 40), the second block's size
`x0` (as on entry) is above the body's `sp` `B`, and `sp` is still `B` (so aligned): the first
scope gave its block back and the failed check moved nothing. -/
def exsTr (t : MachineData) (i : Nat) (s : MachineData) : Prop :=
  i = 40 ∧
    ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec).toNat < t.regs.X0.toBitVec.toNat ∧
    s.regs.SP.toBitVec = (geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec ∧
    s.regs.X0 = t.regs.X0 ∧ SpAligned s

/-- `FunctionContractD`'s final states of the body, for this function. -/
def exsPost (before fl after : Code) [Layout (before ++ (fl ++ after))] (e : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  (atExitD exsCfg.cfg t (fun pc => ∃ j ∈ exits exsCfg exsParts,
      pc = (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter exsCfg).prog.length + j)) st ∧
    (∃ L Out gh, FrameInvD exsCfg.cfg e L Out R ra gh t st.data) ∧ exsQ e t st.data ∧
    SpAligned st.data) ∨
  (∃ i, DynTrapAt exsCfg exsParts i ∧ st.pc = (before ++ (fl ++ after)).toExecutable.addrOf
      (before.length + (enter exsCfg).prog.length + i) ∧ exsTr t i st.data)

/-- **The body, from the prologue's end, with any invariant and stop that `BodyFrame` allows**:
the first scope (16 bytes) runs to its end, back in the body's starting frame; the second
(`x0` bytes) runs to its end and the function's exit when `x0` fits the reservation, and
stops at its allocation's `brk` when `x0` is above `sp`. -/
theorem exs_body [PACFunction] {before fl after : Code} [WellFormedLayout (before ++ (fl ++ after))]
    {Rs : SymbolResolver} {e : Nat} {R : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    {I stop : MachineState → Prop}
    (hB : BodyFrame exsCfg exsParts before fl after Rs e R ra t I stop)
    (hlink : LinkedAs (fnProg exsCfg "exs_fn" exsParts) fl) (he : 16 ≤ e)
    (hx : t.regs.X0.toBitVec.toNat + 16 ≤ e ∨
      ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec).toNat < t.regs.X0.toBitVec.toNat)
    {s : MachineData} (hinv : FrameInv exsCfg.cfg e R ra t s) (hargs : SameArgs t s) :
    Always I (gstepUntil (alignedMachine Rs) SpAligned
        (before ++ (fl ++ after)).toExecutable stop)
      (exsPost before fl after e R ra t)
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter exsCfg).prog.length)⟩ := by
  rw [show (enter exsCfg).prog.length = headLen exsCfg from rfl]
  have hD0 := FrameInv.toD exs_dynamic hinv
  have hroom := hD0.2.2.1
  have hN0 : exsCfg.cfg.N ≤ t.regs.SP.toBitVec.toNat := by
    simp only [geometry_N] at hroom; omega
  obtain ⟨hBv, -, -⟩ := dyn_geometry exs_dynamic hN0
  have hNv : exsCfg.cfg.N = 32 := rfl
  have hBa := hD0.bodySp_aligned
  have hBlt := ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec).isLt
  have hpad : exsCfg.cfg.outPad = 0 := rfl
  have hreal : exsCfg.cfg.realignMax = 0 := rfl
  simp only [geometry_N, hNv, hreal] at hroom
  -- The locals: the mark slot's 8 bytes and the other 8.
  have hA : (geometry exsCfg.cfg).markAddr t.regs.SP.toBitVec 0 =
      (geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec + .ofNat 64 0 := by
    simp only [Geometry.markAddr, Geometry.bodyAddr]
    rw [show (geometry exsCfg.cfg).bodyBase = 0 from rfl,
      show (geometry exsCfg.cfg).slotOff 0 = 0 from rfl]
    simp
  have hD := hD0.mono_locals (L' := Owned 8 ((geometry exsCfg.cfg).markAddr
      t.regs.SP.toBitVec 0) ⋆ Owned 8 ((geometry exsCfg.cfg).markAddr t.regs.SP.toBitVec 0 +
        .ofNat 64 8)) fun m hm => by
    rw [hA, ← Owned.split 8 8 _ (by decide)]
    exact hm
  -- The first scope: 16 bytes.
  rw [show before.length + headLen exsCfg = before.length +
    headLen exsCfg + (bodyProg exsCfg []).length from rfl]
  refine body_scope (pre := []) hB hlink rfl exs_mark exs_a1 exs_r1 (.ofNat 64 16) hD rfl
    (by simp only [dynSp_nil]; simp; omega) (by rw [hpad]; exact Nat.zero_le _) ?_
    fun u3 hF3 hr3 => ?_
  · rw [dynSp_nil, dynTarget_toNat _ _ _ _ (by rw [hpad]; exact Nat.zero_le _),
      dynBlock_toNat _ _ (by decide), hpad, BitVec.toNat_sub]
    simp only [alignDown, BitVec.toNat_ofNat, show (2 : Nat) ^ max 4 4 = 16 from rfl]
    rw [hNv] at hBv
    generalize ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec).toNat = b at *
    omega
  -- The second scope: `x0` bytes, `x0` as on entry.
  have hx0 : (u3.regs.getXReg .X0).toBitVec = t.regs.X0.toBitVec := by
    rw [hr3 .X0 (by decide) (by decide) (by decide)]
    exact congrArg UInt64.toBitVec hargs.1
  have hl1 : (bodyProg exsCfg exsScope1).length = 32 := rfl
  have hlm : exsMark.prog.length = 2 := rfl
  have hla1 : exsA1.prog.length = 24 := rfl
  have hla2 : exsA2.prog.length = 23 := rfl
  have hlr : exsR1.prog.length = 6 := rfl
  have hlr2 : exsR2.prog.length = 6 := rfl
  rw [show before.length + headLen exsCfg + (bodyProg exsCfg []).length +
    exsMark.prog.length + exsA1.prog.length + exsR1.prog.length = before.length +
      headLen exsCfg + (bodyProg exsCfg exsScope1).length by
    rw [hl1, hlm, hla1, hlr]; rfl]
  rw [dynSp_nil] at hF3
  rcases hx with hfit | hbig
  · refine body_scope (pre := exsScope1) (post := []) hB hlink exs_parts exs_mark exs_a2 exs_r2
      (u3.regs.getXReg .X0).toBitVec hF3 rfl ?_ (by rw [hpad]; exact Nat.zero_le _) ?_
      fun u6 hF6 hr6 => ?_
    · rw [dynSp_nil, hx0]; omega
    · rw [dynSp_nil, dynTarget_toNat _ _ _ _ (by rw [hpad]; exact Nat.zero_le _),
        dynBlock_toNat _ _ (by decide), hpad, BitVec.toNat_sub, hx0]
      simp only [alignDown, show (2 : Nat) ^ max 4 4 = 16 from rfl]
      rw [hNv] at hBv
      have := t.regs.X0.toBitVec.isLt
      generalize ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec).toNat = b at *
      generalize t.regs.X0.toBitVec.toNat = x at *
      omega
    -- The exit, at the body's end.
    rw [show before.length + headLen exsCfg + (bodyProg exsCfg exsScope1).length +
      exsMark.prog.length + exsA2.prog.length + exsR2.prog.length = before.length +
        headLen exsCfg + 63 by rw [hl1, hlm, hla2, hlr2]]
    have h63 : 63 ∈ exits exsCfg exsParts := by rw [exs_exits]; simp
    refine body_exit hB exs_dynamic hlink h63 hF6.frameMem hF6.x29_dynFp hF6.sp_aligned
      hF6.inReserve
      (Or.inl ⟨⟨⟨63, h63, rfl⟩, hF6.x29_dynFp⟩, ⟨_, _, _, hF6⟩, ⟨?_, hfit⟩, hF6.sp_aligned⟩)
    show u6.regs.getXReg .X0 = t.regs.X0
    rw [hr6 .X0 (by decide) (by decide) (by decide), hr3 .X0 (by decide) (by decide) (by decide)]
    exact hargs.1
  · refine body_scope_trap (pre := exsScope1) (post := [.release 0 ".Ls" exsR2])
      (Q := exsPost before fl after e R ra t) hB hlink exs_parts exs_mark exs_a2 hF3
      (fun h => ?_) ?_
    · have h1 := h.1
      simp only [DynSize.value, hx0, dynSp_nil] at h1
      omega
    intro u hu hsp
    refine Or.inr ⟨40, exs_trapAt, ?_, rfl, hbig, ?_, ?_⟩
    · exact congrArg (before ++ (fl ++ after)).toExecutable.addrOf (by rw [hl1, hlm]; rfl)
    · show u.regs.SP.toBitVec = _
      rw [hsp]; exact hF3.2.2.2.1
    · refine ⟨?_, ?_⟩
      · show u.regs.getXReg .X0 = t.regs.X0
        rw [hu .X0 (by decide) (by decide), hr3 .X0 (by decide) (by decide) (by decide)]
        exact hargs.1
      · show u.regs.SP.toBitVec.toNat % 16 = 0
        rw [hsp]; exact hF3.sp_aligned

/-! ## The function's contracts -/

theorem exsQ_keep (e : Nat) (t s s' : MachineData) (hag : Clobbers.AgreeOn { xregs := [.X0] } s s')
    (_ : memory s' = memory s) (hq : exsQ e t s) : exsQ e t s' :=
  ⟨(show s'.regs.getXReg .X0 = s.regs.getXReg .X0 from hag.1 .X0 (by simp)).trans hq.1, hq.2⟩

/-- **The function, end to end** (`function_correct_dyn`, its body premise met by `exs_body`):
in every unit `before ++ (fnProg exsCfg "exs_fn" exsParts ++ after)`, at every layout and
against every resolver, from `AAPCS64.Call` with room for the frame and a reservation `e` of 16
bytes at least, when `x0` fits the reservation or is above the body's `sp`, every aligned run
returns to `ra` with `AAPCS64.Ret` and `x0` as on entry (`exsQ`), or stops at a trap of the body:
the second allocation's `brk`, with `x0` above the body's `sp`, `sp` there and `x0` kept
(`exsTr`). -/
theorem exs_correct [PACFunction] (before after : Code)
    [WellFormedLayout (before ++ (fnProg exsCfg "exs_fn" exsParts ++ after))] (Rs : SymbolResolver)
    (e : Nat) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hroom : (geometry exsCfg.cfg).N + exsCfg.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (he : 16 ≤ e)
    (hx : t.regs.X0.toBitVec.toNat + 16 ≤ e ∨
      ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec).toNat < t.regs.X0.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed exsCfg.cfg e t) R ra t) :
    let W := before ++ (fnProg exsCfg "exs_fn" exsParts ++ after)
    Eventually (alignedStep Rs W.toExecutable)
      (fun st => (st.pc = ra ∧ SpAligned st.data ∧
          AAPCS64.Ret (stackNeed exsCfg.cfg e t) R ra t st.data ∧ exsQ e t st.data) ∨
        ∃ i, DynTrapAt exsCfg exsParts i ∧
          st.pc = W.toExecutable.addrOf (before.length + (enter exsCfg).prog.length + i) ∧
          exsTr t i st.data)
      ⟨t, W.toExecutable.addrOf before.length⟩ := by
  intro W
  have hlr : exsCfg.cfg.lr t.pauth ra t.regs.SP.toBitVec = ra := Pac.lr_noPac rfl _ _ _
  have hhl : headLen exsCfg = (enter exsCfg).prog.length := rfl
  have hfn := function_correct_dyn exsCfg exsParts before (fnProg exsCfg "exs_fn" exsParts) after
    Rs e R R ra (exsQ e) exsTr { xregs := [.X0] } t "exs_fn" (fun _ => False)
  simp only [hlr, hhl] at hfn
  refine eventually_weaken _ _ _ _ (fun st h => ?_) (hfn exs_dynamic rfl exs_function
    (LinkedAs.refl _) (fun _ h => h.elim) (by decide) (exsQ_keep e t) hroom
    (fun h => absurd h (by decide))
    (fun _ hinv hargs _ => Always.mono (fun _ h => h) (fun _ _ _ h => h) (fun _ _ h => by
        rcases h with ⟨h1, h2, h3, h4⟩ | h
        · exact .inl ⟨h1, h2, h3, h4, fun h => absurd h (by decide)⟩
        · exact .inr h)
      (exs_body (BodyFrame.D exs_dynamic) (LinkedAs.refl _) he hx hinv hargs))
    hcall)
  rcases h with ⟨h1, h2, h3, h4, -⟩ | h
  · exact .inl ⟨h1, h2, h3, h4⟩
  · exact .inr h

theorem exs_bodySp {t : MachineData} {e : Nat}
    (hroom : (geometry exsCfg.cfg).N + exsCfg.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat) :
    e ≤ ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec).toNat := by
  have hN0 : exsCfg.cfg.N ≤ t.regs.SP.toBitVec.toNat := by
    simp only [geometry_N] at hroom; omega
  obtain ⟨hBv, -, -⟩ := dyn_geometry exs_dynamic hN0
  simp only [geometry_N] at hroom
  omega

/-- **When `x0` fits, the function returns**, with `AAPCS64.Ret` and `x0` as on entry. -/
theorem exs_returns [PACFunction] (before after : Code)
    [WellFormedLayout (before ++ (fnProg exsCfg "exs_fn" exsParts ++ after))] (Rs : SymbolResolver)
    (e : Nat) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hroom : (geometry exsCfg.cfg).N + exsCfg.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hfit : t.regs.X0.toBitVec.toNat + 16 ≤ e)
    (hcall : AAPCS64.Call (stackNeed exsCfg.cfg e t) R ra t) :
    let W := before ++ (fnProg exsCfg "exs_fn" exsParts ++ after)
    Eventually (alignedStep Rs W.toExecutable)
      (fun st => st.pc = ra ∧ SpAligned st.data ∧
        AAPCS64.Ret (stackNeed exsCfg.cfg e t) R ra t st.data ∧ st.data.regs.X0 = t.regs.X0)
      ⟨t, W.toExecutable.addrOf before.length⟩ :=
  eventually_weaken _ _ _ _ (fun _ h => h.elim (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      fun ⟨_, _, _, _, h, _⟩ => absurd h (by have := exs_bodySp hroom; omega))
    (exs_correct before after Rs e R ra t hroom (by omega) (.inl hfit) hcall)

/-- **When `x0` is above the body's `sp`, the function traps**: every run stops at the second
allocation's `brk` (body index 40, the unit's `before.length + 44`), with `sp` the body's `B`
(unchanged by the failed check, and the first scope's block given back) and `x0` as on
entry. -/
theorem exs_traps [PACFunction] (before after : Code)
    [WellFormedLayout (before ++ (fnProg exsCfg "exs_fn" exsParts ++ after))] (Rs : SymbolResolver)
    (e : Nat) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hroom : (geometry exsCfg.cfg).N + exsCfg.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (he : 16 ≤ e)
    (hbig : ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec).toNat < t.regs.X0.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed exsCfg.cfg e t) R ra t) :
    let W := before ++ (fnProg exsCfg "exs_fn" exsParts ++ after)
    Eventually (alignedStep Rs W.toExecutable)
      (fun st => st.pc = W.toExecutable.addrOf (before.length + (enter exsCfg).prog.length + 40) ∧
        W[before.length + (enter exsCfg).prog.length + 40]? = some trapInstr ∧
        st.data.regs.SP.toBitVec = (geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec ∧
        st.data.regs.X0 = t.regs.X0)
      ⟨t, W.toExecutable.addrOf before.length⟩ :=
  eventually_weaken _ _ _ _ (fun _ h => h.elim
      (fun h => absurd h.2.2.2.2 (by have := exs_bodySp hroom; omega))
      fun ⟨_, _, hpc, hi, _, hsp, hx0, _⟩ => by
        subst hi
        exact ⟨hpc, DynTrapAt.brk_at (LinkedAs.refl _) exs_trapAt, hsp, hx0⟩)
    (exs_correct before after Rs e R ra t hroom he (.inr hbig) hcall)

theorem exs_length : (fnProg exsCfg "exs_fn" exsParts).length = 70 := by decide +kernel

/-- **The function, at trace level** (`functionP_correct_dyn`, its body premise met by
`exs_body`): for a return address out of the prologue (`n < 4`) and past the epilogue's first
instruction (`68 ≤ n < 70`; the body's addresses are allowed, as a recursive call's return
would be: the body's states are told from the return by `sp`, `BodyFrame.PD`), every aligned
run's every state, up to the return or a trap, has `FnSegInvD` (the prologue's and epilogue's
states, and `BodyInvPD` in the body: the unwind cells hold and `sp` is within the reservation
throughout both scopes, the allocations' descent loops and the trap path included), and it ends
as `exs_correct` says. -/
theorem exs_correctP [PACFunction] (before after : Code)
    [WellFormedLayout (before ++ (fnProg exsCfg "exs_fn" exsParts ++ after))] (Rs : SymbolResolver)
    (e : Nat) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hroom : (geometry exsCfg.cfg).N + exsCfg.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (he : 16 ≤ e)
    (hx : t.regs.X0.toBitVec.toNat + 16 ≤ e ∨
      ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec).toNat < t.regs.X0.toBitVec.toNat)
    (hra : ∀ n < 70, (n < 4 ∨ 68 ≤ n) →
      ra ≠ (before ++ (fnProg exsCfg "exs_fn" exsParts ++ after)).toExecutable.addrOf
        (before.length + n))
    (hcall : AAPCS64.Call (stackNeed exsCfg.cfg e t) R ra t) :
    let W := before ++ (fnProg exsCfg "exs_fn" exsParts ++ after)
    let X := W.toExecutable
    let base := before.length + (enter exsCfg).prog.length
    let E := t.regs.SP.toBitVec
    let trapped : MachineState → Prop := fun st =>
      ∃ i, DynTrapAt exsCfg exsParts i ∧ st.pc = W.toExecutable.addrOf (base + i)
    let I := BodyInvPD exsCfg.cfg e ra t Rs X (bodyCode exsCfg exsParts W before.length)
      (fun _ _ st => bodyCode exsCfg exsParts W before.length st.pc)
      (fun _ => False) (fun brPc pc => ∃ b ∈ dispatchBrs exsCfg exsParts,
        brPc = W.toExecutable.addrOf (base + b.1) ∧
          ∃ l ∈ b.2, W.toExecutable.labels.label? l = some pc)
    Guarantee machine Rs X (fun st => Returned ra E st ∨ trapped st)
      (FnSegInvD exsCfg exsParts W before.length e R R ra (exsQ e) t I fun _ _ => True)
      (fun st => (Returned ra E st ∧ SpAligned st.data ∧
          AAPCS64.Ret (stackNeed exsCfg.cfg e t) R ra t st.data ∧ exsQ e t st.data) ∨
        ∃ i, DynTrapAt exsCfg exsParts i ∧ st.pc = W.toExecutable.addrOf (base + i) ∧
          exsTr t i st.data)
      ⟨t, W.toExecutable.addrOf before.length⟩ := by
  have hfl := exs_length
  have hro := ReturnsOnceD.of_frame exsCfg exsParts Rs e R ra t hroom hcall (LinkedAs.refl _)
    (by decide) (fun n hn => hra n (Nat.lt_of_lt_of_le hn (by decide)) (.inl hn))
    (fun j hj n hn0 hn => by
      rw [exs_exits, List.mem_singleton] at hj
      subst hj
      have h4 : headLen exsCfg = 4 := rfl
      have h2 : epiRet exsCfg = 2 := rfl
      rw [Nat.add_assoc, Nat.add_assoc]
      exact hra _ (by omega) (.inr (by omega)))
  have hlr : exsCfg.cfg.lr t.pauth ra t.regs.SP.toBitVec = ra := Pac.lr_noPac rfl _ _ _
  have hhl : headLen exsCfg = (enter exsCfg).prog.length := rfl
  have hfn := functionP_correct_dyn exsCfg exsParts before (fnProg exsCfg "exs_fn" exsParts) after
    Rs e R R ra (exsQ e) exsTr { xregs := [.X0] } t "exs_fn" (fun _ => False) (fun _ _ => True)
  simp only [hlr, hhl] at hfn
  refine (hfn exs_dynamic rfl exs_function (LinkedAs.refl _) (fun _ h => h.elim) (by decide)
    (exsQ_keep e t) hroom (fun h => absurd h (by decide)) hro
    (fun _ hinv hargs _ _ => (Always.toRaw (exs_body (BodyFrame.PD exs_dynamic (by decide)
      (by simp only [geometry_N] at hroom ⊢; omega))
      (LinkedAs.refl _) he hx hinv hargs) fun st _ hp => by
        rcases hp with ⟨hex, hF, hq, hsa⟩ | ⟨i, hi, hpc, hT⟩
        · exact ⟨.inl hex, hsa, .inl ⟨hex, hF, hq, fun h => absurd h (by decide)⟩⟩
        · exact ⟨.inr (.inr ⟨i, hi, hpc⟩), hT.2.2.2.2, .inr ⟨i, hi, hpc, hT⟩⟩).weaken
      (fun _ h => ⟨h.1, h.2, trivial⟩) fun _ _ h => h)
    hcall).weaken (fun _ h => h) fun _ _ h => ?_
  rcases h with ⟨h1, h2, h3, h4, -⟩ | h
  · exact .inl ⟨h1, h2, h3, h4⟩
  · exact .inr h

end AArch64Asm.Frame.DynScopeExample
