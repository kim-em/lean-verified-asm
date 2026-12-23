/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.FunctionP
public import AArch64Asm.Frame.Proof.GuardCode

/-!
# The activation's boundary at its entry `sp`

Milestone 21, step 21.8b: the signed entry boundary. A recursive activation entered from a call
of its caller's body is at the caller's `sp` (its own entry `sp` `E`) only at its boundary: its
entry; with `pacRet`, just after `paciasp`; and once its epilogue has restored `sp`, at the
epilogue's return instructions (`autiasp` and `ret`, or `retaa`), up to the return. Each is at a
CIE row (`cieCode`), signed after `paciasp` and before `autiasp` or at `retaa`, unsigned at the
entry and the `ret` (`signedCode`), with the registers `NestedAt` asks: `x30` the
continuation, or under a signed row the continuation signed with key A and `E`, and `x19`–`x29`
the entry's. These theorems classify the rows and prove that register equality; they are not
unwind recovery of the continuation. Under a signed row an unwinder recovers it by
authenticating `x30`, which gives the continuation only with FEAT_PAuth present, valid
translation parameters in that state's PAuth configuration and a signable continuation
(`Pac.ValidRanges`, `Pac.Signable`): `NestedAt.auth_signed`.

The emission premises take `Frame.functionWith` with any options (`FnOptions`), `Frame.function`
being the default ones: the BTI entry pad comes before `fnProg`, so the theorems are about the
code after it, linked at `before := pre ++ [bti c]`, and `AArch64Asm.Frame.Proof.BoundaryBti`
lifts them to the run from the pad.

* `function_boundaryRows`: a function `Frame.function` emits with a stack (`0 < N`) and no
  stack protector has the rows `boundaryRows` checks, which `Frame.function` checks on emission;
* `FnStates.boundary`: from the activation's trace decomposition with its frame states
  (`FnStates`), every state of every raw prefix from the entry at the entry `sp` is the return or
  such a boundary state, for a function `Frame.function` emits with a stack and no stack
  protector and a body whose own invariant keeps `sp` off `E`;
* `FnStates.staysOut`: so a recursive callee stays out of its caller's own states
  (`StaysOut … OwnState`), the premise `EntersValidCallee` asks at the recursive call;
* `NestedAt.auth_signed`: at a signed boundary, an unwinder's authentication of `x30` gives the
  continuation, given FEAT_PAuth, valid ranges in the state's PAuth configuration and a
  signable continuation;
* `signedIdx_nil` and `ownState_unsigned`: without `pacRet` no row of an emitted function is
  signed, and `OwnState` is the unsigned boundary; `OwnState.iff_of_unsigned`: at any address
  whose row is unsigned it is too;
* `proItems_ops`, `proItems_pcs` and `proItemsOk_sound`: the prologue's run with each probe
  loop's iterations as one item, which `boundaryRows` walks, is the prologue's run.

The rows are read from the function's code (`fnFrag`, at the default probe label), and the
states' addresses from the linked unit: distinct instructions of the function have distinct
addresses (`idx_addr_inj`), the probe loop's label aside (`fnFrag_kinds`).

`boundaryRows` is part of `Frame.function`'s checked emission, not a theorem for every emitted
function: it is false for a frame with no stack (`N = 0`, the `.empty` shape, a leaf, which makes no
call to recurse through, and which the emission lets through unchecked), and a theorem would need
what the library does not have: the rows of the generated CFI at the prologue's and the epilogues'
instructions (`rowAt` of `enterFrag`, `leaveFrag` and `epilogueFrag`) for every shape, probe loop,
realignment and protector, matched against `proGhost` and `epiGhost`. The check is linear in the
function's code (`boundaryRows`), not in the pages its prologue probes, and its row queries are
`cieRowAt`'s (`cieRowIn_eq`). Only the signing bit's absence without `pacRet` is proved
(`signedIdx_nil`).

**Unprotected code only.** `boundaryRows` reads `fnFrag`, the code `Frame.function` emits
without a stack protector (`fnProg`), and `Frame.function` runs it only then: a protected
function's code (`fnProgSP`) has the canary store after the prologue and a canary check before
each epilogue, at other indices, and its trace-level contract is deferred (step 21.6), so these
theorems take `stackProtector = false`, as `FunctionContractP` does. Transferring them to
`fnProgSP` waits for that contract.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

/-! ## Instructions and their addresses -/

/-- Whether a directive is an instruction. -/
def isInstrDir : Directive → Bool
  | .instr _ => true
  | _ => false

/-- **A step's instructions do not depend on the probe loop's label**: only its label and its
branch's target do. -/
theorem stepProg_kinds (lbl lbl' : Kraken.Label) (st : Step) :
    (stepProg lbl st).map isInstrDir = (stepProg lbl' st).map isInstrDir := by
  cases st with
  | probeLoop q => simp only [stepProg, loopProg, List.map_append]; rfl
  | _ => rfl

/-- **Nor do the prologue's.** -/
theorem Geometry.enterProg_kinds (g : Geometry) (lbl lbl' : Kraken.Label) :
    (g.enterProg lbl).map isInstrDir = (g.enterProg lbl').map isInstrDir := by
  rw [g.enterProg_eq, g.enterProg_eq]
  split
  · rfl
  · simp only [List.map_append, List.map_flatMap, stepProg_kinds lbl lbl']

/-- **Nor do the function's**: its directive kinds at the default label are those of
`fnProg c name parts` (`fnFrag_prog`). -/
theorem fnFrag_kinds (c : CheckedFrameConfig) (parts : List FnPart) (lbl : Kraken.Label) :
    (fnFrag c parts lbl).prog.map isInstrDir = (fnFrag c parts).prog.map isInstrDir := by
  simp only [fnFrag, concat_prog, List.flatMap_cons, List.map_append]
  rw [show (enter c lbl).prog = (geometry c.cfg).enterProg lbl from rfl,
    show (enter c).prog = (geometry c.cfg).enterProg defaultProbeLabel from rfl,
    Geometry.enterProg_kinds _ lbl defaultProbeLabel]

/-- An instruction of the function's code at the default label is one of `fnProg`. -/
theorem fnProg_instr {c : CheckedFrameConfig} {parts : List FnPart} (name : String) {j : Nat}
    {ins : Instr} (h : (fnFrag c parts).prog[j]? = some (.instr ins)) :
    ∃ ins', (fnProg c name parts)[j]? = some (.instr ins') := by
  have hk := congrArg (·[j]?) (fnFrag_kinds c parts (probeLabel name))
  simp only [List.getElem?_map, h, fnFrag_prog, Option.map_some] at hk
  cases hq : (fnProg c name parts)[j]? with
  | none => simp [hq] at hk
  | some d =>
    cases d with
    | instr i' => exact ⟨i', rfl⟩
    | _ => simp [hq, isInstrDir] at hk

/-- **An index `idxWhere` selects** is an instruction's, whose row satisfies the condition. -/
theorem mem_idxWhere {c : CheckedFrameConfig} {parts : List FnPart} {ok : UnwindRow → Bool}
    {j : Nat} (h : j ∈ idxWhere c parts ok) :
    (∃ ins, (fnFrag c parts).prog[j]? = some (.instr ins)) ∧
      ok ((fragRows (fnFrag c parts))[j]?.getD cieRow) = true := by
  unfold idxWhere at h
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, List.getElem?_toArray] at h
  obtain ⟨-, hi, hok⟩ := h
  refine ⟨?_, hok⟩
  revert hi
  cases (fnFrag c parts).prog[j]? with
  | none => simp
  | some d =>
    cases d with
    | instr ins => exact fun _ => ⟨ins, rfl⟩
    | _ => simp

/-- A CIE-row instruction is not a body-row one: `cieIdx` excludes the body's row. -/
theorem cieIdx_not_bodyIdx {c : CheckedFrameConfig} {parts : List FnPart} {i : Nat}
    (hi : i ∈ cieIdx c parts) (hb : i ∈ bodyIdx c parts) : False := by
  have h1 := (mem_idxWhere (ok := fun r => r.isCie && r != bodyRow c) hi).2
  have h2 := (mem_idxWhere (ok := (· == bodyRow c)) hb).2
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h1 h2
  exact h1.2 h2

section Linked

variable {c : CheckedFrameConfig} {parts : List FnPart} {name : String} {before fl after : Code}
  [WellFormedLayout (before ++ (fl ++ after))]

/-- **Distinct instructions of the function have distinct addresses**, linked at `before`: an
instruction has a positive size. -/
theorem idx_addr_inj (hlink : LinkedAs (fnProg c name parts) fl) {i j : Nat} {a b : Instr}
    (hi : (fnFrag c parts).prog[i]? = some (.instr a))
    (hj : (fnFrag c parts).prog[j]? = some (.instr b))
    (h : (before ++ (fl ++ after)).toExecutable.addrOf (before.length + i) =
      (before ++ (fl ++ after)).toExecutable.addrOf (before.length + j)) : i = j := by
  have hq := linkedAt_of hlink before after
  have pos : ∀ k ins, (fnFrag c parts).prog[k]? = some (.instr ins) →
      ∃ d, (before ++ (fl ++ after))[before.length + k]? = some d ∧
        0 < (inferInstance : WellFormedLayout (before ++ (fl ++ after))).size
          (before.length + k) := by
    intro k ins hk
    obtain ⟨ins', hq'⟩ := fnProg_instr name hk
    obtain ⟨ins'', hW, -⟩ := hq.instr hq'
    exact ⟨_, hW, size_pos_of_instr hW⟩
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · obtain ⟨d, hd, hp⟩ := pos i _ hi
    exact absurd h.symm (addrOf_ne_of_lt hd hp (by omega))
  · rfl
  · obtain ⟨d, hd, hp⟩ := pos j _ hj
    exact absurd h (addrOf_ne_of_lt hd hp (by omega))

/-- **A CIE-row index's address is CIE-row code.** -/
theorem cieCode_of_idx (hlink : LinkedAs (fnProg c name parts) fl) {i : Nat}
    (hi : i ∈ cieIdx c parts) :
    cieCode c parts (before ++ (fl ++ after)) before.length
      ((before ++ (fl ++ after)).toExecutable.addrOf (before.length + i)) := by
  refine ⟨⟨i, hi, rfl⟩, ?_⟩
  rintro ⟨j, hj, hpc⟩
  obtain ⟨⟨a, ha⟩, -⟩ := mem_idxWhere (ok := fun r => r.isCie && r != bodyRow c) hi
  obtain ⟨⟨b, hb⟩, -⟩ := mem_idxWhere (ok := (· == bodyRow c)) hj
  obtain rfl := idx_addr_inj hlink ha hb hpc
  exact cieIdx_not_bodyIdx hi hj

/-- **An instruction's address has its row's signing state.** -/
theorem signedCode_of_idx (hlink : LinkedAs (fnProg c name parts) fl) {i : Nat} {a : Instr}
    (hi : (fnFrag c parts).prog[i]? = some (.instr a)) :
    signedCode c parts (before ++ (fl ++ after)) before.length
      ((before ++ (fl ++ after)).toExecutable.addrOf (before.length + i)) =
      (signedIdx c parts).contains i := by
  unfold signedCode
  by_cases hs : i ∈ signedIdx c parts
  · rw [decide_eq_true ⟨i, hs, rfl⟩]
    exact (List.contains_iff_mem.mpr hs).symm
  · rw [decide_eq_false ?_]
    · exact (Bool.not_eq_true _ ▸ mt List.contains_iff_mem.mp hs).symm
    · rintro ⟨j, hj, hpc⟩
      obtain ⟨⟨b, hb⟩, -⟩ := mem_idxWhere (ok := (·.raSigned)) hj
      obtain rfl := idx_addr_inj hlink hi hb hpc
      exact hs hj

/-- **A boundary index's address**: CIE-row code with the row's signing state `b`. -/
theorem cieRowAt_addr (hlink : LinkedAs (fnProg c name parts) fl) {i : Nat} {b : Bool}
    (h : cieRowAt c parts i b = true) :
    cieCode c parts (before ++ (fl ++ after)) before.length
        ((before ++ (fl ++ after)).toExecutable.addrOf (before.length + i)) ∧
      signedCode c parts (before ++ (fl ++ after)) before.length
        ((before ++ (fl ++ after)).toExecutable.addrOf (before.length + i)) = b := by
  simp only [cieRowAt, Bool.and_eq_true, beq_iff_eq] at h
  have hi := List.contains_iff_mem.mp h.1
  obtain ⟨⟨a, ha⟩, -⟩ := mem_idxWhere (ok := fun r => r.isCie && r != bodyRow c) hi
  exact ⟨cieCode_of_idx hlink hi, (signedCode_of_idx hlink ha).trans h.2⟩

end Linked

/-! ## Where `sp` is -/

/-- **`sp` strictly below the entry's is below it**: by `0 < d ≤ E`, or at the body's `sp` of a
frame with a positive size. -/
theorem SpAt.value_lt {cfg : FrameConfig} {E : BitVec 64} {m : Nat} {sp : SpAt}
    (h : sp.strictlyBelow m = true) (hN : 0 < (geometry cfg).N) (hNE : (geometry cfg).N ≤ E.toNat)
    (hm : m ≤ E.toNat) : (sp.value (geometry cfg) E).toNat < E.toNat := by
  have hE := E.isLt
  cases sp with
  | depth d =>
    simp only [strictlyBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [value, below, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega)]
    omega
  | body =>
    have h2 := cfg.bodyFromE_add (E := E.toNat) (by simpa using hNE)
    have h3 : (geometry cfg).bodySp E = .ofNat 64 (cfg.bodyFromE E.toNat) := rfl
    simp only [value]
    rw [h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [geometry_N] at hN
    omega

/-- **`sp` strictly below the entry's is not the entry's** (`SpAt.value_lt`). -/
theorem SpAt.value_ne {cfg : FrameConfig} {E : BitVec 64} {m : Nat} {sp : SpAt}
    (h : sp.strictlyBelow m = true) (hN : 0 < (geometry cfg).N) (hNE : (geometry cfg).N ≤ E.toNat)
    (hm : m ≤ E.toNat) : sp.value (geometry cfg) E ≠ E := fun he =>
  absurd (congrArg BitVec.toNat he) (Nat.ne_of_lt (value_lt h hN hNE hm))

/-! ## The boundary -/

/-- **An index's membership in `idxWhere`**, read from the function's code and rows. -/
theorem idxWhere_contains (c : CheckedFrameConfig) (parts : List FnPart)
    (ok : UnwindRow → Bool) (j : Nat) :
    (idxWhere c parts ok).contains j =
      ((match (fnFrag c parts).prog.toArray[j]? with | some (.instr _) => true | _ => false) &&
        ok ((fragRows (fnFrag c parts))[j]?.getD cieRow)) := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem]
  unfold idxWhere
  simp only [List.mem_filter, List.mem_range]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    refine Classical.byContradiction fun hj => ?_
    rw [Array.getElem?_eq_none (by omega)] at h
    simp at h

/-- **The emitted check's row query is `cieRowAt`**: two lookups in the function's code and rows,
built once. -/
theorem cieRowIn_eq (c : CheckedFrameConfig) (parts : List FnPart) (i : Nat) (b : Bool) :
    cieRowIn (fnFrag c parts).prog.toArray (fragRows (fnFrag c parts)) (bodyRow c) i b =
      cieRowAt c parts i b := by
  simp only [cieRowIn, cieRowAt, cieIdx, signedIdx]
  rw [idxWhere_contains, idxWhere_contains]
  cases (fnFrag c parts).prog.toArray[i]? with
  | none => simp
  | some d => cases d <;> simp

/-! ## The prologue's run, compressed -/

theorem lineItems_ops : ∀ (off : Nat) (ops : List ProOp),
    (lineItems off ops).flatMap ProItem.ops = ops
  | _, [] => rfl
  | off, o :: ops => by
    simp only [lineItems, List.flatMap_cons, ProItem.ops, lineItems_ops (off + 1) ops,
      List.singleton_append]

theorem lineItems_pcs : ∀ (off : Nat) (ops : List ProOp),
    (lineItems off ops).flatMap ProItem.pcs = List.range' off ops.length
  | _, [] => rfl
  | off, o :: ops => by
    simp only [lineItems, List.flatMap_cons, ProItem.pcs, lineItems_pcs (off + 1) ops,
      List.singleton_append, List.length_cons]
    rfl

theorem stepItems_ops (d off : Nat) (s : Step) :
    (stepItems d off s).flatMap ProItem.ops = ProOp.ofStep d s := by
  cases s <;> simp only [stepItems, lineItems_ops, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, ProItem.ops, List.append_nil, ProOp.ofStep]

theorem stepItems_pcs (d off : Nat) {s : Step} (h : s.IsPro) :
    (stepItems d off s).flatMap ProItem.pcs = s.pcs.map (off + ·) := by
  have key : ∀ {s : Step}, s.isLoop = false →
      stepItems d off s = lineItems off (ProOp.ofStep d s) := by
    intro s h; cases s <;> first | rfl | simp [Step.isLoop] at h
  cases hl : s.isLoop
  · rw [key hl, lineItems_pcs, ProOp.ofStep_length d h, Step.pcs_of_noLoop hl, List.length_range,
      List.range'_eq_map_range]
  · cases s <;> simp only [Step.isLoop, Bool.false_eq_true] at hl
    rename_i q
    simp only [stepItems, List.flatMap_append, lineItems_pcs, List.flatMap_cons,
      List.flatMap_nil, ProItem.pcs, List.append_nil, Step.pcs, List.map_append, List.map_map,
      List.length_map, movScratch_length .X16, List.range'_eq_map_range]
    simp [Function.comp_def, Nat.add_assoc]

theorem stepsItems_ops : ∀ (d off : Nat) (l : List Step),
    (stepsItems d off l).flatMap ProItem.ops = stepsOps d l
  | _, _, [] => rfl
  | d, off, s :: l => by
    simp only [stepsItems, stepsOps, List.flatMap_append, stepItems_ops, stepsItems_ops _ _ l]

theorem stepsItems_pcs : ∀ (d off : Nat) (l : List Step), (∀ s ∈ l, s.IsPro) →
    (stepsItems d off l).flatMap ProItem.pcs = (segPcs (l.map Step.seg)).map (off + ·)
  | _, _, [], _ => rfl
  | d, off, s :: l, h => by
    simp only [stepsItems, List.flatMap_append, stepItems_pcs d off (h s (by simp)),
      stepsItems_pcs _ _ l (fun x hx => h x (by simp [hx])), List.map_cons, segPcs, Step.seg,
      List.map_append, List.map_map]
    simp [Function.comp_def, Nat.add_assoc]

/-- **The compressed run's ops are the prologue's.** -/
theorem proItems_ops (g : Geometry) : g.proItems.flatMap ProItem.ops = g.proOps := by
  cases hp : g.prologue <;> simp only [Geometry.proItems, Geometry.proOps, hp,
    List.flatMap_append, lineItems_ops, stepItems_ops, stepsItems_ops]

/-- **The compressed run's executed indices are the prologue's.** -/
theorem proItems_pcs (cfg : FrameConfig) :
    (geometry cfg).proItems.flatMap ProItem.pcs = (geometry cfg).proPcs := by
  have hpro := cfg.prologue_isPro
  have hsv : (storeOps ProOp.saves (geometry cfg).saveSlots).length =
      (geometry cfg).saveProg.prog.length := by
    rw [storeOps_length, Geometry.saveProg, storesProg_length, List.length_map]
  have hgp : (storeOps ProOp.gps (geometry cfg).gpRegs).length =
      (geometry cfg).gpSaveProg.prog.length := by
    rw [storeOps_length, Geometry.gpSaveProg, storesProg_length]
  rw [Geometry.proItems, Geometry.proPcs, Geometry.enterSegs]
  simp only [geometry_prologue] at hpro ⊢
  cases hp : cfg.prologue with
  | nil =>
    simp only [List.flatMap_append, lineItems_pcs, hsv, hgp, segPcs, List.map_nil,
      List.append_nil, List.range'_eq_map_range]
    simp
  | cons s rest =>
    rw [hp] at hpro
    simp only [List.flatMap_append, lineItems_pcs, hsv, hgp, segPcs, Step.seg,
      stepItems_pcs _ _ (hpro s (by simp)),
      stepsItems_pcs _ _ rest (fun x hx => hpro x (List.mem_cons_of_mem _ hx)),
      List.range'_eq_map_range, List.map_append, List.map_map]
    simp [Function.comp_def, Nat.add_assoc]

/-- **A probe loop's iterations, folded**, are `afterLoop`. -/
theorem afterLoop_eq : ∀ (q : Nat) (g : ProGhost),
    (iterOps q).foldl (fun a o => o.apply a) g = g.afterLoop q
  | 0, g => by simp [iterOps, ProGhost.afterLoop]
  | r + 1, g => by
    simp only [iterOps, List.cons_append, List.nil_append, List.foldl_cons]
    rw [afterLoop_eq r]
    simp only [ProOp.apply]
    by_cases hr : r = 0
    · subst hr
      simp [ProGhost.afterLoop]
    · simp only [ProGhost.afterLoop, hr, ↓reduceIte, Nat.add_one_ne_zero, SpAt.down_down]
      congr 2
      omega

/-- **`sp` within a probe loop's iterations**: after `j` of its ops, `⌈j / 4⌉` pages down. -/
theorem iterOps_take_sp : ∀ (q j : Nat) (g : ProGhost), j ≤ 4 * q →
    (((iterOps q).take j).foldl (fun a o => o.apply a) g).sp = g.sp.down (4096 * ((j + 3) / 4))
  | 0, j, g, h => by
    obtain rfl : j = 0 := by omega
    simp [SpAt.down_zero]
  | r + 1, j, g, h => by
    rcases j with _ | _ | _ | _ | j
    · simp [SpAt.down_zero]
    · simp [iterOps, ProOp.apply]
    · simp [iterOps, ProOp.apply]
    · simp [iterOps, ProOp.apply]
    · simp only [iterOps, List.cons_append, List.nil_append, List.take_succ_cons,
        List.foldl_cons]
      rw [iterOps_take_sp r j _ (by omega)]
      simp only [ProOp.apply, SpAt.down_down]
      congr 1
      omega

/-- `strictlyBelow` is an interval: between two pages' `sp`, every page's. -/
theorem SpAt.strictlyBelow_mid {sp : SpAt} {m q k : Nat} (h0 : sp.strictlyBelow m = true)
    (h1 : (sp.down (4096 * q)).strictlyBelow m = true) (hk : k ≤ q) :
    (sp.down (4096 * k)).strictlyBelow m = true := by
  cases sp <;> simp_all [SpAt.down, SpAt.strictlyBelow]
  omega

/-- **What `proItemsOk` says**, for an `ok` that holds wherever `sp` is strictly below the
entry's: `ok` at every executed instruction of the run, with the ghost before it and its index. -/
theorem proItemsOk_sound {ok : ProGhost → Nat → Bool} {m : Nat} :
    ∀ {items : List ProItem} {g : ProGhost}, proItemsOk ok m g items = true →
      (∀ g pc, g.sp.strictlyBelow m = true → ok g pc = true) →
      ∀ n < (items.flatMap ProItem.ops).length,
        ok (((items.flatMap ProItem.ops).take n).foldl (fun a o => o.apply a) g)
          ((items.flatMap ProItem.pcs)[n]?.getD 0) = true
  | [], _, _, _, n, hn => by simp at hn
  | .one o pc :: rest, g, h, hok, n, hn => by
    simp only [proItemsOk, Bool.and_eq_true] at h
    cases n with
    | zero => simpa [ProItem.pcs] using h.1
    | succ k =>
      have := proItemsOk_sound h.2 hok k (by
        simp only [List.flatMap_cons, ProItem.ops, List.length_append, List.length_singleton]
          at hn
        omega)
      simpa [ProItem.ops, ProItem.pcs] using this
  | .loop q b :: rest, g, h, hok, n, hn => by
    simp only [proItemsOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hl, hr⟩ := h
    have hlen : (iterOps q).length = 4 * q := iterOps_length q
    have hplen : ((iterPcs q).map (b + ·)).length = 4 * q := by
      rw [List.length_map, iterPcs_length]
    simp only [List.flatMap_cons, ProItem.ops, ProItem.pcs, List.length_append, hlen] at hn ⊢
    by_cases hnq : n < 4 * q
    · apply hok
      rw [List.take_append_of_le_length (by omega), iterOps_take_sp q n g (by omega)]
      rcases hl with hq | ⟨h0, h1⟩
      · omega
      · exact SpAt.strictlyBelow_mid h0 h1 (by omega)
    · rw [List.take_append, List.take_of_length_le (by omega), List.foldl_append, afterLoop_eq,
        List.getElem?_append_right (by omega), hlen, hplen]
      exact proItemsOk_sound hr hok (n - 4 * q) (by omega)

/-- **What `boundaryRows` says, unpacked**: its row queries are `cieRowAt`'s (`cieRowIn_eq`), its
ghosts and executed indices read from the scans are `proGhost`'s and `proPc`'s, and its exits are
`exits`' (`exitsW_eq`). -/
theorem boundaryRows_spec {c : CheckedFrameConfig} {parts : List FnPart}
    (h : boundaryRows c parts = true) :
    let G := geometry c.cfg
    let S := (sign c).prog.length
    let L := (leave c).prog.length
    let sg := c.cfg.pacRet.isSome
    let m := G.N + c.cfg.realignMax
    0 < G.N ∧ (0 < S → cieRowAt c parts 0 false = true) ∧
      (∀ n < enterSteps c, (G.proGhost n).sp = .depth 0 →
        (G.proGhost n).fp = none ∧ cieRowAt c parts (S + proPc c n) sg = true) ∧
      (∀ n < enterSteps c, (G.proGhost n).sp ≠ .depth 0 →
        (G.proGhost n).sp.strictlyBelow m = true) ∧
      ∀ j ∈ exits c parts, (∀ k < L, (G.epiGhost k).sp.strictlyBelow m = true) ∧
        cieRowAt c parts (headLen c + j + L) sg = true ∧
        (c.cfg.pacRet = some .adjacent →
          cieRowAt c parts (headLen c + j + L + 1) false = true) := by
  have hlen := proOps_length c.cfg
  simp only [boundaryRows, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hN, hS⟩, hpro⟩, hepiK⟩, hepi⟩ := h
  have hex : exitsW (epilogue c false).prog.length 0 parts = exits c parts := exitsW_eq c 0 parts
  simp only [cieRowIn_eq c parts, hex] at hS hpro hepi
  have hit := proItemsOk_sound hpro (fun g pc hb => by
    have hne : g.sp ≠ .depth 0 := by intro h0; rw [h0] at hb; simp [SpAt.strictlyBelow] at hb
    simp only [hne, ↓reduceIte, hb])
  rw [proItems_ops, proItems_pcs] at hit
  have hpro' : ∀ n < enterSteps c,
      (if ((geometry c.cfg).proGhost n).sp = .depth 0 then
        ((geometry c.cfg).proGhost n).fp.isNone &&
          cieRowAt c parts ((sign c).prog.length + proPc c n) c.cfg.pacRet.isSome
      else ((geometry c.cfg).proGhost n).sp.strictlyBelow
        ((geometry c.cfg).N + c.cfg.realignMax)) = true := by
    intro n hn
    have hn' : n < (geometry c.cfg).proPcs.length := hn
    have := hit n (by rw [hlen]; exact hn)
    simp only [List.getElem?_eq_getElem hn', Option.getD_some] at this
    simp only [proPc, Geometry.proPc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn',
      Option.getD_some]
    exact this
  refine ⟨hN, fun hpos => hS.resolve_left (by omega), fun n hn h0 => ?_, fun n hn h0 => ?_,
    fun j hj => ?_⟩
  · have := hpro' n hn
    simp only [h0, ↓reduceIte, Bool.and_eq_true, Option.isNone_iff_eq_none] at this
    exact this
  · have := hpro' n hn
    simpa only [h0, ↓reduceIte] using this
  · obtain ⟨hr, ha⟩ := hepi j hj
    exact ⟨hepiK, hr, fun hadj => ha.resolve_left fun h => h hadj⟩

/-- **Emission checks the boundary rows**: a function that `Frame.functionWith` emits, with any
options, with a stack (`0 < N`) and no stack protector has the rows `boundaryRows` checks. -/
theorem function_boundaryRows {cfg : FrameConfig} {name : String} {parts : List FnPart}
    {items : List Item} {opts : FnOptions}
    (hf : Frame.functionWith cfg name parts opts = .ok items)
    {c : CheckedFrameConfig} (hc : cfg.checked = .ok c) (hN : 0 < (geometry c.cfg).N)
    (hprot : c.cfg.stackProtector = false) :
    boundaryRows c parts = true := by
  cases hb : boundaryRows c parts
  · exfalso
    have hN0 : ((geometry c.cfg).N == 0) = false := by simpa using Nat.ne_of_gt hN
    simp only [Frame.functionWith, hc, hb, hN0, hprot, Bool.or_false, Bool.not_false, ↓reduceIte,
      bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hf
    repeat' split at hf
    all_goals cases hf
  · rfl

/-- A register holding `ra`'s bits is `ra`. -/
theorem toInt64_of_bits {x : UInt64} {ra : Int64} (h : x.toBitVec = ra.toBitVec) :
    x.toInt64 = ra :=
  Int64.toBitVec_inj.mp (by simpa using h)

/-- **A signed boundary's return address is recovered** by the unwinder's authentication: at a
state `NestedAt true s ret st` with FEAT_PAuth (`st`'s PAuth state `pa`), valid translation
parameters and a signable `ret` (`Pac.ValidRanges`, `Pac.Signable`, as `PacReady` has them),
authenticating `x30` with key A and the CFA, `st`'s `sp`, as libgcc does under
`RA_SIGN_STATE`, gives `ret` (`Pac.auth_lr`). `FnStates.boundary` proves `NestedAt`, not this:
it needs these premises besides. -/
theorem NestedAt.auth_signed [PACFunction] {s : MachineData} {ret : Int64} {st : MachineState}
    {pa : PAuth} (h : NestedAt true s ret st) (hp : st.data.pauth = some pa)
    (hv : Pac.ValidRanges (some pa)) (hs : Pac.Signable (some pa) ret) :
    pa.auth .A false st.data.regs.X30.toBitVec st.data.regs.SP.toBitVec = some ret.toBitVec := by
  have h1 := h.1
  simp only [NestedLr, ↓reduceIte, hp] at h1
  have hx : st.data.regs.X30.toBitVec =
      (Pac.lr (some pa) .A ret st.data.regs.SP.toBitVec).toBitVec := by
    rw [← h1]; simp
  rw [hx]
  exact Pac.auth_lr hv hs .A false _

/-- **The activation's boundary at its entry `sp`** (step 21.8b's signed entry boundary): for a
function `Frame.function` emits with a stack (`0 < N`) and no stack protector (so its code is
`fnProg`, and its rows are those `boundaryRows` checks, `function_boundaryRows`), linked as `fl` at
`before`, entered in `t` with room and `AAPCS64.Call`, and whose body's own invariant `Jb` keeps
`sp` off the entry's `E`, its trace decomposition with its frame states (`FnStates`) gives: every
state of every raw prefix from the entry at `sp = E` is the return (`Returned ra E`) or at a CIE-row
address (`cieCode`) with, under the address's signing state (`signedCode`), the registers `NestedAt`
asks: `x30` the continuation `ra` (`NestedLr`: signed with key A and `E` under a signed row) and
`x19`–`x29` as at `t`. This classifies the states and proves the register equality; that an unwinder
recovers `ra` there under a signed row needs FEAT_PAuth present, `Pac.ValidRanges` in that state's
PAuth configuration and `Pac.Signable ra` besides (`NestedAt.auth_signed`). These states are the
entry (unsigned), the state after `paciasp` (signed, `x30 = Pac.lr pauth .A ra E`), the epilogue's
end with `sp` restored (signed before `autiasp` and at `retaa`, `x30` the link-register value `lr`;
unsigned without `pacRet`), and with `autiasp; ret` the `ret` (unsigned, `x30 = ra`). -/
theorem FnStates.boundary [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart)
    {before fl after : Code} [WellFormedLayout (before ++ (fl ++ after))] {name : String}
    {Rs : SymbolResolver} {e : Nat} {R R' : Mem 64 → Prop} {ra : Int64}
    {Q : MachineData → MachineData → Prop} {t : MachineData} {I : MachineState → Prop}
    {Jb : MachineData → MachineState → Prop} {items : List Item}
    {opts : FnOptions}
    (hf : Frame.functionWith c.cfg name parts opts = .ok items) (hN : 0 < (geometry c.cfg).N)
    (hprot : c.cfg.stackProtector = false) (hlink : LinkedAs (fnProg c name parts) fl)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t)
    (hJb : ∀ s u, Jb s u → u.data.regs.SP.toBitVec ≠ t.regs.SP.toBitVec)
    (h : FnStates c parts (before ++ (fl ++ after)) before.length Rs
      (before ++ (fl ++ after)).toExecutable e R R' ra Q t I Jb) :
    ∀ tr u, Reach machine Rs (before ++ (fl ++ after)).toExecutable
        (Returned ra t.regs.SP.toBitVec)
        ⟨t, (before ++ (fl ++ after)).toExecutable.addrOf before.length⟩ tr u →
      u.data.regs.SP.toBitVec = t.regs.SP.toBitVec →
      Returned ra t.regs.SP.toBitVec u ∨
        (cieCode c parts (before ++ (fl ++ after)) before.length u.pc ∧
          NestedAt (signedCode c parts (before ++ (fl ++ after)) before.length u.pc) t ra u) := by
  intro tr u hr hsp
  obtain ⟨-, hS0, hpro0, hproB, hepi⟩ :=
    boundaryRows_spec (function_boundaryRows hf (FrameConfig.checked_cfg c) hN hprot)
  have hNE : (geometry c.cfg).N ≤ t.regs.SP.toBitVec.toNat := by omega
  have hm : (geometry c.cfg).N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat := by omega
  have h30 := toInt64_of_bits hcall.2.1
  -- The link-register value, in the PAuth state `pauth` at `sp = E`, is `NestedLr`'s.
  have hlr : ∀ (u : MachineState), u.data.pauth = t.pauth →
      u.data.regs.SP.toBitVec = t.regs.SP.toBitVec →
      c.cfg.lr t.pauth ra t.regs.SP.toBitVec =
        NestedLr c.cfg.pacRet.isSome u.data.pauth ra u.data.regs.SP.toBitVec := by
    intro u hpa hsp'
    rw [hpa, hsp']
    rfl
  unfold FnStates FnSegmentsBy at h
  rcases h tr u hr with ⟨-, -, ⟨-, hpa⟩, -⟩ |
    ⟨tr₁, m, tr₂, -, -, -, -, -, -, -, -, hrest⟩
  · -- The prologue.
    rcases hpa with ⟨hS, hpc, hdat⟩ | ⟨n, hn, hpc, hat⟩
    · -- The entry, before the signing.
      right
      obtain ⟨hc, hsg⟩ := cieRowAt_addr (before := before) (after := after) hlink (hS0 hS)
      rw [show u.pc = (before ++ (fl ++ after)).toExecutable.addrOf (before.length + 0) from hpc]
      refine ⟨hc, ?_⟩
      rw [hsg]
      unfold NestedAt
      rw [hdat]
      exact ⟨h30, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · -- The entry the prologue's states are described from: `x30 = lr` after the signing.
      have hat' : ProAt c e R (c.cfg.lr t.pauth ra t.regs.SP.toBitVec)
          (if c.cfg.pacRet.isSome then Pac.signState c.cfg ra t else t) n u.data := hat
      have ht' : ∀ t' : MachineData,
          t' = (if c.cfg.pacRet.isSome then Pac.signState c.cfg ra t else t) →
          t'.regs.SP = t.regs.SP ∧ t'.pauth = t.pauth ∧
            (∀ r, r ≠ .X30 → t'.regs.getXReg r = t.regs.getXReg r) ∧
            t'.regs.X30.toInt64 =
              NestedLr c.cfg.pacRet.isSome t.pauth ra t.regs.SP.toBitVec := by
        rintro _ rfl
        split
        · next hps =>
          refine ⟨Pac.signState_sp, rfl, fun r hr => Pac.signState_getXReg hr, ?_⟩
          rw [toInt64_of_bits Pac.signState_x30]
          rfl
        · next hps =>
          simp only [Bool.not_eq_true] at hps
          exact ⟨rfl, rfl, fun _ _ => rfl, by simp only [NestedLr, hps]; exact h30⟩
      generalize ht'e : (if c.cfg.pacRet.isSome then Pac.signState c.cfg ra t else t) = t'
        at hat'
      obtain ⟨hspt, hpat, hregt, h30t⟩ := ht' t' ht'e.symm
      have hsp' := hat'.2.2.2.2.2.1
      rw [hspt] at hsp'
      by_cases h0 : ((geometry c.cfg).proGhost n).sp = .depth 0
      · obtain ⟨hfp, hrow⟩ := hpro0 n hn h0
        obtain ⟨hc, hsg⟩ := cieRowAt_addr (before := before) (after := after) hlink hrow
        right
        rw [hpc, Nat.add_assoc]
        refine ⟨hc, ?_⟩
        rw [hsg]
        have h29 := hat'.2.2.2.2.2.2.1
        have hregs := hat'.2.2.2.2.2.2.2.1
        rw [hfp] at h29
        simp only [Option.elim] at h29
        have hr : ∀ r : XReg, r ≠ .X16 → r ≠ .X29 → r ≠ .X30 →
            u.data.regs.getXReg r = t.regs.getXReg r :=
          fun r h1 h2 h3 => (hregs r h1 h2).trans (hregt r h3)
        refine ⟨?_, ?_⟩
        · show (u.data.regs.getXReg .X30).toInt64 = _
          rw [hregs .X30 (by decide) (by decide), hat'.2.1, hpat, hsp]
          exact h30t
        · exact ⟨hr .X19 (by decide) (by decide) (by decide),
            hr .X20 (by decide) (by decide) (by decide),
            hr .X21 (by decide) (by decide) (by decide),
            hr .X22 (by decide) (by decide) (by decide),
            hr .X23 (by decide) (by decide) (by decide),
            hr .X24 (by decide) (by decide) (by decide),
            hr .X25 (by decide) (by decide) (by decide),
            hr .X26 (by decide) (by decide) (by decide),
            hr .X27 (by decide) (by decide) (by decide),
            hr .X28 (by decide) (by decide) (by decide),
            UInt64.toBitVec_inj.mp (h29.trans
              (congrArg UInt64.toBitVec (hregt .X29 (by decide))))⟩
      · -- Below the entry's `sp`.
        exact absurd (hsp'.symm.trans hsp) (SpAt.value_ne (hproB n hn h0) hN hNE hm)
  · rcases hrest with ⟨-, -, ⟨-, -, hJ⟩, -⟩ |
      ⟨tr₂', m', tr₃, -, -, -, -, hfi', -, hkk', j, hj, -, -, -, -, ⟨-, hepiS⟩⟩
    · exact absurd hsp (hJb _ _ hJ)
    · obtain ⟨hkL, hend, hadj⟩ := hepi j hj
      rcases hepiS with ⟨k, hk, hpc, hat⟩ | ⟨hadj', hpc, v, hv, hdat⟩ | ⟨hret, -⟩
      · rcases Nat.lt_or_eq_of_le hk with hlt | rfl
        · exact absurd (hat.2.2.2.2.2.1.symm.trans hsp) (SpAt.value_ne (hkL k hlt) hN hNE hm)
        · -- The epilogue's end, `sp` restored: `x30 = lr`.
          right
          obtain ⟨hc, hsg⟩ := cieRowAt_addr (before := before) (after := after) hlink hend
          obtain ⟨⟨-, hsr, hx30, -⟩, -⟩ := hat.atRet hfi'
          rw [hpc, Nat.add_assoc, Nat.add_assoc]
          rw [Nat.add_assoc] at hc hsg
          refine ⟨hc, ?_⟩
          rw [hsg]
          refine ⟨?_, hsr⟩
          rw [toInt64_of_bits hx30]
          cases hps : c.cfg.pacRet.isSome
          · simp [FrameConfig.lr, hps, NestedLr]
          · rw [← hps]
            refine hlr u ?_ hsp
            rw [hat.2.2.1]
            exact hkk' (by rw [hps])
      · -- After `autiasp`, at the `ret`: `x30 = ra`.
        right
        obtain ⟨hc, hsg⟩ :=
          cieRowAt_addr (before := before) (after := after) hlink (hadj hadj')
        obtain ⟨⟨-, hsr, -, -⟩, -⟩ := hv.atRet hfi'
        rw [hpc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
        rw [Nat.add_assoc, Nat.add_assoc] at hc hsg
        refine ⟨hc, ?_⟩
        rw [hsg]
        unfold NestedAt
        rw [hdat]
        refine ⟨?_, hsr⟩
        show (v.regs.setXReg .X30 ra.toBitVec).X30.toInt64 = ra
        exact toInt64_of_bits (by simp [Reg64s.setXReg])
      · exact .inl hret

/-- **A recursive callee stays out of its caller's own states** (`StaysOut … OwnState`), the
premise `EntersValidCallee` asks at a recursive call: for the activation of `FnStates.boundary`
entered from a call at `s` (with `x19`–`x29` as at `s`, as `Called` keeps them) to the
continuation `ra`, every state of every raw prefix from the entry is, at `sp = E`, not one of
the function's own states for that call, or the return. -/
theorem FnStates.staysOut [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart)
    {before fl after : Code} [WellFormedLayout (before ++ (fl ++ after))] {name : String}
    {Rs : SymbolResolver} {e : Nat} {R R' : Mem 64 → Prop} {ra : Int64}
    {Q : MachineData → MachineData → Prop} {t s : MachineData} {I : MachineState → Prop}
    {Jb : MachineData → MachineState → Prop} {items : List Item}
    {opts : FnOptions}
    (hf : Frame.functionWith c.cfg name parts opts = .ok items) (hN : 0 < (geometry c.cfg).N)
    (hprot : c.cfg.stackProtector = false) (hlink : LinkedAs (fnProg c name parts) fl)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t)
    (hJb : ∀ s u, Jb s u → u.data.regs.SP.toBitVec ≠ t.regs.SP.toBitVec)
    (h : FnStates c parts (before ++ (fl ++ after)) before.length Rs
      (before ++ (fl ++ after)).toExecutable e R R' ra Q t I Jb)
    (hs : AAPCS64.SavedRegs s t) :
    ∀ tr u, Reach machine Rs (before ++ (fl ++ after)).toExecutable
        (Returned ra t.regs.SP.toBitVec)
        ⟨t, (before ++ (fl ++ after)).toExecutable.addrOf before.length⟩ tr u →
      StaysOut (OwnState (fnCode c parts (before ++ (fl ++ after)) before.length)
          (cieCode c parts (before ++ (fl ++ after)) before.length)
          (signedCode c parts (before ++ (fl ++ after)) before.length) s ra)
        ra t.regs.SP.toBitVec u := by
  intro tr u hr hsp hown
  rcases FnStates.boundary c parts hf hN hprot hlink hroom hcall hJb h tr u hr hsp with
    hret | ⟨hc, hn⟩
  · exact hret
  · exact absurd ⟨hc, hn.1, savedRegs_trans hs hn.2⟩ hown.2

/-- **The activation stays at or below its entry `sp` and keeps its memory frame**, what a recursive
caller asks of its callee's states besides `FnStates.staysOut`: for an activation entered in `t`
with room and `AAPCS64.Call`, of a function `Frame.function` emits with a stack (`0 < N`) and no
stack protector, and whose body's own invariant `Jb` says the same of its states, every state of
every raw prefix from the entry has `sp` at most the entry's `E`, and memory holding `R` (the
entry's frame) or `R'` (the exit's) beside the rest. -/
theorem FnStates.within [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart)
    {W : Code} [Layout W] {start : Nat} {Rs : SymbolResolver} {X : Executable} {e : Nat}
    {R R' : Mem 64 → Prop} {ra : Int64} {Q : MachineData → MachineData → Prop}
    {t : MachineData} {I : MachineState → Prop} {Jb : MachineData → MachineState → Prop}
    {name : String} {items : List Item} {opts : FnOptions}
    (hf : Frame.functionWith c.cfg name parts opts = .ok items)
    (hN : 0 < (geometry c.cfg).N) (hprot : c.cfg.stackProtector = false)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t)
    (hJb : ∀ s u, Jb s u → u.data.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat ∧
      ((u.data.dmem =⋆ (fun _ => True) ⋆ R) ∨ (u.data.dmem =⋆ (fun _ => True) ⋆ R')))
    (h : FnStates c parts W start Rs X e R R' ra Q t I Jb) :
    ∀ tr u, Reach machine Rs X (Returned ra t.regs.SP.toBitVec)
        ⟨t, W.toExecutable.addrOf start⟩ tr u →
      u.data.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat ∧
        ((u.data.dmem =⋆ (fun _ => True) ⋆ R) ∨ (u.data.dmem =⋆ (fun _ => True) ⋆ R')) := by
  intro tr u hr
  obtain ⟨-, -, -, hproB, hepi⟩ :=
    boundaryRows_spec (function_boundaryRows hf (FrameConfig.checked_cfg c) hN hprot)
  have hNE : (geometry c.cfg).N ≤ t.regs.SP.toBitVec.toNat := by omega
  have hm : (geometry c.cfg).N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat := by omega
  have hneed : stackNeed c.cfg e t ≤ t.regs.SP.toBitVec.toNat :=
    c.cfg.stackNeed_le hcall.1 (by simpa using hroom)
  have keep : ∀ {Y P : Mem 64 → Prop} {d : Mem 64}, (d =⋆ Y ⋆ P) → d =⋆ (fun _ => True) ⋆ P :=
    fun h => Std.ExtHashMap.sep_mono (fun _ _ => trivial) (fun _ h => h) h
  -- `sp` at a ghost's value: the entry's, or strictly below it.
  have hval : ∀ sp : SpAt, (sp = .depth 0 ∨ sp.strictlyBelow ((geometry c.cfg).N +
      c.cfg.realignMax) = true) →
      (sp.value (geometry c.cfg) t.regs.SP.toBitVec).toNat ≤ t.regs.SP.toBitVec.toNat := by
    rintro sp (rfl | hb)
    · simp only [SpAt.value, below, BitVec.sub_zero, Nat.le_refl]
    · exact Nat.le_of_lt (SpAt.value_lt hb hN hNE hm)
  unfold FnStates FnSegmentsBy at h
  rcases h tr u hr with ⟨-, -, ⟨-, hpa⟩, -⟩ |
    ⟨tr₁, m, tr₂, -, -, -, -, -, -, -, -, hrest⟩
  · -- The prologue.
    rcases hpa with ⟨-, -, hdat⟩ | ⟨n, hn, -, hat⟩
    · rw [hdat]
      exact ⟨Nat.le_refl _, .inl (keep hcall.2.2)⟩
    · have hat' : ProAt c e R (c.cfg.lr t.pauth ra t.regs.SP.toBitVec)
          (if c.cfg.pacRet.isSome then Pac.signState c.cfg ra t else t) n u.data := hat
      have ht' : ∀ t' : MachineData,
          t' = (if c.cfg.pacRet.isSome then Pac.signState c.cfg ra t else t) →
          t'.regs.SP = t.regs.SP := by
        rintro _ rfl
        split
        · exact Pac.signState_sp
        · rfl
      generalize ht'e : (if c.cfg.pacRet.isSome then Pac.signState c.cfg ra t else t) = t'
        at hat'
      have hspt := ht' t' ht'e.symm
      have hsp' := hat'.2.2.2.2.2.1
      rw [hspt] at hsp'
      have hneed' : stackNeed c.cfg e t' ≤ t'.regs.SP.toBitVec.toNat := by
        simp only [stackNeed, hspt] at hneed ⊢
        exact hneed
      refine ⟨?_, .inl (keep (hat'.reserve hneed'))⟩
      rw [hsp']
      refine hval _ ?_
      by_cases h0 : ((geometry c.cfg).proGhost n).sp = .depth 0
      · exact .inl h0
      · exact .inr (hproB n hn h0)
  · rcases hrest with ⟨-, -, ⟨-, -, hJ⟩, -⟩ |
      ⟨tr₂', m', tr₃, -, -, -, -, hfi', -, -, j, hj, -, -, -, -, ⟨-, hepiS⟩⟩
    · exact hJb _ _ hJ
    · obtain ⟨hkL, -, -⟩ := hepi j hj
      rcases hepiS with ⟨k, hk, -, hat⟩ | ⟨-, -, v, hv, hdat⟩ | ⟨-, v, hv, hdat⟩
      · rcases Nat.lt_or_eq_of_le hk with hlt | rfl
        · refine ⟨?_, .inr (keep (hat.frameMem hfi'))⟩
          rw [hat.2.2.2.2.2.1]
          exact hval _ (.inr (hkL k hlt))
        · obtain ⟨⟨hsp, -, -, hmem⟩, -⟩ := hat.atRet hfi'
          exact ⟨by rw [hsp]; exact Nat.le_refl _, .inr (keep hmem)⟩
      · obtain ⟨⟨hsp, -, -, hmem⟩, -⟩ := hv.atRet hfi'
        rw [hdat]
        exact ⟨by rw [SP_setXReg']; exact hsp ▸ Nat.le_refl _, .inr (keep hmem)⟩
      · obtain ⟨⟨hsp, -, -, hmem⟩, -⟩ := hv.atRet hfi'
        rw [hdat]
        split
        · exact ⟨by rw [SP_setXReg']; exact hsp ▸ Nat.le_refl _, .inr (keep hmem)⟩
        · exact ⟨hsp ▸ Nat.le_refl _, .inr (keep hmem)⟩

/-! ## Without `pacRet`, no row is signed

The unsigned reading of the signed boundary, proved: a function `Frame.function` emits without
`pacRet` has no signed row (`signedIdx_nil`), since only the signing's and the authentication's
`.cfi_negate_ra_state` toggle the signing state (`NoNegate`: the prologue's, the epilogues' and
the body's CFI have none; `fragRows_unsigned`), so `signedCode` is `false` there
(`signedCode_false`) and `OwnState` is the unsigned boundary (`ownState_unsigned`,
`nestedAt_false`). -/

/-- **A fragment's CFI toggles no signing state**: no `.cfi_negate_ra_state`. -/
def NoNegate (f : Fragment) : Prop := ∀ p ∈ f.cfi, p.2 ≠ .negateRaState

/-- `++` keeps `NoNegate`. -/
theorem noNegate_append {a b : Fragment} (ha : NoNegate a) (hb : NoNegate b) :
    NoNegate (a ++ b) := by
  intro p hp
  have hp' : p ∈ a.cfi ++ b.cfi.map (fun x => (x.fst + a.prog.length, x.snd)) := hp
  rw [List.mem_append, List.mem_map] at hp'
  rcases hp' with hp | ⟨q, hq, rfl⟩
  · exact ha p hp
  · exact hb q hq

/-- `concat`'s loop pushes only its fragments' directives. -/
theorem concat_noNegate_aux : ∀ (l : List Fragment) (a : Array Directive)
    (b : Array (Nat × VerifiedAsm.CfiDirective)) (t : Array (Nat × Kraken.Label))
    (c : Array XReg) (d : Clobbers),
    (∀ p ∈ b.toList, p.2 ≠ .negateRaState) → (∀ f ∈ l, NoNegate f) →
    let r := List.foldl
      (fun b a =>
        (List.foldl Array.push b.fst a.prog,
          List.foldl (fun a x => a.push (x.fst + b.fst.size, x.snd)) b.snd.fst a.cfi,
          List.foldl (fun a x => a.push (x.fst + b.fst.size, x.snd)) b.snd.snd.fst
            a.tlsdescCalls,
          List.foldl Array.push b.snd.snd.snd.fst a.clobbers.xregs,
          b.snd.snd.snd.snd ∪ { a.clobbers with xregs := [] }))
      (a, b, t, c, d) l
    ∀ p ∈ r.2.1.toList, p.2 ≠ .negateRaState
  | [], _, _, _, _, _, hb, _ => hb
  | f :: l, a, b, t, c, d, hb, hl => by
    simp only [List.foldl_cons]
    refine concat_noNegate_aux l _ _ _ _ _ ?_ fun g hg => hl g (List.mem_cons_of_mem _ hg)
    intro p hp
    rw [foldl_push_map_toList (fun x : Nat × CfiDirective => (x.1 + a.size, x.2)), List.mem_append,
      List.mem_map] at hp
    rcases hp with hp | ⟨q, hq, rfl⟩
    · exact hb p hp
    · exact hl f (List.mem_cons_self ..) q hq

/-- `concat` keeps `NoNegate`. -/
theorem noNegate_concat {l : List Fragment} (h : ∀ f ∈ l, NoNegate f) : NoNegate (concat l) := by
  unfold NoNegate concat concatArrays
  simp only [Id.run, List.forIn_pure_yield_eq_foldl]
  exact concat_noNegate_aux l #[] #[] #[] #[] {} (by simp) h

/-- A piece with no `.cfi_negate_ra_state` among its directives. -/
theorem noNegate_piece {c : Code} {w : Clobbers} {ds : List CfiDirective}
    (h : ∀ d ∈ ds, d ≠ .negateRaState) : NoNegate (piece c w ds) := by
  intro p hp
  simp only [piece, List.mem_map] at hp
  obtain ⟨d, hd, rfl⟩ := hp
  exact h d hd

/-- A CFA change is a `.cfi_def_cfa` or `.cfi_def_cfa_offset`. -/
theorem cfaChange_noNegate {a b : Cfa} : ∀ d ∈ cfaChange a b, d ≠ .negateRaState := by
  intro d hd hn
  subst hn
  unfold cfaChange at hd
  repeat' split at hd
  all_goals simp at hd

/-- The members of `pairs l` are `l`'s. -/
theorem mem_pairs {α : Type} {a : α} {b : Option α} :
    ∀ {l : List α}, (a, b) ∈ pairs l → a ∈ l ∧ ∀ x ∈ b, x ∈ l
  | [], h => by simp [pairs] at h
  | [_], h => by
    simp only [pairs, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | x :: y :: rest, h => by
    simp only [pairs, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp
    · obtain ⟨h1, h2⟩ := mem_pairs h
      exact ⟨by simp [h1], fun z hz => by simp [h2 z hz]⟩

/-- A pair's or single's CFI, from its registers'. -/
theorem pairs_noNegate {regs : List (XReg × Nat × List CfiDirective)}
    (h : ∀ x ∈ regs, ∀ d ∈ x.2.2, d ≠ .negateRaState) {x : _} (hx : x ∈ pairs regs) :
    ∀ d ∈ x.1.2.2 ++ (x.2.map (·.2.2)).getD [], d ≠ .negateRaState := by
  obtain ⟨ha, hb⟩ := mem_pairs hx
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact h _ ha d hd
  · cases hx2 : x.2 with
    | none => simp [hx2] at hd
    | some y =>
      simp only [hx2, Option.map_some, Option.getD_some] at hd
      exact h y (hb y (by simp [hx2])) d hd

/-- Stores of registers with no `.cfi_negate_ra_state`. -/
theorem noNegate_storesProg {depth : Nat} {regs : List (XReg × Nat × List CfiDirective)}
    (h : ∀ x ∈ regs, ∀ d ∈ x.2.2, d ≠ .negateRaState) : NoNegate (storesProg depth regs) := by
  refine noNegate_concat fun f hf => ?_
  obtain ⟨⟨⟨a, ka, ca⟩, b⟩, hp, rfl⟩ := List.mem_map.mp hf
  have := pairs_noNegate h hp
  cases b with
  | none => exact noNegate_piece (by simpa using this)
  | some b =>
    obtain ⟨b, kb, cb⟩ := b
    exact noNegate_piece (by simpa using this)

/-- Reloads of registers with no `.cfi_negate_ra_state`. -/
theorem noNegate_reloadsProg {depth : Nat} {regs : List (XReg × Nat × List CfiDirective)}
    (h : ∀ x ∈ regs, ∀ d ∈ x.2.2, d ≠ .negateRaState) : NoNegate (reloadsProg depth regs) := by
  refine noNegate_concat fun f hf => ?_
  obtain ⟨⟨⟨a, ka, ca⟩, b⟩, hp, rfl⟩ := List.mem_map.mp hf
  have := pairs_noNegate h (List.mem_reverse.mp hp)
  cases b with
  | none => exact noNegate_piece (by simpa using this)
  | some b =>
    obtain ⟨b, kb, cb⟩ := b
    exact noNegate_piece (by simpa using this)

/-- The saves' CFI is `.cfi_offset`s. -/
theorem noNegate_saveProg (g : Geometry) : NoNegate g.saveProg :=
  noNegate_storesProg fun x hx d hd hn => by
    obtain ⟨⟨r, k⟩, -, rfl⟩ := List.mem_map.mp hx
    subst hn
    simp at hd

/-- The general-purpose save area has no CFI. -/
theorem noNegate_gpSaveProg (g : Geometry) : NoNegate g.gpSaveProg :=
  noNegate_storesProg fun x hx d hd => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    simp at hd

/-- The reloads' CFI is `.cfi_restore`s. -/
theorem noNegate_reloadProg (g : Geometry) : NoNegate g.reloadProg :=
  noNegate_reloadsProg fun x hx d hd hn => by
    obtain ⟨⟨r, k⟩, -, rfl⟩ := List.mem_map.mp hx
    subst hn
    simp at hd

/-- **The prologue toggles no signing state**: CFA changes and the record's and saves'
rules. -/
theorem noNegate_enterFrag (g : Geometry) (lbl : Kraken.Label) : NoNegate (g.enterFrag lbl) := by
  have hst : ∀ f ∈ g.prologue.zipIdx.map (fun (s, k) => g.enterStep lbl k s), NoNegate f := by
    intro f hf
    obtain ⟨⟨s, k⟩, -, rfl⟩ := List.mem_map.mp hf
    refine noNegate_piece fun d hd => ?_
    rcases List.mem_append.mp hd with hd | hd
    · exact cfaChange_noNegate d hd
    · intro hn
      subst hn
      revert hd
      split <;> simp
  unfold Geometry.enterFrag
  dsimp only
  split
  · exact noNegate_append (noNegate_saveProg g) (noNegate_gpSaveProg g)
  · rename_i first rest heq
    rw [heq] at hst
    refine noNegate_concat fun f hf => ?_
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | rfl | hf
    · exact hst _ (List.mem_cons_self ..)
    · exact noNegate_saveProg g
    · exact noNegate_gpSaveProg g
    · exact hst _ (List.mem_cons_of_mem _ hf)

/-- **Nor does the epilogue without its return**: CFA changes and restores. -/
theorem noNegate_leaveFrag (g : Geometry) : NoNegate g.leaveFrag := by
  have hst : ∀ f ∈ (g.epilogue.zipIdx.map (fun (s, k) => g.leaveStep k s)).reverse,
      NoNegate f := by
    intro f hf
    obtain ⟨⟨s, k⟩, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hf)
    refine noNegate_piece fun d hd => ?_
    rcases List.mem_append.mp hd with hd | hd
    · intro hn
      subst hn
      revert hd
      split <;> simp
    · exact cfaChange_noNegate d hd
  unfold Geometry.leaveFrag
  dsimp only
  split
  · exact noNegate_reloadProg g
  · rename_i last init heq
    rw [heq] at hst
    refine noNegate_concat fun f hf => ?_
    simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    rcases hf with hf | rfl | rfl
    · exact hst _ (List.mem_cons_of_mem _ hf)
    · exact noNegate_reloadProg g
    · exact hst _ (List.mem_cons_self ..)

/-- **Nor does an epilogue with its return, but after `autiasp`**: with `retaa` or without
`pacRet`, the return has no CFI, and an early epilogue adds a remember and a restore. -/
theorem noNegate_epilogueFrag (g : Geometry) (h : g.pacRet ≠ some .adjacent) (last : Bool) :
    NoNegate (g.epilogueFrag last) := by
  have hf : NoNegate (g.leave ++ retFrag g.pacRet) :=
    noNegate_append (noNegate_leaveFrag g) (by intro p hp; simp [retFrag, h] at hp)
  unfold Geometry.epilogueFrag
  dsimp only
  split
  · exact hf
  · intro p hp
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | hp) | rfl
    · nofun
    · exact hf p hp
    · nofun

/-- **An unsigned unwind state**: its row and every remembered row have the return address
unsigned. -/
def UnsignedSt (st : UnwindRow × List UnwindRow) : Prop :=
  st.1.raSigned = false ∧ ∀ r ∈ st.2, r.raSigned = false

/-- A directive other than `.cfi_negate_ra_state` keeps the state unsigned. -/
theorem unsignedSt_step {st : UnwindRow × List UnwindRow} {d : CfiDirective}
    (hd : d ≠ .negateRaState) (h : UnsignedSt st) : UnsignedSt (UnwindRow.step st d) := by
  obtain ⟨r, stk⟩ := st
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  cases d with
  | restoreState =>
    cases stk with
    | nil => exact ⟨h1, by simp [UnwindRow.step]⟩
    | cons r' stk =>
      exact ⟨h2 r' (List.mem_cons_self ..), fun x hx => h2 x (List.mem_cons_of_mem _ hx)⟩
  | negateRaState => exact absurd rfl hd
  | rememberState =>
    refine ⟨h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact h2 x hx
  | _ => exact ⟨by simp [UnwindRow.step, UnwindRow.setSaved, h1], h2⟩

/-- So do a position's directives. -/
theorem unsignedSt_foldl : ∀ (ds : List CfiDirective) {st : UnwindRow × List UnwindRow},
    (∀ d ∈ ds, d ≠ .negateRaState) → UnsignedSt st → UnsignedSt (ds.foldl UnwindRow.step st)
  | [], _, _, h => h
  | d :: ds, _, hds, h =>
    unsignedSt_foldl ds (fun x hx => hds x (List.mem_cons_of_mem _ hx))
      (unsignedSt_step (hds d (List.mem_cons_self ..)) h)

/-- So does the one pass, from an unsigned state, with no toggle in its buckets. -/
theorem rowsScan_unsigned {bk : Nat → List CfiDirective}
    (hbk : ∀ k, ∀ d ∈ bk k, d ≠ .negateRaState) :
    ∀ (m : Nat) {st : UnwindRow × List UnwindRow} (k : Nat), UnsignedSt st →
      ∀ x ∈ rowsScan bk st k m, UnsignedSt x
  | 0, _, _, _, _, hx => by simp [rowsScan] at hx
  | m + 1, _, k, h, x, hx => by
    have h' := unsignedSt_foldl (bk k) (hbk k) h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h'
    · exact rowsScan_unsigned hbk m (k + 1) h' x hx

/-- The buckets' loop adds only the CFI's directives. -/
theorem cfiBuckets_aux (n : Nat) : ∀ (l : List (Nat × CfiDirective))
    (b : Array (List CfiDirective)),
    (∀ k : Nat, ∀ d ∈ b[k]?.getD [], d ≠ CfiDirective.negateRaState) →
    (∀ p ∈ l, p.2 ≠ CfiDirective.negateRaState) →
    ∀ k : Nat, ∀ d ∈ (l.foldl (fun (b : Array (List CfiDirective)) (x : Nat × CfiDirective) =>
      if x.1 < n then b.modify x.1 (x.2 :: ·) else b) b)[k]?.getD [], d ≠ CfiDirective.negateRaState
  | [], _, hb, _ => hb
  | p :: l, b, hb, hl => by
    simp only [List.foldl_cons]
    refine cfiBuckets_aux n l _ ?_ fun q hq => hl q (List.mem_cons_of_mem _ hq)
    intro k d hd
    split at hd
    · rw [Array.getElem?_modify] at hd
      split at hd
      · cases hbk : b[k]? with
        | none => simp [hbk] at hd
        | some xs =>
          simp only [hbk, Option.map_some, Option.getD_some, List.mem_cons] at hd
          rcases hd with rfl | hd
          · exact hl p (List.mem_cons_self ..)
          · exact hb k d (by simp [hbk, hd])
      · exact hb k d hd
    · exact hb k d hd

/-- A bucket, reversed, has its members. -/
theorem mem_getD_map_reverse {α : Type} {d : α} :
    ∀ {o : Option (List α)}, d ∈ (o.map List.reverse).getD [] → d ∈ o.getD []
  | none, h => h
  | some _, h => List.mem_reverse.mp h

/-- A fragment's buckets have only its CFI's directives. -/
theorem cfiBuckets_noNegate {f : Fragment} (h : NoNegate f) (k : Nat) :
    ∀ d ∈ f.cfiBuckets[k]?.getD [], d ≠ .negateRaState := by
  intro d hd
  unfold VerifiedAsm.Fragment.cfiBuckets at hd
  simp only [Array.getElem?_map] at hd
  refine cfiBuckets_aux (f.prog.length + 1) f.cfi _ (fun k d hd => ?_) h k d
    (mem_getD_map_reverse hd)
  rw [Array.getElem?_replicate] at hd
  split at hd <;> simp at hd

/-- **A fragment that toggles no signing state has no signed row.** -/
theorem fragRows_unsigned {f : Fragment} (h : NoNegate f) (j : Nat) :
    ((fragRows f)[j]?.getD cieRow).raSigned = false := by
  unfold fragRows
  simp only [List.getElem?_toArray, List.getElem?_map]
  cases hx : (rowsScan (fun k => f.cfiBuckets[k]?.getD []) (cieRow, []) 0
      f.prog.length)[j]? with
  | none => rfl
  | some x =>
    exact (rowsScan_unsigned (cfiBuckets_noNegate h) _ 0 ⟨rfl, by simp⟩ x
      (List.mem_of_getElem? hx)).1

/-- **So is a function with no `.cfi_negate_ra_state`**: no instruction is at a signed row. -/
theorem signedIdx_nil_of {c : CheckedFrameConfig} {parts : List FnPart}
    (h : NoNegate (fnFrag c parts)) : signedIdx c parts = [] := by
  unfold signedIdx idxWhere
  simp only
  rw [List.filter_eq_nil_iff]
  intro j _
  simp [fragRows_unsigned h j]

/-- A code part `markProblem` accepts has no CFI. -/
theorem markProblem_cfi {f : Fragment} (h : FnPart.markProblem f = none) : f.cfi = [] := by
  cases hc : f.cfi with
  | nil => rfl
  | cons x xs =>
    obtain ⟨k, d⟩ := x
    simp [FnPart.markProblem, hc] at h

/-- Nor does a dynamic-area part `dynProblem` accepts. -/
theorem dynProblem_cfi {cx : FnPart.Ctx} {what : String} {lbl : Option String}
    {built : Except String Fragment} {f : Fragment}
    (h : FnPart.dynProblem cx what lbl built f = none) :
    f.cfi = [] := by
  cases hc : f.cfi with
  | nil => rfl
  | cons x xs =>
    obtain ⟨k, d⟩ := x
    unfold FnPart.dynProblem at h
    split at h
    · cases h
    · simp only [hc] at h
      repeat' split at h
      all_goals first | cases h | simp at h

/-- **An accepted part's fragment carries no CFI** (`FnPart.problem?`), but for an early return,
the early epilogue. -/
theorem FnPart.frag_cfi {cx : FnPart.Ctx} {p : FnPart} (h : p.problem? cx = none)
    (early : Fragment) (hp : p ≠ .earlyReturn) : (p.frag early).cfi = [] := by
  cases p with
  | code f =>
    simp only [FnPart.problem?, Option.or_eq_none_iff] at h
    exact markProblem_cfi h.2
  | dispatch f ts =>
    simp only [FnPart.problem?] at h
    split at h
    · cases h
    · simp only [Option.or_eq_none_iff] at h
      exact markProblem_cfi h.2.2
  | earlyReturn => exact absurd rfl hp
  | dynAlloc _ _ _ _ f => exact dynProblem_cfi (f := f) h
  | alloca _ _ _ _ f => exact dynProblem_cfi (f := f) h
  | mark _ f =>
    simp only [FnPart.problem?] at h
    exact dynProblem_cfi h
  | release _ _ f => exact dynProblem_cfi (f := f) h

/-- **Without `pacRet`, a function whose parts carry no CFI toggles no signing state.** -/
theorem noNegate_fnFrag {c : CheckedFrameConfig} {parts : List FnPart}
    (hp : c.cfg.pacRet = none) (hparts : ∀ p ∈ parts, p ≠ .earlyReturn →
      (p.frag (epilogue c (last := false))).cfi = []) (lbl : Kraken.Label) :
    NoNegate (fnFrag c parts lbl) := by
  have hadj : (geometry c.cfg).pacRet ≠ some .adjacent := by rw [geometry_pacRet, hp]; nofun
  refine noNegate_concat fun f hf => ?_
  simp only [bodyFrags, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | hf | rfl
  · intro q hq
    simp [sign, signFrag, hp] at hq
  · exact noNegate_enterFrag _ lbl
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hf
    by_cases he : p = .earlyReturn
    · subst he
      exact noNegate_epilogueFrag _ hadj false
    · intro q hq
      rw [hparts p hp' he] at hq
      cases hq
  · exact noNegate_epilogueFrag _ hadj true

/-- A loop in `Except` that never stops early and succeeds ran every iteration
successfully. -/
theorem forIn_except_ok {α ε : Type} {f : α → PUnit → Except ε (ForInStep PUnit)}
    (hy : ∀ a s, f a PUnit.unit ≠ .ok (.done s)) :
    ∀ (l : List α) {v : PUnit}, forIn l PUnit.unit f = .ok v →
      ∀ a ∈ l, ∃ s, f a PUnit.unit = .ok s
  | [], _, _, a, ha => absurd ha List.not_mem_nil
  | b :: l, v, h, a, ha => by
    rw [List.forIn_cons] at h
    cases hb : f b PUnit.unit with
    | error e => simp [hb, bind, Except.bind] at h
    | ok s =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨s, hb⟩
      · cases s with
        | done s => exact absurd hb (hy b s)
        | yield s =>
          simp only [hb, bind, Except.bind] at h
          exact forIn_except_ok hy l h a ha

/-- **The parts `Frame.functionWith` accepts, with any options**: none has a problem
(`FnPart.problem?`). -/
theorem function_parts {cfg : FrameConfig} {name : String} {parts : List FnPart}
    {items : List Item} {opts : FnOptions}
    (hf : Frame.functionWith cfg name parts opts = .ok items) :
    ∀ p ∈ parts, p.problem? (FnPart.Ctx.of cfg name parts) = none := by
  intro p hp
  cases hq : p.problem? (FnPart.Ctx.of cfg name parts) with
  | none => rfl
  | some e =>
    exfalso
    cases hc : cfg.checked with
    | error => simp [Frame.functionWith, hc, bind, Except.bind] at hf
    | ok c =>
      simp only [Frame.functionWith, hc, bind, Except.bind, pure, Except.pure] at hf
      generalize FnPart.Ctx.of cfg name parts = cx at hf hq
      split at hf
      · cases hf
      · rename_i v heq
        obtain ⟨s, hs⟩ := forIn_except_ok (fun a s h => by
          revert h; split <;> simp [throw, throwThe, MonadExceptOf.throw]) parts heq p hp
        simp [hq, throw, throwThe, MonadExceptOf.throw] at hs

/-- **Without `pacRet`, no row of a function `Frame.functionWith` emits is signed** (milestone 21,
step 21.8b): `signedIdx` is empty. Only `paciasp`'s and `autiasp`'s
`.cfi_negate_ra_state` toggle the signing state, and the body's parts carry no CFI. -/
theorem signedIdx_nil {cfg : FrameConfig} {name : String} {parts : List FnPart}
    {items : List Item} {opts : FnOptions}
    (hf : Frame.functionWith cfg name parts opts = .ok items)
    {c : CheckedFrameConfig} (hp : c.cfg.pacRet = none) : signedIdx c parts = [] :=
  signedIdx_nil_of (noNegate_fnFrag hp (fun p hp' he =>
    FnPart.frag_cfi (function_parts hf p hp') _ he) _)

/-- **So no address of it is signed** (`signedCode`). -/
theorem signedCode_false {c : CheckedFrameConfig} {parts : List FnPart}
    (h : signedIdx c parts = []) (W : Code) [Layout W] (start : Nat) (pc : Int64) :
    signedCode c parts W start pc = false := by
  simp [signedCode, h, atIdx]

/-- **An unsigned boundary is the unsigned one**: `NestedAt false` asks `x30` the continuation
itself. -/
theorem nestedAt_false [PACFunction] {s : MachineData} {ret : Int64} {st : MachineState} :
    NestedAt false s ret st ↔
      st.data.regs.X30.toInt64 = ret ∧ AAPCS64.SavedRegs s st.data := by
  simp [NestedAt, NestedLr]

/-- **At an address whose row is unsigned, `OwnState` is the unsigned one**, the form before
signed rows (step 21.8a's): exempted exactly when at a CIE-row address with `x30` the
continuation and `x19`–`x29` the call site's. So a trace conclusion's `StaysOut … OwnState`
says there what it said before; only at signed CIE rows does it exempt more (a state whose `x30`
is the signed continuation, `NestedLr`). -/
theorem OwnState.iff_of_unsigned [PACFunction] {InFn InCie : Int64 → Prop}
    {Signed : Int64 → Bool} {s : MachineData} {ret : Int64} {st : MachineState}
    (h : Signed st.pc = false) :
    OwnState InFn InCie Signed s ret st ↔
      InFn st.pc ∧ ¬(InCie st.pc ∧ st.data.regs.X30.toInt64 = ret ∧
        AAPCS64.SavedRegs s st.data) := by
  rw [OwnState, h, nestedAt_false]

/-- **Without signed rows, the function's own states are the unsigned ones**: `OwnState` under
`signedCode` exempts a CIE-row state exactly when `x30` is the continuation and `x19`–`x29` the
call site's. -/
theorem ownState_unsigned [PACFunction] {c : CheckedFrameConfig} {parts : List FnPart}
    (h : signedIdx c parts = []) {W : Code} [Layout W] {start : Nat} {InFn InCie : Int64 → Prop}
    {s : MachineData} {ret : Int64} {st : MachineState} :
    OwnState InFn InCie (signedCode c parts W start) s ret st ↔
      InFn st.pc ∧ ¬(InCie st.pc ∧ st.data.regs.X30.toInt64 = ret ∧
        AAPCS64.SavedRegs s st.data) := by
  rw [OwnState, signedCode_false h, nestedAt_false]

end AArch64Asm.Frame
