/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.PacBody

/-!
# The body's parts as segments of the PAC check

Milestone 21, step 21.10b. Each part of a generated function's body, and the canary check of
each exit, is a segment of one invariant, the body's states (`Gen.bodySeg_ok` with `Body g`):
its labels are the function's own (`Inner`: no callable entry, typed by the body's states), and
each instruction keeps the body's states and branches only to such labels. For a code part this
is `Frame.function`'s checks (`problem_instr`: no return or register branch, no write to `sp`
or to a register the frame keeps, branches to the body's own labels, no mention of a reserved
label) and the user's `PacOkAt`, from states the part may refine (`codeSeg_ok`, whose states are
`BodyR`: the body's, and a family `R` that every body state meets after a label); the frame's
own parts are checked here: a dispatch (`kindB_dispatch`, `dispatch_facts`).
-/

@[expose] public section

open VerifiedAsm
open Kraken.AArch64

namespace AArch64Asm.Pac.Gen

open Frame

/-! ## The function's labels -/

/-- **A label of the function's body** as the check sees it: no callable entry, a name with a
callable binding, defined in code and in this entry, and typed by the body's states. -/
structure Inner (cx : Ctx) (ds : Array Directive) (L : Kraken.Label → St → Prop) (g : Geometry)
    (l : Kraken.Label) : Prop where
  entry : cx.entry l = false
  unc : cx.uncallable l = false
  code : cx.code l = true
  here : hereOf ds l = true
  typ : ∀ σ, L l σ ↔ Body g σ

theorem dest_inner {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop}
    {g : Geometry} {l : Kraken.Label} (h : Inner cx ds L g l) :
    dest cx (hereOf ds) (.label l) = .edge l := by
  simp [dest, h.entry, h.unc, h.code, h.here]

/-! ## `adrp` pairs -/

theorem adrpPaired_place {D : List Directive} {ds : Array Directive} {off i : Nat} {x : Instr}
    (hplace : ∀ k (h : k < D.length), ds[off + k]? = some D[k])
    (h : adrpPaired D.toArray i x = true) : adrpPaired ds (off + i) x = true := by
  by_cases hi : i + 1 < D.length
  · have e : ds[off + i + 1]? = D.toArray[i + 1]? := by
      rw [Nat.add_assoc, hplace (i + 1) hi, List.getElem?_toArray, List.getElem?_eq_getElem hi]
    unfold adrpPaired at h ⊢
    rw [e]; exact h
  · have e : D.toArray[i + 1]? = none := by
      rw [List.getElem?_toArray]; exact List.getElem?_eq_none (by omega)
    unfold adrpPaired at h ⊢
    split
    · rw [e] at h; simp at h
    · rfl

/-- An instruction other than `adrp`. -/
def isAdrp : Instr → Bool
  | ⟨_, .ADRP _ _⟩ => true
  | _ => false

theorem adrpPaired_of {ds : Array Directive} {j : Nat} {x : Instr} (h : isAdrp x = false) :
    adrpPaired ds j x = true := by
  unfold adrpPaired
  split
  · simp [isAdrp] at h
  · rfl

/-! ## `Frame.function`'s checks of a code part -/

theorem problem_instr {cx : FnPart.Ctx} {br : Bool} {i : Instr}
    (h : FnPart.directiveProblem cx br (.instr i) = none) :
    (FnPart.isReturn i = true → br = true ∧ FnPart.isBr i = true) ∧
    (Writes.ofInstr i).sp = false ∧
    cx.keep.find? (fun p => (Writes.ofInstr i).xregs.contains p.1) = none ∧
    (∀ t, i = ⟨.W64, .BL t⟩ → ∃ l, t = .label l) ∧
    (∀ t, FnPart.branchTarget? i = some t → ∃ l, t = .label l ∧ cx.defs.contains l = true) ∧
    FnPart.reservedMention (.instr i) = none := by
  unfold FnPart.directiveProblem at h
  simp only at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hret
  split at h
  · cases h
  rename_i hsp
  split at h
  · cases h
  rename_i hk
  split at h
  · cases h
  rename_i hres
  refine ⟨fun hr => ?_, by simpa using hsp, ?_, ?_, ?_, ?_⟩
  · simp only [hr, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true] at hret
    cases hb : br <;> cases hi : FnPart.isBr i <;> simp_all
  · cases hf : cx.keep.find? (fun p => (Writes.ofInstr i).xregs.contains p.1) with
    | none => rfl
    | some p => exact absurd hf (hk p.1 p.2)
  · intro t he
    subst he
    cases t with
    | label l => exact ⟨l, rfl⟩
    | _ => simp [FnPart.callProblem] at h
  · intro t ht
    split at h
    · simp_all [FnPart.branchTarget?]
    · rw [ht] at h
      cases t with
      | label l =>
        refine ⟨l, rfl, ?_⟩
        simp only [FnPart.targetProblem] at h
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i _ hd
            simpa using hd
      | _ => simp at h
  · cases hm : FnPart.reservedMention (.instr i) with
    | none => rfl
    | some l => exact absurd hm (hres l)

theorem calleeSaved_ne_x29 (r : CalleeSaved) : r.xreg ≠ .X29 := by cases r <;> decide
theorem calleeSaved_ne_x30' (r : CalleeSaved) : r.xreg ≠ .X30 := by cases r <;> decide

/-- **What the `keeps` check allows**: a body that writes `x30` has a record, and one that
writes `x29` has no frame pointer. -/
theorem keeps_find {g : Geometry} {w : Writes}
    (h : (FnPart.keeps g).find? (fun p => w.xregs.contains p.1) = none) :
    (w.xregs.contains .X30 = true → g.record = true) ∧
      (w.xregs.contains .X29 = true → g.fpToCfa = none) := by
  have hn := List.find?_eq_none.mp h
  have hsv : ∀ r, r = XReg.X29 ∨ r = .X30 → (g.saveSlots.map (·.1.xreg)).contains r = false := by
    intro r hr
    simp only [List.contains_eq_any_beq, List.any_map, List.any_eq_false, Function.comp_apply]
    intro p _ he
    rcases hr with rfl | rfl
    · rw [xreg_beq] at he; exact calleeSaved_ne_x29 p.1 (of_decide_eq_true he).symm
    · rw [xreg_beq] at he; exact calleeSaved_ne_x30' p.1 (of_decide_eq_true he).symm
  refine ⟨fun h30 => ?_, fun h29 => ?_⟩
  · cases hr : g.record
    · have hm : (.X30, "x30") ∈ FnPart.keeps g := by
        simp only [FnPart.keeps, FnPart.mayWrite, List.mem_filter, hr, Bool.false_and,
          Bool.false_eq_true, ite_false, List.append_nil]
        refine ⟨by simp [FnPart.rowRegs], ?_⟩
        simp [hsv .X30 (.inr rfl)]
      exact absurd h30 (by simpa using hn _ hm)
    · rfl
  · cases hf : g.fpToCfa
    · rfl
    · have hm : (.X29, "x29") ∈ FnPart.keeps g := by
        simp only [FnPart.keeps, FnPart.mayWrite, List.mem_filter, hf, Option.isNone_some,
          Bool.and_false, Bool.false_eq_true, ite_false, List.append_nil]
        refine ⟨by simp [FnPart.rowRegs], ?_⟩
        have h1 := hsv .X29 (.inl rfl)
        have h2 : ((if g.record = true then [XReg.X30] else []).contains .X29) = false := by
          split <;> rfl
        simp only [List.contains_append, h1, h2, Bool.or_false, Bool.not_false]
      exact absurd h29 (by simpa using hn _ hm)

/-! ## A code part's kinds -/

/-- **Transfers that stay in the body**: branches to the body's labels, calls to labels (which
return, or are the protector's failure call), no return, a `br` only as `hbr` allows, and a
probe loop only where its exit keeps the body's states. -/
theorem kindB_gen {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop}
    {g : Geometry} {j : Nat} {x : Instr}
    (hret : FnPart.isReturn x = true → FnPart.isBr x = true)
    (hbl : ∀ t, x = ⟨.W64, .BL t⟩ → ∃ l, t = .label l)
    (htg : ∀ t, FnPart.branchTarget? x = some t → ∃ l, t = .label l ∧ Inner cx ds L g l)
    (hloop : ∀ r l, x = ⟨.W64, .CBNZ r (.label l)⟩ → loopAt ds j l = true →
      ∀ σ, Body g σ → Body g (counted σ))
    (hbr : FnPart.isBr x = true → KindB cx (hereOf ds) (Body g) L (kind cx (hereOf ds) ds j x)) :
    KindB cx (hereOf ds) (Body g) L (kind cx (hereOf ds) ds j x) := by
  cases hb : isBranchy x
  · rw [kind_plain hb]; trivial
  have hedge : ∀ t, FnPart.branchTarget? x = some t →
      ∃ l, dest cx (hereOf ds) t = .edge l ∧ ∀ σ, Body g σ → L l σ := by
    intro t ht
    obtain ⟨l, rfl, hI⟩ := htg t ht
    exact ⟨l, dest_inner hI, fun σ h => (hI.typ σ).2 h⟩
  rcases x with ⟨w, op⟩
  cases op <;> simp only [isBranchy, Bool.false_eq_true] at hb
  case CBNZ rg tg =>
    obtain ⟨l, rfl, hI⟩ := htg _ rfl
    cases w
    · simp only [kind, dest_inner hI, KindB]; exact ⟨l, rfl, fun σ h => (hI.typ σ).2 h⟩
    · simp only [kind]
      split
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        exact hloop _ l rfl hc.1.2
      · simp only [dest_inner hI, KindB]
        exact ⟨l, rfl, fun σ h => (hI.typ σ).2 h⟩
  case BL t =>
    obtain ⟨l, rfl⟩ := hbl t rfl
    simp only [kind]; split <;> trivial
  all_goals first
    | exact hbr rfl
    | (have := hret rfl; simp [FnPart.isBr] at this; done)
    | (obtain ⟨l, hl, hL⟩ := hedge _ rfl; simp only [kind, hl, KindB]; exact ⟨l, rfl, hL⟩)
    | trivial

/-- **A code part's transfers** stay in the body: its branches go to the body's labels (which
`Frame.function` checks), its calls return, and it holds no return; a `br` is a dispatch's. -/
theorem kindB_of_problem {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop}
    {g : Geometry} {cx' : FnPart.Ctx} {br : Bool} {j : Nat} {x : Instr}
    (hp : FnPart.directiveProblem cx' br (.instr x) = none)
    (hdefs : ∀ l, cx'.defs.contains l = true → Inner cx ds L g l)
    (hnl : ∀ l, loopAt ds j l = false)
    (hbr : FnPart.isBr x = true → KindB cx (hereOf ds) (Body g) L (kind cx (hereOf ds) ds j x)) :
    KindB cx (hereOf ds) (Body g) L (kind cx (hereOf ds) ds j x) := by
  obtain ⟨hret, -, -, hbl, htg, -⟩ := problem_instr hp
  refine kindB_gen (fun h => (hret h).2) hbl (fun t ht => ?_) (fun _ l _ h => by
    rw [hnl l] at h; cases h) hbr
  obtain ⟨l, rfl, hd⟩ := htg t ht
  exact ⟨l, rfl, hdefs l hd⟩

/-! ## Body segments -/

/-- **A part of the body** as a segment of the body's states: its labels the function's own, its
instructions' `adrp`s completed by the next directive of the whole entry (which may be the next
part's first), keeping the body's states and branching to its labels. -/
theorem partSeg_ok {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop}
    {g : Geometry} {off : Nat} {D : List Directive} {Tn : St → Prop}
    (hTn : ∀ σ, Body g σ → Tn σ)
    (hlab : ∀ l, Kraken.Directive.label l ∈ D → Inner cx ds L g l)
    (hins : ∀ (i : Nat) x, D[i]? = some (Kraken.Directive.instr x) →
      adrpPaired ds (off + i) x = true ∧ isSign x = false ∧ authKey x = none ∧
      (∀ σ, Body g σ → Body g (next σ x)) ∧
      KindB cx (hereOf ds) (Body g) L (kind cx (hereOf ds) ds (off + i) x)) :
    SegOk cx ds L off ⟨D, fun _ => Body g⟩ Tn :=
  bodySeg_ok (fun _ h => h.ph) hTn
    (fun _ l h => let hI := hlab l (List.mem_of_getElem? h)
      ⟨hI.entry, fun σ => (hI.typ σ).1, fun σ => (hI.typ σ).2⟩)
    (fun i x h => hins i x h)

theorem pacOk_of {g : Geometry} {x : Instr} (hs : isSign x = false) (ha : authKey x = none)
    (hf : fpFromSp x = false) (hst : store x = none) : PacOk g x :=
  pacOk_mk hs ha hf fun st h => by rw [hst] at h; cases h

/-- **A code part's instruction**, under `Frame.function`'s checks and `PacOk`, keeps the body's
states and branches to its labels. -/
theorem codeIns {g : Geometry} {cx' : FnPart.Ctx} {br : Bool} {x : Instr}
    (hp : FnPart.directiveProblem cx' br (.instr x) = none) (hkeep : cx'.keep = FnPart.keeps g)
    (hok : PacOk g x) :
    ∀ σ, Body g σ → Body g (next σ x) := by
  obtain ⟨-, hsp, hk, -, -, -⟩ := problem_instr hp
  rw [hkeep] at hk
  obtain ⟨h30, h29⟩ := keeps_find hk
  exact fun σ hb => body_next hb hsp h29 h30 (hok.ok σ hb)

/-- The states of a code part refined by `R`: the body's, and `R i` before its `i`-th directive. -/
def BodyR (g : Geometry) (R : Nat → St → Prop) (i : Nat) (σ : St) : Prop := Body g σ ∧ R i σ

theorem after_bodyR {g : Geometry} {R : Nat → St → Prop} {D : List Directive} {Tn : St → Prop}
    (hTn : ∀ σ, Body g σ → Tn σ) {k : Nat} {σ : St} (hb : Body g σ) (hr : R k σ) :
    Seg.after ⟨D, BodyR g R⟩ Tn k σ := by
  simp only [Seg.after]; split
  · exact ⟨hb, hr⟩
  · exact hTn σ hb

/-- **A code part** as a segment, its states the body's refined by `R`: `R` holds of every body
state at the part's start and after each of its labels, and each instruction, which
`Frame.function`'s checks accept, meets `PacOkAt` from the refined states and takes them to the
next directive's. The canonical `R` is the run of the part's instructions since its last label
(or start) from any body state, which the check computes exactly. -/
theorem codeSeg_ok {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop}
    {g : Geometry} {off : Nat} {D : List Directive} {R : Nat → St → Prop} {Tn : St → Prop}
    {cx' : FnPart.Ctx} {br : Bool}
    (hTn : ∀ σ, Body g σ → Tn σ) (hkeep : cx'.keep = FnPart.keeps g)
    (hp : ∀ d ∈ D, FnPart.directiveProblem cx' br d = none)
    (hlab : ∀ l, Kraken.Directive.label l ∈ D → Inner cx ds L g l)
    (hdefs : ∀ l, cx'.defs.contains l = true → Inner cx ds L g l)
    (hnl : ∀ i, i < D.length → ∀ l, loopAt ds (off + i) l = false)
    (hbr : ∀ i x, D[i]? = some (Kraken.Directive.instr x) → FnPart.isBr x = true →
      KindB cx (hereOf ds) (Body g) L (kind cx (hereOf ds) ds (off + i) x))
    (hRl : ∀ i l, D[i]? = some (Kraken.Directive.label l) → ∀ σ, Body g σ → R (i + 1) σ)
    (hRi : ∀ i x, D[i]? = some (Kraken.Directive.instr x) →
      adrpPaired ds (off + i) x = true ∧ isSign x = false ∧ authKey x = none ∧
      ∀ σ, Body g σ → R i σ → PacOkAt g σ x ∧ R (i + 1) (next σ x)) :
    SegOk cx ds L off ⟨D, BodyR g R⟩ Tn := by
  refine bodySegT_ok (fun _ h => h.ph) (fun _ _ _ h => h.1) (fun i l h => ?_) (fun i x h => ?_)
    (fun i d h hx hl => ?_)
  · have hI := hlab l (List.mem_of_getElem? h)
    exact ⟨hI.entry, fun σ => (hI.typ σ).1, fun σ => (hI.typ σ).2,
      fun σ hb => after_bodyR hTn hb (hRl i l h σ hb)⟩
  · have hpx := hp _ (List.mem_of_getElem? h)
    obtain ⟨ha, hs, hk, hR⟩ := hRi i x h
    obtain ⟨-, hsp, hkp, -, -, -⟩ := problem_instr hpx
    rw [hkeep] at hkp
    obtain ⟨h30, h29⟩ := keeps_find hkp
    have hi : i < D.length := (List.getElem?_eq_some_iff.mp h).1
    have hnext : ∀ σ, BodyR g R i σ → Body g (next σ x) ∧ R (i + 1) (next σ x) := fun σ hσ =>
      ⟨body_next hσ.1 hsp h29 h30 (hR σ hσ.1 hσ.2).1, (hR σ hσ.1 hσ.2).2⟩
    refine ⟨ha, hs, hk, fun σ hσ => ⟨(hnext σ hσ).1, after_bodyR hTn (hnext σ hσ).1
      (hnext σ hσ).2⟩, kindB_of_problem hpx hdefs (hnl i hi) (hbr i x h), fun hlp => ?_⟩
    obtain ⟨l, hl⟩ := kind_loop hlp
    rw [hnl i hi l] at hl; cases hl
  · exfalso
    have hpd := hp d (List.mem_of_getElem? h)
    cases d with
    | instr x => exact hx x rfl
    | label l => exact hl l rfl
    | byteArray _ => simp [FnPart.directiveProblem] at hpd
    | word _ _ => simp [FnPart.directiveProblem] at hpd

theorem isReturn_of_isBr' {x : Instr} (h : FnPart.isBr x = true) : FnPart.isReturn x = true := by
  rcases x with ⟨w, op⟩
  cases op <;> first | rfl | cases h

/-! ## A dispatch -/

theorem endsWith_get {ds : Array Directive} {j : Nat} {c : List Directive}
    (h : endsWith ds j c = true) : c.length ≤ j + 1 ∧
      ∀ k, k < c.length → ds[j + 1 - c.length + k]? = c[k]? := by
  simp only [endsWith, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, he⟩ := h
  refine ⟨hl, fun k hk => ?_⟩
  have := congrArg (·[k]?) he
  simp only [List.getElem?_toArray] at this
  rw [← this, Array.getElem?_extract]
  have hsz : j + 1 ≤ ds.size ∨ ds.size < j + 1 := by omega
  rcases hsz with hsz | hsz
  · simp only [Nat.min_eq_left hsz]; split
    · rfl
    · omega
  · have hx := congrArg Array.size he
    simp only [Array.size_extract, List.size_toArray] at hx
    omega

/-- A dispatch's bounds check (nothing for an unchecked table). -/
def dispatchPre (d : JumpTableDecl) : List Directive := match d.dflt with
  | some dflt => Jump.checkCode d.regs d.cases.length dflt
  | none => []

/-- The dispatch's five last directives: the base's `adrp`/`add`, the entry's load, the add and
the `br`. -/
theorem dispatch_tail (d : JumpTableDecl) : d.dispatch = dispatchPre d ++
    [.instr ⟨.W64, .ADRP (.low (.reg d.regs.tmp) .W64) (.label d.base)⟩,
     .instr ⟨.W64, .ADD_e (.low (.reg d.regs.tmp) .W64) (.low (.reg d.regs.tmp) .W64)
       (.imm { imm := .lo12 (.label d.base), shift := .S0 })⟩,
     Jump.loadEntry d.regs.idx d.regs.tmp, Jump.addBase d.regs.idx d.regs.tmp,
     Jump.brDir d.regs.tmp] := rfl

/-- **Dispatches ending at the same `br` have the same base**: its `adrp` names it. -/
theorem base_of_endsWith {ds : Array Directive} {j : Nat} {d d' : JumpTableDecl}
    (h : endsWith ds j d.dispatch = true) (h' : endsWith ds j d'.dispatch = true) :
    d'.base = d.base := by
  have hp := dispatch_tail d
  have hp' := dispatch_tail d'
  generalize dispatchPre d = pre at hp
  generalize dispatchPre d' = pre' at hp'
  obtain ⟨hl, hg⟩ := endsWith_get h
  obtain ⟨hl', hg'⟩ := endsWith_get h'
  rw [hp] at hl hg; rw [hp'] at hl' hg'
  simp only [List.length_append, List.length_cons, List.length_nil] at hl hl' hg hg'
  have e := hg pre.length (by omega)
  have e' := hg' pre'.length (by omega)
  rw [show j + 1 - (pre.length + 5) + pre.length = j - 4 by omega, List.getElem?_append_right
    (Nat.le_refl _), Nat.sub_self] at e
  rw [show j + 1 - (pre'.length + 5) + pre'.length = j - 4 by omega, List.getElem?_append_right
    (Nat.le_refl _), Nat.sub_self] at e'
  rw [e] at e'
  have := congrArg (fun o : Option Directive => match o with
    | some (Kraken.Directive.instr ⟨_, .ADRP _ c⟩) => some c
    | _ => none) e'
  simpa using this.symm

/-- **A dispatch's `br`** goes to the cases of the declared bounds-checked tables whose dispatch
ends there: those with its base, at labels of the body. -/
theorem kindB_dispatch {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop}
    {g : Geometry} {j : Nat} {d : JumpTableDecl} {r : RegOrZr .W64}
    (hd : d ∈ cx.tables) (hc : d.cases ≠ []) (he : endsWith ds j d.dispatch = true)
    (hall : ∀ d' ∈ cx.tables, d'.base = d.base → ∀ c ∈ d'.cases, Inner cx ds L g c) :
    KindB cx (hereOf ds) (Body g) L (kind cx (hereOf ds) ds j ⟨.W64, .BR r⟩) := by
  have hmem : ∀ c ∈ dispatchCases cx ds j, Inner cx ds L g c := by
    intro c hc'
    simp only [dispatchCases, List.mem_flatMap] at hc'
    obtain ⟨d', hd', hc'⟩ := hc'
    split at hc'
    · rename_i he'
      exact hall d' hd' (base_of_endsWith he he') c hc'
    · cases hc'
  have hne : dispatchCases cx ds j ≠ [] := by
    obtain ⟨c, hc'⟩ := List.exists_mem_of_ne_nil _ hc
    intro h
    have : c ∈ dispatchCases cx ds j := by
      simp only [dispatchCases, List.mem_flatMap]
      exact ⟨d, hd, by simp [he, hc']⟩
    rw [h] at this; cases this
  rcases hcs : dispatchCases cx ds j with _ | ⟨c₀, cs⟩
  · exact absurd hcs hne
  · simp only [kind, hcs, KindB]
    intro c hc'
    rw [← hcs] at hc'
    have hI := hmem c hc'
    exact ⟨c, dest_inner hI, fun σ h => (hI.typ σ).2 h⟩

theorem endsWith_of_place {ds : Array Directive} {off : Nat} {D : List Directive}
    (hplace : ∀ k (h : k < D.length), ds[off + k]? = some D[k]) (hD : D ≠ []) :
    endsWith ds (off + D.length - 1) D = true := by
  have hlen : 0 < D.length := List.length_pos_iff.mpr hD
  have hsz : off + D.length ≤ ds.size := by
    have := hplace (D.length - 1) (by omega)
    have := (Array.getElem?_eq_some_iff.mp this).1
    omega
  simp only [endsWith, Bool.and_eq_true, decide_eq_true_eq]
  rw [show off + D.length - 1 + 1 = off + D.length by omega, Nat.add_sub_cancel]
  refine ⟨by omega, ?_⟩
  apply Array.ext_getElem?
  intro k
  rw [Array.getElem?_extract]
  simp only [Nat.min_eq_left hsz, Nat.add_sub_cancel_left]
  split
  · rename_i hk
    rw [hplace k hk, List.getElem?_toArray]
    exact (List.getElem?_eq_getElem hk).symm
  · rename_i hk
    rw [List.getElem?_toArray]
    exact (List.getElem?_eq_none (show D.length ≤ k by omega)).symm

/-- A dispatch's directives, but its `br`, are no branch out of it, no `adrp` but the base's, and
`PacOk`. -/
theorem checkCode_facts {g : Geometry} {r : Jump.Regs} {n : Nat} {dflt : Kraken.Label}
    {x : Instr} (hx : Kraken.Directive.instr x ∈ Jump.checkCode r n dflt) :
    isAdrp x = false ∧ PacOk g x := by
  unfold Jump.checkCode Jump.bound at hx
  split at hx
  · simp only [List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx <;> cases hx <;> exact ⟨rfl, pacOk_of rfl rfl rfl rfl⟩
  · simp only [List.append_assoc, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx
    · unfold movInto at hx
      split at hx
      · cases hx
      · simp only [List.mem_cons, List.mem_map] at hx
        rcases hx with hx | ⟨_, _, hx⟩ <;> cases hx <;> exact ⟨rfl, pacOk_of rfl rfl rfl rfl⟩
    · cases hx; exact ⟨rfl, pacOk_of rfl rfl rfl rfl⟩
    · cases hx; exact ⟨rfl, pacOk_of rfl rfl rfl rfl⟩

/-- **A dispatch's instructions**: `PacOk`, and their `adrp` (the base's) completed by the next. -/
theorem dispatch_facts (g : Geometry) (d : JumpTableDecl) :
    ∀ i x, d.dispatch[i]? = some (Kraken.Directive.instr x) →
      adrpPaired d.dispatch.toArray i x = true ∧ PacOk g x := by
  intro i x hi
  have hp := dispatch_tail d
  have hpre : ∀ y, Kraken.Directive.instr y ∈ dispatchPre d → isAdrp y = false ∧ PacOk g y := by
    intro y hy
    unfold dispatchPre at hy
    split at hy
    · exact checkCode_facts hy
    · cases hy
  generalize dispatchPre d = pre at hp hpre
  rw [hp] at hi ⊢
  rcases Nat.lt_or_ge i pre.length with h | h
  · rw [List.getElem?_append_left h] at hi
    obtain ⟨ha, hok⟩ := hpre x (List.mem_of_getElem? hi)
    exact ⟨adrpPaired_of ha, hok⟩
  · rw [List.getElem?_append_right h] at hi
    obtain ⟨k, rfl⟩ : ∃ k, i = pre.length + k := ⟨i - pre.length, by omega⟩
    rw [Nat.add_sub_cancel_left] at hi
    match k, hi with
    | 0, hi =>
      cases hi
      refine ⟨?_, pacOk_of rfl rfl rfl rfl⟩
      simp [adrpPaired]
    | 1, hi => cases hi; exact ⟨rfl, pacOk_of rfl rfl rfl rfl⟩
    | 2, hi => cases hi; exact ⟨rfl, pacOk_of rfl rfl rfl rfl⟩
    | 3, hi => cases hi; exact ⟨rfl, pacOk_of rfl rfl rfl rfl⟩
    | 4, hi => cases hi; exact ⟨rfl, pacOk_of rfl rfl rfl rfl⟩
    | k + 5, hi => simp at hi

end AArch64Asm.Pac.Gen
