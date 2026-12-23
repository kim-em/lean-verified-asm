/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.PacParts

/-!
# The frame's own body code as segments of the PAC check

Milestone 21, step 21.10b. The code `Frame.function` puts in the body itself, the dynamic-area
parts (`Frame.dynAlloc`, `alloca`, `mark`, `release`) and each exit's canary check, is a segment
of any closed typing of the body's states (`frameSeg_ok`): every instruction of it is a
`FrameI`, one that keeps the body's states and branches only to the code's own labels. In a dynamic frame `sp` may move down
(`sub sp`, the descent's probe loop, whose exit `Gen.body_counted` keeps) or to an unknown value
(`sub sp, sp, x17`, the release's `mov sp, x16`), which `SpOk` allows; the marks are stored below
the record, missing its `x30` cell. The canary check's failure call writes `x30`, which a
protected frame's record allows.
-/

@[expose] public section

open VerifiedAsm
open Kraken.AArch64

namespace AArch64Asm.Pac.Gen

open Frame

/-! ## The frame's instructions -/

/-- **An instruction of the frame's body code**: no signing, authentication, return or call to
anything but a label, and it keeps the body's states. -/
structure FrameI (g : Geometry) (x : Instr) : Prop where
  sign : isSign x = false
  auth : authKey x = none
  ret : FnPart.isReturn x = false
  bl : ∀ t, x = ⟨.W64, .BL t⟩ → ∃ l, t = .label l
  keep : ∀ σ, Body g σ → Body g (next σ x)

theorem frameI_plain {g : Geometry} {x : Instr} (h : plainB (.instr x) = true)
    (hr : FnPart.isReturn x = false) (hc : isCallI x = false) :
    FrameI g x := by
  have h' := h
  simp only [plainB, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h'
  exact ⟨h'.1.2, h'.2, hr, (fun t he => by subst he; cases hc), fun σ hb => body_plain hb h⟩

/-- An instruction that writes neither `sp` nor `x29`, in a frame with a record. -/
theorem frameI_of {g : Geometry} {x : Instr} (hrec : g.record = true)
    (hsp : (Writes.ofInstr x).sp = false) (h29 : (Writes.ofInstr x).xregs.contains .X29 = false)
    (hok : PacOk g x) (hr : FnPart.isReturn x = false)
    (hbl : ∀ t, x = ⟨.W64, .BL t⟩ → ∃ l, t = .label l) : FrameI g x :=
  ⟨hok.sign, hok.auth, hr, hbl, fun σ hb =>
    body_next hb hsp (fun h => by rw [h29] at h; cases h) (fun _ => hrec) (hok.ok σ hb)⟩

/-- An instruction that writes `sp` to a value the body's states allow, and nothing the frame
keeps. -/
theorem frameI_sp {g : Geometry} {x : Instr} (hsp : ∀ σ, Body g σ → SpOk g (next σ x).sp)
    (h29 : (Writes.ofInstr x).xregs.contains .X29 = false)
    (h30 : (Writes.ofInstr x).xregs.contains .X30 = false)
    (hok : PacOk g x) (hr : FnPart.isReturn x = false)
    (hc : isCallI x = false) : FrameI g x :=
  ⟨hok.sign, hok.auth, hr, (fun t he => by subst he; cases hc), fun σ hb =>
    body_next' hb (hsp σ hb) (fun h => by rw [h29] at h; cases h)
      (fun h => by rw [h30] at h; cases h) (hok.ok σ hb)⟩

/-! ## A segment of frame code -/

/-- **Frame code in the body** as a segment of a closed typing of the body's states: its labels
the function's own, its instructions `FrameI`, branching to its own labels. -/
theorem frameSeg_ok {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop}
    {g : Geometry} {off : Nat} {D : List Directive} {T : Nat → St → Prop} {Tn : St → Prop}
    (hplace : ∀ k (h : k < D.length), ds[off + k]? = some D[k])
    (hTB : ∀ i σ, i < D.length → T i σ → Body g σ)
    (hcl : Closed D T L Tn (fun i x => kind cx (hereOf ds) ds (off + i) x)
      (fun i x => edgeLabels cx (hereOf ds) ds (off + i) x))
    (hlab : ∀ l, Kraken.Directive.label l ∈ D → Inner cx ds l)
    (hadrp : ∀ i x, D[i]? = some (Kraken.Directive.instr x) → adrpPaired D.toArray i x = true)
    (hfi : ∀ x, Kraken.Directive.instr x ∈ D → FrameI g x)
    (htg : ∀ x t, Kraken.Directive.instr x ∈ D → FnPart.branchTarget? x = some t →
      ∃ l, t = .label l ∧ Kraken.Directive.label l ∈ D) :
    SegOk cx ds L off ⟨D, T⟩ Tn := by
  refine closedSeg_ok hplace (fun i σ hi h => (hTB i σ hi h).ph) hcl
    (fun l hl => (hlab l hl).entry) (fun i x hx => ?_)
  have hm := List.mem_of_getElem? hx
  have hf := hfi x hm
  refine ⟨adrpPaired_place hplace (hadrp i x hx), fun _ _ => ⟨hf.sign, hf.auth⟩, fun _ => ?_⟩
  refine kindT_gen (fun h => by rw [hf.ret] at h; cases h) hf.bl (fun t ht => ?_) (fun h => ?_)
  · obtain ⟨l, rfl, hl⟩ := htg x t hm ht
    exact ⟨l, rfl, hlab l hl, fun _ _ _ => trivial⟩
  · have := isReturn_of_isBr' h
    rw [hf.ret] at this; cases this

/-! ## The frame's geometry in a dynamic frame -/

theorem fp_of_dynamic {cfg : FrameConfig} (h : cfg.dynamic = true) : cfg.fp = true := by
  simp [FrameConfig.fp, h]

theorem record_of_fp {cfg : FrameConfig} (h : cfg.fp = true) : cfg.record = true := by
  simp [FrameConfig.record, h]

theorem geometry_record (cfg : FrameConfig) : (geometry cfg).record = cfg.record := by
  simp only [Geometry.record, geometry_recordFromE, FrameConfig.recordFromE]
  cases cfg.record <;> rfl

/-- With a frame pointer, `x29` points at the record. -/
theorem fpToCfa_of_fp {cfg : FrameConfig} (h : cfg.fp = true) :
    (geometry cfg).fpToCfa = (geometry cfg).recordFromE := by
  simp [FrameConfig.fpToCfa, h]

theorem recordFromE_isSome {cfg : FrameConfig} (h : cfg.record = true) :
    ∃ r, (geometry cfg).recordFromE = some r := by
  simp [FrameConfig.recordFromE, h]

/-- **`x29` is kept** with a frame pointer. -/
theorem x29_kept {g : Geometry} (h : g.fpToCfa.isSome = true) :
    (XReg.X29, "x29") ∈ FnPart.keeps g := by
  have hsv : (g.saveSlots.map (·.1.xreg)).contains .X29 = false := by
    simp only [List.contains_eq_any_beq, List.any_map, List.any_eq_false, Function.comp_apply]
    intro p _ he
    rw [xreg_beq] at he; exact calleeSaved_ne_x29 p.1 (of_decide_eq_true he).symm
  have h2 : ((if g.record = true then [XReg.X30] else []).contains .X29) = false := by
    split <;> rfl
  have h3 : ((if (g.record && g.fpToCfa.isNone) = true then [XReg.X29] else []).contains .X29) =
      false := by
    rw [Option.isSome_iff_ne_none] at h
    simp [Option.isNone_iff_eq_none, h]
  simp only [FnPart.keeps, FnPart.mayWrite, List.mem_filter, List.contains_append, hsv, h2, h3]
  exact ⟨by simp [FnPart.rowRegs], rfl⟩

/-! ## The dynamic area's code -/

section
variable {cfg : FrameConfig}

/-- `sub sp, sp, #1, lsl #12` in a dynamic frame: `sp` moves down. -/
theorem frameI_subsp1 (hd : cfg.dynamic = true) : FrameI (geometry cfg)
    ⟨.W64, .SUB_e (.low .SP .W64) (.low .SP .W64) (imm12 1 true)⟩ := by
  refine frameI_sp (fun σ hb => ?_) rfl rfl (pacOk_of rfl rfl rfl rfl) rfl rfl
  have h := nextD_subSp (σ := σ) (n := 1) (by decide) true
  simp only [nextD, subImm, spReg, Emit.ins] at h
  rw [h]
  have hs := hb.sp
  simp only [SpOk, geometry_dynamic, hd, ite_true] at hs ⊢
  rcases hs with hs | ⟨d, hs, hle⟩
  · exact .inl (by simp [hs])
  · exact .inr ⟨d + 4096, by simp [hs], by omega⟩

/-- An `sp` write the trace cannot follow, in a dynamic frame: `sp` unknown. -/
theorem frameI_spNone (hd : cfg.dynamic = true) {x : Instr}
    (hn : ∀ σ : St, (next σ x).sp = none)
    (h29 : (Writes.ofInstr x).xregs.contains .X29 = false)
    (h30 : (Writes.ofInstr x).xregs.contains .X30 = false)
    (hok : PacOk (geometry cfg) x) (hr : FnPart.isReturn x = false)
    (hc : isCallI x = false) : FrameI (geometry cfg) x :=
  frameI_sp (fun σ _ => by
    rw [hn σ]; simp [SpOk, hd])
    h29 h30 hok hr hc

theorem next_subX17 (σ : St) :
    (next σ ⟨.W64, .SUB_e (.low .SP .W64) (.low .SP .W64) (extX .X17)⟩).sp = none := by
  obtain ⟨sp, fp, lr, slot, c16, copy, ph⟩ := σ
  cases sp <;> simp [next, Writes.ofInstr, Writes.ofOp, Writes.ofSp, spAfter, amt, isX16Ext,
    extX, xz]

theorem next_movSp (σ : St) :
    (next σ ⟨.W64, .ADD_e (.low .SP .W64) (.low (.reg .X16) .W64) (imm12 0)⟩).sp = none := by
  simp [next, Writes.ofInstr, Writes.ofOp, Writes.ofSp, spAfter, wbAddr]

/-- `movInto r n` for `r` neither `x29` nor `x30`. -/
theorem movInto_frameI {g : Geometry} {r : XReg} (h29 : r ≠ .X29) (h30 : r ≠ .X30) {n : Nat}
    {x : Instr} (hx : Kraken.Directive.instr x ∈ movInto r n) : FrameI g x := by
  refine frameI_plain (movInto_plain h29 h30 n _ hx) ?_ ?_ <;>
  · unfold movInto at hx
    split at hx
    · simp at hx
    · simp only [List.mem_cons, List.mem_map] at hx
      rcases hx with hx | ⟨_, _, hx⟩ <;> cases hx <;> rfl

/-- `movInto r n` for `r` not `x29`, in a frame with a record. -/
theorem movInto_frameI' {g : Geometry} (hrec : g.record = true) {r : XReg} (h29 : r ≠ .X29)
    {n : Nat} {x : Instr} (hx : Kraken.Directive.instr x ∈ movInto r n) : FrameI g x := by
  unfold movInto at hx
  split at hx
  · simp at hx
  · simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with hx | ⟨_, _, hx⟩ <;> cases hx <;>
    · refine frameI_of hrec rfl ?_ (pacOk_of rfl rfl rfl rfl) rfl (fun _ h => by cases h)
      simp [Writes.ofInstr, Writes.ofOp, Writes.ofZr, xz, xreg_beq, Ne.symm h29]

/-- The instructions of a dynamic-area allocation (`dynAllocProg` and `dynResult`), into a
destination the frame does not keep. -/
theorem dynAlloc_frameI (hd : cfg.dynamic = true) {size : DynSize} {k O : Nat} {lbl : String}
    {dst : XReg} (h29 : dst ≠ .X29) (hs : size.ok) {x : Instr}
    (hx : Kraken.Directive.instr x ∈ dynAllocProg size k O lbl ++ dynResult O dst) :
    FrameI (geometry cfg) x := by
  have hrec : (geometry cfg).record = true := by
    rw [geometry_record]; exact record_of_fp (fp_of_dynamic hd)
  simp only [dynAllocProg, dynCheck, dynDescent, dynResult, subsOut, List.mem_append,
    List.mem_cons, List.mem_nil_iff, or_false, or_assoc] at hx
  repeat' (obtain hx | hx := hx)
  all_goals first
    | exact frameI_plain rfl rfl rfl
    | exact frameI_subsp1 hd
    | exact frameI_spNone hd next_subX17 rfl rfl (pacOk_of rfl rfl rfl rfl) rfl rfl
    | skip
  · cases size <;> simp only [DynSize.prep, List.not_mem_nil] at hx
    exact movInto_frameI (by decide) (by decide) hx
  · split at hx
    · simp only [List.mem_singleton] at hx; cases hx; exact frameI_plain rfl rfl rfl
    · simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact movInto_frameI (by decide) (by decide) hx
      · cases hx; exact frameI_plain rfl rfl rfl
  · have hw : ∀ e, (Writes.ofInstr ⟨.W64, .ADD_e (xs dst) spReg e⟩).xregs.contains .X29 = false :=
      fun e => by simp [Writes.ofInstr, Writes.ofOp, Writes.ofSp, xs, xreg_beq, Ne.symm h29]
    have hf : ∀ e, fpFromSp ⟨.W64, .ADD_e (xs dst) spReg e⟩ = false :=
      fun e => by simp [fpFromSp, xs, spReg, h29]
    split at hx
    · simp only [List.mem_singleton] at hx; cases hx
      exact frameI_of hrec rfl (hw _) (pacOk_of rfl rfl (hf _) rfl) rfl (fun _ h => by cases h)
    · simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact movInto_frameI' hrec h29 hx
      · cases hx
        exact frameI_of hrec rfl (hw _) (pacOk_of rfl rfl (hf _) rfl) rfl (fun _ h => by cases h)

/-! ## Frame code as a whole -/

/-- An instruction of the frame code `D`: a `FrameI`, no `adrp`, branching only to `D`'s labels. -/
def FrameIn (g : Geometry) (D : List Directive) (x : Instr) : Prop :=
  FrameI g x ∧ isAdrp x = false ∧
    ∀ t, FnPart.branchTarget? x = some t → ∃ l, t = .label l ∧ Kraken.Directive.label l ∈ D

theorem movInto_facts {r : XReg} {n : Nat} {x : Instr}
    (hx : Kraken.Directive.instr x ∈ movInto r n) :
    isAdrp x = false ∧ FnPart.branchTarget? x = none := by
  unfold movInto at hx
  split at hx
  · simp at hx
  · simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with hx | ⟨_, _, hx⟩ <;> cases hx <;> exact ⟨rfl, rfl⟩

theorem frameIn_movInto {g : Geometry} {D : List Directive} {r : XReg} {n : Nat} {x : Instr}
    (hx : Kraken.Directive.instr x ∈ movInto r n) (hf : FrameI g x) : FrameIn g D x :=
  ⟨hf, (movInto_facts hx).1, fun t ht => by rw [(movInto_facts hx).2] at ht; cases ht⟩

/-- An instruction without `adrp` keeps its `adrp` obligation. -/
theorem adrp_none {D : List Directive} (h : ∀ x, Kraken.Directive.instr x ∈ D → isAdrp x = false) :
    ∀ i x, D[i]? = some (Kraken.Directive.instr x) → adrpPaired D.toArray i x = true :=
  fun _ x hx => adrpPaired_of (h x (List.mem_of_getElem? hx))

/-- **Frame code in the body**, from its instructions: a segment of a closed typing. -/
theorem frameCode_ok {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop}
    {g : Geometry} {off : Nat} {D : List Directive} {T : Nat → St → Prop} {Tn : St → Prop}
    (hplace : ∀ k (h : k < D.length), ds[off + k]? = some D[k])
    (hTB : ∀ i σ, i < D.length → T i σ → Body g σ)
    (hcl : Closed D T L Tn (fun i x => kind cx (hereOf ds) ds (off + i) x)
      (fun i x => edgeLabels cx (hereOf ds) ds (off + i) x))
    (hlab : ∀ l, Kraken.Directive.label l ∈ D → Inner cx ds l)
    (hin : ∀ x, Kraken.Directive.instr x ∈ D → FrameIn g D x) :
    SegOk cx ds L off ⟨D, T⟩ Tn :=
  frameSeg_ok hplace hTB hcl hlab (adrp_none fun x hx => (hin x hx).2.1)
    (fun x hx => (hin x hx).1) (fun x t hx ht => (hin x hx).2.2 t ht)

/-- In a dynamic frame every probe loop's exit keeps the body's states. -/
theorem loop_dynamic {cfg : FrameConfig} (hd : cfg.dynamic = true) {D : List Directive} :
    ∀ x, Kraken.Directive.instr x ∈ D → ∀ r l, x = ⟨.W64, .CBNZ r (.label l)⟩ →
      ∀ σ, Body (geometry cfg) σ → Body (geometry cfg) (counted σ) :=
  fun _ _ _ _ _ _ hb => body_counted (by rw [geometry_dynamic]; exact hd) hb

section
variable {cfg : FrameConfig}

/-- **An allocation's instructions** (`dynAllocProg` and `dynResult`). -/
theorem dynAlloc_in (hd : cfg.dynamic = true) {size : DynSize} {k O : Nat} {lbl : String}
    {dst : XReg} (h29 : dst ≠ .X29) (hs : size.ok) :
    ∀ x, Kraken.Directive.instr x ∈ dynAllocProg size k O lbl ++ dynResult O dst →
      FrameIn (geometry cfg) (dynAllocProg size k O lbl ++ dynResult O dst) x := by
  intro x hx
  refine ⟨dynAlloc_frameI hd h29 hs hx, ?_⟩
  have hD := hx
  simp only [dynAllocProg, dynCheck, dynDescent, dynResult, subsOut, List.mem_append,
    List.mem_cons, List.mem_nil_iff, or_false, or_assoc] at hx
  repeat' (obtain hx | hx := hx)
  all_goals first
    | exact ⟨rfl, fun t ht => by
        first
          | (simp [FnPart.branchTarget?] at ht; done)
          | (cases ht; exact ⟨_, rfl, by simp [dynAllocProg, dynCheck, dynDescent]⟩)⟩
    | skip
  · cases size <;> simp only [DynSize.prep, List.not_mem_nil] at hx
    exact ⟨(movInto_facts hx).1, fun t ht => by rw [(movInto_facts hx).2] at ht; cases ht⟩
  · split at hx
    · simp only [List.mem_singleton] at hx; cases hx
      exact ⟨rfl, fun t ht => by simp [FnPart.branchTarget?] at ht⟩
    · simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact ⟨(movInto_facts hx).1, fun t ht => by rw [(movInto_facts hx).2] at ht; cases ht⟩
      · cases hx; exact ⟨rfl, fun t ht => by simp [FnPart.branchTarget?] at ht⟩
  · split at hx
    · simp only [List.mem_singleton] at hx; cases hx
      exact ⟨rfl, fun t ht => by simp [FnPart.branchTarget?] at ht⟩
    · simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact ⟨(movInto_facts hx).1, fun t ht => by rw [(movInto_facts hx).2] at ht; cases ht⟩
      · cases hx; exact ⟨rfl, fun t ht => by simp [FnPart.branchTarget?] at ht⟩

/-- A mark's store, at `x29 − m`, misses the record's `x30` cell. -/
theorem storeOk_mark {m : Nat} (hm : m ≤ unscaledMin) (hfp : cfg.fp = true) :
    StoreOk (geometry cfg)
      ⟨.W64, .STUR (xz .X16) ⟨xs .X29, .int64 (.ofInt (-(m : Int)))⟩⟩ := by
  intro st hst
  simp only [store, isX30, xz, Option.some.injEq] at hst
  subst hst
  intro b k ha d hb
  refine ⟨rfl, fun r hr => ?_⟩
  simp only [uAddrAt, xs, cnst, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  simp only [BaseDepth] at hb
  rw [fpToCfa_of_fp hfp, hr] at hb
  simp only [Option.map_some, Option.some.injEq] at hb
  subst hb
  rw [toInt_ofInt (by simp [unscaledMin] at hm; omega) (by omega)]
  simp only [overlaps, decide_eq_false_iff_not, Int.ofNat_eq_natCast]
  omega

/-- A store through `x17`, which the trace does not place. -/
theorem storeOk_x17 (g : Geometry) :
    StoreOk g ⟨.W64, .STR (xz .X16) x17Addr⟩ := by
  intro st hst
  simp only [store, isX30, xz, Option.some.injEq] at hst
  subst hst
  intro b k ha d hb
  simp only [x17Addr, addrAt, cnst, xs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, -⟩ := ha
  exact hb.elim

theorem fpBelowX17_in {g : Geometry} {D : List Directive} {m : Nat} {x : Instr}
    (hx : Kraken.Directive.instr x ∈ fpBelowX17 m) : FrameIn g D x := by
  simp only [fpBelowX17, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | hx
  · exact frameIn_movInto hx (movInto_frameI (by decide) (by decide) hx)
  · cases hx
    exact ⟨frameI_plain rfl rfl rfl, rfl, fun t ht => by simp [FnPart.branchTarget?] at ht⟩

/-- **A mark's instructions.** -/
theorem mark_in (hd : cfg.dynamic = true) {m : Nat} :
    ∀ x, Kraken.Directive.instr x ∈ markProg m → FrameIn (geometry cfg) (markProg m) x := by
  have hrec : (geometry cfg).record = true := by
    rw [geometry_record]; exact record_of_fp (fp_of_dynamic hd)
  intro x hx
  simp only [markProg, storeMark, List.mem_cons] at hx
  rcases hx with hx | hx
  · cases hx
    exact ⟨frameI_plain rfl rfl rfl, rfl, fun t ht => by simp [FnPart.branchTarget?] at ht⟩
  · split at hx
    · rename_i hm
      simp only [List.mem_singleton] at hx; cases hx
      exact ⟨frameI_of hrec rfl rfl (pacOk_mk rfl rfl rfl (storeOk_mark hm (fp_of_dynamic hd))) rfl
        (fun _ h => by cases h), rfl, fun t ht => by simp [FnPart.branchTarget?] at ht⟩
    · simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact fpBelowX17_in hx
      · cases hx
        exact ⟨frameI_of hrec rfl rfl (pacOk_mk rfl rfl rfl (storeOk_x17 _)) rfl (fun _ h => by cases h),
          rfl, fun t ht => by simp [FnPart.branchTarget?] at ht⟩

/-- **A release's instructions.** -/
theorem release_in (hd : cfg.dynamic = true) {m : Nat} {lbl : String} :
    ∀ x, Kraken.Directive.instr x ∈ releaseProg m lbl →
      FrameIn (geometry cfg) (releaseProg m lbl) x := by
  intro x hx
  simp only [releaseProg, loadMark, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false] at hx
  rcases hx with hx | hx | hx | hx | hx | hx
  · split at hx
    · simp only [List.mem_singleton] at hx; cases hx
      exact ⟨frameI_plain rfl rfl rfl, rfl, fun t ht => by simp [FnPart.branchTarget?] at ht⟩
    · simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact fpBelowX17_in hx
      · cases hx
        exact ⟨frameI_plain rfl rfl rfl, rfl, fun t ht => by simp [FnPart.branchTarget?] at ht⟩
  · cases hx
    exact ⟨frameI_plain rfl rfl rfl, rfl, fun t ht => by simp [FnPart.branchTarget?] at ht⟩
  · cases hx
    exact ⟨frameI_plain rfl rfl rfl, rfl, fun t ht => by
      cases ht; exact ⟨_, rfl, by simp [releaseProg]⟩⟩
  · cases hx
    exact ⟨frameI_plain rfl rfl rfl, rfl, fun t ht => by simp [FnPart.branchTarget?] at ht⟩
  · cases hx
  · cases hx
    exact ⟨frameI_spNone hd next_movSp rfl rfl (pacOk_of rfl rfl rfl rfl) rfl rfl, rfl,
      fun t ht => by simp [FnPart.branchTarget?] at ht⟩

end

end

/-! ## The guard's address -/

/-- **The guard's `adrp`** is completed by the next directive: in code whose only `adrp` is the
guard's (`guardAddrProg`), every instruction meets its `adrp` obligation. -/
theorem adrp_guard {A B : List Directive}
    (hA : ∀ x, Kraken.Directive.instr x ∈ A → isAdrp x = false)
    (hB : ∀ x, Kraken.Directive.instr x ∈ B → isAdrp x = false) :
    ∀ i x, (A ++ guardAddrProg ++ B)[i]? = some (Kraken.Directive.instr x) →
      adrpPaired (A ++ guardAddrProg ++ B).toArray i x = true := by
  intro i x hx
  cases ha : isAdrp x
  · exact adrpPaired_of ha
  rcases Nat.lt_or_ge i A.length with h | h
  · rw [List.append_assoc, List.getElem?_append_left h] at hx
    rw [hA x (List.mem_of_getElem? hx)] at ha; cases ha
  obtain ⟨k, rfl⟩ : ∃ k, i = A.length + k := ⟨i - A.length, by omega⟩
  have e : ∀ j, (A ++ guardAddrProg ++ B)[A.length + j]? = (guardAddrProg ++ B)[j]? := by
    intro j; rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  rw [e] at hx
  match k, hx with
  | 0, hx =>
    simp only [guardAddrProg, Emit.gotLoad, List.cons_append, List.getElem?_cons_zero,
      Option.some.injEq, Emit.adrp, Emit.ins, Kraken.Directive.instr.injEq] at hx
    subst hx
    have h1 : (A ++ guardAddrProg ++ B).toArray[A.length + 0 + 1]? =
        some (Emit.ldr .X16 .X16 (.got_entry_lo12 .got stackChkGuard)) := by
      rw [List.getElem?_toArray, Nat.add_assoc, e]; rfl
    simp only [adrpPaired, h1, Emit.ldr, Emit.ins]
    decide
  | 1, hx =>
    simp only [guardAddrProg, Emit.gotLoad, List.cons_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq, Emit.ldr, Emit.ins,
      Kraken.Directive.instr.injEq] at hx
    subst hx; cases ha
  | k + 2, hx =>
    rw [List.getElem?_append_right (by simp [guardAddrProg, Emit.gotLoad])] at hx
    rw [hB x (List.mem_of_getElem? hx)] at ha; cases ha

/-! ## The canary check -/

theorem canaryAddr_in {g : Geometry} {D : List Directive} {co : Nat} {x : Instr}
    (hx : Kraken.Directive.instr x ∈ canaryAddrProg co) : FrameIn g D x := by
  unfold canaryAddrProg at hx
  split at hx
  · cases hx
  · simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact frameIn_movInto hx (movInto_frameI (by decide) (by decide) hx)
    · cases hx
      exact ⟨frameI_plain rfl rfl rfl, rfl, fun t ht => by simp [FnPart.branchTarget?] at ht⟩

theorem slotAddr_in {g : Geometry} {D : List Directive} {sl : CanarySlot} {x : Instr}
    (hx : Kraken.Directive.instr x ∈ slotAddrProg sl) : FrameIn g D x := by
  cases sl
  · exact canaryAddr_in hx
  · cases hx

theorem canaryLoad_in {g : Geometry} {D : List Directive} {sl : CanarySlot} {x : Instr}
    (hx : Kraken.Directive.instr x = canaryLdr sl) : FrameIn g D x := by
  cases sl with
  | sp co =>
    simp only [canaryLdr, Emit.ins, Kraken.Directive.instr.injEq] at hx
    subst hx
    unfold canaryMem
    split <;>
      exact ⟨frameI_plain rfl rfl rfl, rfl, fun t ht => by simp [FnPart.branchTarget?] at ht⟩
  | fp =>
    simp only [canaryLdr, Emit.ins, Kraken.Directive.instr.injEq] at hx
    subst hx
    exact ⟨frameI_plain rfl rfl rfl, rfl, fun t ht => by simp [FnPart.branchTarget?] at ht⟩

/-- The canary check's code, split at the guard's address. -/
theorem canaryCheckProg_eq (sl : CanarySlot) (ok : Kraken.Label) :
    canaryCheckProg sl ok = (slotAddrProg sl ++ [canaryLdr sl])
      ++ guardAddrProg ++
      [Emit.ldr .X16 .X16 (.int64 0),
       Emit.ins (.SUBS_s (.low .XZR .W64) (xz .X17) ⟨xz .X16, 0, .LSL⟩), movZero .X16, movZero .X17,
       beqOk ok, failCall, .label ok] := by
  simp [canaryCheckProg, canaryCmpProg]

/-- **The canary check's instructions**, in a frame with a record (every protected one). -/
theorem check_in {g : Geometry} (hrec : g.record = true) {sl : CanarySlot} {ok : Kraken.Label} :
    ∀ x, Kraken.Directive.instr x ∈ canaryCheckProg sl ok →
      FrameI g x ∧ ∀ t, FnPart.branchTarget? x = some t →
        ∃ l, t = .label l ∧ Kraken.Directive.label l ∈ canaryCheckProg sl ok := by
  intro x hx
  rw [canaryCheckProg_eq] at hx
  simp only [guardAddrProg, Emit.gotLoad, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false] at hx
  have hin : ∀ {y}, FrameIn g (canaryCheckProg sl ok) y → FrameI g y ∧ ∀ t,
      FnPart.branchTarget? y = some t →
        ∃ l, t = .label l ∧ Kraken.Directive.label l ∈ canaryCheckProg sl ok :=
    fun h => ⟨h.1, h.2.2⟩
  repeat' (obtain hx | hx := hx)
  · exact hin (slotAddr_in hx)
  · exact hin (canaryLoad_in hx)
  all_goals (try cases hx)
  all_goals first
    | exact ⟨frameI_plain rfl rfl rfl, fun t ht => by
        first
          | (simp [FnPart.branchTarget?] at ht; done)
          | (cases ht; exact ⟨_, rfl, by simp [canaryCheckProg]⟩)⟩
    | exact ⟨frameI_of hrec rfl rfl (pacOk_of rfl rfl rfl rfl) rfl
        (fun t h => by cases h; exact ⟨_, rfl⟩), fun t ht => by simp [FnPart.branchTarget?] at ht⟩

theorem movInto_label {r : XReg} {n : Nat} {l : Kraken.Label} :
    Kraken.Directive.label l ∉ movInto r n := by
  unfold movInto
  split
  · simp
  · simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
    exact ⟨by simp [Emit.ins], fun _ _ h => by simp [Emit.ins] at h⟩

theorem canaryAddr_label {co : Nat} {l : Kraken.Label} :
    Kraken.Directive.label l ∉ canaryAddrProg co := by
  unfold canaryAddrProg
  split
  · simp
  · simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨movInto_label, by simp [Emit.ins]⟩

theorem slotAddr_label {sl : CanarySlot} {l : Kraken.Label} :
    Kraken.Directive.label l ∉ slotAddrProg sl := by
  cases sl
  · exact canaryAddr_label
  · simp [slotAddrProg]

/-- **The canary check** as a segment of a closed typing of the body's states, in a frame with a
record, its label `ok` the function's own. -/
theorem canarySeg_ok {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop}
    {g : Geometry} {off : Nat} {sl : CanarySlot} {ok : Kraken.Label} {T : Nat → St → Prop}
    {Tn : St → Prop}
    (hrec : g.record = true)
    (hplace : ∀ k (h : k < (canaryCheckProg sl ok).length),
      ds[off + k]? = some (canaryCheckProg sl ok)[k])
    (hTB : ∀ i σ, i < (canaryCheckProg sl ok).length → T i σ → Body g σ)
    (hcl : Closed (canaryCheckProg sl ok) T L Tn
      (fun i x => kind cx (hereOf ds) ds (off + i) x)
      (fun i x => edgeLabels cx (hereOf ds) ds (off + i) x)) (hI : Inner cx ds ok) :
    SegOk cx ds L off ⟨canaryCheckProg sl ok, T⟩ Tn := by
  refine frameSeg_ok hplace hTB hcl (fun l hl => ?_) ?_ (fun x hx => (check_in hrec x hx).1)
    (fun x t hx ht => (check_in hrec x hx).2 t ht)
  · rw [canaryCheckProg_eq] at hl
    simp only [guardAddrProg, Emit.gotLoad, List.mem_append, List.mem_cons, List.mem_nil_iff,
      or_false] at hl
    rcases hl with ((hl | hl) | hl | hl) | hl | hl | hl | hl | hl | hl | hl
    · exact absurd hl slotAddr_label
    · cases sl <;> simp [canaryLdr, Emit.ins] at hl
    all_goals first
      | (simp [Emit.ins, Emit.adrp, Emit.ldr, movZero, beqOk, failCall, Emit.bl] at hl; done)
      | (cases hl; exact hI)
  · rw [canaryCheckProg_eq]
    refine adrp_guard (fun x hx => ?_) (fun x hx => ?_)
    · simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact (slotAddr_in (g := g) (D := []) hx).2.1
      · exact (canaryLoad_in (g := g) (D := []) hx).2.1
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with hx | hx | hx | hx | hx | hx | hx <;> cases hx <;> rfl

end AArch64Asm.Pac.Gen

namespace AArch64Asm.Pac.Gen

open Frame BtiGen

/-- **A dynamic-area part** that `Frame.function` accepts: in a dynamic frame, its code the frame's
own (`FrameIn`). -/
theorem dynPart_in {cfg : FrameConfig} {name : String} {parts : List FnPart} {p : FnPart}
    (hn : p.problem? (FnPart.Ctx.of cfg name parts) = none) {f : Fragment}
    (hf : partFrag? p = some f)
    (hnc : ∀ f', p ≠ .code f') (hnd : ∀ f' ts, p ≠ .dispatch f' ts) :
    cfg.dynamic = true ∧ ∀ x, Kraken.Directive.instr x ∈ f.prog → FrameIn (geometry cfg) f.prog x := by
  cases p with
  | code f₀ => exact absurd rfl (hnc f₀)
  | dispatch f₀ ts => exact absurd rfl (hnd f₀ ts)
  | earlyReturn => cases hf
  | dynAlloc size dst lbl la f₀ =>
    cases hf
    obtain ⟨f', hb, he⟩ := prog_of_dynProblem hn
    obtain ⟨h1, -, hd, hs, -, -, -, -, -, hk⟩ := dynAlloc_ok (cfg := cfg) hb
    have h29 : dst ≠ .X29 := fun h => hk _ (x29_kept (by
      rw [fpToCfa_of_fp (fp_of_dynamic hd)]
      obtain ⟨r, hr⟩ := recordFromE_isSome (record_of_fp (fp_of_dynamic hd)); rw [hr]; rfl)) h.symm
    rw [← he, h1]
    exact ⟨hd, dynAlloc_in hd h29 hs⟩
  | alloca size dst lbl la f₀ =>
    cases hf
    obtain ⟨f', hb, he⟩ := prog_of_dynProblem hn
    obtain ⟨h1, -, hd, hs, -, -, -, -, -, hk⟩ := dynAlloc_ok (alloca_ok (cfg := cfg) hb).2
    have h29 : dst ≠ .X29 := fun h => hk _ (x29_kept (by
      rw [fpToCfa_of_fp (fp_of_dynamic hd)]
      obtain ⟨r, hr⟩ := recordFromE_isSome (record_of_fp (fp_of_dynamic hd)); rw [hr]; rfl)) h.symm
    rw [← he, h1]
    exact ⟨hd, dynAlloc_in hd h29 hs⟩
  | mark i f₀ =>
    cases hf
    unfold FnPart.problem? at hn
    obtain ⟨f', hb, he⟩ := prog_of_dynProblem hn
    obtain ⟨h1, -, hc⟩ := mark_ok (cfg := cfg) hb
    have hd := (checkMarkSlot_ok hc).1
    rw [← he, h1]
    exact ⟨hd, mark_in hd⟩
  | release i lbl f₀ =>
    cases hf
    unfold FnPart.problem? at hn
    obtain ⟨f', hb, he⟩ := prog_of_dynProblem hn
    obtain ⟨h1, -, hc⟩ := release_ok (cfg := cfg) hb
    have hd := (checkMarkSlot_ok hc).1
    rw [← he, h1]
    exact ⟨hd, release_in hd⟩

end AArch64Asm.Pac.Gen
