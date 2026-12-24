/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.Mem
import Kraken.SeparationTactics
import all Kraken.Separation

/-!
# The prologue's and the epilogue's contracts

Milestone 19, steps 19.11 and 19.12: `EnterContract` and `LeaveContract`
(`AArch64Asm.Frame.Spec`) for every checked configuration, of each of the five frame shapes
`empty`, `noRecord`, `onePush`, `twoStep` and `realigned` (`enter_correct`, `leave_correct`,
`leave_preservesMem`), and the frame blocks as `Verified` fragments over the aligned machine
(`enterVerified`, `leaveVerified`). The proofs compose the
run lemmas of `AArch64Asm.Frame.Proof.Step` and `.Mem` (step 19.10); every address comes from
`geometry_spec`.

**The prologue.** Every shape's prologue ends in `EnterOut`: the flags, the system registers and the
exclusive monitor as on entry, `sp` at `B`, `x29` at the record with a frame pointer and the
caller's without a record, every register but `x16` and `x29` as on entry, and memory the frame's
parts, the body area, the callees' reservation and the rest. `enter_of_out` turns it into
`EnterContract`'s postcondition, whatever the shape. The memory starts as `reserve_split`'s owned
form (`enter_mem`), and the code is, by `enterProg_eq`:
* `onePush` and `twoStep` (`enter_push_run`): the record's push (`push_run`), filling the
  record's two cells, then `rest_run`;
* `noRecord` with saves (`enter_noRecord_run`): `sub sp, sp, #P` (`allocProg_run`), then
  `rest_run`;
* `empty`, and `noRecord` without saves (`P = 0`; `enter_noSave_run`): `rest_run` from the entry
  state, whose saves are empty;
* `realigned` (`enter_realigned_run`): the record's push, `rest_run` with `add x29, sp, #0` and
  no `sub sp`, then the realignment (`realignProg_run`): `x16 := sp − A_b`, which is `E − N`,
  and `and sp, x16, #-2^k`, which is `alignDown (E − N) 2^k` (`and_neg_pow`), the body's `B`.
  The gap between `B + A_b` and `E − P` stays owned.

`rest_run` is the rest of the prologue from `sp = E − storeDepth`: the saves (`saves_run`, by
`storesProg_run`, filling `SaveArea` and `GpArea`), `add x29, sp, #0` with a frame pointer, then
the `sub sp`s by the pieces of `A_b` (`downs_run`, by induction over the pieces). `enter_run`
picks the shape.

**The epilogue.** Every shape's epilogue ends in `LeaveOut`, from the body's state: memory, the
flags, the system registers and the exclusive monitor as in the body, `sp` back at `E`, each saved
register and the record's `x29` and `x30` reloaded with their entry values, every other register but
`x16` as in the body. `leave_of_out` turns it into `LeaveContract`'s postcondition: `AfterLeave`
from the frame invariant (an unsaved callee-saved register, and without a record `x29` and `x30`,
were already as on entry), the memory merged back into the caller's reservation (`reserve_merge`).
The code is, by `leaveProg_eq_snoc`, a move of `sp` back to `E − storeDepth`, then the reloads
there (`reloads_from_run`, by `reloadsProg_run`), then:
* `onePush` and `twoStep` (`leave_pop_run`): the `add sp`s by the pieces of `A_b` in reverse
  (`ups_run`), the reloads, the record's pop (`pop_run`; `reloads_pop_run`);
* `realigned` (`leave_realigned_run`): `add sp, x29, #0` (`fromFp_run`; `x29` is the record's
  address, `E − P`, whatever the gap), the reloads and the record's pop (`reloads_pop_run`);
* `noRecord` with saves (`leave_noRecord_run`): the `add sp`s and the reloads
  (`ups_reloads_run`), then `add sp, sp, #P` (`deallocProg_run`);
* `empty`, and `noRecord` without saves (`leave_noSave_run`): the `add sp`s.

`leave_run` picks the shape.

`Moved s sp' s'` is the state after `sp` adjustments: `sp = sp'`, `x16` possibly written,
everything else as in `s`.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open Std.ExtHashMap
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

/-! ## Runs of `sp` adjustments -/

/-- **The state after code that moves `sp` and may write `x16`**: `s'` has the memory, the flags,
the system registers, the exclusive monitor and every general-purpose register but `x16` of `s`, and
`sp = sp'`. A run of the pieces of an `Adjust` leaves this (`downs_run`, `ups_run`). -/
def Moved (s : MachineData) (sp' : BitVec 64) (s' : MachineData) : Prop :=
  memory s' = memory s ∧ s'.status = s.status ∧ s'.pauth = s.pauth ∧ s'.tpidrEL0 = s.tpidrEL0 ∧
    s'.excl = s.excl ∧ s'.regs.SP.toBitVec = sp' ∧
    ∀ r, r ≠ .X16 → s'.regs.getXReg r = s.regs.getXReg r

theorem Moved.refl (s : MachineData) : Moved s s.regs.SP.toBitVec s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Moved.trans {s s' s'' : MachineData} {a b : BitVec 64} (h₁ : Moved s a s')
    (h₂ : Moved s' b s'') : Moved s b s'' :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1,
    h₂.2.2.2.2.1.trans h₁.2.2.2.2.1, h₂.2.2.2.2.2.1,
    fun r hr => (h₂.2.2.2.2.2.2 r hr).trans (h₁.2.2.2.2.2.2 r hr)⟩

theorem Moved.of_regsOut {s s' : MachineData} {sp' : BitVec 64} {a : Adjust}
    (h : RegsOut s sp' (a.xregs s.regs) s') : Moved s sp' s' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun r hr =>
    (h.2.2.2.2.2.2 r).trans (Adjust.xregs_ne hr)⟩

theorem Moved.aligned {s s' : MachineData} {sp' : BitVec 64} (h : Moved s sp' s')
    (ha : sp'.toNat % 16 = 0) : SpAligned s' := by
  show s'.regs.SP.toBitVec.toNat % 16 = 0
  rw [h.2.2.2.2.2.1]; exact ha

section

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {post : MachineState → Prop}

/-- **`Step.down`s** (each `allocProg d`, a multiple of 16): `sp` down by their sum, `x16`
possibly written, nothing else changed. -/
theorem downs_run : ∀ {k : Nat} {s : MachineData} (l : List Nat), (∀ d ∈ l, d % 16 = 0) →
    l.sum < 2 ^ 64 → CodeAt p k ((l.map Step.down).flatMap stepProg) → SpAligned s →
    (∀ s', Moved s (s.regs.SP.toBitVec - .ofNat 64 l.sum) s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + ((l.map Step.down).flatMap stepProg).length)⟩) →
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩
  | k, s, [], _, _, _, _, h => by
    have := h s (by simpa using Moved.refl s)
    simpa using this
  | k, s, d :: l, h16, hlt, hc, ha, h => by
    simp only [List.map_cons, List.flatMap_cons, List.sum_cons] at hc h hlt
    have hd16 := h16 d (by simp)
    refine allocProg_run (d := d) (by omega) (CodeAt.left hc) ha fun s' hs' => ?_
    have hm := Moved.of_regsOut hs'
    refine downs_run l (fun d hd => h16 d (by simp [hd])) (by omega) (CodeAt.right hc)
      (hm.aligned (aligned_sub ha hd16)) fun s'' hs'' => ?_
    have := h s'' (by
      refine hm.trans ?_
      rw [hm.2.2.2.2.2.1] at hs''
      have e : s.regs.SP.toBitVec - BitVec.ofNat 64 d - BitVec.ofNat 64 l.sum =
          s.regs.SP.toBitVec - BitVec.ofNat 64 (d + l.sum) := by
        rw [BitVec.sub_sub, BitVec.ofNat_add]
      rw [e] at hs''
      exact hs'')
    rwa [List.length_append, ← Nat.add_assoc] at this

/-- **`Step.up`s** (each `deallocProg d`, a multiple of 16): `sp` up by their sum. -/
theorem ups_run : ∀ {k : Nat} {s : MachineData} (l : List Nat), (∀ d ∈ l, d % 16 = 0) →
    l.sum < 2 ^ 64 → CodeAt p k ((l.map Step.up).flatMap stepProg) → SpAligned s →
    (∀ s', Moved s (s.regs.SP.toBitVec + .ofNat 64 l.sum) s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + ((l.map Step.up).flatMap stepProg).length)⟩) →
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩
  | k, s, [], _, _, _, _, h => by
    have := h s (by simpa using Moved.refl s)
    simpa using this
  | k, s, d :: l, h16, hlt, hc, ha, h => by
    simp only [List.map_cons, List.flatMap_cons, List.sum_cons] at hc h hlt
    have hd16 := h16 d (by simp)
    refine deallocProg_run (d := d) (by omega) hd16 (CodeAt.left hc) ha fun s' hs' => ?_
    have hm := Moved.of_regsOut hs'
    refine ups_run l (fun d hd => h16 d (by simp [hd])) (by omega) (CodeAt.right hc)
      (hm.aligned (aligned_add ha hd16)) fun s'' hs'' => ?_
    have := h s'' (by
      refine hm.trans ?_
      rw [hm.2.2.2.2.2.1] at hs''
      have e : s.regs.SP.toBitVec + BitVec.ofNat 64 d + BitVec.ofNat 64 l.sum =
          s.regs.SP.toBitVec + BitVec.ofNat 64 (d + l.sum) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add]
      rw [e] at hs''
      exact hs'')
    rwa [List.length_append, ← Nat.add_assoc] at this

end

/-! ## The saves -/

/-- A callee-saved register is not the frame code's scratch `x16`, nor `x29` or `x30`. -/
theorem CalleeSaved.xreg_ne (r : CalleeSaved) :
    r.xreg ≠ .X16 ∧ r.xreg ≠ .X29 ∧ r.xreg ≠ .X30 := by
  cases r <;> decide

/-- Nor is a register of the general-purpose save area (one of `x0`–`x7`). -/
theorem Geometry.gpRegs_ne (g : Geometry) {x : XReg × Nat × List CfiDirective}
    (hx : x ∈ g.gpRegs) : x.1 ≠ .X16 ∧ x.1 ≠ .X29 ∧ x.1 ≠ .X30 := by
  simp only [Geometry.gpRegs, List.mem_map, List.mem_range] at hx
  obtain ⟨i, -, rfl⟩ := hx
  generalize 8 - g.gpCount + i = j
  simp only [Geometry.argRegs]
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp

/-- The cells the saves of `saveProg` (or the reloads of `reloadProg`, whatever their CFI `cf`)
fill are `SaveArea`. -/
theorem saveArea_cells (cfg : FrameConfig) (t : MachineData)
    (cf : CalleeSaved × Nat → List CfiDirective) :
    sepAll ((geometry cfg).saveSlots.map ((fun x : XReg × Nat × List CfiDirective =>
      Cell (t.regs.getXReg x.1) (below t.regs.SP.toBitVec x.2.1)) ∘
        fun x => (x.1.xreg, x.2, cf x))) =
      (geometry cfg).SaveArea t := by
  rw [Geometry.SaveArea]
  congr 1

/-- The owned cells the saves of `saveProg` fill, as `saveOwned_eq` splits them. -/
theorem saveOwned_cells (cfg : FrameConfig) (E : BitVec 64)
    (cf : CalleeSaved × Nat → List CfiDirective) :
    sepAll ((geometry cfg).saveSlots.map ((fun x : XReg × Nat × List CfiDirective =>
      Owned 8 (below E x.2.1)) ∘ fun x => (x.1.xreg, x.2, cf x))) =
      sepAll ((geometry cfg).saveSlots.map fun x => Owned 8 (below E x.2)) := by
  congr 1

/-- The cells the stores of `gpSaveProg` fill are `GpArea`. -/
theorem gpArea_cells (cfg : FrameConfig) (t : MachineData) :
    sepAll ((geometry cfg).gpRegs.map fun x : XReg × Nat × List CfiDirective =>
      Cell (t.regs.getXReg x.1) (below t.regs.SP.toBitVec x.2.1)) = (geometry cfg).GpArea t := by
  rw [Geometry.GpArea]

section

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {post : MachineState → Prop}

/-- **The saves** (`saveProg`, then `gpSaveProg`) from `sp = E − storeDepth`, with the saved
registers and `x0`–`x7` as on entry in `t`: the saved registers' cells then hold `SaveArea t`
and the general-purpose save area `GpArea t`. Only memory changes. -/
theorem saves_run {cfg : FrameConfig} {t s : MachineData} {Rest : Mem 64 → Prop} {k : Nat}
    (hc : CodeAt p k ((geometry cfg).saveProg.prog ++ (geometry cfg).gpSaveProg.prog))
    (ha : SpAligned s)
    (hsp : s.regs.SP.toBitVec = below t.regs.SP.toBitVec cfg.storeDepth)
    (hregs : ∀ r, r ≠ .X16 → r ≠ .X29 → r ≠ .X30 → s.regs.getXReg r = t.regs.getXReg r)
    (hm : s.dmem =⋆ Owned cfg.G (below t.regs.SP.toBitVec cfg.G) ⋆
      Owned cfg.Sv (below t.regs.SP.toBitVec (cfg.G + cfg.Sv)) ⋆ Rest)
    (h : ∀ m, (m =⋆ (geometry cfg).GpArea t ⋆ (geometry cfg).SaveArea t ⋆ Rest) →
      ARun R p post ⟨{ s with dmem := m }, p.toExecutable.addrOf (k +
        ((geometry cfg).saveProg.prog ++ (geometry cfg).gpSaveProg.prog).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hdepth := cfg.storeDepth_ge
  have hP := cfg.P_ge
  have hG := cfg.G_le
  rw [saveOwned_eq] at hm
  have hsv := saveSlots_run8 cfg
  have hgp := gpRegs_run8 cfg
  simp only [geometry_gpFromE] at hgp
  -- The saved registers.
  refine storesProg_run (E := t.regs.SP.toBitVec) (v := t.regs.getXReg) (c := cfg.G + cfg.Sv)
    (Rest := Owned cfg.G (below t.regs.SP.toBitVec cfg.G) ⋆ Rest)
    (by rw [List.map_map]; exact hsv)
    (by simp; omega) (CodeAt.left hc) ha (by simpa using hsp)
    (fun x hx => by
      simp only [List.mem_map] at hx
      obtain ⟨⟨r, k⟩, -, rfl⟩ := hx
      obtain ⟨h1, h2, h3⟩ := r.xreg_ne
      exact hregs _ h1 h2 h3)
    (by rw [List.map_map, saveOwned_cells]; ecancel) fun m hm' => ?_
  rw [List.map_map, saveArea_cells, gpOwned_eq] at hm'
  -- The general-purpose save area.
  refine storesProg_run (E := t.regs.SP.toBitVec) (v := t.regs.getXReg) (c := cfg.G)
    (Rest := (geometry cfg).SaveArea t ⋆ Rest) hgp
    (by simp; omega) (CodeAt.right hc) ha (by simpa using hsp)
    (fun x hx => by
      obtain ⟨h1, h2, h3⟩ := (geometry cfg).gpRegs_ne hx
      exact hregs _ h1 h2 h3)
    (by ecancel) fun m' hm'' => ?_
  rw [gpArea_cells] at hm''
  have := h m' (by ecancel)
  rw [List.length_append, ← Nat.add_assoc] at this
  exact this

end

/-! ## The prologue after its first step -/

section

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {post : MachineState → Prop}

/-- **The prologue after its first step** (the record's push, or `sub sp, sp, #P`), from
`sp = E − storeDepth`: the saves, `add x29, sp, #0` when `fp`, then `sub sp`s by the amounts
`L`. `sp` ends `storeDepth + ΣL` below `E`, `x29` is the saves' `sp` when `fp`, the save areas
hold the entry values, and nothing else changes but `x16`. -/
theorem rest_run {cfg : FrameConfig} {t s : MachineData} {Rest : Mem 64 → Prop} {k : Nat}
    {fp : Bool} {L : List Nat}
    (hc : CodeAt p k ((geometry cfg).saveProg.prog ++ ((geometry cfg).gpSaveProg.prog ++
      ((if fp then [Step.setFp] else []) ++ L.map Step.down).flatMap stepProg)))
    (h16 : ∀ d ∈ L, d % 16 = 0) (hlt : cfg.storeDepth + L.sum < 2 ^ 64)
    (ha : SpAligned s) (hsp : s.regs.SP.toBitVec = below t.regs.SP.toBitVec cfg.storeDepth)
    (hregs : ∀ r, r ≠ .X16 → s.regs.getXReg r = t.regs.getXReg r)
    (hm : s.dmem =⋆ Owned cfg.G (below t.regs.SP.toBitVec cfg.G) ⋆
      Owned cfg.Sv (below t.regs.SP.toBitVec (cfg.G + cfg.Sv)) ⋆ Rest)
    (h : ∀ s', s'.status = s.status → s'.pauth = s.pauth → s'.tpidrEL0 = s.tpidrEL0 →
      s'.excl = s.excl → s'.unknownMem = s.unknownMem →
      s'.regs.SP.toBitVec = below t.regs.SP.toBitVec (cfg.storeDepth + L.sum) →
      s'.regs.X29 = (if fp then s.regs.SP else t.regs.X29) →
      (∀ r, r ≠ .X16 → r ≠ .X29 → s'.regs.getXReg r = t.regs.getXReg r) →
      (s'.dmem =⋆ (geometry cfg).GpArea t ⋆ (geometry cfg).SaveArea t ⋆ Rest) →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + ((geometry cfg).saveProg.prog ++
        ((geometry cfg).gpSaveProg.prog ++
          ((if fp then [Step.setFp] else []) ++ L.map Step.down).flatMap stepProg)).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  rw [← List.append_assoc] at hc h
  refine saves_run (CodeAt.left hc) ha hsp (fun r h1 h2 _ => hregs r h1) hm fun m hm' => ?_
  have hc' := CodeAt.right hc
  rw [List.flatMap_append] at hc' h
  have hlen : ∀ x y z : Code, k + (x ++ (y ++ z)).length = k + x.length + y.length + z.length :=
    fun x y z => by simp [Nat.add_assoc]
  rw [hlen] at h
  -- The downs, from the state the saves and `setFp` leave.
  have downs : ∀ (s₁ : MachineData) (j : Nat), s₁.status = s.status → s₁.pauth = s.pauth →
      s₁.tpidrEL0 = s.tpidrEL0 → s₁.excl = s.excl → s₁.unknownMem = s.unknownMem →
      s₁.regs.SP = s.regs.SP →
      s₁.regs.X29 = (if fp then s.regs.SP else t.regs.X29) →
      (∀ r, r ≠ .X16 → r ≠ .X29 → s₁.regs.getXReg r = t.regs.getXReg r) →
      s₁.dmem = m → j = ((if fp then [Step.setFp] else []).flatMap stepProg).length →
      CodeAt p (k + ((geometry cfg).saveProg.prog ++ (geometry cfg).gpSaveProg.prog).length + j)
        ((L.map Step.down).flatMap stepProg) →
      ARun R p post ⟨s₁, p.toExecutable.addrOf
        (k + ((geometry cfg).saveProg.prog ++ (geometry cfg).gpSaveProg.prog).length + j)⟩ := by
    intro s₁ j hst hpa htp hex hun hsp₁ h29 hr hdm hj hcd
    have ha₁ : SpAligned s₁ := by simpa [SpAligned, hsp₁] using ha
    refine downs_run L h16 (by omega) hcd ha₁ fun s' hs' => ?_
    obtain ⟨hd, hs, hp, htp', hex', hsp', hx⟩ := hs'
    have := h s' (hs.trans hst) (hp.trans hpa) (htp'.trans htp) (hex'.trans hex)
      ((unknownMem_of_memory hd).trans hun) (by
        rw [hsp', hsp₁, hsp, below, below, BitVec.sub_sub, BitVec.ofNat_add])
      (by rw [← h29]; exact hx .X29 (by decide)) (fun r h1 h2 => (hx r h1).trans (hr r h1 h2))
      (by rw [dmem_of_memory hd, hdm]; exact hm')
    rw [List.length_append] at this
    cases fp <;> simpa [Nat.add_assoc, hj] using this
  cases fp with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.nil_append] at hc' ⊢
    exact downs { s with dmem := m } 0 rfl rfl rfl rfl rfl rfl (hregs .X29 (by decide))
      (fun r h1 _ => hregs r h1) rfl
      (by simp) (by simpa using hc')
  | true =>
    simp only [↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc' ⊢
    refine setFp_run (CodeAt.left hc') ha fun s₁ hs₁ => ?_
    obtain ⟨hd, hs, hp, htp, hex, hsp₁, hx⟩ := hs₁
    exact downs s₁ 1 hs hp htp hex (unknownMem_of_memory (s := { s with dmem := m }) hd)
      (by simpa using congrArg UInt64.ofBitVec hsp₁)
      (by have := hx .X29; simp at this; exact this)
      (fun r h1 h2 => by rw [hx r]; simp [h2]; exact hregs r h1) (dmem_of_memory hd)
      (by simp [stepProg])
      (by simpa [stepProg] using CodeAt.right hc')

end

/-! ## The prologue's end state -/

/-- **The state at the end of the prologue**, for a function entered in `t`: the flags, the system
registers, the exclusive monitor and the UNKNOWN bytes as on entry, `sp` at the body's `B`, `x29` at the record with a
frame pointer and the caller's without a record, every register but `x16` and `x29` as on entry, and
memory the frame's parts, the body area (owned), the callees' reservation and the rest `R`. Every
shape's prologue ends here (`enter_of_out` gives `EnterContract`'s postcondition from it). -/
def EnterOut (cfg : FrameConfig) (e : Nat) (R : Mem 64 → Prop) (ra : Int64) (t s : MachineData) :
    Prop :=
  let g := geometry cfg
  let E := t.regs.SP.toBitVec
  s.status = t.status ∧ s.pauth = t.pauth ∧ s.tpidrEL0 = t.tpidrEL0 ∧ s.excl = t.excl ∧
  s.unknownMem = t.unknownMem ∧ s.regs.SP.toBitVec = g.bodySp E ∧
  (∀ f, g.fpToCfa = some f → s.regs.X29.toBitVec = below E f) ∧
  (g.record = false → s.regs.X29 = t.regs.X29) ∧
  (∀ r, r ≠ .X16 → r ≠ .X29 → s.regs.getXReg r = t.regs.getXReg r) ∧
  (s.dmem =⋆ FrameParts cfg ra t ⋆ Owned g.A_b (g.bodyAddr E) ⋆ Reserve e (g.bodySp E) ⋆ R)

/-- **`EnterContract`'s postcondition** from the prologue's end state. -/
theorem enter_of_out {c : CheckedFrameConfig} {e : Nat} {R : Mem 64 → Prop} {ra : Int64}
    {t s : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t) (h : EnterOut c.cfg e R ra t s) :
    FrameInv c.cfg e R ra t s ∧ SameArgs t s ∧ SpAligned s ∧ (enter c).clobbers.Agree t s := by
  obtain ⟨hst, hpa, htp, hex, hun, hsp, hfp, hrec, hregs, hm⟩ := h
  obtain ⟨hE, hra, -⟩ := hcall
  have hinv : FrameInv c.cfg e R ra t s := by
    refine ⟨hE, hroom, hsp, hfp, fun hr => ⟨?_, hrec hr⟩, fun r _ => ?_, ?_⟩
    · rw [← hra]; exact congrArg UInt64.toBitVec (hregs .X30 (by decide) (by decide))
    · obtain ⟨h1, h2, -⟩ := r.xreg_ne
      exact hregs _ h1 h2
    · exact sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => h)
        (fun _ h => ⟨h, h⟩) h) (fun _ h => h) h) (fun _ h => h) hm
  have arg : ∀ r, r ≠ .X16 → r ≠ .X29 → s.regs.getXReg r = t.regs.getXReg r := hregs
  refine ⟨hinv, ⟨arg .X0 (by decide) (by decide), arg .X1 (by decide) (by decide),
    arg .X2 (by decide) (by decide), arg .X3 (by decide) (by decide),
    arg .X4 (by decide) (by decide), arg .X5 (by decide) (by decide),
    arg .X6 (by decide) (by decide), arg .X7 (by decide) (by decide),
    arg .X8 (by decide) (by decide)⟩, hinv.sp_aligned, ?_⟩
  refine ⟨fun r hr => ?_, fun h => absurd h (by simp [enter, Geometry.enter,
    Geometry.enterClobbers]), fun _ => hst, fun _ => hex, fun _ => hun, hpa, htp⟩
  simp only [enter, Geometry.enter, Geometry.enterClobbers, List.mem_cons, not_or] at hr
  obtain ⟨h16, h29⟩ := hr
  by_cases hr29 : r = .X29
  · subst hr29
    cases hg : (geometry c.cfg).record
    · exact hrec hg
    · simp [hg] at h29
  · exact hregs r h16 hr29

/-! ## The prologue, per shape -/

/-- The cell holding `x30` on entry is the return address's (`AAPCS64.Call`). -/
theorem cell_eq_raCell {v : UInt64} {ra : Int64} (h : v.toBitVec = ra.toBitVec) (a : BitVec 64) :
    Cell v a = RaCell ra a := by
  simp only [Cell, RaCell, h, Int64.toInt]

namespace FrameConfig

variable (cfg : FrameConfig)

/-! The prologue's and the epilogue's steps, per shape. -/

theorem prologue_twoStep (h : cfg.shape = .twoStep) : cfg.prologue =
    .pushRecord cfg.P :: ((if cfg.fp then [.setFp] else []) ++
      (Adjust.of cfg.A_b).pieces.map .down) := by
  simp [prologue, prologueOf, h]

theorem prologue_onePush (h : cfg.shape = .onePush) : cfg.prologue =
    .pushRecord cfg.N :: ((if cfg.fp then [.setFp] else []) ++ ([] : List Nat).map .down) := by
  simp [prologue, prologueOf, h]

theorem prologue_noRecord (h : cfg.shape = .noRecord) : cfg.prologue =
    (if cfg.P = 0 then [] else [.down cfg.P]) ++ (Adjust.of cfg.A_b).pieces.map .down := by
  simp [prologue, prologueOf, h]

theorem prologue_empty (h : cfg.shape = .empty) : cfg.prologue = [] := by
  simp [prologue, prologueOf, h]

/-- Without realignment, `B = E − N`. -/
theorem bodySp_static (h : cfg.realign = false) {E : BitVec 64} (hN : cfg.N ≤ E.toNat) :
    (geometry cfg).bodySp E = below E cfg.N := by
  rw [Geometry.bodySp, geometry_bodyFromE, bodyFromE_static _ h]
  exact ofNat_sub_toNat E hN

end FrameConfig

/-- The caller's reservation, split: the frame's parts (the realignment gap among them), owned,
the body area, owned, the callees' reservation and the rest. -/
theorem enter_mem {c : CheckedFrameConfig} {e : Nat}
    {R : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t) :
    t.dmem =⋆ FrameOwned c.cfg t.regs.SP.toBitVec ⋆
      Owned c.cfg.A_b ((geometry c.cfg).bodyAddr t.regs.SP.toBitVec) ⋆
      Reserve e ((geometry c.cfg).bodySp t.regs.SP.toBitVec) ⋆ R := by
  have hs : stackNeed c.cfg e t ≤ t.regs.SP.toBitVec.toNat := by
    have := c.cfg.stackNeed_le hcall.1 (by simpa using hroom)
    simpa [stackNeed] using this
  have := hcall.2.2
  rw [reserve_stackNeed c.cfg e t hs] at this
  exact this

section

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {post : MachineState → Prop}

/-- **A prologue that pushes the record** (`onePush`, `twoStep`): `stp x29, x30, [sp, #-n]!`,
the saves at `sp = E − n`, `add x29, sp, #0` with a frame pointer, then `sub sp`s by `L`, with
`n + ΣL = N` and the record at `E − n`. -/
theorem enter_push_run {c : CheckedFrameConfig} (hre : c.cfg.realign = false) {n : Nat}
    {L : List Nat}
    (hpro : c.cfg.prologue = .pushRecord n :: ((if c.cfg.fp then [.setFp] else []) ++ L.map .down))
    (hrecE : c.cfg.recordFromE = some n) (hdepth : c.cfg.storeDepth = n)
    (hfpE : c.cfg.fpToCfa = if c.cfg.fp then some n else none)
    (hn16 : n % 16 = 0) (hL16 : ∀ d ∈ L, d % 16 = 0) (hsum : n + L.sum = c.cfg.N)
    {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) Rm ra t)
    (hc : CodeAt p 0 (enter c).prog)
    (h : ∀ s, EnterOut c.cfg e Rm ra t s →
      ARun R p post ⟨s, p.toExecutable.addrOf (enter c).prog.length⟩) :
    ARun R p post ⟨t, p.toExecutable.addrOf 0⟩ := by
  have hrec : c.cfg.record = true := by
    cases hr : c.cfg.record
    · simp [FrameConfig.recordFromE, hr] at hrecE
    · rfl
  have hE := hcall.1
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have hm := enter_mem hroom hcall
  have hlt := t.regs.SP.toBitVec.isLt
  have hprog : (enter c).prog = pushProg n ++ ((geometry c.cfg).saveProg.prog ++
      ((geometry c.cfg).gpSaveProg.prog ++ (((if c.cfg.fp then [Step.setFp] else []) ++
        L.map Step.down).flatMap stepProg))) := by
    show (geometry c.cfg).enterProg = _
    rw [Geometry.enterProg_eq, geometry_prologue, hpro]
    rfl
  rw [hprog] at hc h
  unfold FrameOwned at hm
  simp only [Geometry.RecordOwned, geometry_recordFromE, hrecE] at hm
  refine push_run (n := n) (Rest := Owned c.cfg.G (below t.regs.SP.toBitVec c.cfg.G) ⋆
      Owned c.cfg.Sv (below t.regs.SP.toBitVec (c.cfg.G + c.cfg.Sv)) ⋆
      Owned (geometry c.cfg).padSize
        (below t.regs.SP.toBitVec ((geometry c.cfg).P - (geometry c.cfg).recordSize)) ⋆
      Owned ((geometry c.cfg).gap t.regs.SP.toBitVec.toNat)
        ((geometry c.cfg).bodySp t.regs.SP.toBitVec + .ofNat 64 (geometry c.cfg).A_b) ⋆
      Owned c.cfg.A_b ((geometry c.cfg).bodyAddr t.regs.SP.toBitVec) ⋆
      Reserve e ((geometry c.cfg).bodySp t.regs.SP.toBitVec) ⋆ Rm)
    (CodeAt.left hc) hE (by ecancel) fun m hm1 => ?_
  refine rest_run (t := t) (CodeAt.right hc) hL16
    (by rw [hdepth]; omega) (aligned_sub hE hn16) (by simp [hdepth])
    (fun r _ => by simp) (by ecancel) fun s' hst hpa htp hex hun hsp h29 hregs hm' => ?_
  have := h s' ⟨hst, hpa, htp, hex, hun, ?_, ?_, ?_, hregs, ?_⟩
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, pushProg] using this
  · rw [hsp, hdepth, hsum, c.cfg.bodySp_static hre hN]
  · intro f hf
    rw [geometry_fpToCfa, hfpE] at hf
    cases hfp : c.cfg.fp <;> simp [hfp] at hf h29
    subst hf; rw [h29]; simp
  · simp [geometry_record, hrec]
  · unfold FrameParts
    simp only [Geometry.RecordCell, geometry_recordFromE, hrecE]
    rw [cell_eq_raCell hcall.2.1] at hm'
    simp only [geometry_A_b] at hm' ⊢
    ecancel

/-- **The `twoStep` prologue**: `stp x29, x30, [sp, #-P]!`, the saves, `add x29, sp, #0` with a
frame pointer, then `sub sp`s by the pieces of `A_b`. -/
theorem enter_twoStep_run {c : CheckedFrameConfig} (hsh : c.cfg.shape = .twoStep) {e : Nat}
    {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) Rm ra t)
    (hc : CodeAt p 0 (enter c).prog)
    (h : ∀ s, EnterOut c.cfg e Rm ra t s →
      ARun R p post ⟨s, p.toExecutable.addrOf (enter c).prog.length⟩) :
    ARun R p post ⟨t, p.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hre, -⟩ := c.cfg.shape_twoStep hsh
  obtain ⟨-, -, hrecE, hdepth, hfpE, -⟩ :=
    (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.2.1 hsh
  simp only [geometry_recordFromE, geometry_storeDepth, geometry_fpToCfa, geometry_P]
    at hrecE hdepth hfpE
  exact enter_push_run hre (c.cfg.prologue_twoStep hsh) hrecE hdepth hfpE c.cfg.P_mod16
    (Adjust.pieces_mod16 c.cfg.A_b_mod16) (by rw [Adjust.pieces_sum]; rfl) hroom hcall hc h

/-- **The `onePush` prologue**: `stp x29, x30, [sp, #-N]!`, the saves, and `add x29, sp, #0`
with a frame pointer. -/
theorem enter_onePush_run {c : CheckedFrameConfig} (hsh : c.cfg.shape = .onePush) {e : Nat}
    {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) Rm ra t)
    (hc : CodeAt p 0 (enter c).prog)
    (h : ∀ s, EnterOut c.cfg e Rm ra t s →
      ARun R p post ⟨s, p.toExecutable.addrOf (enter c).prog.length⟩) :
    ARun R p post ⟨t, p.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hre, -⟩ := c.cfg.shape_onePush hsh
  obtain ⟨-, -, hrecE, hdepth, hfpE, -⟩ :=
    (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.1 hsh
  simp only [geometry_recordFromE, geometry_storeDepth, geometry_fpToCfa, geometry_N]
    at hrecE hdepth hfpE
  exact enter_push_run hre (c.cfg.prologue_onePush hsh) hrecE hdepth hfpE c.cfg.N_mod16
    (by simp) (by simp) hroom hcall hc h

/-- **The `noRecord` prologue with saves** (`P ≠ 0`): `sub sp, sp, #P`, the saves, then `sub sp`s
by the pieces of `A_b`. -/
theorem enter_noRecord_run {c : CheckedFrameConfig} (hsh : c.cfg.shape = .noRecord)
    (hP : c.cfg.P ≠ 0) {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) Rm ra t)
    (hc : CodeAt p 0 (enter c).prog)
    (h : ∀ s, EnterOut c.cfg e Rm ra t s →
      ARun R p post ⟨s, p.toExecutable.addrOf (enter c).prog.length⟩) :
    ARun R p post ⟨t, p.toExecutable.addrOf 0⟩ := by
  obtain ⟨hrec, -⟩ := c.cfg.shape_noRecord hsh
  have hre : c.cfg.realign = false := by
    cases hr : c.cfg.realign
    · rfl
    · rw [c.cfg.fp_record (c.cfg.realign_fp hr)] at hrec; cases hrec
  obtain ⟨-, -, hrecE, hfpE, hdepth, -⟩ :=
    (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.1 hsh
  simp only [geometry_recordFromE, geometry_storeDepth, geometry_fpToCfa, geometry_P]
    at hrecE hdepth hfpE
  have hE := hcall.1
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have hm := enter_mem hroom hcall
  have hlt := t.regs.SP.toBitVec.isLt
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hP16 := c.cfg.P_mod16
  have hprog : (enter c).prog = allocProg c.cfg.P ++ ((geometry c.cfg).saveProg.prog ++
      ((geometry c.cfg).gpSaveProg.prog ++ (((if false then [Step.setFp] else []) ++
        (Adjust.of c.cfg.A_b).pieces.map Step.down).flatMap stepProg))) := by
    show (geometry c.cfg).enterProg = _
    rw [Geometry.enterProg_eq, geometry_prologue, c.cfg.prologue_noRecord hsh]
    simp only [hP, ↓reduceIte, List.singleton_append]
    rfl
  rw [hprog] at hc h
  unfold FrameOwned at hm
  simp only [Geometry.RecordOwned, geometry_recordFromE, hrecE] at hm
  refine allocProg_run (d := c.cfg.P) (by omega) (CodeAt.left hc) hE fun s₁ hs₁ => ?_
  have hm₁ := Moved.of_regsOut hs₁
  refine rest_run (t := t) (CodeAt.right hc) (Adjust.pieces_mod16 c.cfg.A_b_mod16)
    (by rw [hdepth, Adjust.pieces_sum]; omega) (hm₁.aligned (aligned_sub hE hP16))
    (by rw [hm₁.2.2.2.2.2.1, hdepth]) (fun r hr => hm₁.2.2.2.2.2.2 r hr)
    (by rw [dmem_of_memory hm₁.1]; ecancel) fun s' hst hpa htp hex hun hsp h29 hregs hm' => ?_
  have := h s' ⟨hst.trans hm₁.2.1, hpa.trans hm₁.2.2.1, htp.trans hm₁.2.2.2.1,
    hex.trans hm₁.2.2.2.2.1, hun.trans (unknownMem_of_memory hm₁.1), ?_,
    ?_, fun _ => by simpa using h29, hregs, ?_⟩
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  · rw [hsp, hdepth, Adjust.pieces_sum, ← hNd, c.cfg.bodySp_static hre hN]
  · intro f hf
    rw [geometry_fpToCfa, hfpE] at hf
    cases hf
  · unfold FrameParts
    simp only [Geometry.RecordCell, geometry_recordFromE, hrecE]
    simp only [geometry_A_b] at hm' ⊢
    ecancel

/-- **A prologue without saves** (`empty`, and `noRecord` with `P = 0`): `sub sp`s by the pieces
of `A_b`. -/
theorem enter_noSave_run {c : CheckedFrameConfig}
    (hsh : c.cfg.shape = .empty ∨ (c.cfg.shape = .noRecord ∧ c.cfg.P = 0)) {e : Nat}
    {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) Rm ra t)
    (hc : CodeAt p 0 (enter c).prog)
    (h : ∀ s, EnterOut c.cfg e Rm ra t s →
      ARun R p post ⟨s, p.toExecutable.addrOf (enter c).prog.length⟩) :
    ARun R p post ⟨t, p.toExecutable.addrOf 0⟩ := by
  have hrec : c.cfg.record = false := by
    rcases hsh with hsh | ⟨hsh, -⟩
    · cases hr : c.cfg.record
      · rfl
      · have := c.cfg.record_P hr; have := c.cfg.shape_empty hsh
        have : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl; omega
    · exact (c.cfg.shape_noRecord hsh).1
  have hre : c.cfg.realign = false := by
    cases hr : c.cfg.realign
    · rfl
    · rw [c.cfg.fp_record (c.cfg.realign_fp hr)] at hrec; cases hrec
  have hP : c.cfg.P = 0 := by
    rcases hsh with hsh | ⟨-, hP⟩
    · have := c.cfg.shape_empty hsh; have : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl; omega
    · exact hP
  have hshape : c.cfg.shape ≠ .onePush := by rcases hsh with hsh | ⟨hsh, -⟩ <;> rw [hsh] <;> decide
  have hrecE : c.cfg.recordFromE = none := by simp [FrameConfig.recordFromE, hrec]
  have hfpE : c.cfg.fpToCfa = none := by simp [FrameConfig.fpToCfa, hrecE]
  have hdepth : c.cfg.storeDepth = 0 := by simp [FrameConfig.storeDepth, hshape, hP]
  have hPge := c.cfg.P_ge
  have hsv : (geometry c.cfg).saveSlots = [] := by
    have := saveSlots_length' c.cfg
    have : c.cfg.Sv = 0 := by omega
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hgp : (geometry c.cfg).gpRegs = [] := by
    have := gpRegs_length' c.cfg
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hE := hcall.1
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have hm := enter_mem hroom hcall
  have hlt := t.regs.SP.toBitVec.isLt
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hL : c.cfg.prologue = ((Adjust.of c.cfg.A_b).pieces).map Step.down := by
    rcases hsh with hsh | ⟨hsh, -⟩
    · rw [c.cfg.prologue_empty hsh]
      have : c.cfg.A_b = 0 := by have := c.cfg.shape_empty hsh; omega
      rw [this]; rfl
    · rw [c.cfg.prologue_noRecord hsh]; simp [hP]
  have hprog : (enter c).prog = (geometry c.cfg).saveProg.prog ++
      ((geometry c.cfg).gpSaveProg.prog ++ (((if false then [Step.setFp] else []) ++
        (Adjust.of c.cfg.A_b).pieces.map Step.down).flatMap stepProg)) := by
    have h1 : (geometry c.cfg).saveProg.prog = [] := by
      simp only [Geometry.saveProg, hsv, List.map_nil]; rfl
    have h2 : (geometry c.cfg).gpSaveProg.prog = [] := by
      simp only [Geometry.gpSaveProg, hgp]; rfl
    show (geometry c.cfg).enterProg = _
    rw [Geometry.enterProg_eq, geometry_prologue, hL, h1, h2]
    cases (Adjust.of c.cfg.A_b).pieces <;> rfl
  rw [hprog] at hc h
  unfold FrameOwned at hm
  simp only [Geometry.RecordOwned, geometry_recordFromE, hrecE] at hm
  refine rest_run (t := t) hc (Adjust.pieces_mod16 c.cfg.A_b_mod16)
    (by rw [hdepth, Adjust.pieces_sum]; omega) hE (by rw [hdepth]; simp [below])
    (fun r _ => rfl) (by ecancel) fun s' hst hpa htp hex hun hsp h29 hregs hm' => ?_
  have := h s' ⟨hst, hpa, htp, hex, hun, ?_, ?_, fun _ => by simpa using h29, hregs, ?_⟩
  · simpa using this
  · rw [hsp, hdepth, Adjust.pieces_sum, Nat.zero_add, c.cfg.bodySp_static hre hN, hNd, hP,
      Nat.zero_add]
  · intro f hf
    rw [geometry_fpToCfa, hfpE] at hf
    cases hf
  · unfold FrameParts
    simp only [Geometry.RecordCell, geometry_recordFromE, hrecE]
    simp only [geometry_A_b] at hm' ⊢
    ecancel
/-- **The `realigned` prologue**: `stp x29, x30, [sp, #-P]!`, the saves, `add x29, sp, #0`, then
`x16 := sp − A_b` and `and sp, x16, #-2^k`, which puts `sp` at the body's `B`,
`alignDown (E − N) 2^k`. The gap above `B` stays owned. -/
theorem enter_realigned_run {c : CheckedFrameConfig} (hsh : c.cfg.shape = .realigned) {e : Nat}
    {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) Rm ra t)
    (hc : CodeAt p 0 (enter c).prog)
    (h : ∀ s, EnterOut c.cfg e Rm ra t s →
      ARun R p post ⟨s, p.toExecutable.addrOf (enter c).prog.length⟩) :
    ARun R p post ⟨t, p.toExecutable.addrOf 0⟩ := by
  have hre := c.cfg.shape_realigned hsh
  have hrec : c.cfg.record = true := c.cfg.fp_record (c.cfg.realign_fp hre)
  obtain ⟨hpro, -, hsum, henc, -, hk12, -⟩ := c.cfg.realign_step hsh
  have hk : c.cfg.maxLog2Align < 64 := by have := hk12 c.valid; omega
  obtain ⟨hbody, -, hrecE, hdepth, hfpE, -⟩ :=
    (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.2.2 hsh
  simp only [geometry_recordFromE, geometry_storeDepth, geometry_fpToCfa, geometry_P,
    geometry_bodyFromE, geometry_N] at hbody hrecE hdepth hfpE
  have hE := hcall.1
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have hm := enter_mem hroom hcall
  have hlt := t.regs.SP.toBitVec.isLt
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hP16 := c.cfg.P_mod16
  have hprog : (enter c).prog = (pushProg c.cfg.P ++ ((geometry c.cfg).saveProg.prog ++
      ((geometry c.cfg).gpSaveProg.prog ++ (((if true then [Step.setFp] else []) ++
        ([] : List Nat).map Step.down).flatMap stepProg)))) ++
      realignProg (Adjust.fromSp c.cfg.A_b) c.cfg.maxLog2Align := by
    show (geometry c.cfg).enterProg = _
    rw [Geometry.enterProg_eq, geometry_prologue, hpro]
    simp [stepProg]
  rw [hprog] at hc h
  have hc₁ := CodeAt.left hc
  have hc₂ := CodeAt.right hc
  rw [List.length_append, ← Nat.add_assoc] at hc₂
  unfold FrameOwned at hm
  simp only [Geometry.RecordOwned, geometry_recordFromE, hrecE] at hm
  refine push_run (n := c.cfg.P) (Rest := Owned c.cfg.G (below t.regs.SP.toBitVec c.cfg.G) ⋆
      Owned c.cfg.Sv (below t.regs.SP.toBitVec (c.cfg.G + c.cfg.Sv)) ⋆
      Owned (geometry c.cfg).padSize
        (below t.regs.SP.toBitVec ((geometry c.cfg).P - (geometry c.cfg).recordSize)) ⋆
      Owned ((geometry c.cfg).gap t.regs.SP.toBitVec.toNat)
        ((geometry c.cfg).bodySp t.regs.SP.toBitVec + .ofNat 64 (geometry c.cfg).A_b) ⋆
      Owned c.cfg.A_b ((geometry c.cfg).bodyAddr t.regs.SP.toBitVec) ⋆
      Reserve e ((geometry c.cfg).bodySp t.regs.SP.toBitVec) ⋆ Rm)
    (CodeAt.left hc₁) hE (by ecancel) fun m hm1 => ?_
  refine rest_run (t := t) (fp := true) (L := []) (CodeAt.right hc₁) (by simp)
    (by rw [hdepth, List.sum_nil]; omega) (aligned_sub hE hP16) (by simp [hdepth])
    (fun r _ => by simp) (by ecancel) fun s' hst hpa htp hex hun hsp h29 hregs hm' => ?_
  have ha' : SpAligned s' := by
    have h1 : (below t.regs.SP.toBitVec c.cfg.P).toNat = t.regs.SP.toBitVec.toNat - c.cfg.P := by
      rw [← ofNat_sub_toNat _ (by omega), BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hE' : t.regs.SP.toBitVec.toNat % 16 = 0 := hE
    show s'.regs.SP.toBitVec.toNat % 16 = 0
    rw [hsp, hdepth, List.sum_nil, Nat.add_zero, h1]; omega
  refine realignProg_run (henc (by omega)) hc₂ ha' fun s'' hs'' => ?_
  obtain ⟨hd, hst', hpa', htp', hex', hsp', hx⟩ := hs''
  have hB : (s'.regs.SP.toBitVec - .ofNat 64 (Adjust.fromSp c.cfg.A_b).pieces.sum) &&&
      -(BitVec.ofNat 64 (2 ^ c.cfg.maxLog2Align)) = (geometry c.cfg).bodySp t.regs.SP.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [and_neg_pow _ hk, hsum, hsp, hdepth, List.sum_nil, Nat.add_zero, Geometry.bodySp,
      BitVec.toNat_ofNat, geometry_bodyFromE, hbody]
    have h1 : below t.regs.SP.toBitVec c.cfg.P - .ofNat 64 c.cfg.A_b =
        below t.regs.SP.toBitVec c.cfg.N := by
      rw [below, below, BitVec.sub_sub, ← BitVec.ofNat_add, hNd]
    rw [h1, ← ofNat_sub_toNat _ hN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by unfold alignDown; omega)]
  have := h s'' ⟨hst'.trans hst, hpa'.trans hpa, htp'.trans htp, hex'.trans hex,
    (unknownMem_of_memory hd).trans hun, hsp'.trans hB, ?_, ?_, ?_, ?_⟩
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, pushProg] using this
  · intro f hf
    rw [geometry_fpToCfa, hfpE] at hf
    cases hf
    have h29'' : s''.regs.X29 = s'.regs.X29 := by
      have := hx .X29; simp at this; exact this
    rw [h29'', h29]; simp
  · simp [geometry_record, hrec]
  · intro r h16 h29'
    rw [hx r]; simp only [h16, ↓reduceIte]; exact hregs r h16 h29'
  · unfold FrameParts
    simp only [Geometry.RecordCell, geometry_recordFromE, hrecE]
    rw [cell_eq_raCell hcall.2.1] at hm'
    rw [dmem_of_memory hd]
    simp only [geometry_A_b] at hm' ⊢
    ecancel

/-- **The prologue runs to `EnterOut`**, shape by shape. -/
theorem enter_run {c : CheckedFrameConfig} {e : Nat}
    {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) Rm ra t)
    (hc : CodeAt p 0 (enter c).prog)
    (h : ∀ s, EnterOut c.cfg e Rm ra t s →
      ARun R p post ⟨s, p.toExecutable.addrOf (enter c).prog.length⟩) :
    ARun R p post ⟨t, p.toExecutable.addrOf 0⟩ := by
  cases hsh : c.cfg.shape with
  | empty => exact enter_noSave_run (.inl hsh) hroom hcall hc h
  | noRecord =>
    by_cases hP : c.cfg.P = 0
    · exact enter_noSave_run (.inr ⟨hsh, hP⟩) hroom hcall hc h
    · exact enter_noRecord_run hsh hP hroom hcall hc h
  | onePush => exact enter_onePush_run hsh hroom hcall hc h
  | twoStep => exact enter_twoStep_run hsh hroom hcall hc h
  | realigned => exact enter_realigned_run hsh hroom hcall hc h

end

/-! ## `EnterContract` -/

/-- **The prologue meets its contract** for every configuration. -/
theorem enter_correct [PACFunction] (c : CheckedFrameConfig) :
    EnterContract c := by
  intro _ e R ra t hroom hcall
  refine fragmentSpec_of_run fun s hs => ?_
  subst hs
  exact enter_run hroom hcall (CodeAt.refl _)
    fun s' hs' => .done _ ⟨rfl, enter_of_out hroom hcall hs'⟩

/-! ## The epilogue -/
 /-- **The state at the end of the epilogue**, from the body's state `s` of a function entered in
`t`: memory, the flags, the system registers and the exclusive monitor as in `s`, `sp` back at `E`,
each saved register reloaded with its entry value, the record's `x29` and `x30` reloaded (the
caller's `x29` and
`ra`), and every other register but `x16` as in `s`. Every shape's epilogue ends here
(`leave_of_out` gives `LeaveContract`'s postcondition from it). -/
def LeaveOut (cfg : FrameConfig) (ra : Int64) (t s s' : MachineData) : Prop :=
  let g := geometry cfg
  memory s' = memory s ∧ s'.status = s.status ∧ s'.pauth = s.pauth ∧ s'.tpidrEL0 = s.tpidrEL0 ∧
  s'.excl = s.excl ∧ s'.regs.SP.toBitVec = t.regs.SP.toBitVec ∧
  (∀ r : CalleeSaved, r ∈ g.saved → s'.regs.getXReg r.xreg = t.regs.getXReg r.xreg) ∧
  (g.record = true → s'.regs.X29 = t.regs.X29 ∧ s'.regs.X30.toBitVec = ra.toBitVec) ∧
  (∀ r, r ≠ .X16 → r ∉ g.saved.map CalleeSaved.xreg → (g.record = true → r ≠ .X29 ∧ r ≠ .X30) →
    s'.regs.getXReg r = s.regs.getXReg r)

/-- `xreg` is injective on the callee-saved registers. -/
theorem CalleeSaved.mem_xreg {r : CalleeSaved} {l : List CalleeSaved} :
    r.xreg ∈ l.map CalleeSaved.xreg ↔ r ∈ l := by
  constructor
  · intro h
    obtain ⟨r', hr', he⟩ := List.mem_map.mp h
    have : r' = r := by cases r <;> cases r' <;> first | rfl | cases he
    exact this ▸ hr'
  · exact List.mem_map_of_mem

/-- **`LeaveContract`'s postcondition** from the epilogue's end state. -/
theorem leave_of_out {c : CheckedFrameConfig} {e : Nat} {R : Mem 64 → Prop} {ra : Int64}
    {t s s' : MachineData} (hinv : FrameInv c.cfg e R ra t s) (h : LeaveOut c.cfg ra t s s') :
    AfterLeave c.cfg e R ra t s' ∧ SpAligned s' ∧ (leave c).clobbers.Agree s s' ∧
      memory s' = memory s := by
  obtain ⟨hd, hst, hpa, htp, hex, hsp, hsaved, hrec, hregs⟩ := h
  obtain ⟨hE, hroom, -, -, hnorec, hunsaved, hm⟩ := hinv
  -- A callee-saved register is as on entry.
  have cs : ∀ r : CalleeSaved, s'.regs.getXReg r.xreg = t.regs.getXReg r.xreg := fun r => by
    by_cases hr : r ∈ (geometry c.cfg).saved
    · exact hsaved r hr
    · obtain ⟨h1, h2, h3⟩ := r.xreg_ne
      rw [hregs _ h1 (fun h => hr (CalleeSaved.mem_xreg.mp h)) (fun _ => ⟨h2, h3⟩)]
      exact hunsaved r hr
  have h29 : s'.regs.X29 = t.regs.X29 := by
    cases hg : (geometry c.cfg).record
    · rw [← (hnorec hg).2]
      exact hregs .X29 (by decide) (fun h => by
          obtain ⟨r, -, he⟩ := List.mem_map.mp h; exact r.xreg_ne.2.1 he)
        (fun h => by rw [hg] at h; cases h)
    · exact (hrec hg).1
  have h30 : s'.regs.X30.toBitVec = ra.toBitVec := by
    cases hg : (geometry c.cfg).record
    · rw [← (hnorec hg).1]
      exact congrArg UInt64.toBitVec (hregs .X30 (by decide) (fun h => by
          obtain ⟨r, -, he⟩ := List.mem_map.mp h; exact r.xreg_ne.2.2 he)
        (fun h => by rw [hg] at h; cases h))
    · exact (hrec hg).2
  have hs : stackNeed c.cfg e t ≤ t.regs.SP.toBitVec.toNat := by
    have := c.cfg.stackNeed_le hE (by simpa using hroom)
    simpa [stackNeed] using this
  refine ⟨⟨hsp, ⟨cs .x19, cs .x20, cs .x21, cs .x22, cs .x23, cs .x24, cs .x25, cs .x26, cs .x27,
    cs .x28, h29⟩, h30, by rw [dmem_of_memory hd]; exact reserve_merge hs hm⟩, ?_, ?_, hd⟩
  · show s'.regs.SP.toBitVec.toNat % 16 = 0
    rw [hsp]; exact hE
  · refine ⟨fun r hr => ?_, fun h => absurd h (by simp [leave, Geometry.leave,
      Geometry.leaveClobbers]), fun _ => hst, fun _ => hex, fun _ => unknownMem_of_memory hd, hpa,
      htp⟩
    simp only [leave, Geometry.leave, Geometry.leaveClobbers, List.mem_cons, List.mem_append,
      not_or] at hr
    obtain ⟨⟨h16, hrec'⟩, hsv⟩ := hr
    refine hregs r h16 (by simpa [Geometry.saved] using hsv) fun hg => ?_
    simp only [hg, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, not_or] at hrec'
    exact hrec'

namespace FrameConfig

variable (cfg : FrameConfig)

theorem epilogue_twoStep (h : cfg.shape = .twoStep) : cfg.epilogue =
    (Adjust.of cfg.A_b).pieces.reverse.map .up ++ [.popRecord cfg.P] := by
  simp [epilogue, epilogueOf, h]

theorem epilogue_onePush (h : cfg.shape = .onePush) : cfg.epilogue =
    ([] : List Nat).map .up ++ [.popRecord cfg.N] := by
  simp [epilogue, epilogueOf, h]

theorem epilogue_noRecord (h : cfg.shape = .noRecord) : cfg.epilogue =
    (Adjust.of cfg.A_b).pieces.reverse.map .up ++ (if cfg.P = 0 then [] else [.up cfg.P]) := by
  simp [epilogue, epilogueOf, h]

theorem epilogue_empty (h : cfg.shape = .empty) : cfg.epilogue = [] := by
  simp [epilogue, epilogueOf, h]

end FrameConfig

/-- The epilogue without reloads is its steps' code. -/
theorem Geometry.leaveProg_noSave (g : Geometry) (h : g.reloadProg.prog = []) :
    g.leaveProg = g.epilogue.flatMap stepProg := by
  rcases List.eq_nil_or_concat g.epilogue with he | ⟨init, last, he⟩
  · rw [g.leaveProg_eq_nil he, h, he]; rfl
  · rw [List.concat_eq_append] at he
    rw [g.leaveProg_eq_snoc he, h, he]; simp

/-- `n` above `E − n` is `E`. -/
theorem below_add_self (E : BitVec 64) (n : Nat) : below E n + .ofNat 64 n = E :=
  BitVec.sub_add_cancel _ _

/-- Without realignment, `add sp`s by `d` from the body's `B = E − N` reach `E − D`, for
`D + d = N`. -/
theorem bodySp_add {cfg : FrameConfig} (hre : cfg.realign = false) {E : BitVec 64}
    (hN : cfg.N ≤ E.toNat) {D d : Nat} (hsum : D + d = cfg.N) :
    (geometry cfg).bodySp E + .ofNat 64 d = below E D := by
  rw [cfg.bodySp_static hre hN, ← below_add _ (show D ≤ cfg.N by omega),
    show cfg.N - D = d by omega]

theorem FrameConfig.storeDepth_le_N (cfg : FrameConfig) : cfg.storeDepth ≤ cfg.N := by
  unfold FrameConfig.storeDepth
  have : cfg.N = cfg.P + cfg.A_b := rfl
  split <;> omega

section

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {post : MachineState → Prop}

/-- **The reloads** from a state `s₁` the body's state `s` reaches by moving `sp` to
`E − storeDepth` (the `add sp`s, or `add sp, x29, #0` in `realigned`): the saved registers get
their entry values, nothing else changes but `x16`. -/
theorem reloads_from_run {cfg : FrameConfig} {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64}
    {t s s₁ : MachineData} {k : Nat} {sp₁ : BitVec 64}
    (hinv : FrameInv cfg e Rm ra t s) (hmv : Moved s sp₁ s₁)
    (hsp₁ : sp₁ = below t.regs.SP.toBitVec cfg.storeDepth)
    (hc : CodeAt p k (geometry cfg).reloadProg.prog)
    (h : ∀ s', memory s' = memory s → s'.status = s.status → s'.pauth = s.pauth →
      s'.tpidrEL0 = s.tpidrEL0 → s'.excl = s.excl →
      s'.regs.SP.toBitVec = below t.regs.SP.toBitVec cfg.storeDepth →
      (∀ r : CalleeSaved, r ∈ (geometry cfg).saved →
        s'.regs.getXReg r.xreg = t.regs.getXReg r.xreg) →
      (∀ r, r ≠ .X16 → r ∉ (geometry cfg).saved.map CalleeSaved.xreg →
        s'.regs.getXReg r = s.regs.getXReg r) →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (geometry cfg).reloadProg.prog.length)⟩) :
    ARun R p post ⟨s₁, p.toExecutable.addrOf k⟩ := by
  obtain ⟨hE, hroom, -, -, -, -, hm⟩ := hinv
  have hN : cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have hlt := t.regs.SP.toBitVec.isLt
  have hdepth := cfg.storeDepth_ge
  have hdN := cfg.storeDepth_le_N
  have hP := cfg.P_ge
  have hG := cfg.G_le
  have hsp₁' : s₁.regs.SP.toBitVec = below t.regs.SP.toBitVec cfg.storeDepth :=
    hmv.2.2.2.2.2.1.trans hsp₁
  have ha₁ : SpAligned s₁ := by
    show s₁.regs.SP.toBitVec.toNat % 16 = 0
    have := hdepth.2.2
    have hE' : t.regs.SP.toBitVec.toNat % 16 = 0 := hE
    have hle : cfg.storeDepth ≤ t.regs.SP.toBitVec.toNat := by omega
    have h1 : (below t.regs.SP.toBitVec cfg.storeDepth).toNat =
        t.regs.SP.toBitVec.toNat - cfg.storeDepth := by
      rw [← ofNat_sub_toNat _ hle, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hsp₁', h1]
    omega
  have hsv := saveSlots_run8 cfg
  refine reloadsProg_run (E := t.regs.SP.toBitVec) (v := t.regs.getXReg) (c := cfg.G + cfg.Sv)
    (Rest := (geometry cfg).GpArea t ⋆
      (geometry cfg).RecordCell t.regs.X29 ra t.regs.SP.toBitVec ⋆
      Owned (geometry cfg).padSize
        (below t.regs.SP.toBitVec ((geometry cfg).P - (geometry cfg).recordSize)) ⋆
      Owned ((geometry cfg).gap t.regs.SP.toBitVec.toNat)
        ((geometry cfg).bodySp t.regs.SP.toBitVec + .ofNat 64 (geometry cfg).A_b) ⋆
      (geometry cfg).BodyArea t.regs.SP.toBitVec
        (Owned (geometry cfg).A_b ((geometry cfg).bodyAddr t.regs.SP.toBitVec)) ⋆
      Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ Rm)
    (by rw [List.map_map]; exact hsv) (by simp; omega) hc ha₁ (by simpa using hsp₁')
    (by
      rw [List.map_map, saveArea_cells, dmem_of_memory hmv.1]
      dsimp only [FrameParts] at hm
      ecancel) fun s' hs' => ?_
  obtain ⟨hd, hst, hpa, htp, hex, hsp', hx⟩ := hs'
  have hfst : ((geometry cfg).saveSlots.map fun x => (x.1.xreg, x.2,
      [CfiDirective.restore x.1.dwarf])).map Prod.fst =
      (geometry cfg).saved.map CalleeSaved.xreg := by
    simp [Geometry.saved]
  exact h s' (hd.trans hmv.1) (hst.trans hmv.2.1) (hpa.trans hmv.2.2.1) (htp.trans hmv.2.2.2.1)
    (hex.trans hmv.2.2.2.2.1) (hsp'.trans hsp₁') (fun r hr => by
      rw [hx r.xreg]
      exact reloaded_of_mem (by rw [hfst]; exact List.mem_map_of_mem hr))
    (fun r h16 hr => by
      rw [hx r, reloaded_of_not_mem (by rw [hfst]; exact hr)]
      exact hmv.2.2.2.2.2.2 r h16)

/-- **The epilogue before its last step**, without realignment: from the body's state, `add sp`s
by `L`, back to `sp = E − storeDepth`, then the reloads of the saved registers. -/
theorem ups_reloads_run {cfg : FrameConfig} (hre : cfg.realign = false) {e : Nat}
    {Rm : Mem 64 → Prop} {ra : Int64} {t s : MachineData} {k : Nat} {L : List Nat}
    (hinv : FrameInv cfg e Rm ra t s)
    (hc : CodeAt p k ((L.map Step.up).flatMap stepProg ++ (geometry cfg).reloadProg.prog))
    (hL16 : ∀ d ∈ L, d % 16 = 0) (hsum : cfg.storeDepth + L.sum = cfg.N)
    (h : ∀ s', memory s' = memory s → s'.status = s.status → s'.pauth = s.pauth →
      s'.tpidrEL0 = s.tpidrEL0 → s'.excl = s.excl →
      s'.regs.SP.toBitVec = below t.regs.SP.toBitVec cfg.storeDepth →
      (∀ r : CalleeSaved, r ∈ (geometry cfg).saved →
        s'.regs.getXReg r.xreg = t.regs.getXReg r.xreg) →
      (∀ r, r ≠ .X16 → r ∉ (geometry cfg).saved.map CalleeSaved.xreg →
        s'.regs.getXReg r = s.regs.getXReg r) →
      ARun R p post ⟨s', p.toExecutable.addrOf (k +
        ((L.map Step.up).flatMap stepProg ++ (geometry cfg).reloadProg.prog).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  have ha := hinv.sp_aligned
  have hroom := hinv.2.1
  have hN : cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  refine ups_run L hL16 (by have := t.regs.SP.toBitVec.isLt; omega) (CodeAt.left hc) ha
    fun s₁ hs₁ => ?_
  rw [hinv.2.2.1, bodySp_add hre hN hsum] at hs₁
  refine reloads_from_run hinv hs₁ rfl (CodeAt.right hc) fun s' a b c d e' f g h' => ?_
  have := h s' a b c d e' f g h'
  rwa [List.length_append, ← Nat.add_assoc] at this

/-- **The reloads and the record's pop**, from a state `s₁` the body's state `s` reaches by moving
`sp` to `E − n`, with the record at `E − n`: `ldp x29, x30, [sp], #n` after the reloads, to
`LeaveOut`. -/
theorem reloads_pop_run {cfg : FrameConfig} {n : Nat} (hrecE : cfg.recordFromE = some n)
    (hdepth : cfg.storeDepth = n) {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64}
    {t s s₁ : MachineData} {k : Nat} {sp₁ : BitVec 64}
    (hinv : FrameInv cfg e Rm ra t s) (hmv : Moved s sp₁ s₁)
    (hsp₁ : sp₁ = below t.regs.SP.toBitVec n)
    (hc : CodeAt p k ((geometry cfg).reloadProg.prog ++ popProg n))
    (h : ∀ s', LeaveOut cfg ra t s s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (k +
        ((geometry cfg).reloadProg.prog ++ popProg n).length)⟩) :
    ARun R p post ⟨s₁, p.toExecutable.addrOf k⟩ := by
  have hrec : (geometry cfg).record = true := by
    simp [Geometry.record, geometry_recordFromE, hrecE]
  have hm := hinv.2.2.2.2.2.2
  refine reloads_from_run hinv hmv (by rw [hsp₁, hdepth]) (CodeAt.left hc)
    fun s₂ hd hst hpa htp hex hsp hsaved hregs => ?_
  have hsp' : s₂.regs.SP.toBitVec = below t.regs.SP.toBitVec n := by rw [hsp, hdepth]
  have ha₂ : SpAligned s₂ := by
    have := (FrameConfig.storeDepth_ge cfg).2.2
    have hdN := cfg.storeDepth_le_N
    have hE : t.regs.SP.toBitVec.toNat % 16 = 0 := hinv.1
    have hroom := hinv.2.1
    have hle : n ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
    have h1 : (below t.regs.SP.toBitVec n).toNat = t.regs.SP.toBitVec.toNat - n := by
      rw [← ofNat_sub_toNat _ hle, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := t.regs.SP.toBitVec.isLt; omega)
    show s₂.regs.SP.toBitVec.toNat % 16 = 0
    rw [hsp', h1]; omega
  have hm₂ : s₂.dmem =⋆ Cell t.regs.X29 s₂.regs.SP.toBitVec ⋆
      Cell (UInt64.ofBitVec ra.toBitVec) (s₂.regs.SP.toBitVec + 8) ⋆
      ((geometry cfg).GpArea t ⋆ (geometry cfg).SaveArea t ⋆
        Owned (geometry cfg).padSize
          (below t.regs.SP.toBitVec ((geometry cfg).P - (geometry cfg).recordSize)) ⋆
        Owned ((geometry cfg).gap t.regs.SP.toBitVec.toNat)
          ((geometry cfg).bodySp t.regs.SP.toBitVec + .ofNat 64 (geometry cfg).A_b) ⋆
        (geometry cfg).BodyArea t.regs.SP.toBitVec
          (Owned (geometry cfg).A_b ((geometry cfg).bodyAddr t.regs.SP.toBitVec)) ⋆
        Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ Rm) := by
    dsimp only [FrameParts] at hm
    simp only [Geometry.RecordCell, geometry_recordFromE, hrecE] at hm
    rw [← cell_eq_raCell (v := UInt64.ofBitVec ra.toBitVec) (ra := ra) rfl] at hm
    rw [dmem_of_memory hd, hsp']
    ecancel
  refine pop_run (n := n) (CodeAt.right hc) ha₂ hm₂ fun s' hs' => ?_
  obtain ⟨hd', hst', hpa', htp', hex', hsp'', hx⟩ := hs'
  have := h s' ⟨hd'.trans hd, hst'.trans hst, hpa'.trans hpa, htp'.trans htp, hex'.trans hex,
    ?_, ?_, ?_, ?_⟩
  · simpa [popProg, Nat.add_assoc] using this
  · rw [hsp'', hsp', below_add_self]
  · intro r hr
    obtain ⟨-, h29, h30⟩ := r.xreg_ne
    rw [hx]; simp only [h29, h30, ↓reduceIte]; exact hsaved r hr
  · intro _
    have h29 := hx .X29
    have h30 := hx .X30
    simp only [↓reduceIte, reduceCtorEq] at h29 h30
    exact ⟨h29, by rw [show s'.regs.X30 = _ from h30]⟩
  · intro r h16 hsv h2
    obtain ⟨h29, h30⟩ := h2 hrec
    rw [hx]; simp only [h29, h30, ↓reduceIte]; exact hregs r h16 hsv

end

section

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {post : MachineState → Prop}

/-- **An epilogue that pops the record** (`onePush`, `twoStep`): `add sp`s by `L`, the reloads at
`sp = E − n`, then `ldp x29, x30, [sp], #n`, with `n + ΣL = N` and the record at `E − n`. -/
theorem leave_pop_run {c : CheckedFrameConfig} (hre : c.cfg.realign = false) {n : Nat}
    {L : List Nat} (hepi : c.cfg.epilogue = L.map .up ++ [.popRecord n])
    (hrecE : c.cfg.recordFromE = some n) (hdepth : c.cfg.storeDepth = n)
    (hL16 : ∀ d ∈ L, d % 16 = 0) (hsum : n + L.sum = c.cfg.N)
    {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
    (hinv : FrameInv c.cfg e Rm ra t s) (hc : CodeAt p 0 (leave c).prog)
    (h : ∀ s', LeaveOut c.cfg ra t s s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (leave c).prog.length⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf 0⟩ := by
  have hprog : (leave c).prog = (L.map Step.up).flatMap stepProg ++
      ((geometry c.cfg).reloadProg.prog ++ popProg n) := by
    show (geometry c.cfg).leaveProg = _
    rw [Geometry.leaveProg_eq_snoc _ (by rw [geometry_epilogue, hepi])]
    rfl
  rw [hprog] at hc h
  have hroom := hinv.2.1
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  refine ups_run L hL16 (by have := t.regs.SP.toBitVec.isLt; omega) (CodeAt.left hc)
    hinv.sp_aligned fun s₁ hs₁ => ?_
  rw [hinv.2.2.1, bodySp_add hre hN hsum] at hs₁
  refine reloads_pop_run hrecE hdepth hinv hs₁ rfl (CodeAt.right hc) fun s' hs' => ?_
  have := h s' hs'
  rw [List.length_append] at this
  simpa only [Nat.zero_add] using this

/-- **The `realigned` epilogue**: `add sp, x29, #0` (`sp` back at the record, `E − P`), the
reloads, then `ldp x29, x30, [sp], #P`. The gap is never walked: `x29` gives the record's
address whatever the realignment took. -/
theorem leave_realigned_run {c : CheckedFrameConfig} (hsh : c.cfg.shape = .realigned)
    {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
    (hinv : FrameInv c.cfg e Rm ra t s) (hc : CodeAt p 0 (leave c).prog)
    (h : ∀ s', LeaveOut c.cfg ra t s s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (leave c).prog.length⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, -, hrecE, hdepth, hfpE, -⟩ :=
    (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.2.2 hsh
  simp only [geometry_recordFromE, geometry_storeDepth, geometry_fpToCfa, geometry_P]
    at hrecE hdepth hfpE
  have hepi : c.cfg.epilogue = [Step.fromFp] ++ [.popRecord c.cfg.P] := by
    simp [FrameConfig.epilogue, epilogueOf, hsh]
  have hprog : (leave c).prog = stepProg .fromFp ++
      ((geometry c.cfg).reloadProg.prog ++ popProg c.cfg.P) := by
    show (geometry c.cfg).leaveProg = _
    rw [Geometry.leaveProg_eq_snoc _ (by rw [geometry_epilogue, hepi])]
    rfl
  rw [hprog] at hc h
  have h29 : s.regs.X29.toBitVec = below t.regs.SP.toBitVec c.cfg.P :=
    hinv.2.2.2.1 _ (by rw [geometry_fpToCfa, hfpE])
  refine fromFp_run (CodeAt.left hc) hinv.sp_aligned fun s₁ hs₁ => ?_
  have hmv : Moved s s.regs.X29.toBitVec s₁ :=
    ⟨hs₁.1, hs₁.2.1, hs₁.2.2.1, hs₁.2.2.2.1, hs₁.2.2.2.2.1, hs₁.2.2.2.2.2.1,
      fun r _ => hs₁.2.2.2.2.2.2 r⟩
  refine reloads_pop_run hrecE hdepth hinv hmv h29 (CodeAt.right hc) fun s' hs' => ?_
  have := h s' hs'
  rw [List.length_append] at this
  exact this

/-- **The `noRecord` epilogue with saves** (`P ≠ 0`): `add sp`s by the pieces of `A_b`, the
reloads, then `add sp, sp, #P`. -/
theorem leave_noRecord_run {c : CheckedFrameConfig} (hsh : c.cfg.shape = .noRecord)
    (hP : c.cfg.P ≠ 0) {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
    (hinv : FrameInv c.cfg e Rm ra t s) (hc : CodeAt p 0 (leave c).prog)
    (h : ∀ s', LeaveOut c.cfg ra t s s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (leave c).prog.length⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf 0⟩ := by
  obtain ⟨hrec, -⟩ := c.cfg.shape_noRecord hsh
  have hre : c.cfg.realign = false := by
    cases hr : c.cfg.realign
    · rfl
    · rw [c.cfg.fp_record (c.cfg.realign_fp hr)] at hrec; cases hrec
  obtain ⟨-, -, -, -, hdepth, -⟩ := (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.1 hsh
  simp only [geometry_storeDepth, geometry_P] at hdepth
  have hvalid := c.cfg.valid_N c.valid
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hprog : (leave c).prog = (((Adjust.of c.cfg.A_b).pieces.reverse.map Step.up).flatMap
      stepProg ++ (geometry c.cfg).reloadProg.prog) ++ deallocProg c.cfg.P := by
    show (geometry c.cfg).leaveProg = _
    have he : (geometry c.cfg).epilogue =
        (Adjust.of c.cfg.A_b).pieces.reverse.map Step.up ++ [Step.up c.cfg.P] := by
      rw [geometry_epilogue, c.cfg.epilogue_noRecord hsh]
      simp only [hP, ↓reduceIte]
    rw [Geometry.leaveProg_eq_snoc _ he, List.append_assoc]
    rfl
  rw [hprog] at hc h
  have hL16 : ∀ d ∈ (Adjust.of c.cfg.A_b).pieces.reverse, d % 16 = 0 := fun d hd =>
    Adjust.pieces_mod16 c.cfg.A_b_mod16 d (List.mem_reverse.mp hd)
  refine ups_reloads_run hre hinv (CodeAt.left hc) hL16
    (by rw [List.sum_reverse, Adjust.pieces_sum, hdepth]; rfl)
    fun s₁ hd hst hpa htp hex hsp hsaved hregs => ?_
  have hsp' : s₁.regs.SP.toBitVec = below t.regs.SP.toBitVec c.cfg.P := by rw [hsp, hdepth]
  have ha₁ : SpAligned s₁ := by
    have := c.cfg.P_mod16
    have hE : t.regs.SP.toBitVec.toNat % 16 = 0 := hinv.1
    have hroom := hinv.2.1
    have hle : c.cfg.P ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
    have h1 : (below t.regs.SP.toBitVec c.cfg.P).toNat = t.regs.SP.toBitVec.toNat - c.cfg.P := by
      rw [← ofNat_sub_toNat _ hle, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := t.regs.SP.toBitVec.isLt; omega)
    show s₁.regs.SP.toBitVec.toNat % 16 = 0
    rw [hsp', h1]; omega
  refine deallocProg_run (d := c.cfg.P) (by omega) c.cfg.P_mod16 (CodeAt.right hc) ha₁
    fun s' hs' => ?_
  obtain ⟨hd', hst', hpa', htp', hex', hsp'', hx⟩ := Moved.of_regsOut hs'
  have hrec' : (geometry c.cfg).record = false := by rw [geometry_record]; exact hrec
  have := h s' ⟨hd'.trans hd, hst'.trans hst, hpa'.trans hpa, htp'.trans htp, hex'.trans hex,
    ?_,
    fun r hr => (hx _ r.xreg_ne.1).trans (hsaved r hr), (fun h => by rw [hrec'] at h; cases h),
    fun r h16 hsv _ => (hx r h16).trans (hregs r h16 hsv)⟩
  · simpa [Nat.add_assoc] using this
  · rw [hsp'', hsp', below_add_self]

/-- **An epilogue without reloads** (`empty`, and `noRecord` with `P = 0`): `add sp`s by the
pieces of `A_b`. -/
theorem leave_noSave_run {c : CheckedFrameConfig}
    (hsh : c.cfg.shape = .empty ∨ (c.cfg.shape = .noRecord ∧ c.cfg.P = 0)) {e : Nat}
    {Rm : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
    (hinv : FrameInv c.cfg e Rm ra t s) (hc : CodeAt p 0 (leave c).prog)
    (h : ∀ s', LeaveOut c.cfg ra t s s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (leave c).prog.length⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf 0⟩ := by
  have hrec : c.cfg.record = false := by
    rcases hsh with hsh | ⟨hsh, -⟩
    · cases hr : c.cfg.record
      · rfl
      · have := c.cfg.record_P hr; have := c.cfg.shape_empty hsh
        have : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl; omega
    · exact (c.cfg.shape_noRecord hsh).1
  have hre : c.cfg.realign = false := by
    cases hr : c.cfg.realign
    · rfl
    · rw [c.cfg.fp_record (c.cfg.realign_fp hr)] at hrec; cases hrec
  have hP : c.cfg.P = 0 := by
    rcases hsh with hsh | ⟨-, hP⟩
    · have := c.cfg.shape_empty hsh; have : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl; omega
    · exact hP
  have hshape : c.cfg.shape ≠ .onePush := by rcases hsh with hsh | ⟨hsh, -⟩ <;> rw [hsh] <;> decide
  have hdepth : c.cfg.storeDepth = 0 := by simp [FrameConfig.storeDepth, hshape, hP]
  have hPge := c.cfg.P_ge
  have hsv : (geometry c.cfg).saveSlots = [] := by
    have := saveSlots_length' c.cfg
    have : c.cfg.Sv = 0 := by omega
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hr0 : (geometry c.cfg).reloadProg.prog = [] := by
    simp only [Geometry.reloadProg, hsv, List.map_nil]; rfl
  have hL : c.cfg.epilogue = ((Adjust.of c.cfg.A_b).pieces.reverse).map Step.up := by
    rcases hsh with hsh | ⟨hsh, -⟩
    · rw [c.cfg.epilogue_empty hsh]
      have : c.cfg.A_b = 0 := by
        have := c.cfg.shape_empty hsh; have : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl; omega
      rw [this]; rfl
    · rw [c.cfg.epilogue_noRecord hsh]; simp [hP]
  have hprog : (leave c).prog = ((Adjust.of c.cfg.A_b).pieces.reverse.map Step.up).flatMap
      stepProg ++ (geometry c.cfg).reloadProg.prog := by
    show (geometry c.cfg).leaveProg = _
    rw [Geometry.leaveProg_noSave _ hr0, geometry_epilogue, hL, hr0, List.append_nil]
  rw [hprog] at hc h
  have hL16 : ∀ d ∈ (Adjust.of c.cfg.A_b).pieces.reverse, d % 16 = 0 := fun d hd =>
    Adjust.pieces_mod16 c.cfg.A_b_mod16 d (List.mem_reverse.mp hd)
  refine ups_reloads_run hre hinv hc hL16
    (by rw [List.sum_reverse, Adjust.pieces_sum, hdepth]; show _ = c.cfg.P + c.cfg.A_b; omega)
    fun s' hd hst hpa htp hex hsp hsaved hregs => ?_
  have hrec' : (geometry c.cfg).record = false := by rw [geometry_record]; exact hrec
  rw [Nat.zero_add]
  exact h s' ⟨hd, hst, hpa, htp, hex, (by rw [hsp, hdepth]; simp [below]), hsaved,
    (fun h => by rw [hrec'] at h; cases h), fun r h16 hsv _ => hregs r h16 hsv⟩

/-- **The epilogue runs to `LeaveOut`**, shape by shape. -/
theorem leave_run {c : CheckedFrameConfig} {e : Nat}
    {Rm : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
    (hinv : FrameInv c.cfg e Rm ra t s) (hc : CodeAt p 0 (leave c).prog)
    (h : ∀ s', LeaveOut c.cfg ra t s s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (leave c).prog.length⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf 0⟩ := by
  cases hsh : c.cfg.shape with
  | empty => exact leave_noSave_run (.inl hsh) hinv hc h
  | noRecord =>
    by_cases hP : c.cfg.P = 0
    · exact leave_noSave_run (.inr ⟨hsh, hP⟩) hinv hc h
    · exact leave_noRecord_run hsh hP hinv hc h
  | onePush =>
    obtain ⟨-, -, hrecE, hdepth, -, -⟩ :=
      (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.1 hsh
    simp only [geometry_recordFromE, geometry_storeDepth, geometry_N] at hrecE hdepth
    exact leave_pop_run (c.cfg.shape_onePush hsh).2.1 (c.cfg.epilogue_onePush hsh) hrecE hdepth (by simp) (by simp)
      hinv hc h
  | twoStep =>
    obtain ⟨-, -, hrecE, hdepth, -, -⟩ :=
      (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.2.1 hsh
    simp only [geometry_recordFromE, geometry_storeDepth, geometry_P] at hrecE hdepth
    exact leave_pop_run (c.cfg.shape_twoStep hsh).2.1 (c.cfg.epilogue_twoStep hsh) hrecE hdepth
      (fun d hd => Adjust.pieces_mod16 c.cfg.A_b_mod16 d (List.mem_reverse.mp hd))
      (by rw [List.sum_reverse, Adjust.pieces_sum]; rfl) hinv hc h
  | realigned => exact leave_realigned_run hsh hinv hc h

end

section

variable [PACFunction]

/-! ## `LeaveContract` -/

/-- **The epilogue meets its contract** for every configuration. -/
theorem leave_correct (c : CheckedFrameConfig) :
    LeaveContract c := by
  intro _ e R ra t
  refine fragmentSpec_of_run fun s hs => ?_
  exact leave_run hs (CodeAt.refl _) fun s' hs' => .done _ ⟨rfl, leave_of_out hs hs'⟩

/-- **The epilogue leaves memory as it was.** -/
theorem leave_preservesMem (c : CheckedFrameConfig) : LeavePreservesMem c :=
  LeaveContract.preservesMem (leave_correct c)

/-! ## As `Verified` fragments -/

/-- The ghost values a frame's contracts share: the callees' reservation `e`, the rest of memory
`R`, the return address and the entry state. -/
structure FrameGhost where
  e : Nat
  R : Mem 64 → Prop
  ra : Int64
  entry : MachineData

/-- `Frame.enter` with its contract (`enter_correct`), over the aligned machine: from
`AAPCS64.Call` in the entry state, with room for the frame, to the frame invariant, the
arguments unchanged and `sp` aligned. -/
def enterVerified (c : CheckedFrameConfig) :
    VerifiedAsm.Verified (alignedMachine SymbolResolver.empty) FrameGhost where
  toFragment := enter c
  pre _ g s := s = g.entry ∧
    (geometry c.cfg).N + c.cfg.realignMax + g.e ≤ g.entry.regs.SP.toBitVec.toNat ∧
    AAPCS64.Call (stackNeed c.cfg g.e g.entry) g.R g.ra g.entry
  post _ g _ s' := FrameInv c.cfg g.e g.R g.ra g.entry s' ∧ SameArgs g.entry s' ∧ SpAligned s'
  closed := enter_closed c
  spec l g := fun s ⟨hs, hroom, hcall⟩ => by
    subst hs
    letI := l
    exact eventually_weaken _ _ _ _ (fun _ ⟨hpc, hi, ha, hsp, hag⟩ => ⟨hpc, ⟨hi, ha, hsp⟩, hag⟩)
      (enter_correct c g.e g.R g.ra g.entry hroom hcall g.entry rfl)

/-- `Frame.leave` (without the `ret`) with its contract (`leave_correct`), over the aligned
machine: from the frame invariant to `AfterLeave`, `sp` aligned and memory unchanged. -/
def leaveVerified (c : CheckedFrameConfig) :
    VerifiedAsm.Verified (alignedMachine SymbolResolver.empty) FrameGhost where
  toFragment := leave c
  pre _ g s := FrameInv c.cfg g.e g.R g.ra g.entry s
  post _ g s s' := AfterLeave c.cfg g.e g.R g.ra g.entry s' ∧ SpAligned s' ∧ memory s' = memory s
  closed := leave_closed c
  spec l g := fun s hs => by
    letI := l
    exact eventually_weaken _ _ _ _ (fun _ ⟨hpc, ha, hsp, hag, hm⟩ => ⟨hpc, ⟨ha, hsp, hm⟩, hag⟩)
      (leave_correct c g.e g.R g.ra g.entry s hs)

end

end AArch64Asm.Frame
