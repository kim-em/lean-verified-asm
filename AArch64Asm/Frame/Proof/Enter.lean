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
theorem downs_run {lbl : Kraken.Label} : ∀ {k : Nat} {s : MachineData} (l : List Nat),
    (∀ d ∈ l, d % 16 = 0) →
    l.sum < 2 ^ 64 → CodeAt p k ((l.map Step.down).flatMap (stepProg lbl)) → SpAligned s →
    (∀ s', Moved s (s.regs.SP.toBitVec - .ofNat 64 l.sum) s' →
      ARun R p post ⟨s', p.toExecutable.addrOf
        (k + ((l.map Step.down).flatMap (stepProg lbl)).length)⟩) →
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
theorem ups_run {lbl : Kraken.Label} : ∀ {k : Nat} {s : MachineData} (l : List Nat),
    (∀ d ∈ l, d % 16 = 0) →
    l.sum < 2 ^ 64 → CodeAt p k ((l.map Step.up).flatMap (stepProg lbl)) → SpAligned s →
    (∀ s', Moved s (s.regs.SP.toBitVec + .ofNat 64 l.sum) s' →
      ARun R p post ⟨s', p.toExecutable.addrOf
        (k + ((l.map Step.up).flatMap (stepProg lbl)).length)⟩) →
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

/-! ## Probed descents -/

/-- **Readable in a part** of a separating conjunction, left or right. -/
theorem Readable.sep_left {m : Mem 64} {a : BitVec 64} {P Q : Mem 64 → Prop} (h : m =⋆ P ⋆ Q)
    (hp : ∀ x, P x → Readable x a) : Readable m a := by
  obtain ⟨x, y, hu, hd, hx, hy⟩ := h
  obtain ⟨bs, hl, R', hR⟩ := hp x hx
  refine ⟨bs, hl, R' ⋆ Q, ?_⟩
  rw [← sep_assoc]; exact ⟨x, y, hu, hd, hR, hy⟩

theorem Readable.sep_right {m : Mem 64} {a : BitVec 64} {P Q : Mem 64 → Prop} (h : m =⋆ P ⋆ Q)
    (hq : ∀ y, Q y → Readable y a) : Readable m a :=
  Readable.sep_left (by rw [sep_comm]; exact h) hq

/-- **8 readable bytes inside an owned block.** -/
theorem Readable.of_owned_in {m : Mem 64} {n : Nat} {lo a : BitVec 64} (h : Owned n lo m)
    (h1 : lo.toNat ≤ a.toNat) (h2 : a.toNat + 8 ≤ lo.toNat + n) (h3 : lo.toNat + n ≤ 2 ^ 64) :
    Readable m a := by
  have hi : lo + .ofNat 64 (a.toNat - lo.toNat) = a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.toNat - lo.toNat <
      2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  have hs := Owned.split (a.toNat - lo.toNat) (n - (a.toNat - lo.toNat)) lo (by omega)
  rw [show a.toNat - lo.toNat + (n - (a.toNat - lo.toNat)) = n by omega, hi] at hs
  have hs' := Owned.split 8 (n - (a.toNat - lo.toNat) - 8) a (by have := a.isLt; omega)
  rw [show 8 + (n - (a.toNat - lo.toNat) - 8) = n - (a.toNat - lo.toNat) by omega] at hs'
  rw [hs, hs'] at h
  exact Readable.sep_right h fun y hy => Readable.of_owned hy

/-- **8 readable bytes at a cell.** -/
theorem Readable.of_cell {m : Mem 64} {v : UInt64} {a : BitVec 64} (h : Cell v a m) :
    Readable m a :=
  ⟨_, Int.toBytes_length _ _, emp, by rw [sep_emp]; exact h⟩

/-- **A descent's run**: the code of the steps `D` (`lbl` its loop's label) from an aligned `s`,
the 8 bytes `e` below `sp` readable for every multiple of 16 `lo ≤ e ≤ A` (where it probes),
ends with `sp` `A` lower and nothing else changed but `x16` (`Moved`). -/
def DescRun [PACFunction] (lbl : Kraken.Label) (D : List Step) (A lo : Nat) : Prop :=
  ∀ (R : SymbolResolver) (p : Kraken.AArch64.Program) [WellFormedLayout p]
    (post : MachineState → Prop) (k : Nat) (s : MachineData),
    CodeAt p k (D.flatMap (stepProg lbl)) → SpAligned s →
    (∀ e, lo ≤ e → e ≤ A → e % 16 = 0 →
      Readable s.dmem (s.regs.SP.toBitVec - .ofNat 64 e)) →
    (∀ s', Moved s (s.regs.SP.toBitVec - .ofNat 64 A) s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (D.flatMap (stepProg lbl)).length)⟩) →
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩

/-- The probe loop's end state is `Moved`. -/
theorem Moved.of_loop {s s' : MachineData} {sp' : BitVec 64}
    (h : RegsOut s sp' (fun r => if r = .X16 then 0 else s.regs.getXReg r) s') :
    Moved s sp' s' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun r hr => by
    rw [h.2.2.2.2.2.2 r]; simp [hr]⟩

namespace DescRun

variable [PACFunction] {lbl : Kraken.Label}

theorem mono {D : List Step} {A lo lo' : Nat} (h : DescRun lbl D A lo') (hl : lo ≤ lo') :
    DescRun lbl D A lo :=
  fun R p _ post k s hc ha hr hout =>
    h R p post k s hc ha (fun e h1 h2 h3 => hr e (by omega) h2 h3) hout

theorem downs {L : List Nat} (h16 : ∀ d ∈ L, d % 16 = 0) (hlt : L.sum < 2 ^ 64) (lo : Nat) :
    DescRun lbl (L.map .down) L.sum lo :=
  fun _ _ _ _ _ _ hc ha _ hout => downs_run L h16 hlt hc ha hout

theorem nil (lo : Nat) : DescRun lbl [] 0 lo :=
  fun _ _ _ _ _ s _ _ _ hout => by simpa using hout s (by simpa using Moved.refl s)

/-- One after the other: the second's probes are the first's amount further down. -/
theorem append {D₁ D₂ : List Step} {A₁ A₂ lo₁ lo₂ : Nat} (h₁ : DescRun lbl D₁ A₁ lo₁)
    (h₂ : DescRun lbl D₂ A₂ lo₂) (hA₁ : A₁ % 16 = 0) (hlo : lo₁ ≤ A₁ + lo₂) :
    DescRun lbl (D₁ ++ D₂) (A₁ + A₂) lo₁ := by
  intro R p _ post k s hc ha hr hout
  rw [List.flatMap_append] at hc hout
  refine h₁ R p post k s (CodeAt.left hc) ha
    (fun e h1 h2 h3 => hr e h1 (by omega) h3) fun s₁ hs₁ => ?_
  have hd : s₁.dmem = s.dmem := dmem_of_memory hs₁.1
  refine h₂ R p post _ s₁ (CodeAt.right hc) (hs₁.aligned (aligned_sub ha hA₁))
    (fun e h1 h2 h3 => ?_) fun s₂ hs₂ => ?_
  · rw [hd, hs₁.2.2.2.2.2.1, BitVec.sub_sub, ← BitVec.ofNat_add]
    exact hr (A₁ + e) (by omega) (by omega) (by omega)
  · have := hout s₂ (hs₁.trans (by
      rw [hs₁.2.2.2.2.2.1, BitVec.sub_sub, ← BitVec.ofNat_add] at hs₂; exact hs₂))
    rwa [List.length_append, ← Nat.add_assoc] at this

/-- A probe of `sp` itself. -/
theorem probe : DescRun lbl [.probe] 0 0 := by
  intro R p _ post k s hc ha hr hout
  refine probe_run (CodeAt.head hc) ha
    (by simpa using hr 0 (Nat.le_refl _) (Nat.le_refl _) rfl) ?_
  simpa [stepProg] using hout s (by simpa using Moved.refl s)

/-- `sub sp, sp, #n` and a probe of the new `sp`. -/
theorem downProbe {n : Nat} (h16 : n % 16 = 0) (hn : 0 < n) (hlt : n < 2 ^ 64) :
    DescRun lbl [.down n, .probe] n 16 := by
  have := (downs (lbl := lbl) (L := [n]) (by simpa using h16) (by simpa using hlt) 16).append
    (probe (lbl := lbl)) (by simpa using h16) (by simp; omega)
  simpa using this

/-- Pieces, each `sub sp` and a probe. -/
theorem pieces : ∀ {L : List Nat}, (∀ n ∈ L, n % 16 = 0 ∧ 0 < n) → L.sum < 2 ^ 64 →
    DescRun lbl (L.flatMap fun n => [.down n, .probe]) L.sum 16
  | [], _, _ => by simpa using nil (lbl := lbl) 16
  | n :: L, h, hlt => by
    have hn := h n (by simp)
    simp only [List.sum_cons] at hlt
    have := (downProbe (lbl := lbl) hn.1 hn.2 (by omega)).append
      (pieces (fun m (hm : m ∈ L) => h m (List.mem_cons_of_mem _ hm)) (by omega)) hn.1
      (by omega)
    simpa using this

/-- The probe loop of `q` pages. -/
theorem loop {q : Nat} (hq : 0 < q) (hlt : 4096 * q < 2 ^ 64) :
    DescRun lbl [.probeLoop q] (4096 * q) 16 := by
  intro R p _ post k s hc ha hr hout
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, stepProg] at hc hout
  refine loopProg_run hq (by omega) hc ha (fun i h1 h2 => hr _ (by omega) (by
    exact Nat.mul_le_mul_left _ h2) (by omega)) fun s' hs' => hout s' (Moved.of_loop hs')

/-- **A probed descent of `d` bytes.** -/
theorem probedDescent {d : Nat} (h16 : d % 16 = 0) (hlt : d < 2 ^ 64) :
    DescRun lbl (Frame.probedDescent d) d 16 := by
  unfold Frame.probedDescent
  split
  · have := pieces (lbl := lbl) (L := probedPieces d)
      (fun n hn => ⟨probedPieces_mod16 h16 n hn, probedPieces_pos d n hn⟩)
      (by rw [probedPieces_sum]; exact hlt)
    rwa [probedPieces_sum] at this
  · rename_i hge
    have hL : loopMin = 65536 := rfl
    have hPI : probeInterval = 4096 := rfl
    simp only [hPI]
    have hq : 0 < d / 4096 := by omega
    have hd := Nat.div_add_mod d 4096
    have hl := loop (lbl := lbl) hq (by omega)
    split
    · have := hl.append (nil 16) (by omega) (by omega)
      simp only [List.append_nil, Nat.add_zero] at this
      rwa [show 4096 * (d / 4096) = d by omega] at this
    · have := hl.append (downProbe (lbl := lbl) (n := d % 4096) (by omega) (by omega)
        (by omega)) (by omega) (by omega)
      simp only [List.singleton_append] at this
      rwa [hd] at this

/-- **The descent of the body area, `d` bytes.** -/
theorem descentSteps {d : Nat} (h16 : d % 16 = 0) (hlt : d < 2 ^ 64) :
    DescRun lbl (Frame.descentSteps d) d 16 := by
  unfold Frame.descentSteps
  split
  · have := downs (lbl := lbl) (Adjust.pieces_mod16 h16) (by rw [Adjust.pieces_sum]; exact hlt) 16
    rwa [Adjust.pieces_sum] at this
  · exact probedDescent h16 hlt

/-- **A `twoStep` frame's body descent, `d` bytes** (probed whatever its size with a dynamic
area). -/
theorem bodyDescent {dyn : Bool} {d : Nat} (h16 : d % 16 = 0) (hlt : d < 2 ^ 64) :
    DescRun lbl (Frame.bodyDescent dyn d) d 16 := by
  unfold Frame.bodyDescent
  split
  · exact probedDescent h16 hlt
  · exact descentSteps h16 hlt

/-- **A recordless frame's header probe, then the body area's descent.** -/
theorem header {pad d : Nat} (h16 : d % 16 = 0) (hlt : d < 2 ^ 64) :
    DescRun lbl (headerProbe pad d ++ Frame.descentSteps d) d
      (if pad ≠ 0 ∧ probeMin ≤ d then 0 else 16) := by
  unfold headerProbe
  split
  · have := (probe (lbl := lbl)).append (descentSteps (lbl := lbl) h16 hlt) rfl (by omega)
    simpa using this
  · simpa using descentSteps (lbl := lbl) h16 hlt

end DescRun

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
`sp = E − storeDepth`: the saves, `add x29, sp, #0` when `fp`, then the descent `D` by `A`
(`DescRun`), its probes readable once the saves are done. `sp` ends `storeDepth + A` below `E`,
`x29` is the saves' `sp` when `fp`, the save areas hold the entry values, and nothing else
changes but `x16`. -/
theorem rest_run {cfg : FrameConfig} {t s : MachineData} {Rest : Mem 64 → Prop} {k : Nat}
    {lbl : Kraken.Label} {fp : Bool} {D : List Step} {A lo : Nat}
    (hc : CodeAt p k ((geometry cfg).saveProg.prog ++ ((geometry cfg).gpSaveProg.prog ++
      ((if fp then [Step.setFp] else []) ++ D).flatMap (stepProg lbl))))
    (hD : DescRun lbl D A lo)
    (ha : SpAligned s) (hsp : s.regs.SP.toBitVec = below t.regs.SP.toBitVec cfg.storeDepth)
    (hregs : ∀ r, r ≠ .X16 → s.regs.getXReg r = t.regs.getXReg r)
    (hm : s.dmem =⋆ Owned cfg.G (below t.regs.SP.toBitVec cfg.G) ⋆
      Owned cfg.Sv (below t.regs.SP.toBitVec (cfg.G + cfg.Sv)) ⋆ Rest)
    (hread : ∀ m, (m =⋆ (geometry cfg).GpArea t ⋆ (geometry cfg).SaveArea t ⋆ Rest) →
      ∀ e, lo ≤ e → e ≤ A → e % 16 = 0 →
        Readable m (below t.regs.SP.toBitVec (cfg.storeDepth + e)))
    (h : ∀ s', s'.status = s.status → s'.pauth = s.pauth → s'.tpidrEL0 = s.tpidrEL0 →
      s'.excl = s.excl → s'.unknownMem = s.unknownMem →
      s'.regs.SP.toBitVec = below t.regs.SP.toBitVec (cfg.storeDepth + A) →
      s'.regs.X29 = (if fp then s.regs.SP else t.regs.X29) →
      (∀ r, r ≠ .X16 → r ≠ .X29 → s'.regs.getXReg r = t.regs.getXReg r) →
      (s'.dmem =⋆ (geometry cfg).GpArea t ⋆ (geometry cfg).SaveArea t ⋆ Rest) →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + ((geometry cfg).saveProg.prog ++
        ((geometry cfg).gpSaveProg.prog ++
          ((if fp then [Step.setFp] else []) ++ D).flatMap (stepProg lbl))).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  rw [← List.append_assoc] at hc h
  refine saves_run (CodeAt.left hc) ha hsp (fun r h1 h2 _ => hregs r h1) hm fun m hm' => ?_
  have hc' := CodeAt.right hc
  rw [List.flatMap_append] at hc' h
  have hlen : ∀ x y z : Code, k + (x ++ (y ++ z)).length = k + x.length + y.length + z.length :=
    fun x y z => by simp [Nat.add_assoc]
  rw [hlen] at h
  -- The descent, from the state the saves and `setFp` leave.
  have downs : ∀ (s₁ : MachineData) (j : Nat), s₁.status = s.status → s₁.pauth = s.pauth →
      s₁.tpidrEL0 = s.tpidrEL0 → s₁.excl = s.excl → s₁.unknownMem = s.unknownMem →
      s₁.regs.SP = s.regs.SP →
      s₁.regs.X29 = (if fp then s.regs.SP else t.regs.X29) →
      (∀ r, r ≠ .X16 → r ≠ .X29 → s₁.regs.getXReg r = t.regs.getXReg r) →
      s₁.dmem = m → j = ((if fp then [Step.setFp] else []).flatMap (stepProg lbl)).length →
      CodeAt p (k + ((geometry cfg).saveProg.prog ++ (geometry cfg).gpSaveProg.prog).length + j)
        (D.flatMap (stepProg lbl)) →
      ARun R p post ⟨s₁, p.toExecutable.addrOf
        (k + ((geometry cfg).saveProg.prog ++ (geometry cfg).gpSaveProg.prog).length + j)⟩ := by
    intro s₁ j hst hpa htp hex hun hsp₁ h29 hr hdm hj hcd
    have ha₁ : SpAligned s₁ := by simpa [SpAligned, hsp₁] using ha
    refine hD R p post _ s₁ hcd ha₁ (fun e h1 h2 h3 => ?_) fun s' hs' => ?_
    · have hb : s₁.regs.SP.toBitVec - BitVec.ofNat 64 e =
          below t.regs.SP.toBitVec (cfg.storeDepth + e) := by
        rw [hsp₁, hsp]; simp only [below, BitVec.sub_sub, BitVec.ofNat_add]
      rw [hdm, hb]
      exact hread m hm' e h1 h2 h3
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
registers, the exclusive monitor and the UNKNOWN bytes as on entry, `sp` at the body's `B`, `x29`
at the record with a frame pointer and the caller's without a record, every register but `x16` and
`x29` as on entry, and memory the frame's parts, the body area (owned), the callees' reservation
and the rest `R`. Every shape's prologue ends here (`enter_of_out` gives `EnterContract`'s
postcondition from it). -/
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

/-- `below E k` as a natural number. -/
theorem below_toNat {E : BitVec 64} {k : Nat} (h : k ≤ E.toNat) :
    (below E k).toNat = E.toNat - k := by
  rw [← ofNat_sub_toNat E h, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := E.isLt; omega)

/-- **8 readable bytes `j` below `E`** inside `n ≤ N` owned bytes from `N` below `E`. -/
theorem readable_below {m : Mem 64} {E : BitVec 64} {n N j : Nat} (h : Owned n (below E N) m)
    (hN : N ≤ E.toNat) (hjN : j ≤ N) (hn : N - j + 8 ≤ n) (hnN : n ≤ N) :
    Readable m (below E j) :=
  Readable.of_owned_in h (by rw [below_toNat hN, below_toNat (by omega)]; omega)
    (by rw [below_toNat hN, below_toNat (by omega)]; omega)
    (by rw [below_toNat hN]; have := E.isLt; omega)

namespace FrameConfig

variable (cfg : FrameConfig)

/-! The prologue's and the epilogue's steps, per shape. -/

theorem prologue_twoStep (h : cfg.shape = .twoStep) : cfg.prologue =
    .pushRecord cfg.P ::
      ((if cfg.fp then [.setFp] else []) ++ bodyDescent cfg.dynamic cfg.A_b) := by
  simp [prologue, prologueOf, h]

/-- **A dynamic frame's prologue**: the record's push, `add x29, sp, #0`, and the body area's
descent probed whatever its size (`bodyDescent`). -/
theorem prologue_dyn (hd : cfg.dynamic = true) (hv : cfg.layoutValid = true) :
    cfg.prologue = [.pushRecord cfg.P, .setFp] ++ probedDescent cfg.A_b := by
  rw [cfg.prologue_twoStep (cfg.dynamic_shape hd hv), cfg.dynamic_fp hd, hd]; rfl

/-- **A dynamic frame's prologue ends with a probe of the body's `sp`** (`B = E − N`): with a
body area, its last step is a probe after steps that move `sp` by `N` in all, or the probe loop
of `A_b / 4096` pages after the record's push, whose last iteration moves `sp` to `B` and probes
it. (With no body area, `B = E − P` is the record's address, which its push wrote.) So the body
starts from a touched `sp`, and a first allocation, which probes at most a page below it
(`dynProbeAddrs_chain`), keeps the 4 KiB stride. -/
theorem prologue_dyn_probe (hd : cfg.dynamic = true) (hv : cfg.layoutValid = true)
    (hA : 0 < cfg.A_b) :
    (∃ l, cfg.prologue = l ++ [.probe] ∧ Step.total l = cfg.N) ∨
      (cfg.A_b % probeInterval = 0 ∧
        cfg.prologue = [.pushRecord cfg.P, .setFp, .probeLoop (cfg.A_b / probeInterval)]) := by
  rw [cfg.prologue_dyn hd hv]
  have hN : cfg.N = cfg.P + cfg.A_b := rfl
  rcases probedDescent_last hA with ⟨l, hl, ht⟩ | ⟨hm, hl⟩
  · refine .inl ⟨[.pushRecord cfg.P, .setFp] ++ l, by rw [hl, List.append_assoc], ?_⟩
    rw [Step.total_append, ht]
    simp [Step.total, Step.amount, hN]
  · exact .inr ⟨hm, by rw [hl]; rfl⟩

theorem prologue_onePush (h : cfg.shape = .onePush) : cfg.prologue =
    .pushRecord cfg.N :: ((if cfg.fp then [.setFp] else []) ++ []) := by
  simp [prologue, prologueOf, h]

theorem prologue_noRecord (h : cfg.shape = .noRecord) : cfg.prologue =
    (if cfg.P = 0 then [] else
      .down cfg.P :: headerProbe (cfg.P - cfg.recordSize - cfg.Sv - cfg.G) cfg.A_b) ++
      descentSteps cfg.A_b := by
  simp [prologue, prologueOf, h]

theorem prologue_empty (h : cfg.shape = .empty) : cfg.prologue = [] := by
  simp [prologue, prologueOf, h]

/-- Without realignment, `B = E − N`. -/
theorem bodySp_static (h : cfg.realign = false) {E : BitVec 64} (hN : cfg.N ≤ E.toNat) :
    (geometry cfg).bodySp E = below E cfg.N := by
  rw [Geometry.bodySp, geometry_bodyFromE, bodyFromE_static _ h]
  exact ofNat_sub_toNat E hN

/-- `B = E − N − gap`. -/
theorem bodySp_gap {E : BitVec 64} (hN : cfg.N ≤ E.toNat) :
    (geometry cfg).bodySp E = below E (cfg.N + cfg.gap E.toNat) := by
  have := cfg.bodyFromE_add hN
  rw [Geometry.bodySp, geometry_bodyFromE, ← ofNat_sub_toNat E (by omega)]
  congr 1; omega

/-- The save area's padding is 0 or 8 bytes. -/
theorem pad_eight (h : cfg.P - cfg.recordSize - cfg.Sv - cfg.G ≠ 0) :
    8 ≤ cfg.P - cfg.recordSize - cfg.Sv - cfg.G := by
  have := cfg.P_mod16; have := cfg.P_ge; have := (cfg.G_le).2
  have hS : cfg.Sv % 8 = 0 := by simp [Sv]
  have hr : cfg.recordSize % 8 = 0 := by unfold recordSize; split <;> rfl
  omega

end FrameConfig

section

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {post : MachineState → Prop}

omit [PACFunction] in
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

/-- **A prologue that pushes the record** (`onePush`, `twoStep`): `stp x29, x30, [sp, #-n]!`,
the saves at `sp = E − n`, `add x29, sp, #0` with a frame pointer, then the descent `D` by `A`,
with `n + A = N` and the record at `E − n`; a descent that probes (`lo ≤ A`) is the body
area's, at `B = E − N`. -/
theorem enter_push_run {c : CheckedFrameConfig} {lbl : Kraken.Label}
    (hre : c.cfg.realign = false) {n : Nat} {D : List Step} {A lo : Nat}
    (hpro : c.cfg.prologue = .pushRecord n :: ((if c.cfg.fp then [.setFp] else []) ++ D))
    (hD : DescRun lbl D A lo)
    (hrecE : c.cfg.recordFromE = some n) (hdepth : c.cfg.storeDepth = n)
    (hfpE : c.cfg.fpToCfa = if c.cfg.fp then some n else none)
    (hn16 : n % 16 = 0) (hsum : n + A = c.cfg.N)
    (hbody : lo ≤ A → 8 ≤ lo ∧ (geometry c.cfg).bodyBase = 0 ∧ A = c.cfg.A_b)
    {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) Rm ra t)
    (hc : CodeAt p 0 (enter c lbl).prog)
    (h : ∀ s, EnterOut c.cfg e Rm ra t s →
      ARun R p post ⟨s, p.toExecutable.addrOf (enter c lbl).prog.length⟩) :
    ARun R p post ⟨t, p.toExecutable.addrOf 0⟩ := by
  have hrec : c.cfg.record = true := by
    cases hr : c.cfg.record
    · simp [FrameConfig.recordFromE, hr] at hrecE
    · rfl
  have hE := hcall.1
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have hm := enter_mem hroom hcall
  have hlt := t.regs.SP.toBitVec.isLt
  have hprog : (enter c lbl).prog = pushProg n ++ ((geometry c.cfg).saveProg.prog ++
      ((geometry c.cfg).gpSaveProg.prog ++ (((if c.cfg.fp then [Step.setFp] else []) ++
        D).flatMap (stepProg lbl)))) := by
    show (geometry c.cfg).enterProg lbl = _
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
  refine rest_run (t := t) (CodeAt.right hc) hD
    (aligned_sub hE hn16) (by simp [hdepth])
    (fun r _ => by simp) (by ecancel) (fun m' hm' j h1 h2 h3 => ?_)
    fun s' hst hpa htp hex hun hsp h29 hregs hm' => ?_
  · obtain ⟨h8, hbase, hA⟩ := hbody (by omega)
    obtain ⟨R', hb⟩ : ∃ R', m' =⋆ Owned c.cfg.A_b
        ((geometry c.cfg).bodyAddr t.regs.SP.toBitVec) ⋆ R' := ⟨_, by ecancel⟩
    refine Readable.sep_left hb fun x hx => ?_
    have hba : (geometry c.cfg).bodyAddr t.regs.SP.toBitVec = below t.regs.SP.toBitVec c.cfg.N := by
      rw [Geometry.bodyAddr, hbase, c.cfg.bodySp_static hre hN]; simp
    rw [hba] at hx
    exact readable_below hx hN (by omega) (by omega) (by omega)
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
frame pointer, then the descent of the body area (`descentSteps`, probed from 1 KiB). -/
theorem enter_twoStep_run {c : CheckedFrameConfig} {lbl : Kraken.Label}
    (hsh : c.cfg.shape = .twoStep) {e : Nat}
    {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) Rm ra t)
    (hc : CodeAt p 0 (enter c lbl).prog)
    (h : ∀ s, EnterOut c.cfg e Rm ra t s →
      ARun R p post ⟨s, p.toExecutable.addrOf (enter c lbl).prog.length⟩) :
    ARun R p post ⟨t, p.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hre, -⟩ := c.cfg.shape_twoStep hsh
  obtain ⟨-, hbase, hrecE, hdepth, hfpE, -⟩ :=
    (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.2.1 hsh
  simp only [geometry_recordFromE, geometry_storeDepth, geometry_fpToCfa, geometry_P]
    at hrecE hdepth hfpE
  have hlt := t.regs.SP.toBitVec.isLt
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  exact enter_push_run hre (c.cfg.prologue_twoStep hsh)
    (DescRun.bodyDescent c.cfg.A_b_mod16 (by omega)) hrecE hdepth hfpE c.cfg.P_mod16 rfl
    (fun _ => ⟨by decide, hbase, rfl⟩) hroom hcall hc h

/-- **The `onePush` prologue**: `stp x29, x30, [sp, #-N]!`, the saves, and `add x29, sp, #0`
with a frame pointer. -/
theorem enter_onePush_run {c : CheckedFrameConfig} {lbl : Kraken.Label}
    (hsh : c.cfg.shape = .onePush) {e : Nat}
    {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) Rm ra t)
    (hc : CodeAt p 0 (enter c lbl).prog)
    (h : ∀ s, EnterOut c.cfg e Rm ra t s →
      ARun R p post ⟨s, p.toExecutable.addrOf (enter c lbl).prog.length⟩) :
    ARun R p post ⟨t, p.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hre, -⟩ := c.cfg.shape_onePush hsh
  obtain ⟨-, -, hrecE, hdepth, hfpE, -⟩ :=
    (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.1 hsh
  simp only [geometry_recordFromE, geometry_storeDepth, geometry_fpToCfa, geometry_N]
    at hrecE hdepth hfpE
  exact enter_push_run hre (c.cfg.prologue_onePush hsh) (DescRun.nil 16) hrecE hdepth hfpE
    c.cfg.N_mod16 rfl (fun h => absurd h (by decide)) hroom hcall hc h

/-- **The `noRecord` prologue with saves** (`P ≠ 0`): `sub sp, sp, #P`, the saves, the header's
probe of the padding (`headerProbe`), then the descent of the body area. -/
theorem enter_noRecord_run {c : CheckedFrameConfig} {lbl : Kraken.Label}
    (hsh : c.cfg.shape = .noRecord)
    (hP : c.cfg.P ≠ 0) {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) Rm ra t)
    (hc : CodeAt p 0 (enter c lbl).prog)
    (h : ∀ s, EnterOut c.cfg e Rm ra t s →
      ARun R p post ⟨s, p.toExecutable.addrOf (enter c lbl).prog.length⟩) :
    ARun R p post ⟨t, p.toExecutable.addrOf 0⟩ := by
  obtain ⟨hrec, -⟩ := c.cfg.shape_noRecord hsh
  have hre : c.cfg.realign = false := by
    cases hr : c.cfg.realign
    · rfl
    · rw [c.cfg.fp_record (c.cfg.realign_fp hr)] at hrec; cases hrec
  obtain ⟨-, hbase, hrecE, hfpE, hdepth, -⟩ :=
    (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.1 hsh
  simp only [geometry_recordFromE, geometry_storeDepth, geometry_fpToCfa, geometry_P]
    at hrecE hdepth hfpE
  have hE := hcall.1
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have hm := enter_mem hroom hcall
  have hlt := t.regs.SP.toBitVec.isLt
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hP16 := c.cfg.P_mod16
  have hrs : c.cfg.recordSize = 0 := by simp [FrameConfig.recordSize, hrec]
  have hD := DescRun.header (lbl := lbl) (pad := c.cfg.P - c.cfg.recordSize - c.cfg.Sv - c.cfg.G)
    c.cfg.A_b_mod16 (show c.cfg.A_b < 2 ^ 64 by omega)
  have hprog : (enter c lbl).prog = allocProg c.cfg.P ++ ((geometry c.cfg).saveProg.prog ++
      ((geometry c.cfg).gpSaveProg.prog ++ (((if false then [Step.setFp] else []) ++
        (headerProbe (c.cfg.P - c.cfg.recordSize - c.cfg.Sv - c.cfg.G) c.cfg.A_b ++
          descentSteps c.cfg.A_b)).flatMap (stepProg lbl)))) := by
    show (geometry c.cfg).enterProg lbl = _
    rw [Geometry.enterProg_eq, geometry_prologue, c.cfg.prologue_noRecord hsh]
    simp only [hP, ↓reduceIte, List.cons_append]
    rfl
  rw [hprog] at hc h
  unfold FrameOwned at hm
  simp only [Geometry.RecordOwned, geometry_recordFromE, hrecE] at hm
  refine allocProg_run (d := c.cfg.P) (by omega) (CodeAt.left hc) hE fun s₁ hs₁ => ?_
  have hm₁ := Moved.of_regsOut hs₁
  refine rest_run (t := t) (CodeAt.right hc) hD
    (hm₁.aligned (aligned_sub hE hP16))
    (by rw [hm₁.2.2.2.2.2.1, hdepth]) (fun r hr => hm₁.2.2.2.2.2.2 r hr)
    (by rw [dmem_of_memory hm₁.1]; ecancel) (fun m' hm' j h1 h2 h3 => ?_)
    fun s' hst hpa htp hex hun hsp h29 hregs hm' => ?_
  · rw [hdepth]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · -- The header's probe: the padding, at `E − P`.
      have hpad : c.cfg.P - c.cfg.recordSize - c.cfg.Sv - c.cfg.G ≠ 0 := by
        intro hz; simp [hz] at h1
      have h8 := c.cfg.pad_eight hpad
      obtain ⟨R', hb⟩ : ∃ R', m' =⋆ Owned (geometry c.cfg).padSize
          (below t.regs.SP.toBitVec ((geometry c.cfg).P - (geometry c.cfg).recordSize)) ⋆ R' :=
        ⟨_, by ecancel⟩
      refine Readable.sep_left hb fun x hx => ?_
      rw [geometry_padSize, geometry_P, geometry_recordSize, hrs, Nat.sub_zero] at hx
      exact readable_below hx (by omega) (Nat.le_refl _) (by omega) (by omega)
    · -- The body area's probes.
      have hj16 : 16 ≤ j := by omega
      obtain ⟨R', hb⟩ : ∃ R', m' =⋆ Owned c.cfg.A_b
          ((geometry c.cfg).bodyAddr t.regs.SP.toBitVec) ⋆ R' := ⟨_, by ecancel⟩
      refine Readable.sep_left hb fun x hx => ?_
      have hba : (geometry c.cfg).bodyAddr t.regs.SP.toBitVec =
          below t.regs.SP.toBitVec c.cfg.N := by
        rw [Geometry.bodyAddr, hbase, c.cfg.bodySp_static hre hN]; simp
      rw [hba] at hx
      exact readable_below hx hN (by omega) (by omega) (by omega)
  have := h s' ⟨hst.trans hm₁.2.1, hpa.trans hm₁.2.2.1, htp.trans hm₁.2.2.2.1,
    hex.trans hm₁.2.2.2.2.1, hun.trans (unknownMem_of_memory hm₁.1), ?_,
    ?_, fun _ => by simpa using h29, hregs, ?_⟩
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  · rw [hsp, hdepth, ← hNd, c.cfg.bodySp_static hre hN]
  · intro f hf
    rw [geometry_fpToCfa, hfpE] at hf
    cases hf
  · unfold FrameParts
    simp only [Geometry.RecordCell, geometry_recordFromE, hrecE]
    simp only [geometry_A_b] at hm' ⊢
    ecancel

/-- **A prologue without saves** (`empty`, and `noRecord` with `P = 0`): the descent of the body
area. -/
theorem enter_noSave_run {c : CheckedFrameConfig} {lbl : Kraken.Label}
    (hsh : c.cfg.shape = .empty ∨ (c.cfg.shape = .noRecord ∧ c.cfg.P = 0)) {e : Nat}
    {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) Rm ra t)
    (hc : CodeAt p 0 (enter c lbl).prog)
    (h : ∀ s, EnterOut c.cfg e Rm ra t s →
      ARun R p post ⟨s, p.toExecutable.addrOf (enter c lbl).prog.length⟩) :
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
  have hbase : (geometry c.cfg).bodyBase = 0 := by
    simp [geometry_bodyBase, FrameConfig.bodyBase, hshape]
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
  have hL : c.cfg.prologue = descentSteps c.cfg.A_b := by
    rcases hsh with hsh | ⟨hsh, -⟩
    · rw [c.cfg.prologue_empty hsh]
      have : c.cfg.A_b = 0 := by have := c.cfg.shape_empty hsh; omega
      rw [this]; rfl
    · rw [c.cfg.prologue_noRecord hsh]; simp [hP]
  have hprog : (enter c lbl).prog = (geometry c.cfg).saveProg.prog ++
      ((geometry c.cfg).gpSaveProg.prog ++ (((if false then [Step.setFp] else []) ++
        descentSteps c.cfg.A_b).flatMap (stepProg lbl))) := by
    have h1 : (geometry c.cfg).saveProg.prog = [] := by
      simp only [Geometry.saveProg, hsv, List.map_nil]; rfl
    have h2 : (geometry c.cfg).gpSaveProg.prog = [] := by
      simp only [Geometry.gpSaveProg, hgp]; rfl
    show (geometry c.cfg).enterProg lbl = _
    rw [Geometry.enterProg_eq, geometry_prologue, hL, h1, h2]
    cases descentSteps c.cfg.A_b <;> rfl
  rw [hprog] at hc h
  unfold FrameOwned at hm
  simp only [Geometry.RecordOwned, geometry_recordFromE, hrecE] at hm
  refine rest_run (t := t) hc (DescRun.descentSteps c.cfg.A_b_mod16 (show c.cfg.A_b < 2 ^ 64 by
      omega)) hE (by rw [hdepth]; simp [below])
    (fun r _ => rfl) (by ecancel) (fun m' hm' j h1 h2 h3 => ?_)
    fun s' hst hpa htp hex hun hsp h29 hregs hm' => ?_
  · obtain ⟨R', hb⟩ : ∃ R', m' =⋆ Owned c.cfg.A_b
        ((geometry c.cfg).bodyAddr t.regs.SP.toBitVec) ⋆ R' := ⟨_, by ecancel⟩
    refine Readable.sep_left hb fun x hx => ?_
    have hba : (geometry c.cfg).bodyAddr t.regs.SP.toBitVec = below t.regs.SP.toBitVec c.cfg.N := by
      rw [Geometry.bodyAddr, hbase, c.cfg.bodySp_static hre hN]; simp
    rw [hba] at hx
    rw [hdepth]
    exact readable_below hx hN (by omega) (by omega) (by omega)
  have := h s' ⟨hst, hpa, htp, hex, hun, ?_, ?_, fun _ => by simpa using h29, hregs, ?_⟩
  · simpa using this
  · rw [hsp, hdepth, Nat.zero_add, c.cfg.bodySp_static hre hN, hNd, hP, Nat.zero_add]
  · intro f hf
    rw [geometry_fpToCfa, hfpE] at hf
    cases hf
  · unfold FrameParts
    simp only [Geometry.RecordCell, geometry_recordFromE, hrecE]
    simp only [geometry_A_b] at hm' ⊢
    ecancel

/-- **The `realigned` prologue**, from its steps `[push, setFp] ++ D ++ [realign a k, probe]`:
`stp x29, x30, [sp, #-P]!`, the saves, `add x29, sp, #0`, the descent `D` by `A` (probed), then
`x16 := sp − n` (`a`'s amount `n`, `A + n = A_b`) and `and sp, x16, #-2^k`, which puts `sp` at
the body's `B`, `alignDown (E − N) 2^k`, and a probe of `B`. The gap above `B` stays owned. -/
theorem enter_realigned_gen {c : CheckedFrameConfig} {lbl : Kraken.Label}
    (hsh : c.cfg.shape = .realigned) {D : List Step} {A : Nat} {a : Adjust}
    (hpro : c.cfg.prologue =
      [.pushRecord c.cfg.P, .setFp] ++ D ++ [.realign a c.cfg.maxLog2Align, .probe])
    (hD : DescRun lbl D A 16) (hA16 : A % 16 = 0) (hAa : A + a.pieces.sum = c.cfg.A_b)
    (henc : a.Encodable) {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) Rm ra t)
    (hc : CodeAt p 0 (enter c lbl).prog)
    (h : ∀ s, EnterOut c.cfg e Rm ra t s →
      ARun R p post ⟨s, p.toExecutable.addrOf (enter c lbl).prog.length⟩) :
    ARun R p post ⟨t, p.toExecutable.addrOf 0⟩ := by
  have hre := c.cfg.shape_realigned hsh
  have hrec : c.cfg.record = true := c.cfg.fp_record (c.cfg.realign_fp hre)
  have hk : c.cfg.maxLog2Align < 64 := by have := (c.cfg.check_spec.1 c.valid).2.1; omega
  obtain ⟨hbody, hbase, hrecE, hdepth, hfpE, -⟩ :=
    (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.2.2 hsh
  simp only [geometry_recordFromE, geometry_storeDepth, geometry_fpToCfa, geometry_P,
    geometry_bodyFromE, geometry_N] at hbody hrecE hdepth hfpE
  have hE := hcall.1
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have hgap : c.cfg.gap t.regs.SP.toBitVec.toNat ≤ c.cfg.realignMax :=
    c.cfg.realignGap_le hE hN
  have hNg : c.cfg.N + c.cfg.gap t.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat := by
    simp only [geometry_N] at hroom; omega
  have hm := enter_mem hroom hcall
  have hlt := t.regs.SP.toBitVec.isLt
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hP16 := c.cfg.P_mod16
  have hB := c.cfg.bodySp_gap hN
  have hprog : (enter c lbl).prog = (pushProg c.cfg.P ++ ((geometry c.cfg).saveProg.prog ++
      ((geometry c.cfg).gpSaveProg.prog ++ (((if true then [Step.setFp] else []) ++
        D).flatMap (stepProg lbl))))) ++
      (realignProg a c.cfg.maxLog2Align ++ [probeInstr]) := by
    show (geometry c.cfg).enterProg lbl = _
    rw [Geometry.enterProg_eq, geometry_prologue, hpro]
    simp [stepProg, List.flatMap_append]
  rw [hprog] at hc h
  have hc₁ := CodeAt.left hc
  have hc₂ := CodeAt.right hc
  rw [List.length_append, ← Nat.add_assoc, show (pushProg c.cfg.P).length = 1 from rfl] at hc₂
  unfold FrameOwned at hm
  simp only [Geometry.RecordOwned, geometry_recordFromE, hrecE] at hm
  -- The gap and the body area, `[B, E − P)`, one owned block.
  have hblock : ∀ m Q, (m =⋆ Owned ((geometry c.cfg).gap t.regs.SP.toBitVec.toNat)
        ((geometry c.cfg).bodySp t.regs.SP.toBitVec + .ofNat 64 (geometry c.cfg).A_b) ⋆
        Owned c.cfg.A_b ((geometry c.cfg).bodyAddr t.regs.SP.toBitVec) ⋆ Q) →
      m =⋆ Owned (c.cfg.A_b + c.cfg.gap t.regs.SP.toBitVec.toNat)
        (below t.regs.SP.toBitVec (c.cfg.N + c.cfg.gap t.regs.SP.toBitVec.toNat)) ⋆ Q := by
    intro m Q hmq
    rw [Owned.split _ _ _ (by omega), ← hB]
    have hba : (geometry c.cfg).bodyAddr t.regs.SP.toBitVec =
        (geometry c.cfg).bodySp t.regs.SP.toBitVec := by
      rw [Geometry.bodyAddr, hbase]; simp
    rw [hba] at hmq
    simp only [geometry_gap, geometry_A_b] at hmq
    rwa [sep_comm (Owned c.cfg.A_b _)]
  refine push_run (n := c.cfg.P) (Rest := Owned c.cfg.G (below t.regs.SP.toBitVec c.cfg.G) ⋆
      Owned c.cfg.Sv (below t.regs.SP.toBitVec (c.cfg.G + c.cfg.Sv)) ⋆
      Owned (geometry c.cfg).padSize
        (below t.regs.SP.toBitVec ((geometry c.cfg).P - (geometry c.cfg).recordSize)) ⋆
      Owned ((geometry c.cfg).gap t.regs.SP.toBitVec.toNat)
        ((geometry c.cfg).bodySp t.regs.SP.toBitVec + .ofNat 64 (geometry c.cfg).A_b) ⋆
      Owned c.cfg.A_b ((geometry c.cfg).bodyAddr t.regs.SP.toBitVec) ⋆
      Reserve e ((geometry c.cfg).bodySp t.regs.SP.toBitVec) ⋆ Rm)
    (CodeAt.left hc₁) hE (by ecancel) fun m hm1 => ?_
  refine rest_run (t := t) (fp := true) (CodeAt.right hc₁) hD
    (aligned_sub hE hP16) (by simp [hdepth])
    (fun r _ => by simp) (by ecancel) (fun m' hm' j h1 h2 h3 => ?_)
    fun s' hst hpa htp hex hun hsp h29 hregs hm' => ?_
  · obtain ⟨R', hb⟩ : ∃ R', m' =⋆ Owned ((geometry c.cfg).gap t.regs.SP.toBitVec.toNat)
        ((geometry c.cfg).bodySp t.regs.SP.toBitVec + .ofNat 64 (geometry c.cfg).A_b) ⋆
        Owned c.cfg.A_b ((geometry c.cfg).bodyAddr t.regs.SP.toBitVec) ⋆ R' := ⟨_, by ecancel⟩
    refine Readable.sep_left (hblock _ _ hb) fun x hx => ?_
    rw [hdepth]
    exact readable_below hx hNg (by omega) (by omega) (by omega)
  have ha' : SpAligned s' := by
    have hE' : t.regs.SP.toBitVec.toNat % 16 = 0 := hE
    have h16 : (c.cfg.P + A) % 16 = 0 := by
      have := c.cfg.A_b_mod16
      omega
    show s'.regs.SP.toBitVec.toNat % 16 = 0
    rw [hsp, hdepth, below_toNat (by omega)]; omega
  refine realignProg_run henc (CodeAt.left hc₂) ha' fun s'' hs'' => ?_
  obtain ⟨hd, hst', hpa', htp', hex', hsp', hx⟩ := hs''
  have hBv : (s'.regs.SP.toBitVec - .ofNat 64 a.pieces.sum) &&&
      -(BitVec.ofNat 64 (2 ^ c.cfg.maxLog2Align)) = (geometry c.cfg).bodySp t.regs.SP.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [and_neg_pow _ hk, hsp, hdepth, Geometry.bodySp, BitVec.toNat_ofNat, geometry_bodyFromE,
      hbody]
    have h1 : below t.regs.SP.toBitVec (c.cfg.P + A) - .ofNat 64 a.pieces.sum =
        below t.regs.SP.toBitVec c.cfg.N := by
      rw [below, below, BitVec.sub_sub, ← BitVec.ofNat_add, hNd, ← hAa, Nat.add_assoc]
    rw [h1, ← ofNat_sub_toNat _ hN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by unfold alignDown; omega)]
  have hsp'' : s''.regs.SP.toBitVec = (geometry c.cfg).bodySp t.regs.SP.toBitVec :=
    hsp'.trans hBv
  have hg16 := c.cfg.gap_mod16 hE hN
  have ha'' : SpAligned s'' := by
    have hE' : t.regs.SP.toBitVec.toNat % 16 = 0 := hE
    have := c.cfg.N_mod16
    show s''.regs.SP.toBitVec.toNat % 16 = 0
    rw [hsp'', hB, below_toNat hNg]
    omega
  refine probe_run (CodeAt.head (CodeAt.right hc₂)) ha'' ?_ ?_
  · -- The probe of `B`: in the gap and the body area, or, both empty, the record's `x29`.
    rw [hsp'', hB, dmem_of_memory hd]
    by_cases hz : c.cfg.A_b + c.cfg.gap t.regs.SP.toBitVec.toNat = 0
    · have hP' : c.cfg.N + c.cfg.gap t.regs.SP.toBitVec.toNat = c.cfg.P := by omega
      rw [hP']
      obtain ⟨R', hb⟩ : ∃ R', s'.dmem =⋆ Cell t.regs.X29 (below t.regs.SP.toBitVec c.cfg.P) ⋆ R' :=
        ⟨_, by ecancel⟩
      exact Readable.sep_left hb fun x hx => Readable.of_cell hx
    · obtain ⟨R', hb⟩ : ∃ R', s'.dmem =⋆ Owned ((geometry c.cfg).gap t.regs.SP.toBitVec.toNat)
          ((geometry c.cfg).bodySp t.regs.SP.toBitVec + .ofNat 64 (geometry c.cfg).A_b) ⋆
          Owned c.cfg.A_b ((geometry c.cfg).bodyAddr t.regs.SP.toBitVec) ⋆ R' :=
        ⟨_, by ecancel⟩
      have h16 : 16 ≤ c.cfg.A_b + c.cfg.gap t.regs.SP.toBitVec.toNat := by
        have := c.cfg.A_b_mod16
        omega
      exact Readable.sep_left (hblock _ _ hb) fun x hx =>
        readable_below hx hNg (Nat.le_refl _) (by omega) (by omega)
  have := h s'' ⟨hst'.trans hst, hpa'.trans hpa, htp'.trans htp, hex'.trans hex,
    (unknownMem_of_memory hd).trans hun, hsp'', ?_, ?_, ?_, ?_⟩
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

/-- **The `realigned` prologue**, probed or not (`realignProbed`). -/
theorem enter_realigned_run {c : CheckedFrameConfig} {lbl : Kraken.Label}
    (hsh : c.cfg.shape = .realigned) {e : Nat}
    {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) Rm ra t)
    (hc : CodeAt p 0 (enter c lbl).prog)
    (h : ∀ s, EnterOut c.cfg e Rm ra t s →
      ARun R p post ⟨s, p.toExecutable.addrOf (enter c lbl).prog.length⟩) :
    ARun R p post ⟨t, p.toExecutable.addrOf 0⟩ := by
  have hlt := t.regs.SP.toBitVec.isLt
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  cases hp : realignProbed c.cfg.A_b c.cfg.maxLog2Align
  · obtain ⟨hpro, -, hsum, henc, -⟩ := c.cfg.realign_step hsh hp
    exact enter_realigned_gen hsh (D := []) (by simpa using hpro) (DescRun.nil 16) rfl
      (by simpa using hsum) (henc (by omega)) hroom hcall hc h
  · exact enter_realigned_gen hsh (c.cfg.realignProbed_step hsh hp)
      (DescRun.probedDescent c.cfg.A_b_mod16 (by omega)) c.cfg.A_b_mod16
      (by simp [Adjust.fromSp_pieces_sum])
      (Adjust.fromSp_encodable (by omega)) hroom hcall hc h

/-- **The prologue runs to `EnterOut`**, shape by shape. -/
theorem enter_run {c : CheckedFrameConfig} {lbl : Kraken.Label} {e : Nat}
    {Rm : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) Rm ra t)
    (hc : CodeAt p 0 (enter c lbl).prog)
    (h : ∀ s, EnterOut c.cfg e Rm ra t s →
      ARun R p post ⟨s, p.toExecutable.addrOf (enter c lbl).prog.length⟩) :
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

/-- **The prologue meets its contract** for every configuration and loop label. -/
theorem enter_correct [PACFunction] (c : CheckedFrameConfig) :
    EnterContract c := by
  intro lbl _ e R ra t hroom hcall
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

theorem epilogue_twoStep (h : cfg.shape = .twoStep) (hd : cfg.dynamic = false) : cfg.epilogue =
    (Adjust.of cfg.A_b).pieces.reverse.map .up ++ [.popRecord cfg.P] := by
  simp [epilogue, epilogueOf, h, hd]

/-- A dynamic frame's epilogue starts from the frame pointer. -/
theorem epilogue_dyn (hd : cfg.dynamic = true) (h : cfg.shape = .twoStep) :
    cfg.epilogue = [Step.fromFp] ++ [.popRecord cfg.P] := by
  simp [epilogue, epilogueOf, h, hd]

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
    g.leaveProg = g.epilogue.flatMap (stepProg defaultProbeLabel) := by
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
    (hc : CodeAt p k ((L.map Step.up).flatMap (stepProg defaultProbeLabel) ++
      (geometry cfg).reloadProg.prog))
    (hL16 : ∀ d ∈ L, d % 16 = 0) (hsum : cfg.storeDepth + L.sum = cfg.N)
    (h : ∀ s', memory s' = memory s → s'.status = s.status → s'.pauth = s.pauth →
      s'.tpidrEL0 = s.tpidrEL0 → s'.excl = s.excl →
      s'.regs.SP.toBitVec = below t.regs.SP.toBitVec cfg.storeDepth →
      (∀ r : CalleeSaved, r ∈ (geometry cfg).saved →
        s'.regs.getXReg r.xreg = t.regs.getXReg r.xreg) →
      (∀ r, r ≠ .X16 → r ∉ (geometry cfg).saved.map CalleeSaved.xreg →
        s'.regs.getXReg r = s.regs.getXReg r) →
      ARun R p post ⟨s', p.toExecutable.addrOf (k +
        ((L.map Step.up).flatMap (stepProg defaultProbeLabel) ++
          (geometry cfg).reloadProg.prog).length)⟩) :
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
  have hprog : (leave c).prog = (L.map Step.up).flatMap (stepProg defaultProbeLabel) ++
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

/-- **An epilogue that starts from the frame pointer** (`realigned`, and `twoStep` with a dynamic
area): `add sp, x29, #0` (`sp` back at the record, `E − P`), the reloads, then
`ldp x29, x30, [sp], #P`. The body's `sp` is never used: `x29` gives the record's address whatever
the realignment or the body's blocks took. -/
theorem leave_fromFp_run {c : CheckedFrameConfig}
    (hepi : c.cfg.epilogue = [Step.fromFp] ++ [.popRecord c.cfg.P])
    {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
    (hrecE : c.cfg.recordFromE = some c.cfg.P)
    (hdepth : c.cfg.storeDepth = c.cfg.P) (hfpE : c.cfg.fpToCfa = some c.cfg.P)
    (hinv : FrameInv c.cfg e Rm ra t s) (hc : CodeAt p 0 (leave c).prog)
    (h : ∀ s', LeaveOut c.cfg ra t s s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (leave c).prog.length⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf 0⟩ := by
  have hprog : (leave c).prog = stepProg defaultProbeLabel .fromFp ++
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

/-- **The `realigned` epilogue** starts from the frame pointer (`leave_fromFp_run`). -/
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
  exact leave_fromFp_run (by simp [FrameConfig.epilogue, epilogueOf, hsh]) hrecE hdepth hfpE
    hinv hc h

/-- **The `twoStep` epilogue of a dynamic frame** starts from the frame pointer
(`leave_fromFp_run`): the body's blocks leave `sp` anywhere below `B`. -/
theorem leave_dyn_run {c : CheckedFrameConfig} (hsh : c.cfg.shape = .twoStep)
    (hd : c.cfg.dynamic = true)
    {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
    (hinv : FrameInv c.cfg e Rm ra t s) (hc : CodeAt p 0 (leave c).prog)
    (h : ∀ s', LeaveOut c.cfg ra t s s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (leave c).prog.length⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, -, hrecE, hdepth, hfpE, -⟩ :=
    (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.2.1 hsh
  simp only [geometry_recordFromE, geometry_storeDepth, geometry_fpToCfa, geometry_P,
    c.cfg.dynamic_fp hd, ↓reduceIte] at hrecE hdepth hfpE
  exact leave_fromFp_run (c.cfg.epilogue_dyn hd hsh) hrecE hdepth hfpE hinv hc h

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
      (stepProg defaultProbeLabel) ++ (geometry c.cfg).reloadProg.prog) ++
      deallocProg c.cfg.P := by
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
      (stepProg defaultProbeLabel) ++ (geometry c.cfg).reloadProg.prog := by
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
    exact leave_pop_run (c.cfg.shape_onePush hsh).2.1 (c.cfg.epilogue_onePush hsh) hrecE hdepth
      (by simp) (by simp)
      hinv hc h
  | twoStep =>
    cases hd : c.cfg.dynamic
    case true => exact leave_dyn_run hsh hd hinv hc h
    obtain ⟨-, -, hrecE, hdepth, -, -⟩ :=
      (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.2.1 hsh
    simp only [geometry_recordFromE, geometry_storeDepth, geometry_P] at hrecE hdepth
    exact leave_pop_run (c.cfg.shape_twoStep hsh).2.1 (c.cfg.epilogue_twoStep hsh hd) hrecE hdepth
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
def enterVerified (c : CheckedFrameConfig) (lbl : Kraken.Label := defaultProbeLabel) :
    VerifiedAsm.Verified (alignedMachine SymbolResolver.empty) FrameGhost where
  toFragment := enter c lbl
  pre _ g s := s = g.entry ∧
    (geometry c.cfg).N + c.cfg.realignMax + g.e ≤ g.entry.regs.SP.toBitVec.toNat ∧
    AAPCS64.Call (stackNeed c.cfg g.e g.entry) g.R g.ra g.entry
  post _ g _ s' := FrameInv c.cfg g.e g.R g.ra g.entry s' ∧ SameArgs g.entry s' ∧ SpAligned s'
  closed := enter_closed c lbl
  spec l g := fun s ⟨hs, hroom, hcall⟩ => by
    subst hs
    letI := l
    exact eventually_weaken _ _ _ _ (fun _ ⟨hpc, hi, ha, hsp, hag⟩ => ⟨hpc, ⟨hi, ha, hsp⟩, hag⟩)
      (enter_correct c lbl g.e g.R g.ra g.entry hroom hcall g.entry rfl)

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
