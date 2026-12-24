/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.Step
import Kraken.SeparationTactics
import all Kraken.Separation

/-!
# The frame's memory

Milestone 19, step 19.10: the memory layer of the proofs of the frame contracts of
`AArch64Asm.Frame.Spec`.

**Runs of cells.** `Run8 c ks`: the offsets `ks` below `E` are `c, c − 8, c − 16, …`, all at
least 8, so the cells `E − k` lie end to end upwards from `E − c`. The general-purpose save area
(`gpRegs_run8`) and the saved registers (`saveSlots_run8`) are such runs. Over a run, the owned
cells are one owned block (`owned_run`), and cells holding values are the one block of their
bytes (`cells_run`): `GpArea` is one contiguous `List.At` (`gpArea_eq`), which `va_start`'s
proofs need, and `SaveArea` likewise (`saveArea_eq`).

**The frame's reservation.** `FrameOwned cfg E`: the frame's parts (`FrameParts`) with their
contents forgotten. The caller's reservation `Reserve (stackNeed cfg e t) E` is exactly
`FrameOwned ⋆ Owned A_b (bodyAddr E) ⋆ Reserve e B` (`reserve_split`, from `areas_disjoint`),
the prologue's starting point; and the frame invariant's memory gives the reservation back
(`reserve_merge`), the epilogue's end.

**The body area at a call.** `Geometry.bodyArea_split`: the body area holding the outgoing
arguments, the rest of the outgoing area and `L` is those two and `LocalArea E L`, because the
first two have a fixed footprint (`sep_cancel_footprint`). `CallRule` hands `LocalArea E L` to
the callee; on the way back, `bodyArea_of_parts` rebuilds the body area with the outgoing
area owned, its contents forgotten.

**The stores and the reloads.** `storesProg_run`: the stores of `storesProg depth l` from
`sp = E − depth`, over a run of owned cells, leave the cells holding the registers' values;
`reloadsProg_run`: the reloads of `reloadsProg depth l` from such cells set the registers to
the cells' values and change nothing else (`RegsOut`). Both by induction over `pairs`.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open Std.ExtHashMap
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

/-! ## `sepAll` -/

@[simp] theorem sepAll_nil : sepAll [] = emp := rfl

@[simp] theorem sepAll_cons (p : Mem 64 → Prop) (ps : List (Mem 64 → Prop)) :
    sepAll (p :: ps) = p ⋆ sepAll ps := rfl

theorem sepAll_append (l₁ l₂ : List (Mem 64 → Prop)) :
    sepAll (l₁ ++ l₂) = sepAll l₁ ⋆ sepAll l₂ := by
  induction l₁ with
  | nil => simp [emp_sep]
  | cons p ps ih => simp [ih, sep_assoc]

theorem sepAll_mono {α : Type} {l : List α} {f g : α → Mem 64 → Prop} (h : ∀ x ∈ l, ∀ m, f x m → g x m)
    {m : Mem 64} (hm : sepAll (l.map f) m) : sepAll (l.map g) m := by
  induction l generalizing m with
  | nil => exact hm
  | cons x xs ih =>
    exact sep_mono (h x (by simp)) (fun _ h' => ih (fun y hy => h y (by simp [hy])) h') hm

/-- A cell is owned. -/
theorem Cell.owned {v : UInt64} {a : BitVec 64} {m : Mem 64} (h : Cell v a m) : Owned 8 a m :=
  ⟨_, Int.toBytes_length _ _, h⟩

theorem RaCell.owned {ra : Int64} {a : BitVec 64} {m : Mem 64} (h : RaCell ra a m) :
    Owned 8 a m :=
  ⟨_, Int.toBytes_length _ _, h⟩

/-! ## Addresses below `E` -/

theorem below_add (E : BitVec 64) {d k : Nat} (h : k ≤ d) :
    below E d + .ofNat 64 (d - k) = below E k := by
  have : BitVec.ofNat 64 d = .ofNat 64 k + .ofNat 64 (d - k) := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  simp only [below]; rw [this]; bv_omega

theorem below_add_eight (E : BitVec 64) {c : Nat} (h : 8 ≤ c) :
    below E c + BitVec.ofNat 64 8 = below E (c - 8) := by
  have := below_add E (show c - 8 ≤ c by omega)
  rwa [show c - (c - 8) = 8 by omega] at this

/-- An address below `E`, as a natural number, without wrap-around. -/
theorem ofNat_sub_toNat (E : BitVec 64) {k : Nat} (h : k ≤ E.toNat) :
    BitVec.ofNat 64 (E.toNat - k) = below E k := by
  apply BitVec.eq_of_toNat_eq
  have := E.isLt
  simp only [below, BitVec.toNat_ofNat, BitVec.toNat_sub]
  rw [Nat.mod_eq_of_lt (by omega : E.toNat - k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  omega

/-! ## Runs of cells -/

/-- The offsets `ks` below `E` are `c, c − 8, c − 16, …`, all at least 8: the cells at `E − k`
lie end to end upwards from `E − c`. -/
def Run8 : Nat → List Nat → Prop
  | _, [] => True
  | c, k :: ks => k = c ∧ 8 ≤ c ∧ Run8 (c - 8) ks

theorem Run8.cons {c k : Nat} {ks : List Nat} :
    Run8 c (k :: ks) ↔ k = c ∧ 8 ≤ c ∧ Run8 (c - 8) ks := Iff.rfl

theorem Run8.le : ∀ {c : Nat} {ks : List Nat}, Run8 c ks → ∀ k ∈ ks, k ≤ c
  | _, [], _, _, h => by cases h
  | c, k :: ks, ⟨hk, h8, h⟩, k', hk' => by
    rcases List.mem_cons.mp hk' with rfl | hm
    · omega
    · have := Run8.le h k' hm; omega

theorem Run8.length : ∀ {c : Nat} {ks : List Nat}, Run8 c ks → 8 * ks.length ≤ c
  | _, [], _ => by simp
  | c, k :: ks, ⟨_, h8, h⟩ => by
    have := Run8.length h; simp only [List.length_cons]; omega

/-- A run of indexed offsets `c − 8i`. -/
theorem run8_of_getElem {c : Nat} :
    ∀ {ks : List Nat}, 8 * ks.length ≤ c → (∀ i (h : i < ks.length), ks[i] = c - 8 * i) →
      Run8 c ks
  | [], _, _ => trivial
  | k :: ks, hl, h => by
    simp only [List.length_cons] at hl
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.sub_zero] at h0
    refine ⟨h0, by omega, run8_of_getElem (by omega) fun i hi => ?_⟩
    have := h (i + 1) (by simp; omega)
    simp only [List.getElem_cons_succ] at this
    rw [this]; omega

/-- **Owned cells over a run are one owned block.** -/
theorem owned_run (E : BitVec 64) {α : Type} (key : α → Nat) :
    ∀ {c : Nat} {l : List α}, Run8 c (l.map key) → c ≤ 2 ^ 64 →
      sepAll (l.map fun x => Owned 8 (below E (key x))) = Owned (8 * l.length) (below E c)
  | _, [], _, _ => by simp
  | c, x :: l, h, hc => by
    obtain ⟨hk, h8, h⟩ := h
    have hl := Run8.length h
    simp only [List.length_map] at hl
    rw [List.map_cons, sepAll_cons, owned_run E key h (by omega), hk,
      show 8 * (x :: l).length = 8 + 8 * l.length by simp; omega,
      Owned.split 8 _ _ (by omega), below_add_eight E h8]

/-- The bytes of cells holding `v x`, in order. -/
def cellBytes {α : Type} (v : α → UInt64) (l : List α) : List UInt8 :=
  l.flatMap fun x => Int.toBytes 8 (v x).toBitVec.toInt

theorem cellBytes_length {α : Type} (v : α → UInt64) (l : List α) :
    (cellBytes v l).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [cellBytes, List.flatMap_cons, List.length_append, Int.toBytes_length] at ih ⊢
    simp only [List.length_cons, ih]; omega

/-- **Cells over a run are one block of bytes.** -/
theorem cells_run (E : BitVec 64) {α : Type} (key : α → Nat) (v : α → UInt64) :
    ∀ {c : Nat} {l : List α}, Run8 c (l.map key) → c ≤ 2 ^ 64 →
      sepAll (l.map fun x => Cell (v x) (below E (key x))) =
        Eq ((cellBytes v l).At (below E c))
  | c, [], _, _ => by
    funext m
    simp only [List.map_nil, sepAll_nil, cellBytes, List.flatMap_nil]
    rw [← Owned.zero (below E c)]
    apply propext
    constructor
    · rintro ⟨bs, hl, h⟩
      rw [List.length_eq_zero_iff.mp hl] at h
      exact h
    · exact fun h => ⟨[], rfl, h⟩
  | c, x :: l, h, hc => by
    obtain ⟨hk, h8, h⟩ := h
    have hl := Run8.length h
    simp only [List.length_map] at hl
    have hb : cellBytes v (x :: l) = Int.toBytes 8 (v x).toBitVec.toInt ++ cellBytes v l := rfl
    rw [List.map_cons, sepAll_cons, cells_run E key v h (by omega), hb,
      Mem.At_append_sep _ _ _ (by rw [Int.toBytes_length, cellBytes_length]; omega),
      Int.toBytes_length, hk, below_add_eight E h8]

/-! ## The general-purpose save area and the saved registers -/

namespace Geometry

variable (g : Geometry)

@[simp] theorem gpRegs_length : g.gpRegs.length = g.gpCount := by simp [gpRegs]

end Geometry

section
variable (cfg : FrameConfig)

theorem geometry_gpCount : (geometry cfg).gpCount = cfg.G / 8 := rfl

theorem geometry_Sv : (geometry cfg).Sv = cfg.Sv := by
  simp [Geometry.Sv, FrameConfig.Sv, FrameConfig.saveSlots]

theorem geometry_record : (geometry cfg).record = cfg.record := by
  simp only [Geometry.record, geometry_recordFromE, FrameConfig.recordFromE]
  split <;> simp_all

theorem geometry_recordSize : (geometry cfg).recordSize = cfg.recordSize := by
  simp [Geometry.recordSize, FrameConfig.recordSize, geometry_record]

theorem geometry_padSize :
    (geometry cfg).padSize = cfg.P - cfg.recordSize - cfg.Sv - cfg.G := by
  simp [Geometry.padSize, geometry_recordSize, geometry_Sv]

/-- **The general-purpose save area is a run** `G, G − 8, …, 8` below `E`. -/
theorem gpRegs_run8 :
    Run8 (geometry cfg).gpFromE ((geometry cfg).gpRegs.map (·.2.1)) := by
  have hG := cfg.G_eq
  apply run8_of_getElem
  · simp only [List.length_map, Geometry.gpRegs_length, geometry_gpCount, geometry_gpFromE]
    omega
  · intro i hi
    simp [Geometry.gpRegs, FrameConfig.gpSlot]

/-- **The saved registers are a run** `G + Sv, G + Sv − 8, …, G + 8` below `E`. -/
theorem saveSlots_run8 :
    Run8 (cfg.G + cfg.Sv) ((geometry cfg).saveSlots.map (·.2)) := by
  apply run8_of_getElem
  · simp [FrameConfig.saveSlots, FrameConfig.Sv]
  · intro i hi
    simp [FrameConfig.saveSlots]

theorem gpRegs_length' : 8 * (geometry cfg).gpRegs.length = cfg.G := by
  have hG := cfg.G_eq
  simp only [Geometry.gpRegs_length, geometry_gpCount]; omega

theorem saveSlots_length' : 8 * (geometry cfg).saveSlots.length = cfg.Sv := by
  simp [FrameConfig.saveSlots, FrameConfig.Sv]

/-- The bytes of the general-purpose save area of a function entered in `t`: `x_NGRN`–`x7`'s
entry values, in order. -/
def gpBytes (t : MachineData) : List UInt8 :=
  cellBytes (fun x : XReg × Nat × List CfiDirective => t.regs.getXReg x.1) (geometry cfg).gpRegs

theorem gpBytes_length (t : MachineData) : (gpBytes cfg t).length = cfg.G := by
  rw [gpBytes, cellBytes_length, gpRegs_length']

/-- **The general-purpose save area is one contiguous block** at `E − G`. -/
theorem gpArea_eq (t : MachineData) :
    (geometry cfg).GpArea t = Eq ((gpBytes cfg t).At (below t.regs.SP.toBitVec cfg.G)) := by
  have := cells_run t.regs.SP.toBitVec (fun x : XReg × Nat × List CfiDirective => x.2.1)
    (fun x => t.regs.getXReg x.1) (gpRegs_run8 cfg) (by have := cfg.G_le; simp; omega)
  simp only [geometry_gpFromE] at this
  rw [Geometry.GpArea, gpBytes, ← this]

/-- The bytes of the saved registers of a function entered in `t`, in order. -/
def saveBytes (t : MachineData) : List UInt8 :=
  cellBytes (fun x : CalleeSaved × Nat => t.regs.getXReg x.1.xreg) (geometry cfg).saveSlots

/-- **The saved registers are one contiguous block** at `E − G − Sv`. -/
theorem saveArea_eq (t : MachineData) :
    (geometry cfg).SaveArea t =
      Eq ((saveBytes cfg t).At (below t.regs.SP.toBitVec (cfg.G + cfg.Sv))) := by
  have := cells_run t.regs.SP.toBitVec (fun x : CalleeSaved × Nat => x.2)
    (fun x => t.regs.getXReg x.1.xreg) (saveSlots_run8 cfg)
    (by have := cfg.G_le; have := cfg.P_le; have := cfg.P_ge; omega)
  rw [Geometry.SaveArea, saveBytes, ← this]

/-- The owned general-purpose save area, as its cells. -/
theorem gpOwned_eq (E : BitVec 64) :
    Owned cfg.G (below E cfg.G) =
      sepAll ((geometry cfg).gpRegs.map fun x => Owned 8 (below E x.2.1)) := by
  have := owned_run E (fun x : XReg × Nat × List CfiDirective => x.2.1) (gpRegs_run8 cfg)
    (by have := cfg.G_le; simp; omega)
  rw [this, gpRegs_length', geometry_gpFromE]

/-- The owned saved registers, as their cells. -/
theorem saveOwned_eq (E : BitVec 64) :
    Owned cfg.Sv (below E (cfg.G + cfg.Sv)) =
      sepAll ((geometry cfg).saveSlots.map fun x => Owned 8 (below E x.2)) := by
  have := owned_run E (fun x : CalleeSaved × Nat => x.2) (saveSlots_run8 cfg)
    (by have := cfg.G_le; have := cfg.P_le; have := cfg.P_ge; omega)
  rw [this, saveSlots_length']

theorem gpArea_owned {t : MachineData} {m : Mem 64} (h : (geometry cfg).GpArea t m) :
    Owned cfg.G (below t.regs.SP.toBitVec cfg.G) m := by
  rw [gpOwned_eq]
  refine sepAll_mono ?_ h
  rintro ⟨r, k, _⟩ - m h
  exact Cell.owned h

theorem saveArea_owned {t : MachineData} {m : Mem 64} (h : (geometry cfg).SaveArea t m) :
    Owned cfg.Sv (below t.regs.SP.toBitVec (cfg.G + cfg.Sv)) m := by
  rw [saveOwned_eq]
  refine sepAll_mono ?_ h
  rintro ⟨r, k⟩ - m h
  exact Cell.owned h

end


/-! ## The stores and the reloads -/

/-- The address of `[sp, #(depth − k)]` from `sp = E − depth`: `E − k`. -/
theorem spOff_addr {s : MachineData} {E : BitVec 64} {depth k : Nat}
    (hsp : s.regs.SP.toBitVec = below E depth) (h : k ≤ depth) :
    immAddr s.regs .SP (Int64.ofInt ((depth - k : Nat) : Int)) none = below E k := by
  show s.regs.SP.toBitVec + _ = _
  rw [hsp, toBitVec_ofInt_nat, below_add E h]

section

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {post : MachineState → Prop}

/-- **The stores of `storesProg depth l`** from `sp = E − depth`, over owned cells at `E − k`
for a run of `k`s at most `depth`: the cells then hold the registers' values `v`. Only memory
changes. -/
theorem storesProg_run {depth : Nat} {E : BitVec 64} {v : XReg → UInt64} :
    ∀ {c k : Nat} {s : MachineData} {Rest : Mem 64 → Prop}
      {l : List (XReg × Nat × List CfiDirective)},
    Run8 c (l.map (·.2.1)) → c ≤ depth →
    CodeAt p k (storesProg depth l).prog → SpAligned s →
    s.regs.SP.toBitVec = below E depth →
    (∀ x ∈ l, s.regs.getXReg x.1 = v x.1) →
    (s.dmem =⋆ sepAll (l.map fun x => Owned 8 (below E x.2.1)) ⋆ Rest) →
    (∀ m, (m =⋆ sepAll (l.map fun x => Cell (v x.1) (below E x.2.1)) ⋆ Rest) →
      ARun R p post ⟨{ s with dmem := m },
        p.toExecutable.addrOf (k + (storesProg depth l).prog.length)⟩) →
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩
  | _, k, s, _, [], _, _, _, _, _, _, hm, h => by
    have := h s.dmem hm
    rw [storesProg_nil, List.length_nil, Nat.add_zero] at this
    exact this
  | c, k, s, Rest, [x], hr, hcd, hc, ha, hsp, hv, hm, h => by
    obtain ⟨hx, h8, -⟩ := hr
    dsimp only at hx
    rw [storesProg_one] at hc h
    have ha1 := spOff_addr hsp (show x.2.1 ≤ depth by omega)
    simp only [List.map_cons, List.map_nil, sepAll_cons, sepAll_nil, sep_emp] at hm h
    refine str_sp_run (a := x.1) (i := none) (Rest := Rest) hc.head ha (by rw [ha1]; exact hm)
      fun m hm' => ?_
    rw [ha1, hv x (by simp)] at hm'
    exact h m hm'
  | c, k, s, Rest, x :: y :: rest, hr, hcd, hc, ha, hsp, hv, hm, h => by
    obtain ⟨hx, h8, hy, h8', hr⟩ := hr
    dsimp only at hx hy
    rw [storesProg_cons₂] at hc h
    have ha1 := spOff_addr hsp (show x.2.1 ≤ depth by omega)
    have ha2 : below E x.2.1 + 8 = below E y.2.1 := by
      rw [hy, hx]; exact below_add_eight E h8
    simp only [List.map_cons, sepAll_cons] at hm h
    refine stp_sp_run (a := x.1) (b := y.1) (i := none)
      (Rest := sepAll (rest.map fun x => Owned 8 (below E x.2.1)) ⋆ Rest) hc.head ha
      (by rw [ha1, ha2]; ecancel) fun m hm' => ?_
    rw [ha1, ha2, hv x (by simp), hv y (by simp)] at hm'
    refine storesProg_run (c := c - 8 - 8) (Rest := Cell (v x.1) (below E x.2.1) ⋆
      Cell (v y.1) (below E y.2.1) ⋆ Rest) hr (by omega) hc.tail ha hsp
      (fun z hz => hv z (by simp [hz])) (by ecancel) fun m' hm'' => ?_
    have := h m' (by ecancel)
    rw [List.length_cons, show k + ((storesProg depth rest).prog.length + 1) =
      k + 1 + (storesProg depth rest).prog.length by omega] at this
    exact this

end

/-- The registers after reloading `l`'s registers from cells holding `v`: `v r` for a register
`r` of `l`, else `r`'s value in `rs`. -/
def reloaded : List (XReg × Nat × List CfiDirective) → (XReg → UInt64) → Reg64s → XReg → UInt64
  | [], _, rs, r => rs.getXReg r
  | x :: l, v, rs, r => if r = x.1 then v r else reloaded l v rs r

theorem reloaded_of_mem {l : List (XReg × Nat × List CfiDirective)} {v : XReg → UInt64}
    {rs : Reg64s} {r : XReg} (h : r ∈ l.map Prod.fst) : reloaded l v rs r = v r := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    simp only [reloaded]
    split
    · rfl
    · exact ih (by simp_all)

theorem reloaded_of_not_mem {l : List (XReg × Nat × List CfiDirective)} {v : XReg → UInt64}
    {rs : Reg64s} {r : XReg} (h : r ∉ l.map Prod.fst) : reloaded l v rs r = rs.getXReg r := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [reloaded]
    split
    · simp_all
    · exact ih (by simp_all)

section

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {post : MachineState → Prop}

/-- **The reloads of `reloadsProg depth l`** from `sp = E − depth`, of cells at `E − k` holding
`v` for a run of `k`s at most `depth`: the registers of `l` get their cells' values and nothing
else changes (`RegsOut`). -/
theorem reloadsProg_run {depth : Nat} {E : BitVec 64} {v : XReg → UInt64} :
    ∀ {c k : Nat} {s : MachineData} {Rest : Mem 64 → Prop}
      {l : List (XReg × Nat × List CfiDirective)},
    Run8 c (l.map (·.2.1)) → c ≤ depth →
    CodeAt p k (reloadsProg depth l).prog → SpAligned s →
    s.regs.SP.toBitVec = below E depth →
    (s.dmem =⋆ sepAll (l.map fun x => Cell (v x.1) (below E x.2.1)) ⋆ Rest) →
    (∀ s', RegsOut s s.regs.SP.toBitVec (reloaded l v s.regs) s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (reloadsProg depth l).prog.length)⟩) →
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩
  | _, k, s, _, [], _, _, _, _, _, _, h => by
    have := h s ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    rw [reloadsProg_nil, List.length_nil, Nat.add_zero] at this
    exact this
  | c, k, s, Rest, [x], hr, hcd, hc, ha, hsp, hm, h => by
    obtain ⟨hx, h8, -⟩ := hr
    dsimp only at hx
    rw [reloadsProg_one] at hc h
    have ha1 := spOff_addr hsp (show x.2.1 ≤ depth by omega)
    simp only [List.map_cons, List.map_nil, sepAll_cons, sepAll_nil, sep_emp] at hm
    refine ldr_sp_run (a := x.1) (i := none) (Rest := Rest) hc.head ha (by rw [ha1]; exact hm) ?_
    refine h _ (RegsOut.of_regs (by simp) fun r => ?_)
    simp only [getXReg_setXReg, reloaded, UInt64.ofBitVec_toBitVec]
    split <;> simp_all [immWb]
  | c, k, s, Rest, x :: y :: rest, hr, hcd, hc, ha, hsp, hm, h => by
    obtain ⟨hx, h8, hy, h8', hr⟩ := hr
    dsimp only at hx hy
    rw [reloadsProg_cons₂] at hc h
    simp only [List.map_cons, sepAll_cons] at hm
    refine reloadsProg_run (c := c - 8 - 8) (Rest := Cell (v x.1) (below E x.2.1) ⋆
      Cell (v y.1) (below E y.2.1) ⋆ Rest) hr (by omega) hc.left ha hsp (by ecancel)
      fun s' hs' => ?_
    have hsp' : s'.regs.SP.toBitVec = below E depth := hs'.2.2.2.2.2.1.trans hsp
    have ha1 := spOff_addr hsp' (show x.2.1 ≤ depth by omega)
    have ha2 : below E x.2.1 + 8 = below E y.2.1 := by
      rw [hy, hx]; exact below_add_eight E h8
    have hm' : s'.dmem =⋆ Cell (v x.1) (below E x.2.1) ⋆ Cell (v y.1) (below E y.2.1) ⋆
        (sepAll (rest.map fun x => Cell (v x.1) (below E x.2.1)) ⋆ Rest) := by
      rw [dmem_of_memory hs'.1]; ecancel
    refine ldp_sp_run (a := x.1) (b := y.1) (i := none) hc.right.head (hs'.aligned ha)
      (by rw [ha1, ha2]; exact hm') ?_
    have := h { s' with regs := ((immWb s'.regs .SP (Int64.ofInt ((depth - x.2.1 : Nat) : Int))
      none).setXReg x.1 (v x.1).toBitVec).setXReg y.1 (v y.1).toBitVec }
      ⟨hs'.1, hs'.2.1, hs'.2.2.1, hs'.2.2.2.1, hs'.2.2.2.2.1, by simpa using hs'.2.2.2.2.2.1,
        fun r => ?_⟩
    · rw [List.length_append, List.length_singleton, ← Nat.add_assoc] at this
      exact this
    · have := hs'.2.2.2.2.2.2 r
      simp only [immWb] at this ⊢
      simp only [getXReg_setXReg, UInt64.ofBitVec_toBitVec, this, reloaded]
      by_cases h1 : r = y.1 <;> by_cases h2 : r = x.1 <;> simp_all

end


/-! ## The frame's reservation -/

namespace Geometry

variable (g : Geometry)

/-- The record's two cells, owned: the record (`RecordCell`) with its contents forgotten. -/
def RecordOwned (E : BitVec 64) : Mem 64 → Prop :=
  match g.recordFromE with
  | some r => Owned 8 (below E r) ⋆ Owned 8 (below E r + 8)
  | none => emp

theorem recordCell_owned {x29 : UInt64} {ra : Int64} {E : BitVec 64} {m : Mem 64}
    (h : g.RecordCell x29 ra E m) : g.RecordOwned E m := by
  cases hr : g.recordFromE with
  | none => simp only [RecordCell, RecordOwned, hr] at h ⊢; exact h
  | some r =>
    simp only [RecordCell, RecordOwned, hr] at h ⊢
    exact sep_mono (fun _ h => Cell.owned h) (fun _ h => RaCell.owned h) h

theorem recordOwned_some {E : BitVec 64} {r : Nat} (h : g.recordFromE = some r) :
    g.RecordOwned E = Owned 16 (below E r) := by
  rw [RecordOwned, h]
  exact (Owned.split 8 8 _ (by decide)).symm

theorem recordOwned_none {E : BitVec 64} (h : g.recordFromE = none) : g.RecordOwned E = emp := by
  rw [RecordOwned, h]

end Geometry

/-- **The frame's parts, owned**: `FrameParts` with the contents forgotten, in its order. The
prologue fills it. -/
def FrameOwned (cfg : FrameConfig) (E : BitVec 64) : Mem 64 → Prop :=
  let g := geometry cfg
  Owned cfg.G (below E cfg.G) ⋆ Owned cfg.Sv (below E (cfg.G + cfg.Sv)) ⋆ g.RecordOwned E ⋆
    Owned g.padSize (below E (g.P - g.recordSize)) ⋆
    Owned (g.gap E.toNat) (g.bodySp E + .ofNat 64 g.A_b)

/-- The frame's parts are owned. -/
theorem frameParts_owned {cfg : FrameConfig} {ra : Int64} {t : MachineData} {m : Mem 64}
    (h : FrameParts cfg ra t m) : FrameOwned cfg t.regs.SP.toBitVec m :=
  sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => sep_mono
    (fun _ h => gpArea_owned cfg h) (fun _ h => saveArea_owned cfg h) h)
    (fun _ h => Geometry.recordCell_owned _ h) h) (fun _ h => h) h) (fun _ h => h) h

/-- `A_b` owned bytes at the body area: the body area with its contents forgotten. -/
theorem bodyArea_owned {g : Geometry} {E : BitVec 64} {S : Mem 64 → Prop} {m : Mem 64}
    (h : g.BodyArea E S m) : Owned g.A_b (g.bodyAddr E) m := h.1

theorem Tiles.le : ∀ {l : List (Area × Nat × Nat)} {a b : Nat}, Tiles l a b → a ≤ b
  | [], _, _, h => by simp only [Tiles] at h; omega
  | (_, _, _) :: rest, _, _, h => by
    simp only [Tiles] at h
    have := Tiles.le h.2; omega

/-- **Owned tiles**: the owned bytes from `a` to `b` are the owned areas tiling them. -/
theorem owned_tiles : ∀ {l : List (Area × Nat × Nat)} {a b : Nat}, Tiles l a b → b ≤ 2 ^ 64 →
    Owned (b - a) (.ofNat 64 a) = sepAll (l.map fun x => Owned x.2.2 (.ofNat 64 x.2.1))
  | [], a, b, h, _ => by
    simp only [Tiles] at h; subst h; simp
  | (ar, s, n) :: rest, a, b, h, hb => by
    simp only [Tiles] at h
    obtain ⟨rfl, h⟩ := h
    have := Tiles.le h
    rw [List.map_cons, sepAll_cons, ← owned_tiles h hb, show b - s = n + (b - (s + n)) by omega,
      Owned.split _ _ _ (by omega), BitVec.ofNat_add]

theorem ofNat_sub_ofNat {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have : BitVec.ofNat 64 a = .ofNat 64 (a - b) + .ofNat 64 b := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [this]; bv_omega

namespace FrameConfig

variable (cfg : FrameConfig)

/-- The caller's reservation covers the frame: from the prologue's precondition. -/
theorem stackNeed_le {E : Nat} {e : Nat} (hE : E % 16 = 0) (h : cfg.N + cfg.realignMax + e ≤ E) :
    cfg.N + cfg.gap E + e ≤ E := by
  have := cfg.realignGap_le hE (by omega); omega

end FrameConfig

/-- The record outside `onePush`: `recordSize` bytes at `E − P` (`geometry_spec`). -/
theorem recordOwned_of_ne_onePush (cfg : FrameConfig) (hs : cfg.shape ≠ .onePush)
    (E : BitVec 64) :
    (geometry cfg).RecordOwned E = Owned cfg.recordSize (below E cfg.P) := by
  have hspec := cfg.geometry_spec E.toNat
  rw [← geometry_recordSize]
  have hnone : (geometry cfg).recordFromE = none →
      (geometry cfg).RecordOwned E = Owned (geometry cfg).recordSize (below E cfg.P) := by
    intro h
    rw [Geometry.recordOwned_none _ h, Geometry.recordSize, Geometry.record, h]
    simp
  have hsome : (geometry cfg).recordFromE = some (geometry cfg).P →
      (geometry cfg).RecordOwned E = Owned (geometry cfg).recordSize (below E cfg.P) := by
    intro h
    rw [Geometry.recordOwned_some _ h, Geometry.recordSize, Geometry.record, h]
    simp
  cases hsh : cfg.shape with
  | empty => exact hnone (hspec.1 hsh).2.2.2.1
  | noRecord => exact hnone (hspec.2.1 hsh).2.2.1
  | onePush => exact absurd hsh hs
  | twoStep => exact hsome (hspec.2.2.2.1 hsh).2.2.1
  | realigned => exact hsome (hspec.2.2.2.2 hsh).2.2.1

/-- **The caller's reservation, split**: for an entry `sp` `E` with room for the frame and its
gap, the `N + gap + e` bytes below `E` are the frame's parts, owned, the body area, owned, and
the `e` bytes below the body's `sp` `B` for the callees. From `areas_disjoint`. -/
theorem reserve_split (cfg : FrameConfig) (e : Nat) (E : BitVec 64)
    (h : cfg.N + cfg.gap E.toNat + e ≤ E.toNat) :
    Reserve (cfg.N + cfg.gap E.toNat + e) E =
      FrameOwned cfg E ⋆ Owned cfg.A_b ((geometry cfg).bodyAddr E) ⋆
        Reserve e ((geometry cfg).bodySp E) := by
  have hlt := E.isLt
  have hB := cfg.bodyFromE_add (E := E.toNat) (by omega)
  have hP := cfg.P_ge
  have hNd : cfg.N = cfg.P + cfg.A_b := rfl
  have hG := cfg.G_le
  -- The reservation is `e` bytes at `B − e` and the frame `[B, E)`.
  have hsplit : Reserve (cfg.N + cfg.gap E.toNat + e) E =
      Owned e (.ofNat 64 (cfg.bodyFromE E.toNat - e)) ⋆
        Owned (E.toNat - cfg.bodyFromE E.toNat) (.ofNat 64 (cfg.bodyFromE E.toNat)) := by
    simp only [Reserve]
    rw [show E - BitVec.ofNat 64 (cfg.N + cfg.gap E.toNat + e) =
      BitVec.ofNat 64 (E.toNat - (cfg.N + cfg.gap E.toNat + e)) from (ofNat_sub_toNat E h).symm,
      show E.toNat - (cfg.N + cfg.gap E.toNat + e) =
      cfg.bodyFromE E.toNat - e by omega, show cfg.N + cfg.gap E.toNat + e =
      e + (E.toNat - cfg.bodyFromE E.toNat) by omega, Owned.split _ _ _ (by omega),
      ← BitVec.ofNat_add, show cfg.bodyFromE E.toNat - e + e = cfg.bodyFromE E.toNat by omega]
  have hres : Reserve e ((geometry cfg).bodySp E) =
      Owned e (.ofNat 64 (cfg.bodyFromE E.toNat - e)) := by
    simp only [Reserve, Geometry.bodySp, geometry_bodyFromE]
    rw [ofNat_sub_ofNat (by omega)]
  rw [hsplit, hres, owned_tiles (cfg.areas_disjoint (by omega)) (by omega), FrameOwned]
  simp only [geometry_padSize, geometry_recordSize, geometry_P, geometry_A_b, geometry_gap]
  have hbs : (geometry cfg).bodySp E = .ofNat 64 (cfg.bodyFromE E.toNat) := rfl
  have hba : (geometry cfg).bodyAddr E = .ofNat 64 (cfg.bodyFromE E.toNat + cfg.bodyBase) := by
    rw [Geometry.bodyAddr, hbs, geometry_bodyBase, BitVec.ofNat_add]
  rw [hba, hbs, ← BitVec.ofNat_add]
  -- The tiles' starts as addresses below `E`.
  have hrs : cfg.recordSize ≤ 16 := by unfold FrameConfig.recordSize; split <;> omega
  have hgpA : BitVec.ofNat 64 (E.toNat - cfg.G) = below E cfg.G := ofNat_sub_toNat E (by omega)
  have hsvA : BitVec.ofNat 64 (E.toNat - cfg.G - cfg.Sv) = below E (cfg.G + cfg.Sv) := by
    rw [Nat.sub_sub]; exact ofNat_sub_toNat E (by omega)
  have hpadA : BitVec.ofNat 64 (E.toNat - cfg.P + cfg.recordSize) =
      below E (cfg.P - cfg.recordSize) := by
    rw [show E.toNat - cfg.P + cfg.recordSize = E.toNat - (cfg.P - cfg.recordSize) by omega]
    exact ofNat_sub_toNat E (by omega)
  have hrecA : BitVec.ofNat 64 (E.toNat - cfg.P) = below E cfg.P := ofNat_sub_toNat E (by omega)
  unfold FrameConfig.areas
  by_cases hs : cfg.shape = .onePush
  · -- `onePush`: the record at `B = E − N`, the body above it (`geometry_spec`).
    obtain ⟨hB1, hbb, hrecE, -, -, -⟩ := (cfg.geometry_spec E.toNat).2.2.1 hs
    simp only [geometry_bodyFromE, geometry_N, geometry_bodyBase] at hB1 hbb
    have hrec : cfg.record = true := (cfg.shape_onePush hs).1
    have hr : cfg.recordSize = 16 := by simp [FrameConfig.recordSize, hrec]
    have hgap : cfg.gap E.toNat = 0 := by simp [FrameConfig.gap, (cfg.shape_onePush hs).2.1]
    have hbodyA : BitVec.ofNat 64 (cfg.bodyFromE E.toNat) = below E cfg.N := by
      rw [hB1]; exact ofNat_sub_toNat E (by omega)
    have hro : (geometry cfg).RecordOwned E = Owned 16 (below E cfg.N) :=
      Geometry.recordOwned_some _ hrecE
    rw [hr] at hpadA
    simp only [hs, ↓reduceIte, List.map_cons, List.map_nil, sepAll_cons, sepAll_nil, hro, hgap,
      Owned.zero, sep_emp, hbb, hr, hbodyA, hpadA, hsvA, hgpA]
    ac_rfl
  · -- The other shapes: the body at `B`, the record (if any) at `E − P`.
    have hbb : cfg.bodyBase = 0 := by simp [FrameConfig.bodyBase, hs]
    have hro := recordOwned_of_ne_onePush cfg hs E
    simp only [hs, ↓reduceIte, List.map_cons, List.map_nil, sepAll_cons, sepAll_nil, hro,
      sep_emp, hbb, Nat.add_zero, hrecA, hpadA, hsvA, hgpA]
    ac_rfl

/-- **The caller's reservation, split** (`reserve_split`), for a function entered in `t`. -/
theorem reserve_stackNeed (cfg : FrameConfig) (e : Nat) (t : MachineData)
    (h : stackNeed cfg e t ≤ t.regs.SP.toBitVec.toNat) :
    Reserve (stackNeed cfg e t) t.regs.SP.toBitVec =
      FrameOwned cfg t.regs.SP.toBitVec ⋆ Owned cfg.A_b ((geometry cfg).bodyAddr t.regs.SP.toBitVec) ⋆
        Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) :=
  reserve_split cfg e _ h

/-- **The frame's memory gives the reservation back**: the frame's parts, the body area with
any contents and the callees' reservation are the caller's reservation. -/
theorem reserve_merge {cfg : FrameConfig} {e : Nat} {ra : Int64} {t : MachineData}
    {S R : Mem 64 → Prop} {m : Mem 64} (h : stackNeed cfg e t ≤ t.regs.SP.toBitVec.toNat)
    (hm : m =⋆ FrameParts cfg ra t ⋆ (geometry cfg).BodyArea t.regs.SP.toBitVec S ⋆
      Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ R) :
    m =⋆ Reserve (stackNeed cfg e t) t.regs.SP.toBitVec ⋆ R := by
  rw [reserve_stackNeed cfg e t h]
  exact sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => frameParts_owned h)
    (fun _ h => bodyArea_owned h) h) (fun _ h => h) h) (fun _ h => h) hm


/-! ## The body area at a call -/

/-- **Separation cancels over a fixed footprint**: two splits of one memory whose left parts
have the same addresses have the same right part. -/
theorem sep_cancel_footprint {a b a' b' m : Mem 64} (hu : a.union b = m) (hd : a.inter b = ∅)
    (hu' : a'.union b' = m) (hd' : a'.inter b' = ∅) (hdom : ∀ k, k ∈ a ↔ k ∈ a') : b = b' := by
  apply Std.ExtHashMap.ext_getElem?
  intro k
  have h1 := eq_empty_iff_forall_not_mem.mp hd k
  have h2 := eq_empty_iff_forall_not_mem.mp hd' k
  simp only [inter_eq, mem_inter_iff] at h1 h2
  have hm : (a.union b)[k]? = (a'.union b')[k]? := by rw [hu, hu']
  simp only [union_eq, getElem?_union] at hm
  by_cases ha : k ∈ a
  · have ha' := (hdom k).1 ha
    rw [getElem?_eq_none fun hb => h1 ⟨ha, hb⟩, getElem?_eq_none fun hb => h2 ⟨ha', hb⟩]
  · have ha' : k ∉ a' := fun h => ha ((hdom k).2 h)
    rw [getElem?_eq_none ha, getElem?_eq_none ha'] at hm
    simpa using hm

/-- The addresses of `n` owned bytes at `a`. -/
theorem Owned.mem {n : Nat} {a : BitVec 64} {x : Mem 64} (h : Owned n a x) (k : BitVec 64) :
    k ∈ x ↔ ∃ i < n, k = a + .ofNat 64 i := by
  obtain ⟨bs, hl, rfl⟩ := h
  rw [mem_At_iff, hl]

/-- **The body area at a call, split**: the body area holding the outgoing arguments `args` at
its base, the rest of the outgoing area owned, and `L`, is the arguments, the rest of the
outgoing area, and the locals' part holding `L` (`LocalArea`). The arguments and the rest of the
outgoing area have a fixed footprint, the first `out` bytes, so `L` holds of exactly the bytes
above them. The return side, `bodyArea_of_parts`, is weaker: it rebuilds the body area as
`Owned out base ⋆ L` from the callee's returned memory, the outgoing arguments' contents
forgotten (the callee's `AAPCS64.Ret` returns ownership of them, not their bytes). -/
theorem Geometry.bodyArea_split (g : Geometry) {E : BitVec 64} {args : List UInt8}
    {L : Mem 64 → Prop} {m : Mem 64} (hlen : args.length ≤ g.out) (hout : g.out ≤ g.A_b)
    (hA : g.A_b ≤ 2 ^ 64)
    (h : g.BodyArea E (Args args (g.bodyAddr E) ⋆
      Owned (g.out - args.length) (g.bodyAddr E + .ofNat 64 args.length) ⋆ L) m) :
    (Args args (g.bodyAddr E) ⋆
      Owned (g.out - args.length) (g.bodyAddr E + .ofNat 64 args.length) ⋆ g.LocalArea E L) m := by
  obtain ⟨hown, x, y, hu, hd, hx, hL⟩ := h
  -- The arguments and the rest of the outgoing area are the first `out` bytes.
  have hxo : Owned g.out (g.bodyAddr E) x := by
    have hs := Owned.split args.length (g.out - args.length) (g.bodyAddr E) (by omega)
    rw [show args.length + (g.out - args.length) = g.out by omega] at hs
    rw [hs]
    exact sep_mono (fun _ h => ⟨args, rfl, h⟩) (fun _ h => h) hx
  -- The body area is the first `out` bytes and the locals' part.
  have hs := Owned.split g.out (g.A_b - g.out) (g.bodyAddr E) (by omega)
  rw [show g.out + (g.A_b - g.out) = g.A_b by omega] at hs
  rw [hs] at hown
  obtain ⟨x', y', hu', hd', hx', hy'⟩ := hown
  have hy : y = y' := sep_cancel_footprint hu hd hu' hd' fun k => by
    rw [Owned.mem hxo, Owned.mem hx']
  subst hy
  exact ⟨x, y, hu, hd, hx, hy', hL⟩

end AArch64Asm.Frame
