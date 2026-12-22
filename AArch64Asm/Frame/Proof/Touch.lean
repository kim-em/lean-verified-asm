/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.RawStep
public import AArch64Asm.Frame.Code
public import VerifiedAsm.Touches

/-!
# What the frame code's instructions touch

Milestone 21, step 21.6's instruction layer: for each instruction the frame code emits, the
addresses its steps touch (`VerifiedAsm.Writes.Touches`), from every state, with no premise on
memory. A load or a store touches its address whether or not the address is in memory: Kraken
asks for the permission first (`MachineData.load`, `MachineData.store`), and then reads known
bytes, takes UNKNOWN ones as `undefined` choices (`readBytes`), or calls a device, whose
callback rejects (`nonmem_load`, `nonmem_store`). A misaligned `sp` base rejects. So:

* `touchFree_touches`: the register-only forms (`add`, `sub`, `subs`, `and`, `ubfm`, `movz`,
  `movk`, the branches, `brk`) and labels touch nothing;
* `ldrSp_touches`, `strSp_touches`, `stpSp_touches`: an access at `[sp, #c]` (with or without a
  writeback) touches its address, `stp` its two halves, low first, when it does not wrap;
* `probe_touches`: the probe `ldr xzr, [sp]` touches `sp`.
-/

open Kraken (WellFormedLayout require_access)
open Kraken.AArch64
open VerifiedAsm VerifiedAsm.Writes
open AArch64Asm.Atomic.RawStep (T spanOf spanOf_lower)

@[expose] public section

namespace AArch64Asm.Frame.Touch

/-! ## Memory access, from any state -/

section Mem

variable {s : MachineData} {ns : List Node} {st' : MachineState}

/-- An access that does not wrap, up to the top of memory, is one requirement, of `spanOf`. -/
theorem require_access_le {Data : Type}
    {f : Std.Rco Kraken.AddressBound → (Unit → Kraken.Effects Data) → Kraken.Effects Data}
    {A : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : A.toNat + n ≤ 2 ^ 64)
    (k : Unit → Kraken.Effects Data) :
    require_access f A (UInt64.ofNat n) k = f (spanOf A n) k := by
  have hb : (UInt64.ofNat n).toNat = n := by
    simp; omega
  unfold require_access
  simp only [hb]
  have h' : (A.toFin.castSucc : Kraken.AddressBound).val + n ≤ UInt64.size := by
    show A.toNat + n ≤ 2 ^ 64; omega
  simp only [h', dite_true, spanOf]
  congr
  simp [Nat.mod_eq_of_lt (show A.toNat + n < 2 ^ 64 + 1 by omega)]

/-- Reading bytes passes only choices. -/
theorem readBytes_path {o : Outcome MachineData} :
    ∀ {n : Nat} {addr : BitVec 64} {k : List UInt8 → Effects} {ns : List Node},
      Path (s.readBytes addr n k) ns o → ∃ bs ns', touched ns = touched ns' ∧ Path (k bs) ns' o
  | 0, _, _, ns, h => ⟨[], ns, rfl, h⟩
  | n + 1, addr, k, ns, h => by
    simp only [MachineData.readBytes] at h
    split at h
    · obtain ⟨bs, ns', h1, h2⟩ := readBytes_path (n := n) h
      exact ⟨_, _, h1, h2⟩
    · obtain ⟨v, ns₁, rfl, h₁⟩ := path_undefined_iff.mp h
      obtain ⟨bs, ns', h1, h2⟩ := readBytes_path (n := n) h₁
      exact ⟨_, _, by simpa using h1, h2⟩

/-- A device callback whose every branch rejects reaches no next state. -/
theorem deviceView_not {k : DataMem → Effects} (hk : ∀ view ns, ¬ Path (k view) ns (.next st'))
    (h : Path (s.deviceView k) ns (.next st')) : False := by
  simp only [MachineData.deviceView] at h
  split at h
  · exact hk _ _ h
  · obtain ⟨_, _, -, h⟩ := path_undefined_iff.mp h
    exact hk _ _ h

/-- **A load touches its address**, then its continuation's. -/
theorem load_path {A : BitVec 64} {w : MemWidth} {ret : w.type → MachineData → Effects}
    (hnw : A.toNat + w.bytes ≤ 2 ^ 64) (h : Path (s.load A w ret) ns (.next st')) :
    ∃ v ns', touched ns = A.toNat :: touched ns' ∧ Path (ret v s) ns' (.next st') := by
  simp only [MachineData.load] at h
  rw [require_access_le (by cases w <;> decide) hnw] at h
  obtain ⟨ns₁, rfl, h₁⟩ := path_read_iff.mp h
  clear h
  simp only [touched_read, spanOf_lower]
  split at h₁
  · exact ⟨_, _, rfl, h₁⟩
  · split at h₁
    · obtain ⟨bs, ns', h1, h2⟩ := readBytes_path h₁
      exact ⟨_, _, by rw [h1], h2⟩
    · exact (deviceView_not (fun _ _ h => by cases h) h₁).elim

/-- **A store touches its address**, then its continuation's. -/
theorem store_path {A : BitVec 64} {w : MemWidth} {v : w.type} {ret : MachineData → Effects}
    (hnw : A.toNat + w.bytes ≤ 2 ^ 64) (h : Path (s.store A v ret) ns (.next st')) :
    ∃ s' ns', touched ns = A.toNat :: touched ns' ∧ Path (ret s') ns' (.next st') := by
  simp only [MachineData.store] at h
  rw [require_access_le (by cases w <;> decide) hnw] at h
  obtain ⟨ns₁, rfl, h₁⟩ := path_write_iff.mp h
  clear h
  simp only [touched_write, spanOf_lower]
  split at h₁
  · exact ⟨_, _, rfl, h₁⟩
  · split at h₁
    · exact ⟨_, _, rfl, h₁⟩
    · exact (deviceView_not (fun _ _ h => by cases h) h₁).elim

/-- An `sp`-based access passes the alignment check only from an aligned `sp`. -/
theorem checkSP_path {mem : AddrExpr} (hb : mem.base = .low .SP .W64) {ok : Unit → Effects}
    (h : Path (mem.checkSPAlignment s ok) ns (.next st')) :
    s.regs.SP.toBitVec.toNat % 16 = 0 ∧ Path (ok ()) ns (.next st') := by
  rcases mem with ⟨⟨b, _⟩, off⟩
  cases hb
  simp only [AddrExpr.checkSPAlignment] at h
  split at h
  · cases h
  · rename_i hal
    refine ⟨?_, h⟩
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hal
    have := congrArg BitVec.toNat hal
    simpa [Reg64s.getRegOrSp, RegOrSp.base, BitVec.take, Reg64s.getRegOrSp64,
      BitVec.toNat_umod] using this

end Mem

/-! ## Instructions -/

section Instrs

variable {L : Kraken.Labels} {R : SymbolResolver} {q : Std.Rco Int64} {s : MachineData}
  {pc' : Int64}

/-- The register-only forms the frame code emits: they touch no memory. -/
def touchFree : {w : RegWidth} → Operation w → Bool
  | _, .ADD_e .. | _, .SUB_e .. | _, .SUBS_e .. | _, .AND_i .. | _, .UBFM .. | _, .MOVZ ..
  | _, .MOVK .. | _, .CBZ .. | _, .CBNZ .. | _, .B_cond .. | _, .B _ | _, .BRK _ => true
  | _, _ => false

/-- **A register-only instruction touches nothing.** -/
theorem touchFree_touches {i : Instr} (h : touchFree i.operation = true) :
    Touches (T L R (.instr i) s q pc') [] := by
  intro ns st hp
  rcases i with ⟨w, op⟩
  cases op <;> simp only [touchFree, Bool.false_eq_true] at h
  all_goals
    simp only [T, Directive.interp, Instr.interp, Operation.interp, MachineData.setRegOrSp,
      MachineData.setRegOrZr, path_exec_iff] at hp
    obtain ⟨_, rfl, hp⟩ := hp
    (try split at hp) <;> cases hp <;> rfl

/-- A label touches nothing. -/
theorem label_touches (lbl : Kraken.Label) : Touches (T L R (.label lbl) s q pc') [] := by
  intro ns st hp
  simp only [T, Directive.interp] at hp
  rw [(path_done_iff.mp hp).1]; rfl

/-- A register-only instruction or a label. -/
def touchFreeD : Directive → Bool
  | .instr i => touchFree i.operation
  | .label _ => true
  | _ => false

/-- Code of register-only instructions and labels. -/
def touchFreeB (c : Code) : Bool := c.all touchFreeD

theorem touchFreeD_touches {d : Directive} (h : touchFreeD d = true) :
    Touches (T L R d s q pc') [] := by
  cases d with
  | instr i => exact touchFree_touches h
  | label lbl => exact label_touches lbl
  | _ => simp [touchFreeD] at h

theorem touchFreeB_append {c c' : Code} (h : touchFreeB c = true) (h' : touchFreeB c' = true) :
    touchFreeB (c ++ c') = true := by
  simp only [touchFreeB, List.all_append, Bool.and_eq_true] at h h' ⊢
  exact ⟨h, h'⟩

theorem touchFreeB_movInto (r : XReg) (n : Nat) : touchFreeB (movInto r n) = true := by
  unfold movInto
  split
  · rfl
  · simp [touchFreeB, touchFreeD, touchFree, Emit.ins]

/-- The address of an access at `[sp, #c]`. -/
abbrev spAt (s : MachineData) (c : Int64) (i : Option Index) : BitVec 64 :=
  immAddr s.regs .SP c i

/-- **A load at `[sp, #c]` touches its address.** -/
theorem ldrSp_touches {w : RegWidth} {d : RegOrZr w} {c : Int64} {i : Option Index}
    (hnw : (spAt s c i).toNat + w.bytes ≤ 2 ^ 64) :
    Touches (T L R (.instr ⟨w, .LDR d (.addr ⟨.low .SP .W64, .imm ⟨.int64 c, i⟩⟩)⟩) s q pc')
      [(spAt s c i).toNat] := by
  intro ns st hp
  simp only [T, Directive.interp, Instr.interp, Operation.interp, AddrOrLit.interpLoad,
    AddrExpr.interpLoad, path_exec_iff] at hp
  obtain ⟨_, rfl, hp⟩ := hp
  obtain ⟨-, hp⟩ := checkSP_path rfl hp
  rw [Interp.eval_imm] at hp
  obtain ⟨v, ns', h1, h2⟩ := load_path (w := (w : MemWidth)) hnw hp
  simp only [MachineData.setRegOrZr] at h2
  rw [touched_exec, h1, (path_done_iff.mp h2).1]; rfl

/-- **A store at `[sp, #c]` touches its address.** -/
theorem strSp_touches {w : RegWidth} {d : RegOrZr w} {c : Int64} {i : Option Index}
    (hnw : (spAt s c i).toNat + w.bytes ≤ 2 ^ 64) :
    Touches (T L R (.instr ⟨w, .STR d ⟨.low .SP .W64, .imm ⟨.int64 c, i⟩⟩⟩) s q pc')
      [(spAt s c i).toNat] := by
  intro ns st hp
  simp only [T, Directive.interp, Instr.interp, Operation.interp, AddrExpr.interpStore,
    path_exec_iff] at hp
  obtain ⟨_, rfl, hp⟩ := hp
  obtain ⟨-, hp⟩ := checkSP_path rfl hp
  rw [Interp.eval_imm] at hp
  obtain ⟨s', ns', h1, h2⟩ := store_path (w := (w : MemWidth)) hnw hp
  rw [touched_exec, h1, (path_done_iff.mp h2).1]; rfl

/-- **A pair store at `[sp, #c]` touches its two halves**, low first. -/
theorem stpSp_touches {a b : RegOrZr .W64} {c : Int64} {i : Option Index}
    (hnw : (spAt s c i).toNat + 16 ≤ 2 ^ 64) :
    Touches (T L R (.instr ⟨.W64, .STP a b ⟨.low .SP .W64, .imm ⟨.int64 c, i⟩⟩⟩) s q pc')
      [(spAt s c i).toNat, (spAt s c i).toNat + 8] := by
  intro ns st hp
  simp only [T, Directive.interp, Instr.interp, Operation.interp, path_exec_iff] at hp
  obtain ⟨_, rfl, hp⟩ := hp
  obtain ⟨-, hp⟩ := checkSP_path rfl hp
  rw [Interp.eval_imm] at hp
  have hnw' : (immAddr s.regs .SP c i).toNat + 16 ≤ 2 ^ 64 := hnw
  obtain ⟨s', ns', h1, h2⟩ := store_path (w := .W64) (by simp; omega) hp
  have h8 : (spAt s c i + RegWidth.W64.bytesv).toNat = (spAt s c i).toNat + 8 := by
    simp only [spAt, RegWidth.bytesv, BitVec.toNat_add]; simp; omega
  obtain ⟨s'', ns'', h3, h4⟩ := store_path (w := .W64) (by simp; omega) h2
  rw [touched_exec, h1, h3, (path_done_iff.mp h4).1, h8]; rfl

/-- **The probe touches `sp`.** -/
theorem probe_touches : Touches (T L R probeInstr s q pc') [s.regs.SP.toBitVec.toNat] := by
  intro ns st hp
  have hp' := hp
  simp only [probeInstr, Emit.ins, spAddr, spReg, T, Directive.interp, Instr.interp,
    Operation.interp, AddrOrLit.interpLoad, AddrExpr.interpLoad, path_exec_iff] at hp'
  obtain ⟨_, -, hp'⟩ := hp'
  obtain ⟨hal, -⟩ := checkSP_path rfl hp'
  have hlt := s.regs.SP.toBitVec.isLt
  have he : s.regs.SP.toNat = s.regs.SP.toBitVec.toNat := rfl
  have ha : (spAt s (.ofInt 0) none).toNat = s.regs.SP.toBitVec.toNat := by
    simp [spAt, immAddr, Reg64s.getRegOrSp64]
  have h := ldrSp_touches (L := L) (R := R) (q := q) (pc' := pc') (w := .W64)
    (d := .low .XZR .W64) (c := .ofInt 0) (i := none) (s := s) (by rw [ha]; simp; omega) ns st
    (by simpa [probeInstr, Emit.ins, spAddr, spReg] using hp)
  rw [h, ha]

/-- **The probe changes nothing**: its resolutions to a next state are to `s`, at `pc'`. -/
theorem probe_next_eq {ns : List Node} {st : MachineState}
    (hp : Path (T L R probeInstr s q pc') ns (.next st)) : st = ⟨s, pc'⟩ := by
  simp only [probeInstr, Emit.ins, spAddr, spReg, T, Directive.interp, Instr.interp,
    Operation.interp, AddrOrLit.interpLoad, AddrExpr.interpLoad, path_exec_iff] at hp
  obtain ⟨_, -, hp⟩ := hp
  obtain ⟨hal, hp⟩ := checkSP_path rfl hp
  rw [Interp.eval_imm] at hp
  have hlt := s.regs.SP.toBitVec.isLt
  have hnw : (immAddr s.regs .SP (.ofInt 0) none).toNat + (RegWidth.W64 : MemWidth).bytes ≤
      2 ^ 64 := by
    have he : s.regs.SP.toNat = s.regs.SP.toBitVec.toNat := rfl
    simp [immAddr, Reg64s.getRegOrSp64]; omega
  obtain ⟨v, ns', -, h2⟩ := load_path hnw hp
  simp only [MachineData.setRegOrZr, immWb_none, setRegOrZr_low_xzr] at h2
  cases (path_done_iff.mp h2).2
  rfl

end Instrs

end AArch64Asm.Frame.Touch
