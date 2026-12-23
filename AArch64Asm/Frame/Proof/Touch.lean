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
* `probe_touches`: the probe `ldr xzr, [sp]` touches `sp`, from every state, whether or not it
  is readable, and `probe_next_eq`: a probe that completes changes nothing.

For the prologue's run with no premise on memory (`AArch64Asm.Frame.Proof.EnterTouches`), the
steps' next states are also memory-blind: `noMem` erases memory, a register-only instruction
maps states equal up to memory to such states (`touchFree_noMem`), and a store changes only
memory and its writeback (`strSp_next`, `stpSp_next`).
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

/-- **A state's registers and flags**: everything but memory. -/
def noMem (s : MachineData) : MachineData := { s with dmem := ∅, unknownMem := ∅ }

theorem noMem_regs {a b : MachineData} (h : noMem a = noMem b) : a.regs = b.regs := by
  show (noMem a).regs = (noMem b).regs
  rw [h]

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

/-- A device callback whose every branch is rejected at once is rejected, touching nothing. -/
theorem deviceView_reject {k : DataMem → Effects} {o : Outcome MachineData}
    (hk : ∀ view ns, Path (k view) ns o → ns = [] ∧ o = .reject)
    (h : Path (s.deviceView k) ns o) : touched ns = [] ∧ o = .reject := by
  simp only [MachineData.deviceView] at h
  split at h
  · obtain ⟨rfl, ho⟩ := hk _ _ h; exact ⟨rfl, ho⟩
  · obtain ⟨_, _, rfl, h'⟩ := path_undefined_iff.mp h
    obtain ⟨rfl, ho⟩ := hk _ _ h'; exact ⟨rfl, ho⟩

/-- **A load touches its address**, then its continuation's from the same state, or it is
rejected there (an address not in memory, a device's). -/
theorem load_path {A : BitVec 64} {w : MemWidth} {ret : w.type → MachineData → Effects}
    {o : Outcome MachineData} (hnw : A.toNat + w.bytes ≤ 2 ^ 64)
    (h : Path (s.load A w ret) ns o) :
    ∃ t₁, touched ns = A.toNat :: t₁ ∧
      ((∃ v ns', touched ns' = t₁ ∧ Path (ret v s) ns' o) ∨ (t₁ = [] ∧ o = .reject)) := by
  simp only [MachineData.load] at h
  rw [require_access_le (by cases w <;> decide) hnw] at h
  obtain ⟨ns₁, rfl, h₁⟩ := path_read_iff.mp h
  clear h
  simp only [touched_read, spanOf_lower]
  refine ⟨_, rfl, ?_⟩
  split at h₁
  · exact .inl ⟨_, _, rfl, h₁⟩
  · split at h₁
    · obtain ⟨bs, ns', h1, h2⟩ := readBytes_path h₁
      exact .inl ⟨_, _, h1.symm, h2⟩
    · exact .inr (deviceView_reject (fun _ _ h => by cases h; exact ⟨rfl, rfl⟩) h₁)

/-- **A store touches its address**, then its continuation's from a state that differs only in
memory (`noMem`), or it is rejected there. -/
theorem store_path {A : BitVec 64} {w : MemWidth} {v : w.type} {ret : MachineData → Effects}
    {o : Outcome MachineData} (hnw : A.toNat + w.bytes ≤ 2 ^ 64)
    (h : Path (s.store A v ret) ns o) :
    ∃ t₁, touched ns = A.toNat :: t₁ ∧
      ((∃ s' ns', noMem s' = noMem s ∧ touched ns' = t₁ ∧ Path (ret s') ns' o) ∨
        (t₁ = [] ∧ o = .reject)) := by
  simp only [MachineData.store] at h
  rw [require_access_le (by cases w <;> decide) hnw] at h
  obtain ⟨ns₁, rfl, h₁⟩ := path_write_iff.mp h
  clear h
  simp only [touched_write, spanOf_lower]
  refine ⟨_, rfl, ?_⟩
  split at h₁
  · exact .inl ⟨_, _, by rfl, rfl, h₁⟩
  · split at h₁
    · exact .inl ⟨_, _, by rfl, rfl, h₁⟩
    · exact .inr (deviceView_reject (fun _ _ h => by cases h; exact ⟨rfl, rfl⟩) h₁)

/-- **A store's continuation, wherever it is**: a resolution of a store to a next state is one
of its continuation from a state that differs only in memory (wrapping or not). -/
theorem store_cont {A : BitVec 64} {w : MemWidth} {v : w.type} {ret : MachineData → Effects}
    {st : MachineState} (h : Path (s.store A v ret) ns (.next st)) :
    ∃ s' ns', noMem s' = noMem s ∧ Path (ret s') ns' (.next st) := by
  have hk : ∀ ns, Path ((fun _unit : Unit => match Mem.loadInt s.dmem A w.bytes with
      | .some _ => ret { s with dmem := Mem.storeInt s.dmem A w.bytes v.toInt }
      | .none =>
        if s.mapped A w.bytes then ret (s.write A (Int.toBytes w.bytes v.toInt))
        else s.deviceView fun view => nonmem_store view A v
          (fun dmem => ret (s.afterDevice view dmem))) ()) ns (.next st) →
      ∃ s' ns', noMem s' = noMem s ∧ Path (ret s') ns' (.next st) := by
    intro ns h₁
    dsimp only at h₁
    split at h₁
    · exact ⟨_, _, by rfl, h₁⟩
    · split at h₁
      · exact ⟨_, _, by rfl, h₁⟩
      · cases (deviceView_reject (o := .next st) (fun _ _ h => by cases h) h₁).2
  simp only [MachineData.store, require_access] at h
  split at h
  · obtain ⟨ns₁, -, h₁⟩ := path_write_iff.mp h
    exact hk _ h₁
  · obtain ⟨ns₁, -, h₁⟩ := path_write_iff.mp h
    obtain ⟨ns₂, -, h₂⟩ := path_write_iff.mp h₁
    exact hk _ h₂

/-- An `sp`-based access passes the alignment check only from an aligned `sp`; else it is
rejected, touching nothing. -/
theorem checkSP_path {mem : AddrExpr} (hb : mem.base = .low .SP .W64) {ok : Unit → Effects}
    {o : Outcome MachineData} (h : Path (mem.checkSPAlignment s ok) ns o) :
    (s.regs.SP.toBitVec.toNat % 16 = 0 ∧ Path (ok ()) ns o) ∨ (ns = [] ∧ o = .reject) := by
  rcases mem with ⟨⟨b, _⟩, off⟩
  cases hb
  simp only [AddrExpr.checkSPAlignment] at h
  split at h
  · cases h; exact .inr ⟨rfl, rfl⟩
  · rename_i hal
    refine .inl ⟨?_, h⟩
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hal
    have := congrArg BitVec.toNat hal
    simpa [Reg64s.getRegOrSp, RegOrSp.base, BitVec.take, Reg64s.getRegOrSp64,
      BitVec.toNat_umod] using this

end Mem

/-! ## Instructions -/

section Instrs

variable [PACFunction] {L : Kraken.Labels} {R : SymbolResolver} {q : Std.Rco Int64}
  {s : MachineData}
  {pc' : Int64}

/-- The register-only forms the frame code emits: they touch no memory. -/
def touchFree : {w : RegWidth} → Operation w → Bool
  | _, .ADD_e .. | _, .SUB_e .. | _, .SUBS_e .. | _, .AND_i .. | _, .UBFM .. | _, .MOVZ ..
  | _, .MOVK .. | _, .CBZ .. | _, .CBNZ .. | _, .B_cond .. | _, .B _ | _, .BRK _ => true
  | _, _ => false

omit [PACFunction] in
/-- A tree whose every resolution touches nothing. -/
theorem Touches.of_nil {t : Effects} (h : ∀ ns o, Path t ns o → touched ns = []) :
    Touches t [] :=
  fun ns o hp => by rw [h ns o hp]; exact ⟨List.prefix_refl _, fun _ _ => rfl⟩

/-- Every resolution of a register-only instruction touches nothing. -/
theorem touchFree_nil {i : Instr} (h : touchFree i.operation = true) {ns : List Node}
    {o : Outcome MachineData} (hp : Path (T L R (.instr i) s q pc') ns o) : touched ns = [] := by
  rcases i with ⟨w, op⟩
  cases op <;> simp only [touchFree, Bool.false_eq_true] at h
  all_goals
    simp only [T, Directive.interp, Instr.interp, Operation.interp, MachineData.setRegOrSp,
      MachineData.setRegOrZr, path_exec_iff] at hp
    obtain ⟨_, rfl, hp⟩ := hp
    (try split at hp) <;> cases hp <;> rfl

/-- **A register-only instruction touches nothing.** -/
theorem touchFree_touches {i : Instr} (h : touchFree i.operation = true) :
    Touches (T L R (.instr i) s q pc') [] :=
  Touches.of_nil fun _ _ hp => touchFree_nil h hp

/-- **A register-only instruction ignores memory**: from two states that differ only in memory,
its steps go to the same pc and to states that differ only in memory. -/
theorem touchFree_noMem {i : Instr} (h : touchFree i.operation = true) {s₂ : MachineData}
    (hs : noMem s = noMem s₂) {ns ns₂ : List Node} {st st₂ : MachineState}
    (hp : Path (T L R (.instr i) s q pc') ns (.next st))
    (hp₂ : Path (T L R (.instr i) s₂ q pc') ns₂ (.next st₂)) :
    noMem st.data = noMem st₂.data ∧ st.pc = st₂.pc := by
  rcases s with ⟨r, f, tp, pa, ex, d, u⟩
  rcases s₂ with ⟨r₂, f₂, tp₂, pa₂, ex₂, d₂, u₂⟩
  simp only [noMem, MachineData.mk.injEq, and_true] at hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
  rcases i with ⟨w, op⟩
  cases op <;> simp only [touchFree, Bool.false_eq_true] at h
  all_goals
    simp only [T, Directive.interp, Instr.interp, Operation.interp, MachineData.setRegOrSp,
      MachineData.setRegOrZr, path_exec_iff] at hp hp₂
    obtain ⟨_, rfl, hp⟩ := hp
    obtain ⟨_, rfl, hp₂⟩ := hp₂
    (try split at hp) <;> (try split at hp₂) <;> (try simp_all) <;> cases hp <;> cases hp₂ <;>
      exact ⟨rfl, rfl⟩

/-- A label touches nothing. -/
theorem label_touches (lbl : Kraken.Label) : Touches (T L R (.label lbl) s q pc') [] :=
  Touches.of_nil fun ns o hp => by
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

omit [PACFunction] in
theorem touchFreeB_append {c c' : Code} (h : touchFreeB c = true) (h' : touchFreeB c' = true) :
    touchFreeB (c ++ c') = true := by
  simp only [touchFreeB, List.all_append, Bool.and_eq_true] at h h' ⊢
  exact ⟨h, h'⟩

omit [PACFunction] in
theorem touchFreeB_movInto (r : XReg) (n : Nat) : touchFreeB (movInto r n) = true := by
  unfold movInto
  split
  · rfl
  · simp [touchFreeB, touchFreeD, touchFree, Emit.ins]

/-- The address of an access at `[sp, #c]`. -/
abbrev spAt (s : MachineData) (c : Int64) (i : Option Index) : BitVec 64 :=
  immAddr s.regs .SP c i

/-- **A load at `[sp, #c]` touches its address**, whether or not it is in memory (from an
aligned `sp`, where it does not wrap; from an unaligned one it is rejected, touching nothing). -/
theorem ldrSp_touches {w : RegWidth} {d : RegOrZr w} {c : Int64} {i : Option Index}
    (hnw : s.regs.SP.toBitVec.toNat % 16 = 0 → (spAt s c i).toNat + w.bytes ≤ 2 ^ 64) :
    Touches (T L R (.instr ⟨w, .LDR d (.addr ⟨.low .SP .W64, .imm ⟨.int64 c, i⟩⟩)⟩) s q pc')
      [(spAt s c i).toNat] := by
  intro ns o hp
  simp only [T, Directive.interp, Instr.interp, Operation.interp, AddrOrLit.interpLoad,
    AddrExpr.interpLoad, path_exec_iff] at hp
  obtain ⟨_, rfl, hp⟩ := hp
  rcases checkSP_path rfl hp with ⟨hal, hp⟩ | ⟨rfl, rfl⟩
  · rw [Interp.eval_imm] at hp
    obtain ⟨t₁, h1, h2⟩ := load_path (w := (w : MemWidth)) (hnw hal) hp
    rw [touched_exec, h1]
    rcases h2 with ⟨v, ns', h3, h4⟩ | ⟨rfl, rfl⟩
    · simp only [MachineData.setRegOrZr] at h4
      rw [← h3, (path_done_iff.mp h4).1]
      exact ⟨List.prefix_refl _, fun _ _ => rfl⟩
    · exact ⟨List.prefix_refl _, fun _ h => by cases h⟩
  · exact ⟨List.nil_prefix, fun _ h => by cases h⟩

/-- **A store at `[sp, #c]` touches its address**, whether or not it is in memory. -/
theorem strSp_touches {w : RegWidth} {d : RegOrZr w} {c : Int64} {i : Option Index}
    (hnw : (spAt s c i).toNat + w.bytes ≤ 2 ^ 64) :
    Touches (T L R (.instr ⟨w, .STR d ⟨.low .SP .W64, .imm ⟨.int64 c, i⟩⟩⟩) s q pc')
      [(spAt s c i).toNat] := by
  intro ns o hp
  simp only [T, Directive.interp, Instr.interp, Operation.interp, AddrExpr.interpStore,
    path_exec_iff] at hp
  obtain ⟨_, rfl, hp⟩ := hp
  rcases checkSP_path rfl hp with ⟨-, hp⟩ | ⟨rfl, rfl⟩
  · rw [Interp.eval_imm] at hp
    obtain ⟨t₁, h1, h2⟩ := store_path (w := (w : MemWidth)) hnw hp
    rw [touched_exec, h1]
    rcases h2 with ⟨s', ns', -, h3, h4⟩ | ⟨rfl, rfl⟩
    · rw [← h3, (path_done_iff.mp h4).1]
      exact ⟨List.prefix_refl _, fun _ _ => rfl⟩
    · exact ⟨List.prefix_refl _, fun _ h => by cases h⟩
  · exact ⟨List.nil_prefix, fun _ h => by cases h⟩

/-- **A pair store at `[sp, #c]` touches its two halves**, low first, whether or not they are
in memory. -/
theorem stpSp_touches {a b : RegOrZr .W64} {c : Int64} {i : Option Index}
    (hnw : (spAt s c i).toNat + 16 ≤ 2 ^ 64) :
    Touches (T L R (.instr ⟨.W64, .STP a b ⟨.low .SP .W64, .imm ⟨.int64 c, i⟩⟩⟩) s q pc')
      [(spAt s c i).toNat, (spAt s c i).toNat + 8] := by
  intro ns o hp
  simp only [T, Directive.interp, Instr.interp, Operation.interp, path_exec_iff] at hp
  obtain ⟨_, rfl, hp⟩ := hp
  rcases checkSP_path rfl hp with ⟨-, hp⟩ | ⟨rfl, rfl⟩
  · rw [Interp.eval_imm] at hp
    have hnw' : (immAddr s.regs .SP c i).toNat + 16 ≤ 2 ^ 64 := hnw
    obtain ⟨t₁, h1, h2⟩ := store_path (w := .W64) (by simp; omega) hp
    have h8 : (spAt s c i + RegWidth.W64.bytesv).toNat = (spAt s c i).toNat + 8 := by
      simp only [spAt, RegWidth.bytesv, BitVec.toNat_add]; simp; omega
    rw [touched_exec, h1]
    rcases h2 with ⟨s', ns', -, h3, h4⟩ | ⟨rfl, rfl⟩
    · obtain ⟨t₂, h5, h6⟩ := store_path (w := .W64) (by simp; omega) h4
      rw [← h3, h5, h8]
      rcases h6 with ⟨s'', ns'', -, h7, h9⟩ | ⟨rfl, rfl⟩
      · rw [← h7, (path_done_iff.mp h9).1]
        exact ⟨List.prefix_refl _, fun _ _ => rfl⟩
      · exact ⟨List.prefix_refl _, fun _ h => by cases h⟩
    · exact ⟨⟨[_], rfl⟩, fun _ h => by cases h⟩
  · exact ⟨List.nil_prefix, fun _ h => by cases h⟩

omit [PACFunction] in
/-- States that differ only in memory, with the same registers written, still do. -/
theorem noMem_withRegs {a b : MachineData} (h : noMem a = noMem b) (f : Reg64s → Reg64s) :
    noMem { a with regs := f a.regs } = noMem { b with regs := f b.regs } := by
  rcases a with ⟨r, fl, tp, pa, ex, d, u⟩
  rcases b with ⟨r₂, fl₂, tp₂, pa₂, ex₂, d₂, u₂⟩
  simp only [noMem, MachineData.mk.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- **A store at `[sp, #c]` changes only memory and the writeback**: its resolutions to a next
state are at `pc'`, with the registers of the writeback. -/
theorem strSp_next {w : RegWidth} {d : RegOrZr w} {c : Int64} {i : Option Index}
    {ns : List Node} {st : MachineState}
    (hp : Path (T L R (.instr ⟨w, .STR d ⟨.low .SP .W64, .imm ⟨.int64 c, i⟩⟩⟩) s q pc') ns
      (.next st)) :
    st.pc = pc' ∧ noMem st.data = noMem { s with regs := immWb s.regs .SP c i } := by
  simp only [T, Directive.interp, Instr.interp, Operation.interp, AddrExpr.interpStore,
    path_exec_iff] at hp
  obtain ⟨_, -, hp⟩ := hp
  rcases checkSP_path rfl hp with ⟨-, hp⟩ | ⟨-, h⟩
  · rw [Interp.eval_imm] at hp
    obtain ⟨s', ns', hs', h4⟩ := store_cont hp
    cases (path_done_iff.mp h4).2
    exact ⟨rfl, hs'⟩
  · cases h

/-- **A pair store at `[sp, #c]` changes only memory and the writeback.** -/
theorem stpSp_next {a b : RegOrZr .W64} {c : Int64} {i : Option Index}
    {ns : List Node} {st : MachineState}
    (hp : Path (T L R (.instr ⟨.W64, .STP a b ⟨.low .SP .W64, .imm ⟨.int64 c, i⟩⟩⟩) s q pc') ns
      (.next st)) :
    st.pc = pc' ∧ noMem st.data = noMem { s with regs := immWb s.regs .SP c i } := by
  simp only [T, Directive.interp, Instr.interp, Operation.interp, path_exec_iff] at hp
  obtain ⟨_, -, hp⟩ := hp
  rcases checkSP_path rfl hp with ⟨-, hp⟩ | ⟨-, h⟩
  · rw [Interp.eval_imm] at hp
    obtain ⟨s', ns', hs', h4⟩ := store_cont hp
    obtain ⟨s'', ns'', hs'', h9⟩ := store_cont h4
    cases (path_done_iff.mp h9).2
    exact ⟨rfl, hs''.trans hs'⟩
  · cases h

/-- **The probe touches `sp`**, whether or not it is readable: a probe of the guard page is
rejected after its read requirement, which is in its touches. -/
theorem probe_touches : Touches (T L R probeInstr s q pc') [s.regs.SP.toBitVec.toNat] := by
  have hlt := s.regs.SP.toBitVec.isLt
  have he : s.regs.SP.toNat = s.regs.SP.toBitVec.toNat := rfl
  have ha : (spAt s (.ofInt 0) none).toNat = s.regs.SP.toBitVec.toNat := by
    simp [spAt, immAddr, Reg64s.getRegOrSp64]
  have hnw : s.regs.SP.toBitVec.toNat % 16 = 0 →
      (spAt s (.ofInt 0) none).toNat + (RegWidth.W64).bytes ≤ 2 ^ 64 := by
    intro hal
    have h8 : (RegWidth.W64).bytes = 8 := rfl
    omega
  have h := ldrSp_touches (L := L) (R := R) (q := q) (pc' := pc') (w := .W64)
    (d := .low .XZR .W64) (c := .ofInt 0) (i := none) (s := s) hnw
  rw [ha] at h
  simpa [probeInstr, Emit.ins, spAddr, spReg] using h

/-- **The probe changes nothing**: its resolutions to a next state are to `s`, at `pc'`. -/
theorem probe_next_eq {ns : List Node} {st : MachineState}
    (hp : Path (T L R probeInstr s q pc') ns (.next st)) : st = ⟨s, pc'⟩ := by
  simp only [probeInstr, Emit.ins, spAddr, spReg, T, Directive.interp, Instr.interp,
    Operation.interp, AddrOrLit.interpLoad, AddrExpr.interpLoad, path_exec_iff] at hp
  obtain ⟨_, -, hp⟩ := hp
  rcases checkSP_path rfl hp with ⟨hal, hp⟩ | ⟨-, h⟩
  · rw [Interp.eval_imm] at hp
    have hlt := s.regs.SP.toBitVec.isLt
    have hnw : (immAddr s.regs .SP (.ofInt 0) none).toNat + (RegWidth.W64 : MemWidth).bytes ≤
        2 ^ 64 := by
      have he : s.regs.SP.toNat = s.regs.SP.toBitVec.toNat := rfl
      simp [immAddr, Reg64s.getRegOrSp64]; omega
    obtain ⟨t₁, -, h2⟩ := load_path hnw hp
    rcases h2 with ⟨v, ns', -, h2⟩ | ⟨-, h⟩
    · simp only [MachineData.setRegOrZr, immWb_none, setRegOrZr_low_xzr] at h2
      cases (path_done_iff.mp h2).2
      rfl
    · cases h
  · cases h

end Instrs

end AArch64Asm.Frame.Touch
