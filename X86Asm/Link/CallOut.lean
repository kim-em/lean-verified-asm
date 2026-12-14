/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Link.Lowering
public import X86Asm.Atomic.Lib
public import X86Asm.Step
import all Kraken.Separation

/-!
# Calls out of the unit: the call boundary

A call to a function whose code is not in the unit (`__tls_get_addr` in the dynamic linker, a
libatomic entry point) cannot be run by Kraken: the callee's address is outside the executable,
where `step1` makes no progress. Such code is specified at the call boundary, in two halves:

* **out** (`pltCall_out`): the code runs from its entry to the callee's first instruction, in a
  state satisfying the System V entry conditions (`SysV.Call`) with the return address of the
  call pushed and the arguments in place;
* **back** (`ret_back`): from the return address, in any state the callee's contract allows
  (`SysV.Ret` and the callee's own effect), the code goes on.

Composed statements quantify over the return state inside the first half's postcondition:
`Eventually … (fun st => st.pc = f ∧ … ∧ ∀ t', Contract st.data t' → …)`. Nothing is assumed
about the callee: its contract appears only as the hypothesis of that inner implication, so the
statements are not vacuous (and `ret_exists` shows the System V part of a contract can always be
met).
-/

@[expose] public section

-- The `EquivBEq`/`LawfulBEq (BitVec 64)` instances in the statements (under `⋆`) as elaborated
-- before this file was a `module` (issue #31), so that every statement is unchanged.
attribute [local instance high] Std.LawfulBEqOrd.equivBEq Std.LawfulBEqOrd.lawfulBEq

open VerifiedAsm
namespace X86Asm.Link

open Kraken (WellFormedLayout Labels label! label?)
open Kraken.X64.Stack Kraken.X64.SysV

/-- The caller's state at a call: `%rsp` 16-byte aligned, DF clear, the return-address slot and
`d` bytes below it free, the rest `R`. -/
def AtCall (d : Nat) (R : DataMem → Prop) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec.toNat % 16 = 0 ∧ s.df = false ∧
    (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ (Reserve d (s.regs.rsp.toBitVec - 8) ⋆ R))

theorem rsp_aligned_sub (x : BitVec 64) (h : x.toNat % 16 = 0) : (x - 8#64).toNat % 16 = 8 := by
  rw [BitVec.toNat_sub]
  have := x.isLt
  simp only [BitVec.toNat_ofNat] at *
  omega

/-- **Out.** The `call sym@PLT` at index `k` of the unit `W`, linked against `M`, reaches the
callee `f = bind sym` in the state `t` with the return address `addrOf (k + 1)` pushed: `t`
satisfies `SysV.Call d R`, and `t` is `s` with `%rsp` moved down 8 (every other register, the
flags, the segment bases and the vector registers kept). -/
theorem pltCall_out (W : Code) [WellFormedLayout W] (k : Nat) (sym : Kraken.Label)
    (hk : W[k]? = some (Emit.callq (.sym .plt sym))) {M : LinkModel} {f : Int64}
    (hf : M.bind sym = some f) {d : Nat} (R : DataMem → Prop) (s : MachineData)
    (hs : AtCall d R s) {post : MachineState → Prop}
    (h : ∀ t, Kraken.X64.SysV.Call d R (W.toExecutable.addrOf (k + 1)) t →
      t.regs = s.regs.set64 .rsp (s.regs.rsp.toBitVec - 8) → t.status = s.status →
      t.zmms = s.zmms → t.fsBase = s.fsBase → t.gsBase = s.gsBase → post ⟨t, f⟩) :
    Eventually (step1 (W.toExecutable.withResolver M.resolver)) post
      ⟨s, W.toExecutable.addrOf k⟩ := by
  obtain ⟨hal, hdf, hm⟩ := hs
  obtain ⟨bs, hbs, hm1⟩ := Owned.elim hm
  refine step_at_withResolver M.resolver (k := k) hk ?_
  have hsym : @symbol! M.resolver .plt sym = f := SymbolResolver.symbol!_of_symbol? hf
  simp only [Emit.callq, Emit.ins, Directive.interp, Instr.interp,
    Kraken.Effects.All, Operation.interp, RelRegOrMem.interp, ConstExpr.interp!, hsym,
    Int64.add_sub_cancel_left]
  have e8 : s.regs.get64 Reg64.rsp - Width.W64.bytesv = s.regs.rsp.toBitVec - 8 := rfl
  rw [e8]
  rw [store_sep { s with regs := s.regs.set64 Reg64.rsp (s.regs.rsp.toBitVec - 8) } _ .W64 _ _
    bs _ hm1 hbs, Kraken.Effects.All_require_write_access]
  simp only [Kraken.Effects.All, Int64.ofBitVec_toBitVec]
  have hst := Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩
    (W.toExecutable.addrOf (k + 1)).toBitVec.toInt
  refine .done _ (h _ ⟨?_, hdf, hst⟩ rfl rfl rfl rfl rfl)
  show (s.regs.rsp.toBitVec - 8).toNat % 16 = 8
  exact rsp_aligned_sub _ hal

/-- **Back.** After the callee returns (`SysV.Ret d R'` from the entry state `t` of
`pltCall_out`), `%rsp` is the caller's again, the callee-saved registers are the caller's, DF is
clear, and memory is the return-address slot and the reservation (owned again) and `R'`. -/
theorem ret_back {d : Nat} {R' : DataMem → Prop} {ra : Int64} {s t t' : MachineData}
    (ht : t.regs = s.regs.set64 .rsp (s.regs.rsp.toBitVec - 8))
    (hr : Kraken.X64.SysV.Ret d R' ra t t') :
    t'.regs.rsp = s.regs.rsp ∧ SavedRegs s t' ∧ t'.df = false ∧
      (t'.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
        (Reserve d (s.regs.rsp.toBitVec - 8) ⋆ R')) := by
  obtain ⟨hrsp, hdf, hsaved, hmem⟩ := hr
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 := by rw [ht]; rfl
  refine ⟨?_, ?_, hdf, ?_⟩
  · apply UInt64.toBitVec_inj.mp
    rw [hrsp, hrt]
    exact BitVec.sub_add_cancel _ _
  · simp only [SavedRegs, ht] at hsaved; exact hsaved
  · rw [hrt] at hmem; exact hmem

/-- The System V part of a callee contract can always be met: from any entry state, returning
(popping the return address, keeping the callee-saved registers, `R` and the rest) gives a
state satisfying `SysV.Ret`. -/
theorem ret_exists {d : Nat} {R : DataMem → Prop} {ra : Int64} {t : MachineData}
    (ht : Kraken.X64.SysV.Call d R ra t) (v : BitVec 64) :
    ∃ t', Kraken.X64.SysV.Ret d R ra t t' ∧ t'.regs.rax.toBitVec = v ∧
      t'.fsBase = t.fsBase ∧ t'.gsBase = t.gsBase := by
  obtain ⟨_, hdf, hm⟩ := ht
  refine ⟨{ t with regs := (t.regs.set64 .rsp (t.regs.rsp.toBitVec + 8)).set64 .rax v },
    ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, rfl, rfl, rfl⟩
  obtain ⟨x, y, hu, hd, hx, hy⟩ := hm
  exact ⟨x, y, hu, hd, ⟨_, Int.toBytes_length _ _, hx⟩, hy⟩

end X86Asm.Link
