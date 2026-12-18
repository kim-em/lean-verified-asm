/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Sse.Step

/-!
# Stepping scalar SSE without the builtins

This module imports only `X86Asm.Sse.Step` (no `X86Asm.Builtin*`, no `X86Asm.Step`), as a
compiler's emission proofs would. It steps a hand-written example with spilled inputs, `(long)
(x + y)` with the doubles `x` and `y` in stack slots, so with `disp(%rsp)` memory sources:

    movsd     8(%rsp), %xmm0
    addsd     16(%rsp), %xmm0
    cvttsd2si %xmm0, %rax

`addSpilled_correct` runs it with the `Eventually` lemmas. `addsd_wp` steps the `addsd` through
its effect tree instead (`step_instr`, `addsdMem_interp`, `require_access_of_le`), for a
predicate on effect trees in the style of a client's weakest precondition (`Wp`), which tells
a permission fault on the read span from a successful step and asks for execute permission on
the instruction's span. `addsd_denied` shows a refused read faulting without knowing whether
the bytes are mapped (`addsdMem_interp_raw`). `addsd_linked` steps it in the program linked
against any resolver.
-/

open Kraken (WellFormedLayout)
open X86Asm X86Asm.Step X86Asm.Regs

@[expose] public section

namespace SseStepUse

def addSpilled : _root_.Program :=
  [sseI (.movsd (.avx (.xmm .mm0)) (.mem (baseDisp .rsp 8))),
   sseI (.addsd (.xmm .mm0) (.mem (baseDisp .rsp 16))),
   sseI (.cvttsd2si .W64 (.low .rax .W64) (.avx (.xmm .mm0)))]

/-- With the doubles `x` and `y` in the stack slots `8(%rsp)` and `16(%rsp)`, the sequence ends
with `%rax = cvtt64 (x + y)`, `%rsp` and memory unchanged, and the `double` lane of `%xmm0`
holding the sum. -/
theorem addSpilled_correct [WellFormedLayout addSpilled] (s : MachineData) (x y : Int)
    (hx : Mem.loadInt s.dmem (s.regs.get64 .rsp + 8) 8 = some x)
    (hy : Mem.loadInt s.dmem (s.regs.get64 .rsp + 16) 8 = some y) :
    Eventually (step1 addSpilled.toExecutable)
      (fun st => st.pc = addSpilled.toExecutable.addrOf 3 ∧
        st.data.regs.get64 .rax =
          (X86Float.F64.cvtt64 (X86Float.F64.add (.ofBits (BitVec.ofInt 64 x)) (.ofBits (BitVec.ofInt 64 y)))).toBitVec ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp ∧
        lane st.data.zmms .mm0 64 = (X86Float.F64.add (.ofBits (BitVec.ofInt 64 x)) (.ofBits (BitVec.ofInt 64 y))).toBits ∧
        st.data.dmem = s.dmem)
      ⟨s, addSpilled.toExecutable.addrOf 0⟩ := by
  refine movsdLoad (k := 0) rfl (by rw [ea_baseDisp]; exact hx) ?_
  refine addsdMem (k := 1) rfl (by rw [ea_baseDisp]; exact hy) ?_
  refine cvttsd2siq (k := 2) rfl ?_
  refine .done _ ⟨rfl, ?_, get64_set64_ne (x := .rax) (y := .rsp) _ _ (by decide), ?_, rfl⟩
  · rw [get64_set64_self, lane_set512_legacyLow _ _ _ _ (by decide),
      lane_set512_replaceLow _ _ _ _ (by decide), IEEEFloat.F64.ofBits_toBits]
  · rw [lane_set512_legacyLow _ _ _ _ (by decide),
      lane_set512_replaceLow _ _ _ _ (by decide)]

/-- A weakest precondition on effect trees, in the style of a compiler's: every outcome is a
state in `Q`, or a read refused by the read permissions `R` (a fault, which must satisfy `F`);
fetching the instruction needs execute permission `X` on its span. -/
def Wp (R F : Std.Rco Kraken.AddressBound → Prop) (X : Std.Rco Int64 → Prop)
    (Q : MachineState → Prop) : Effects → Prop
  | .done s => Q s
  | .require_read_access span ok => (R span → Wp R F X Q (ok ())) ∧ (¬ R span → F span)
  | .require_exec_access span ok => X span ∧ Wp R F X Q (ok ())
  | _ => False

/-- The `addsd 16(%rsp), %xmm0` step, through its effects. Kraken checks execute permission on
the instruction's span (`hx`) and, when the 8 bytes at `%rsp + 16` do not cross 2^64, read
permission on exactly the span `[%rsp + 16, %rsp + 24)`: that is its only read check. A refusal
is a fault on that span; otherwise the step reaches the next directive with the sum in
`%xmm0`. -/
theorem addsd_wp [WellFormedLayout addSpilled] (s : MachineData) (y : Int)
    (R F : Std.Rco Kraken.AddressBound → Prop) (X : Std.Rco Int64 → Prop)
    (hx : X ⟨addSpilled.toExecutable.addrOf 1, addSpilled.toExecutable.addrOf 2⟩)
    (hy : Mem.loadInt s.dmem (s.regs.get64 .rsp + 16) 8 = some y)
    (hfit : (s.regs.get64 .rsp + 16).toNat + 8 ≤ 2 ^ 64)
    (hF : ∀ span : Std.Rco Kraken.AddressBound, span.lower.val = (s.regs.get64 .rsp + 16).toNat →
      span.upper.val = (s.regs.get64 .rsp + 16).toNat + 8 → ¬ R span → F span) :
    Wp R F X
      (fun st => st.pc = addSpilled.toExecutable.addrOf 2 ∧
        lane st.data.zmms .mm0 64 = (X86Float.F64.add (.ofBits (lane s.zmms .mm0 64)) (.ofBits (BitVec.ofInt 64 y))).toBits)
      (Executable.step addSpilled.toExecutable ⟨s, addSpilled.toExecutable.addrOf 1⟩ .done) := by
  letI := addSpilled.toExecutable.labels
  letI := addSpilled.toExecutable.resolver
  have hy' (q : Std.Rco Int64) : Mem.loadInt s.dmem (eaAt q s (baseDisp .rsp 16)) 8 = some y := by
    rw [eaAt_baseDisp]; exact hy
  rw [step_instr (k := 1) (i := .avx .W64 .W128 (.addsd (.xmm .mm0) (.mem (baseDisp .rsp 16))))
    rfl]
  rw [addsdMem_interp (hy' _), eaAt_baseDisp, require_access_of_le (by exact hfit)]
  simp only [Wp]
  exact ⟨hx, fun _ => ⟨trivial, lane_set512_legacyLow _ _ _ _ (by decide)⟩, hF _ rfl rfl⟩

/-- A refused read faults whatever the memory: with no read permission on
`[%rsp + 16, %rsp + 24)`, the `addsd` step is that fault, for every postcondition and whether or
not the bytes are mapped (`addsdMem_interp_raw`, no `Mem.loadInt` hypothesis). -/
theorem addsd_denied [WellFormedLayout addSpilled] (s : MachineData)
    (R F : Std.Rco Kraken.AddressBound → Prop) (X : Std.Rco Int64 → Prop)
    (Q : MachineState → Prop)
    (hx : X ⟨addSpilled.toExecutable.addrOf 1, addSpilled.toExecutable.addrOf 2⟩)
    (hfit : (s.regs.get64 .rsp + 16).toNat + 8 ≤ 2 ^ 64)
    (hR : ∀ span : Std.Rco Kraken.AddressBound, span.lower.val = (s.regs.get64 .rsp + 16).toNat →
      span.upper.val = (s.regs.get64 .rsp + 16).toNat + 8 → ¬ R span ∧ F span) :
    Wp R F X Q
      (Executable.step addSpilled.toExecutable ⟨s, addSpilled.toExecutable.addrOf 1⟩ .done) := by
  letI := addSpilled.toExecutable.labels
  letI := addSpilled.toExecutable.resolver
  rw [step_instr (k := 1) (i := .avx .W64 .W128 (.addsd (.xmm .mm0) (.mem (baseDisp .rsp 16))))
    rfl]
  rw [addsdMem_interp_raw, eaAt_baseDisp, require_access_of_le (by exact hfit)]
  simp only [Wp]
  exact ⟨hx, fun h => absurd h (hR _ rfl rfl).1, fun _ => (hR _ rfl rfl).2⟩

/-- The `addsd` step in the program linked against any resolver `R` (the relation of a linked
run): its operand is at `eaL R …`, which for `16(%rsp)` is `%rsp + 16` as unlinked. -/
theorem addsd_linked [WellFormedLayout addSpilled] (R : SymbolResolver) (s : MachineData) (y : Int)
    (post : MachineState → Prop)
    (hy : Mem.loadInt s.dmem (s.regs.get64 .rsp + 16) 8 = some y)
    (h : Eventually (step1 (addSpilled.toExecutable.withResolver R)) post
      ⟨{ s with zmms := s.zmms.set512 .mm0 (Feasibility.Float.legacyLow (s.zmms.get512 .mm0)
          (X86Float.F64.add (.ofBits (lane s.zmms .mm0 64)) (.ofBits (BitVec.ofInt 64 y))).toBits) },
        addSpilled.toExecutable.addrOf 2⟩) :
    Eventually (step1 (addSpilled.toExecutable.withResolver R)) post
      ⟨s, addSpilled.toExecutable.addrOf 1⟩ :=
  addsdMem_linked (k := 1) R rfl (by rw [eaL_baseDisp]; exact hy) h

end SseStepUse
