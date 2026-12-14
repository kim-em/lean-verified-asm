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
a permission fault on the read span from a successful step.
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
          X86Float.F64.cvtt64 (X86Float.F64.add (BitVec.ofInt 64 x) (BitVec.ofInt 64 y)) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp ∧
        lane st.data.zmms .mm0 64 = X86Float.F64.add (BitVec.ofInt 64 x) (BitVec.ofInt 64 y) ∧
        st.data.dmem = s.dmem)
      ⟨s, addSpilled.toExecutable.addrOf 0⟩ := by
  refine movsdLoad (k := 0) rfl (by rw [ea_baseDisp]; exact hx) ?_
  refine addsdMem (k := 1) rfl (by rw [ea_baseDisp]; exact hy) ?_
  refine cvttsd2siq (k := 2) rfl ?_
  refine .done _ ⟨rfl, ?_, get64_set64_ne (x := .rax) (y := .rsp) _ _ (by decide), ?_, rfl⟩
  · rw [get64_set64_self, lane_set512_legacyLow _ _ _ _ (by decide),
      lane_set512_replaceLow _ _ _ _ (by decide)]
  · rw [lane_set512_legacyLow _ _ _ _ (by decide),
      lane_set512_replaceLow _ _ _ _ (by decide)]

/-- A weakest precondition on effect trees, in the style of a compiler's: every outcome is a
state in `Q`, or a read refused by the permissions `R` (a fault, which must satisfy `F`). -/
def Wp (R F : Std.Rco Kraken.AddressBound → Prop) (Q : MachineState → Prop) : Effects → Prop
  | .done s => Q s
  | .require_read_access span ok => (R span → Wp R F Q (ok ())) ∧ (¬ R span → F span)
  | .require_exec_access _ ok => Wp R F Q (ok ())
  | _ => False

/-- The `addsd 16(%rsp), %xmm0` step, through its effects: when the 8 bytes at `%rsp + 16` do
not cross 2^64, Kraken checks exactly the span `[%rsp + 16, %rsp + 24)`; a refusal is a fault
on that span, and otherwise the step reaches the next directive with the sum in `%xmm0`. -/
theorem addsd_wp [WellFormedLayout addSpilled] (s : MachineData) (y : Int)
    (R F : Std.Rco Kraken.AddressBound → Prop)
    (hy : Mem.loadInt s.dmem (s.regs.get64 .rsp + 16) 8 = some y)
    (hfit : (s.regs.get64 .rsp + 16).toNat + 8 ≤ 2 ^ 64)
    (hF : ∀ span : Std.Rco Kraken.AddressBound, span.lower.val = (s.regs.get64 .rsp + 16).toNat →
      span.upper.val = (s.regs.get64 .rsp + 16).toNat + 8 → ¬ R span → F span) :
    Wp R F
      (fun st => st.pc = addSpilled.toExecutable.addrOf 2 ∧
        lane st.data.zmms .mm0 64 = X86Float.F64.add (lane s.zmms .mm0 64) (BitVec.ofInt 64 y))
      (Executable.step addSpilled.toExecutable ⟨s, addSpilled.toExecutable.addrOf 1⟩ .done) := by
  letI := addSpilled.toExecutable.labels
  letI := addSpilled.toExecutable.resolver
  have hy' (q : Std.Rco Int64) : Mem.loadInt s.dmem (eaAt q s (baseDisp .rsp 16)) 8 = some y := by
    rw [eaAt_baseDisp]; exact hy
  rw [step_instr (k := 1) (i := .avx .W64 .W128 (.addsd (.xmm .mm0) (.mem (baseDisp .rsp 16))))
    rfl]
  rw [addsdMem_interp (hy' _), eaAt_baseDisp, require_access_of_le (by exact hfit)]
  simp only [Wp]
  exact ⟨fun _ => ⟨trivial, lane_set512_legacyLow _ _ _ _ (by decide)⟩, hF _ rfl rfl⟩

end SseStepUse
