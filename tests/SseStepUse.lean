/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Sse.Step

/-!
# Stepping scalar SSE without the builtins

This module imports only `X86Asm.Sse.Step` (no `X86Asm.Builtin*`, no `X86Asm.Step`), as a
compiler's emission proofs would. It steps a three-instruction sequence with `disp(%rsp)`
memory sources, the code `spillAll` produces for `(long) (x + y)` with both doubles spilled:

    movsd     8(%rsp), %xmm0
    addsd     16(%rsp), %xmm0
    cvttsd2si %xmm0, %rax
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

end SseStepUse
