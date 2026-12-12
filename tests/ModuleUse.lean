/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Feasibility.Frame
public import LeanX86Asm.Feasibility.JumpTable
public import LeanX86Asm.Feasibility.ConstPool
public import LeanX86Asm.Select.Spec
public import LeanX86Asm.Json.RoundTrip
import Kraken.X64.Parser
meta import Kraken.X64.PrintATT
meta import LeanX86Asm.Feasibility.JumpTable
meta import LeanX86Asm.Feasibility.ConstPool

/-!
# Using the feasibility contracts from a downstream `module`

The building blocks' contracts must be usable across the module-system import boundary:
callers unfold the frame invariant's predicates, decide the jump-table side conditions and build
the table's memory image. These examples fail to elaborate if a definition's body is hidden.
-/

open Kraken.X64 Kraken.X64.Parser LeanX86Asm.Feasibility

-- A body's precondition yields the argument registers.
example (t s : MachineData) (h : Frame.SameArgs t s) : s.regs.rdi = t.regs.rdi := by
  simp only [Frame.SameArgs] at h; exact h.1

-- The jump-table entry condition is decidable for concrete bodies.
example : JumpTable.startsWithInstr ⸨prog| ret ⸩ = true := by decide
example : JumpTable.startsWithInstr ⸨prog| .Lx: ⸩ = false := by decide

-- The table image unfolds to its entries.
example [Kraken.Labels] (jt : Int64) (c : Kraken.Label) (a : BitVec 64) :
    JumpTable.TableImage jt [c] a =
      (Eq ((Int.toBytes 4 (Kraken.label! c - jt).toInt).At a) ⋆ Std.ExtHashMap.emp) := by
  simp only [JumpTable.TableImage]

-- `constLoad` only takes registers that legacy `movsd` can encode.
example : ConstPool.isLegacyXmm .mm15 = true := by decide
example : ConstPool.isLegacyXmm .mm16 = false := by decide

-- The printed jump table: the indirect jump has its `*`, and entries are label differences.
#guard toATT JumpTable.clangSwitch ==
  "lea .LJT(%rip), %rcx\nmovslq (%rcx,%rax,4), %rax\naddq %rcx, %rax\njmp *%rax\n" ++
  ".Lcase0:\nmovl $10, %eax\nret\n.Lcase1:\nmovl $20, %eax\nret\n.Lcase2:\nmovl $30, %eax\nret\n" ++
  ".Ldefault:\nxorl %eax, %eax\nret\n.LJT:\n.long .Lcase0-.LJT\n.long .Lcase1-.LJT\n" ++
  ".long .Lcase2-.LJT"

-- The printed constant-pool load uses legacy `movsd`.
#guard toATT (ConstPool.constLoad ⟨.mm15, rfl⟩ 42) ==
  "start:\nmovsd .LC0(%rip), %xmm15\njmp done\n.LC0:\n.quad 42\ndone:"

-- The builtins' and Select's postconditions unfold downstream.
example (s s' : MachineData) (h : LeanX86Asm.Builtin.Result .w64 .rax 0 s s') :
    s'.dmem = s.dmem := by
  simp only [LeanX86Asm.Builtin.Result] at h; exact h.2
example (s : MachineData) (h : CondCode.z.interp s.status = false) :
    LeanX86Asm.Select.xmmValue .z .mm1 .mm2 s = s.zmms.get512 .mm1 := by
  simp [LeanX86Asm.Select.xmmValue, h]

-- The JSON round trip, and the decoder's bodies, are usable from a downstream module.
example (p : LeanX86Asm.Program LeanX86Asm.x86_64) :
    LeanX86Asm.Program.fromJson p.toJson = .ok p :=
  LeanX86Asm.JsonFmt.fromJson_toJson p

example : LeanX86Asm.JsonFmt.X64.decReg .W32 (.str "r9d") = .ok (.low .r9 .W32) := rfl
