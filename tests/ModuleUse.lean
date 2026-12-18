/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Feasibility.Frame
public import X86Asm.Feasibility.JumpTable
public import X86Asm.Feasibility.ConstPool
public import X86Asm.Select.Spec
public import X86Asm.Json.RoundTrip
-- Every public entry module (STATUS.md, "Public entry modules"), imported from a `module`.
public import VerifiedAsm
public import VerifiedAsm.Program.Print
public import VerifiedAsm.Program.Check
public import VerifiedAsm.Program.CodeModel
public import VerifiedAsm.Json.Program
public import VerifiedAsm.Elf.Object
public import VerifiedAsm.Call.Types
public import X86Asm
public import X86Asm.Interface
public import X86Asm.Program.X86
public import X86Asm.Check
public import X86Asm.Encode.Basic
public import X86Asm.Encode.NormInstr
public import X86Asm.Encode.Format
public import X86Asm.Encode.Encode
public import X86Asm.Encode.Lower
public import X86Asm.Encode.Resolve
public import X86Asm.Decode.Decode
public import X86Asm.Decode.Normalise
public import X86Asm.Link.Model
public import X86Asm.Link.Range
public import X86Asm.Link.Relocs
public import X86Asm.Link.Lowering
public import X86Asm.Elf.Object
public import X86Asm.Json.Program
public import X86Asm.Call.Classify
public import AArch64Asm
public import AArch64Asm.Json.Program
import Kraken.X64.Parser
meta import Kraken.X64.PrintATT
meta import X86Asm.Feasibility.JumpTable
meta import X86Asm.Feasibility.ConstPool
meta import X86Asm.Interface

/-!
# Using the feasibility contracts from a downstream `module`

The building blocks' contracts must be usable across the module-system import boundary:
callers unfold the frame invariant's predicates, decide the jump-table side conditions and build
the table's memory image. These examples fail to elaborate if a definition's body is hidden.
-/

open Kraken.X64 Kraken.X64.Parser X86Asm.Feasibility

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
example (s s' : MachineData) (h : X86Asm.Builtin.Result .w64 .rax 0 s s') :
    s'.dmem = s.dmem := by
  simp only [X86Asm.Builtin.Result] at h; exact h.2
example (s : MachineData) (h : CondCode.z.interp s.status = false) :
    X86Asm.Select.xmmValue .z .mm1 .mm2 s = s.zmms.get512 .mm1 := by
  simp [X86Asm.Select.xmmValue, h]

-- The JSON round trip, and the decoder's bodies, are usable from a downstream module.
example (p : X86Asm.Program) :
    X86Asm.Program.fromJson p.toJson = .ok p :=
  X86Asm.JsonFmt.fromJson_toJson p

example : X86Asm.JsonFmt.X64.decReg .W32 (.str "r9d") = .ok (.low .r9 .W32) := rfl
-- The AArch64 codec, from a module.
example : AArch64Asm.JsonFmt.A64.decZr .W32 (.str "w9") = .ok (.low (.reg .X9) .W32) := rfl
example (A : VerifiedAsm.Arch) (hI : A.Instr = Kraken.AArch64.Instr)
    (hC : A.Const = Kraken.AArch64.ConstExpr) : @VerifiedAsm.JsonFmt.LawfulCodec A
      (AArch64Asm.JsonFmt.codecOf A hI hC) :=
  AArch64Asm.JsonFmt.lawfulCodecOf A hI hC

-- The AArch64 frame contracts (step 17.5) unfold downstream: the frame invariant's first
-- conjunct, and the epilogue contract's memory half.
example (cfg : AArch64Asm.Frame.FrameConfig) (e : Nat) (S R : Mem 64 → Prop) (ra : Int64)
    (t s : Kraken.AArch64.MachineData) (h : AArch64Asm.Frame.FrameInvS cfg e S R ra t s) :
    AArch64Asm.SpAligned t := h.1
example (c : AArch64Asm.Frame.CheckedFrameConfig) (h : AArch64Asm.Frame.LeaveContract c) :
    AArch64Asm.Frame.LeavePreservesMem c := by
  intro _ e R ra t s hs
  exact eventually_weaken _ _ _ _ (fun _ ⟨hpc, _, _, _, hm⟩ => ⟨hpc, hm⟩) (h e R ra t s hs)

-- The entry modules' definitions unfold downstream: the encoder's byte order, the encoder and
-- the instruction checker on `ret`, and the interface's constants.
example : X86Asm.Encode.leBytes 2 0x1234 = [0x34, 0x12] := by decide
example : (X86Asm.Encode.encode (Instr.regular .W64 .W64 .ret false) matches .ok _) = true := by
  decide
example : (X86Asm.checkInstr [] (Instr.regular .W64 .W64 .ret false) matches .ok _) = true := by
  decide
example : X86Asm.Interface.maxInstrLength = 15 := rfl

-- The interface runs from a downstream module: check and print a one-instruction program.
def retProgram : X86Asm.Program :=
  { sections := [⟨.text, [.kraken (.instr (Instr.regular .W64 .W64 .ret false))]⟩],
    symbols := [] }

#guard match X86Asm.emit {} retProgram with
  | .ok s => (s.splitOn "ret").length == 2
  | .error _ => false

-- `check` and `emit` reduce downstream: the checked program is `.ok`, and so is its text.
example : (X86Asm.check {} retProgram matches .ok _) = true := by decide
example : (X86Asm.emit {} retProgram matches .ok _) = true := by decide
example : (X86Asm.emit {} { sections := [], symbols := [] } matches .ok _) = true := by decide

-- The inline-asm command line unfolds (where it doesn't reach core's `String.startsWith`,
-- whose body Lean's module system doesn't expose at this toolchain).
example : X86Asm.Cli.parseInline [] = .error "inline-asm: no template" := rfl
example : (X86Asm.Cli.goInline [] (some "nop") { template := "" }).map (·.template) = .ok "nop" :=
  rfl

-- Derived `DecidableEq` decides downstream, on Kraken's instructions and on the encoder's types.
example : Instr.regular .W64 .W64 .ret false ≠ Instr.regular .W64 .W64 .endbr64 false := by decide
example : (Instr.regular .W64 .W64 .ret false == Instr.regular .W64 .W64 .ret false) = true := by
  decide
example : X86Asm.Feature.adx ≠ X86Asm.Feature.bmi2 := by decide
example : ({ bytes := [0xc3] } : X86Asm.Encode.Fragment) ≠ { bytes := [0x90] } := by decide
example : X86Asm.Encode.encode (Instr.regular .W64 .W64 .ret false) = .ok { bytes := [0xc3] } := rfl

/-! ## The common entry points, from a downstream module (milestone 17, step 17.11)

Each entry point of the parity table (`tests/parity.txt`, `scripts/check-parity.py`) that a
consumer builds code or states a proof with, used on both architectures. Each example reduces the
definition (`decide`, `rfl`, or applying a contract to its arguments), so it fails to elaborate if
the entry point is missing or its body is hidden (`private`, `@[irreducible]`, not exposed). -/

namespace ParityUse

/-- `long f(long, ...)`. -/
def sigV : VerifiedAsm.Call.Signature :=
  { ret := some VerifiedAsm.Call.CType.long, params := [VerifiedAsm.Call.CType.long],
    variadic := true }

/-! ### x86-64 -/

-- `FrameConfig` and `Frame.layout`: one slot and `%rbx`, below the pushed `%rbx`.
example : (X86Asm.Frame.layout { slots := [{ size := 8 }], saved := [.rbx] }).frameSize = 16 := by
  decide
-- `Frame.function` over a list of parts, with an early return.
example : (X86Asm.Frame.function { saved := [.rbx] } "f"
    [.code { prog := ⸨prog| nop ⸩ }, .earlyReturn]).toBool = true := by decide
-- `Frame.enter`, `leave` and `epilogue` of the default (empty) checked frame.
example : ((X86Asm.Frame.enter default).prog.length, (X86Asm.Frame.leave default).prog.length,
    (X86Asm.Frame.epilogue default).prog.length) = (1, 1, 2) := by decide
-- `Call.classify` of a `Signature`, read through `CallLayout`.
example : (X86Asm.Call.classify sigV : X86Asm.Call.CallLayout).gpUsed = 1 := by decide
-- `Varargs.Start.ofSignature`, `StartOps.check`, `Varargs.start` and `StartOps.clobbers`.
example : X86Asm.Varargs.Start.ofSignature sigV = .ok ⟨8, 48, 0⟩ := rfl
example : (match X86Asm.Varargs.StartOps.check ⟨.rsp, 0⟩ ⟨.rsp, 8⟩ ⟨.rsp, 16⟩ .rax with
    | .ok o => ((X86Asm.Varargs.start ⟨8, 48, 0⟩ o).length, (X86Asm.Varargs.StartOps.clobbers o).gprs)
    | .error _ => (0, [])) = (6, [.rax]) := by decide
-- `VerifiedAsm.Fragment`'s append, and the core's `Verified.seq` and `Linked.seq`, at x86-64.
example (f g : X86Asm.Fragment) : (f ++ g).prog = f.prog ++ g.prog := rfl
example (a b : X86Asm.Verified Unit) (h : a.Chains b) :
    (VerifiedAsm.Verified.seq a b h).prog = a.prog ++ b.prog := rfl
example (a b : X86Asm.Linked Unit) (hft : a.FallsThrough) (h : a.Chains b) :
    (VerifiedAsm.Linked.seq a b hft h).prog = a.prog ++ b.prog := rfl
-- The resolver instance's resolvers are Kraken's.
example : VerifiedAsm.ResolverMachine.Resolver X86Asm.machine = SymbolResolver := rfl
-- `GRun` unfolds to a guarded run.
example (A : MachineData → Prop) (e : Kraken.Executable Instr ConstExpr) (a b : Int64)
    (P : MachineData → Prop) (Q : MachineData → MachineData → Prop)
    (h : VerifiedAsm.GRun X86Asm.machine A e a b P Q) (s : MachineData) (hs : P s) :
    Eventually (VerifiedAsm.gstep X86Asm.machine A e)
      (fun st => st.pc = b ∧ Q s st.data) ⟨s, a⟩ := h s hs
-- `FrameInv` unfolds: DF is clear in the body.
example (cfg : X86Asm.Frame.FrameConfig) (e : Nat) (R : Mem 64 → Prop) (ra : Int64)
    (t s : MachineData) (h : X86Asm.Frame.FrameInv cfg e R ra t s) : s.df = false := h.2.2.2.2.1
example (cfg : X86Asm.Frame.FrameConfig) (e : Nat) (S R : Mem 64 → Prop) (ra : Int64)
    (t s : MachineData) (h : X86Asm.Frame.FrameInvS cfg e S R ra t s) : s.df = false := h.2.2.2.2.1
-- The machines' clobber sets are the architectures' `Clobbers`.
example : X86Asm.machine.Clob = X86Asm.Clobbers := rfl
example : AArch64Asm.machine.Clob = AArch64Asm.Clobbers := rfl
-- `FrameConfig.check`/`checked`, `functionWith` (with `endbr64`), the frame blocks as `Verified`
-- fragments, and `Varargs.spill`.
example : (X86Asm.Frame.FrameConfig.check { saved := [.rbx] }).toBool = true := by decide
example : (X86Asm.Frame.FrameConfig.checked {}).toBool = true := by decide
example : (X86Asm.Frame.functionWith { saved := [.rbx] } "f" [.earlyReturn] { endbr := true }).toBool =
    true := by decide
example : (X86Asm.Frame.enterVerified default (by decide)).prog = (X86Asm.Frame.enter default).prog :=
  rfl
example : (X86Asm.Frame.leaveVerified default (by decide)).prog = (X86Asm.Frame.leave default).prog :=
  rfl
example : (X86Asm.Varargs.spill ⟨8, 48, 0⟩ ⟨.rsp, 0⟩ ".Lskip").length = 16 := by decide

/-! ### AArch64 -/

/-- `nop`. -/
def a64nop : AArch64Asm.Fragment := { prog := [AArch64Asm.Emit.ins (.NOP (w := .W64))] }

example : (AArch64Asm.Frame.layout { slots := [{ size := 8 }], saved := [.x19] }).frameBytes =
    48 := by decide
example : (AArch64Asm.Frame.function { saved := [.x19] } "f" [.code a64nop, .earlyReturn]).toBool =
    true := by decide
example : ((AArch64Asm.Frame.enter default).prog.length, (AArch64Asm.Frame.leave default).prog.length,
    (AArch64Asm.Frame.epilogue default).prog.length) = (1, 1, 2) := by decide
-- The frame blocks as `Verified` fragments over the aligned machine, and the epilogue's memory
-- half, proved without realignment (step 19.11).
example : (AArch64Asm.Frame.enterVerified default (by decide)).prog =
    (AArch64Asm.Frame.enter default).prog := rfl
example : (AArch64Asm.Frame.leaveVerified default (by decide)).prog =
    (AArch64Asm.Frame.leave default).prog := rfl
example (c : AArch64Asm.Frame.CheckedFrameConfig) (h : c.cfg.realign = false) :
    AArch64Asm.Frame.LeavePreservesMem c := AArch64Asm.Frame.leave_preservesMem c h
example : ((AArch64Asm.Call.classify sigV).map (·.ngrn) : Except AArch64Asm.Call.Unsupported Nat) =
    .ok 1 := rfl
example : AArch64Asm.Varargs.Start.ofSignature sigV = .ok ⟨1, 0⟩ := rfl
example : (match AArch64Asm.Varargs.StartOps.check ⟨.SP, 0⟩ ⟨.SP, 8⟩ ⟨.reg .X29, 16⟩ ⟨.X9, .X10⟩ with
    | .ok o => ((AArch64Asm.Varargs.start ⟨1, 0⟩ o).length,
      (AArch64Asm.Varargs.StartOps.clobbers o).xregs)
    | .error _ => (0, [])) = (9, [.X9]) := by decide
example (f g : AArch64Asm.Fragment) : (f ++ g).prog = f.prog ++ g.prog := rfl
example (a b : AArch64Asm.Verified Unit) (h : a.Chains b) :
    (VerifiedAsm.Verified.seq a b h).prog = a.prog ++ b.prog := rfl
example (a b : AArch64Asm.Linked Unit) (hft : a.FallsThrough) (h : a.Chains b) :
    (VerifiedAsm.Linked.seq a b hft h).prog = a.prog ++ b.prog := rfl
example : VerifiedAsm.ResolverMachine.Resolver AArch64Asm.machine = Kraken.AArch64.SymbolResolver :=
  rfl
example (A : Kraken.AArch64.MachineData → Prop) (e : Kraken.AArch64.Executable) (a b : Int64)
    (P : Kraken.AArch64.MachineData → Prop)
    (Q : Kraken.AArch64.MachineData → Kraken.AArch64.MachineData → Prop)
    (h : VerifiedAsm.GRun AArch64Asm.machine A e a b P Q) (s : Kraken.AArch64.MachineData)
    (hs : P s) :
    Eventually (VerifiedAsm.gstep AArch64Asm.machine A e)
      (fun st => st.pc = b ∧ Q s st.data) ⟨s, a⟩ := h s hs
-- `FrameInv` unfolds to `FrameInvS` with the body area owned, and that to its conjuncts.
example (cfg : AArch64Asm.Frame.FrameConfig) (e : Nat) (R : Mem 64 → Prop) (ra : Int64)
    (t s : Kraken.AArch64.MachineData) (h : AArch64Asm.Frame.FrameInv cfg e R ra t s) :
    AArch64Asm.SpAligned t := h.1
-- The stated contracts unfold to their quantified statements, applied to every argument, with
-- their conclusions' shapes as the expected types: an added argument or premise, or another
-- conclusion, fails to elaborate.
example (cfg : AArch64Asm.Frame.FrameConfig) (h : AArch64Asm.Frame.CallRule cfg)
    (cm : VerifiedAsm.CodeModel) (nullable : Bool) (sym skip : Kraken.Label) (off : Int64)
    (before rest : AArch64Asm.Code)
    [Kraken.WellFormedLayout (AArch64Asm.Link.callUnit before cm nullable sym skip off rest)]
    (M : AArch64Asm.Link.LinkModel) (null : Kraken.Label → Bool) (a slot : Int64)
    (T : Kraken.Label → Int → Int → Option Int) (e : Nat) (args : List UInt8)
    (L L' R₀ R₀' : Mem 64 → Prop) (ra : Int64) (t : Kraken.AArch64.MachineData)
    (Stop : Kraken.AArch64.MachineState → Prop) (Pre : Kraken.AArch64.MachineData → Prop)
    (Mres : Kraken.AArch64.MachineData → Kraken.AArch64.MachineData → Prop) : True := by
  -- Twelve premises, then the run from every call-site state.
  have _ : _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ →
      ∀ s, Pre s → AArch64Asm.Always _ (VerifiedAsm.gstepUntil AArch64Asm.alignedMachine
        AArch64Asm.SpAligned _ _) _ ⟨s, _⟩ :=
    h cm nullable sym skip off before rest M null a slot T e args L L' R₀ R₀' ra t Stop Pre Mres
  trivial
example (s : AArch64Asm.Varargs.Start) (o : AArch64Asm.Varargs.StartOps)
    (h : AArch64Asm.Frame.StartContract s o)
    [Kraken.WellFormedLayout (AArch64Asm.Varargs.start s o)] (E va : Int) (gs : List UInt8)
    (F : Mem 64 → Prop) (hg : gs.length = s.gpSize) : True := by
  have _ : Kraken.FragmentSpec AArch64Asm.alignedStep (AArch64Asm.Varargs.start s o) _ _ :=
    h E va gs F hg
  trivial
example (c : AArch64Asm.Frame.CheckedFrameConfig) (h : AArch64Asm.Frame.EnterContract c)
    [Kraken.WellFormedLayout (AArch64Asm.Frame.enter c).prog] (e : Nat) (R : Mem 64 → Prop)
    (ra : Int64) (t : Kraken.AArch64.MachineData) : True := by
  have _ : _ → _ → Kraken.FragmentSpec AArch64Asm.alignedStep (AArch64Asm.Frame.enter c).prog _ _ :=
    h e R ra t
  trivial
example (c : AArch64Asm.Frame.CheckedFrameConfig) (h : AArch64Asm.Frame.LeaveContract c)
    [Kraken.WellFormedLayout (AArch64Asm.Frame.leave c).prog] (e : Nat) (R : Mem 64 → Prop)
    (ra : Int64) (t : Kraken.AArch64.MachineData) : True := by
  have _ : Kraken.FragmentSpec AArch64Asm.alignedStep (AArch64Asm.Frame.leave c).prog _ _ :=
    h e R ra t
  trivial
example (c : AArch64Asm.Frame.CheckedFrameConfig) (parts : List AArch64Asm.Frame.FnPart)
    (h : AArch64Asm.Frame.FunctionContract c parts) (before fl after : AArch64Asm.Code)
    [Kraken.WellFormedLayout (before ++ (fl ++ after))] (Rs : Kraken.AArch64.SymbolResolver)
    (e : Nat) (R R' : Mem 64 → Prop) (ra : Int64)
    (Q : Kraken.AArch64.MachineData → Kraken.AArch64.MachineData → Prop)
    (d : AArch64Asm.Clobbers) (t : Kraken.AArch64.MachineData) (name : String)
    (ValidEntry : Int64 → Prop) : True := by
  -- Eight premises, then the run to the return address.
  have _ : _ → _ → _ → _ → _ → _ → _ → _ → Eventually _ _ _ :=
    h before fl after Rs e R R' ra Q d t name ValidEntry
  trivial
example (cfg : AArch64Asm.Frame.FrameConfig) (v : AArch64Asm.Frame.VaStart (AArch64Asm.Frame.geometry cfg))
    (h : AArch64Asm.Frame.FrameStartContract cfg v) [Kraken.WellFormedLayout (AArch64Asm.Frame.vaStart v)]
    (e : Nat) (S R : Mem 64 → Prop) (ra : Int64) (t : Kraken.AArch64.MachineData) (va : Int)
    (inBody : Bool) : True := by
  have _ : Kraken.FragmentSpec AArch64Asm.alignedStep (AArch64Asm.Frame.vaStart v) _ _ :=
    h e S R ra t va inBody
  trivial

-- The frame-facing varargs entry points reduce: a variadic frame from its signature, its
-- geometry, a `va_list` in its slot (`Frame.slotAddr`), the operands from the geometry
-- (`Frame.vaOps`) and the code (`Frame.vaStart`); and the body's checks (`FnPart.ok`).
/-- `long f(long, ...)`'s frame, with a 32-byte slot for its `va_list`. -/
def a64va : Except String AArch64Asm.Frame.CheckedFrameConfig := do
  (← AArch64Asm.Frame.FrameConfig.ofSignature sigV { slots := [{ size := 32 }] }).checked
example : (a64va.toOption.map fun c => (c.cfg.start, (AArch64Asm.Frame.geometry c.cfg).N)) =
    some (some ⟨1, 0⟩, 112) := by decide
example : (a64va.toOption.map fun c => AArch64Asm.Frame.slotAddr c 0) = some ⟨.SP, 16⟩ := by decide
example : (match a64va with
    | .ok c => match AArch64Asm.Frame.vaOps c (AArch64Asm.Frame.slotAddr c 0) ⟨.X9, .X10⟩ with
      | .ok v => some (v.ops.va, v.ops.save, v.ops.cfa, (AArch64Asm.Frame.vaStart v).length)
      | .error _ => none
    | .error _ => none) = some (⟨.SP, 16⟩, ⟨.SP, 56⟩, ⟨.SP, 112⟩, 9) := by decide
example : (AArch64Asm.Frame.FnPart.ok {} "f" [.code a64nop, .earlyReturn],
    AArch64Asm.Frame.FnPart.ok { leaf := true } "f"
      [.code { prog := [AArch64Asm.Emit.ins (.BL (.label "ext"))] }]) = (true, false) := by
  decide

end ParityUse
