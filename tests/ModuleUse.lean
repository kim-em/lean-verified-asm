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
-- `GRun` unfolds to a guarded run.
example (A : MachineData → Prop) (e : Kraken.Executable Instr ConstExpr) (a b : Int64)
    (P : MachineData → Prop) (Q : MachineData → MachineData → Prop)
    (h : VerifiedAsm.GRun X86Asm.machine A e a b P Q) (s : MachineData) (hs : P s) :
    Eventually (VerifiedAsm.gstep X86Asm.machine A e)
      (fun st => st.pc = b ∧ Q s st.data) ⟨s, a⟩ := h s hs
-- `FrameInv` unfolds: DF is clear in the body.
example (cfg : X86Asm.Frame.FrameConfig) (e : Nat) (R : Mem 64 → Prop) (ra : Int64)
    (t s : MachineData) (h : X86Asm.Frame.FrameInv cfg e R ra t s) : s.df = false := h.2.2.2.2.1

/-! ### AArch64 -/

/-- `nop`. -/
def a64nop : AArch64Asm.Fragment := { prog := [AArch64Asm.Emit.ins (.NOP (w := .W64))] }

example : (AArch64Asm.Frame.layout { slots := [{ size := 8 }], saved := [.x19] }).frameBytes =
    48 := by decide
example : (AArch64Asm.Frame.function { saved := [.x19] } "f" [.code a64nop, .earlyReturn]).toBool =
    true := by decide
example : ((AArch64Asm.Frame.enter default).prog.length, (AArch64Asm.Frame.leave default).prog.length,
    (AArch64Asm.Frame.epilogue default).prog.length) = (1, 1, 2) := by decide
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
-- `CallRule` and `StartContract` unfold to their quantified statements.
example (cfg : AArch64Asm.Frame.FrameConfig) (h : AArch64Asm.Frame.CallRule cfg)
    (cm : VerifiedAsm.CodeModel) (nullable : Bool) (sym skip : Kraken.Label) (off : Int64)
    (before rest : AArch64Asm.Code)
    [Kraken.WellFormedLayout (AArch64Asm.Link.callUnit before cm nullable sym skip off rest)] :
    True := by
  have := h cm nullable sym skip off before rest
  trivial
example (s : AArch64Asm.Varargs.Start) (o : AArch64Asm.Varargs.StartOps)
    (h : AArch64Asm.Frame.StartContract s o)
    [Kraken.WellFormedLayout (AArch64Asm.Varargs.start s o)] (E va : Int) (gs : List UInt8)
    (F : Mem 64 → Prop) (hg : gs.length = s.gpSize) : True := by
  have := h E va gs F hg
  trivial

end ParityUse

/-! ## The shape test (milestone 17, step 17.11)

One consumer, written once: the body of `parity_consumer` is the same source text for both
architectures, and is instantiated from the public imports `X86Asm` and `AArch64Asm` alone. Only
the two one-instruction fragments, the three base registers and the scratch are passed in. A
difference between the architectures in an entry point's name, argument order, argument types or
constructor names makes one of the two instances fail to elaborate. -/

set_option hygiene false in
/-- `parity_consumer ns f₁ f₂ b₁ b₂ b₃ scratch`: the common consumer, in namespace `Parity<ns>`,
against the architecture namespace `ns`. -/
local macro "parity_consumer " ns:ident f₁:term:max f₂:term:max b₁:term:max b₂:term:max
    b₃:term:max sc:term:max : command => do
  let nsFrame := Lean.mkIdent (ns.getId ++ `Frame)
  let here := Lean.mkIdent (.mkSimple s!"Parity{ns.getId}")
  `(namespace $here
    open $ns:ident $nsFrame:ident

    /-- One slot and one saved register. -/
    def cfg : FrameConfig := { slots := [{ size := 32 }], saved := CalleeSaved.all.take 1 }
    example : cfg.check.toBool = true := by decide
    example : (Frame.layout cfg).spOffsets.length = 1 := by decide

    def fn := Frame.function cfg "f" [.code $f₁, .earlyReturn, .code $f₂]
    example : fn.toBool = true := by decide

    def frameCode := match cfg.checked with
      | .ok c => (Frame.enter c ++ Frame.leave c ++ Frame.epilogue c (last := false)).prog.length
      | .error _ => 0
    example : (frameCode != 0) = true := by decide

    /-- `long f(long, ...)`. -/
    def sig : VerifiedAsm.Call.Signature :=
      { ret := some VerifiedAsm.Call.CType.long, params := [VerifiedAsm.Call.CType.long],
        variadic := true }
    def callLayout := Call.classify sig

    def vaStart := (do
      let s ← Varargs.Start.ofSignature sig
      let o ← Varargs.StartOps.check ⟨$b₁, 0⟩ ⟨$b₂, 8⟩ ⟨$b₃, 16⟩ $sc
      let c : Clobbers := Varargs.StartOps.clobbers o
      return (Varargs.start s o, c) : Except String _)
    example : (match vaStart with | .ok (p, _) => !p.isEmpty | .error _ => false) = true := by
      decide

    end $here)

parity_consumer X86Asm { prog := ⸨prog| nop ⸩ } { prog := ⸨prog| nop ⸩ } .rsp .rsp .rsp .rax
parity_consumer AArch64Asm { prog := [AArch64Asm.Emit.ins (.NOP (w := .W64))] }
  { prog := [AArch64Asm.Emit.ins (.NOP (w := .W64))] } .SP .SP (.reg .X29) ⟨.X9, .X10⟩
