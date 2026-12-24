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
meta import AArch64Asm.Atomic.Code

/-!
# Using the feasibility contracts from a downstream `module`

The building blocks' contracts must be usable across the module-system import boundary:
callers unfold the frame invariant's predicates, decide the jump-table side conditions and build
the table's memory image. These examples fail to elaborate if a definition's body is hidden.
-/

open Kraken.X64 Kraken.X64.Parser X86Asm.Feasibility

-- The AArch64 contracts are stated at a PAC algorithm (a `PACFunction` instance), which none of
-- these uses depends on: Kraken's `PACFunction.unimplemented`.
attribute [local instance] Kraken.AArch64.PACFunction.unimplemented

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
-- The body's checks (`FnPart.ok`, issue #115): a push outside a dynamic frame is refused.
example : (X86Asm.Frame.FnPart.ok { saved := [.rbx] } "f" [.code { prog := ⸨prog| nop ⸩ }, .earlyReturn],
    X86Asm.Frame.FnPart.ok {} "f" [.code { prog := ⸨prog| pushq %rax ⸩ }]) = (true, false) := by
  decide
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
-- Issue #207: a CFI entry past a fragment's end cannot be built (`Fragment.cfi_le`). The
-- reproducer, one directive with `.cfi_def_cfa_offset 64` at 2, would have been emitted before
-- the second directive of the fragment `++` appended to it.
example : ¬∃ f : X86Asm.Fragment, f.prog.length = 1 ∧ (2, .defCfaOffset 64) ∈ f.cfi := by
  rintro ⟨f, hp, hc⟩
  have := f.cfi_le _ hc
  simp [hp] at this
-- So past `a`'s end, `a ++ b` has `b`'s CFI alone (`Fragment.cfiAt_append`).
example (a b : X86Asm.Fragment) {k : Nat} (hk : a.prog.length < k) :
    (a ++ b).cfiAt k = b.cfiAt (k - a.prog.length) := by
  rw [VerifiedAsm.Fragment.cfiAt_append, a.cfiAt_eq_nil hk, List.nil_append,
    ite_eq_left (Nat.le_of_lt hk)]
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
    true := by decide +kernel
example : ((AArch64Asm.Frame.enter default).prog.length, (AArch64Asm.Frame.leave default).prog.length,
    (AArch64Asm.Frame.epilogue default).prog.length) = (1, 1, 2) := by decide
-- The frame blocks as `Verified` fragments over the aligned machine, and the epilogue's memory
-- half, for every configuration (steps 19.11 and 19.12).
example : (AArch64Asm.Frame.enterVerified default).prog = (AArch64Asm.Frame.enter default).prog :=
  rfl
example : (AArch64Asm.Frame.leaveVerified default).prog = (AArch64Asm.Frame.leave default).prog :=
  rfl
example (c : AArch64Asm.Frame.CheckedFrameConfig) : AArch64Asm.Frame.LeavePreservesMem c :=
  AArch64Asm.Frame.leave_preservesMem c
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
-- The resolver requirement: sequencing conjoins the parts', a closed fragment has none.
example (a b : AArch64Asm.Linked Unit) (hft : a.FallsThrough) (h : a.Chains b)
    (R : Kraken.AArch64.SymbolResolver) :
    (VerifiedAsm.Linked.seq a b hft h).req R = (a.req R ∧ b.req R) := rfl
example (v : AArch64Asm.Verified Unit) (hrf) (R : Kraken.AArch64.SymbolResolver) :
    (v.toLinked hrf).req R = True := rfl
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
    (Stop : Kraken.AArch64.MachineState → Prop) (Own : Kraken.AArch64.MachineState → Prop)
    (Pre : Kraken.AArch64.MachineData → Prop)
    (Mres : Kraken.AArch64.MachineData → Kraken.AArch64.MachineData → Prop) : True := by
  -- Twelve premises, then the run from every call-site state.
  have _ : _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ →
      ∀ s, Pre s → VerifiedAsm.Always _ (VerifiedAsm.gstepUntil
        (AArch64Asm.alignedMachine M.resolver) AArch64Asm.SpAligned _ _) _ ⟨s, _⟩ :=
    h cm nullable sym skip off before rest M null a slot T e args L L' R₀ R₀' ra t Stop Own Pre Mres
  trivial
example (s : AArch64Asm.Varargs.Start) (o : AArch64Asm.Varargs.StartOps)
    (h : AArch64Asm.Frame.StartContract s o)
    [Kraken.WellFormedLayout (AArch64Asm.Varargs.start s o)] (E va : Int) (gs : List UInt8)
    (F : Mem 64 → Prop) (hg : gs.length = s.gpSize) : True := by
  have _ : Kraken.FragmentSpec (AArch64Asm.alignedStep .empty) (AArch64Asm.Varargs.start s o) _ _ :=
    h E va gs F hg
  trivial
example (c : AArch64Asm.Frame.CheckedFrameConfig) (h : AArch64Asm.Frame.EnterContract c)
    [Kraken.WellFormedLayout (AArch64Asm.Frame.enter c).prog] (e : Nat) (R : Mem 64 → Prop)
    (ra : Int64) (t : Kraken.AArch64.MachineData) : True := by
  have _ : _ → _ → Kraken.FragmentSpec (AArch64Asm.alignedStep .empty)
      (AArch64Asm.Frame.enter c).prog _ _ :=
    h AArch64Asm.Frame.defaultProbeLabel e R ra t
  trivial
example (c : AArch64Asm.Frame.CheckedFrameConfig) (h : AArch64Asm.Frame.LeaveContract c)
    [Kraken.WellFormedLayout (AArch64Asm.Frame.leave c).prog] (e : Nat) (R : Mem 64 → Prop)
    (ra : Int64) (t : Kraken.AArch64.MachineData) : True := by
  have _ : Kraken.FragmentSpec (AArch64Asm.alignedStep .empty)
      (AArch64Asm.Frame.leave c).prog _ _ :=
    h e R ra t
  trivial
example (c : AArch64Asm.Frame.CheckedFrameConfig) (parts : List AArch64Asm.Frame.FnPart)
    (h : AArch64Asm.Frame.FunctionContract c parts) (before fl after : AArch64Asm.Code)
    [Kraken.WellFormedLayout (before ++ (fl ++ after))] (Rs : Kraken.AArch64.SymbolResolver)
    (e : Nat) (R R' : Mem 64 → Prop) (ra : Int64)
    (Q : Kraken.AArch64.MachineData → Kraken.AArch64.MachineData → Prop)
    (d : AArch64Asm.Clobbers) (t : Kraken.AArch64.MachineData) (name : String)
    (ValidEntry : Int64 → Prop) : True := by
  -- Ten premises, then the run to the return address.
  have _ : _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → Eventually _ _ _ :=
    h before fl after Rs e R R' ra Q d t name ValidEntry
  trivial
example (cfg : AArch64Asm.Frame.FrameConfig) (v : AArch64Asm.Frame.VaStart (AArch64Asm.Frame.geometry cfg))
    (h : AArch64Asm.Frame.FrameStartContract cfg v) [Kraken.WellFormedLayout (AArch64Asm.Frame.vaStart v)]
    (e : Nat) (S R : Mem 64 → Prop) (ra : Int64) (t : Kraken.AArch64.MachineData) (va : Int)
    (inBody : Bool) : True := by
  have _ : Kraken.FragmentSpec (AArch64Asm.alignedStep .empty) (AArch64Asm.Frame.vaStart v) _ _ :=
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

/-! ## The milestone-19 entry points, from a downstream module (step 19.23)

The blocks, jump tables, builtins and `Select` of the parity table, on both architectures, and
AArch64's proofs of milestone 17's contracts. As above, each example reduces the definition or
applies the contract to every argument with its conclusion's shape as the expected type. -/

/-! ### x86-64 -/

/-- A 24-byte copy from `%rsi` to `%rdi`: three unrolled 8-byte moves. -/
def x64copy : X86Asm.Block.CopyArgs := { n := 24, src := ⟨.rsi, 0⟩, dst := ⟨.rdi, 0⟩ }
/-- A 24-byte set of `0xab` at `%rdi`: the pattern into `%rax`, then three 8-byte stores. -/
def x64set : X86Asm.Block.SetArgs := { n := 24, dst := ⟨.rdi, 0⟩, fill := .imm 0xab }
-- `Block.copy` and `Block.set` accept them, with `copyVerified`'s and `setVerified`'s code; and
-- refuse a scratch register that is a base.
example : (match X86Asm.Block.copy x64copy with | .ok v => v.prog.length | .error _ => 0) = 6 := by
  decide
example : (match X86Asm.Block.set x64set with | .ok v => v.prog.length | .error _ => 0) = 4 := by
  decide
example : (X86Asm.Block.copy { x64copy with scratch := .rsi }).toBool = false := by decide
example (h : x64copy.ok = true) : (X86Asm.Block.copyVerified x64copy h).prog = x64copy.prog := rfl
example (h : x64set.ok = true) : (X86Asm.Block.setVerified x64set h).prog = x64set.prog := rfl
-- The contracts, applied, and their preconditions unfolded.
example (a : X86Asm.Block.CopyArgs) (h : a.ok = true) [Kraken.WellFormedLayout a.prog]
    (g : X86Asm.Block.CopyGhost) (s : MachineData) (hs : a.pre g s) : g.bs.length = a.n := by
  have _ : FragmentSpec a.prog _ _ := X86Asm.Block.CopyArgs.spec a h g
  exact hs.2.1
example (a : X86Asm.Block.SetArgs) (h : a.ok = true) [Kraken.WellFormedLayout a.prog]
    (g : X86Asm.Block.SetGhost) (s : MachineData) (hs : a.pre g s) : s.df = false := by
  have _ : FragmentSpec a.prog _ _ := X86Asm.Block.SetArgs.spec a h g
  exact hs.1
-- The rep forms.
example : (X86Asm.Block.repCopyProg ⟨.rsi, 0⟩ ⟨.rdi, 0⟩ 4096).length = 2 := by decide
example : (X86Asm.Block.repSetProg ⟨.rdi, 0⟩ (.reg .rax) 4096).length = 2 := by decide

/-- A two-case relative table under `Cet.endbr`, indexed by `%rax` through `%rcx`. -/
def x64jump := X86Asm.Jump.table .rel .endbr ".LJT" [".Lc0", ".Lc1"] { idx := .rax, tmp := .rcx }
-- `Jump.table` and `Jump.tableChecked`: the dispatch, its one data block, and the cases as
-- landing pads.
example : (x64jump.prog.length, x64jump.data.length, x64jump.landingPads) =
    (4, 1, [".Lc0", ".Lc1"]) := by decide
example : (X86Asm.Jump.tableChecked .rel .notrack ".LJT" ".Ld" [".Lc0"]
    { idx := .rax, tmp := .rcx }).landingPads = [] := rfl
-- `tableChecked`'s bounds check: `cmpq $1, %rax; jae .Ld` before the dispatch, with `.Ld` among
-- its references.
example : ((X86Asm.Jump.tableChecked .rel .notrack ".LJT" ".Ld" [".Lc0"]
      { idx := .rax, tmp := .rcx }).prog.take 2, (X86Asm.Jump.tableChecked .rel .notrack ".LJT"
      ".Ld" [".Lc0"] { idx := .rax, tmp := .rcx }).externs) =
    (X86Asm.Jump.checkCode .rax 1 ".Ld", [".Ld", ".LJT", ".Lc0"]) := by decide
-- `Jump.table_jumps`, applied: from an index in bounds, four more premises (the labels resolved,
-- the entries' and the dispatch's encodability, and the table's image), then the run to the case.
example (Rs : SymbolResolver) (form : X86Asm.Jump.Form) (cet : X86Asm.Jump.Cet) (jt : Kraken.Label)
    (cases : List Kraken.Label) (r : X86Asm.Jump.Regs) (pfx rest : _root_.Program)
    [Kraken.WellFormedLayout (pfx ++ ((X86Asm.Jump.table form cet jt cases r).prog ++ rest))]
    (A : Kraken.Label → Int64) (R : Mem 64 → Prop) (s : MachineData) (i : Nat)
    (hidx : (s.regs.get64 r.idx).toNat = i) (hi : i < cases.length) : True := by
  have _ : _ → _ → _ → _ → Eventually _ _ _ := fun hres =>
    X86Asm.Jump.table_jumps Rs form cet jt cases r pfx rest A hres R s i hidx hi
  trivial

-- The builtins: `bswap`, `clz` and `ctz` (with the feature, or with a scratch register that is
-- not the destination), `trap`, its terminal contract, `seqTerminal` and `Terminal.run_in`.
example : (X86Asm.Builtin.bswap .w16 .rax).prog.length = 1 := rfl
example : ((X86Asm.Builtin.clz true .w64 .rax .rbx .rax).toBool,
    (X86Asm.Builtin.clz false .w64 .rax .rbx .rax).toBool,
    (X86Asm.Builtin.ctz false .w32 .rax .rbx .rcx).toBool) = (true, false, true) := by decide
example : X86Asm.Builtin.trap.prog.length = 1 := rfl
example : X86Asm.OpWidth.w16.bits = 16 := rfl
example : (X86Asm.Builtin.trapTerminal Unit).toFragment = X86Asm.Builtin.trap := rfl
example (a : X86Asm.Verified Unit) (t : X86Asm.Builtin.Terminal Unit) (h) :
    (X86Asm.Verified.seqTerminal a t h).prog = a.prog ++ t.prog := rfl
example (t : X86Asm.Builtin.Terminal Unit) (W : _root_.Program) [Kraken.WellFormedLayout W]
    {lt : Kraken.WellFormedLayout t.prog} (i : Nat) (hsub : VerifiedAsm.Sub t.prog W i) (s : MachineData)
    (hs : t.pre lt () s) : True := by
  have _ : Eventually _ _ _ := X86Asm.Builtin.Terminal.run_in t hsub () s hs
  trivial
-- `Select.gpr`: one `cmov`, whose postcondition is a `Result`.
example : (X86Asm.Select.gpr .z .w64 .rax .rbx).prog.length = 1 := rfl
example (l : Kraken.WellFormedLayout (X86Asm.Select.gpr .z .w32 .rax .rbx).prog) (s s' : MachineData) :
    (X86Asm.Select.gpr .z .w32 .rax .rbx).post l () s s' =
      X86Asm.Builtin.Result .w32 .rax (X86Asm.Select.gprValue .z .w32 .rax .rbx s) s s' := rfl
-- `Builtin.Result` unfolds: the destination holds the value merged into its old bits.
example (v : BitVec 16) (s s' : MachineData) (h : X86Asm.Builtin.Result .w16 .rax v s s') :
    s'.regs.get64 .rax = X86Asm.mergeLow .W16 (s.regs.get64 .rax) v := h.1

/-! ### AArch64 -/

/-- A 24-byte copy from `[sp]` to `[x1]`: a pair move and an 8-byte move. -/
def a64copy : AArch64Asm.Block.CopyArgs := { n := 24, src := ⟨.SP, 0⟩, dst := ⟨.reg .X1, 0⟩ }
/-- A 24-byte set of zero at `[x1]`: `xzr` stored as a pair and once more. -/
def a64set : AArch64Asm.Block.SetArgs := { n := 24, dst := ⟨.reg .X1, 0⟩, fill := .zero }
example : (match AArch64Asm.Block.copy a64copy with | .ok f => f.prog.length | .error _ => 0) =
    4 := by decide
example : (match AArch64Asm.Block.set a64set with | .ok f => f.prog.length | .error _ => 0) =
    2 := by decide
example : (AArch64Asm.Block.copy { a64copy with data := (.X1, .X10) }).toBool = false := by decide
example (h : a64copy.ok = true) :
    (AArch64Asm.Block.copyVerified a64copy h).prog = a64copy.prog := rfl
example (h : a64set.ok = true) : (AArch64Asm.Block.setVerified a64set h).prog = a64set.prog := rfl
example (a : AArch64Asm.Block.CopyArgs) (h : a.ok = true) [Kraken.WellFormedLayout a.prog]
    (g : AArch64Asm.Block.CopyGhost) (s : Kraken.AArch64.MachineData) (hs : a.pre g s) :
    g.bs.length = a.n := by
  have _ : Kraken.FragmentSpec AArch64Asm.machine.step a.prog _ _ :=
    AArch64Asm.Block.CopyArgs.spec a h g
  exact hs.1
example (a : AArch64Asm.Block.SetArgs) (h : a.ok = true) [Kraken.WellFormedLayout a.prog]
    (g : AArch64Asm.Block.SetGhost) (s : Kraken.AArch64.MachineData) (hs : a.pre g s) :
    a.spPre s := by
  have _ : Kraken.FragmentSpec AArch64Asm.machine.step a.prog _ _ :=
    AArch64Asm.Block.SetArgs.spec a h g
  exact hs.2.1

/-- A two-case table under `Bti.on`, indexed by `x0` through `x1`. -/
def a64jump := AArch64Asm.Jump.table .on ".LJT" [".Lc0", ".Lc1"] { idx := .X0, tmp := .X1 }
example : (a64jump.prog.length, a64jump.data.length, a64jump.landingPads) =
    (5, 1, [".Lc0", ".Lc1"]) := by decide
example : (AArch64Asm.Jump.tableChecked .off ".LJT" ".Ld" [".Lc0"]
    { idx := .X0, tmp := .X1 }).landingPads = [] := rfl
-- `tableChecked`'s bounds check: `cmp x0, #1; b.hs .Ld` before the dispatch, with `.Ld` among
-- its references.
example : ((AArch64Asm.Jump.tableChecked .off ".LJT" ".Ld" [".Lc0"]
      { idx := .X0, tmp := .X1 }).prog.take 2, (AArch64Asm.Jump.tableChecked .off ".LJT" ".Ld"
      [".Lc0"] { idx := .X0, tmp := .X1 }).externs) =
    (AArch64Asm.Jump.checkCode { idx := .X0, tmp := .X1 } 1 ".Ld", [".Ld", ".LJT", ".Lc0"]) := by
  decide
example (Rs : Kraken.AArch64.SymbolResolver) (bti : AArch64Asm.Jump.Bti) (jt : Kraken.Label)
    (cases : List Kraken.Label) (r : AArch64Asm.Jump.Regs) (pfx rest : AArch64Asm.Code)
    [Kraken.WellFormedLayout (pfx ++ ((AArch64Asm.Jump.table bti jt cases r).prog ++ rest))]
    (A : Kraken.Label → Int64) (R : Mem 64 → Prop) (s : Kraken.AArch64.MachineData) (i : Nat)
    (hidx : (s.regs.getXReg r.idx).toNat = i) (hi : i < cases.length) : True := by
  have _ : _ → _ → _ → _ → Eventually _ _ _ := fun hres =>
    AArch64Asm.Jump.table_jumps Rs bti jt cases r pfx rest A hres R s i hidx hi
  trivial

example : (AArch64Asm.Builtin.bswap .w16 .X0 .X1).prog.length = 2 := rfl
example : ((AArch64Asm.Builtin.clz .w16 .X0 .X1).prog.length,
    (AArch64Asm.Builtin.ctz .w64 .X0 .X0).prog.length) = (3, 2) := rfl
example : AArch64Asm.Builtin.trap.prog.length = 1 := rfl
example : AArch64Asm.OpWidth.w16.bits = 16 := rfl
example : (AArch64Asm.Builtin.trapTerminal Unit).toFragment = AArch64Asm.Builtin.trap := rfl
example (a : AArch64Asm.Verified Unit) (t : AArch64Asm.Terminal Unit) (h) :
    (AArch64Asm.Verified.seqTerminal a t h).prog = a.prog ++ t.prog := rfl
example (t : AArch64Asm.Terminal Unit) (W : Kraken.AArch64.Program) [Kraken.WellFormedLayout W]
    {lt : Kraken.WellFormedLayout t.prog} (i : Nat) (hsub : VerifiedAsm.Sub t.prog W i)
    (s : Kraken.AArch64.MachineData) (hs : t.pre lt () s) : True := by
  have _ : Eventually _ _ _ := AArch64Asm.Terminal.run_in t hsub () s hs
  trivial
-- `Result` zero-extends, and keeps `sp`.
example {n : Nat} (v : BitVec n) (s s' : Kraken.AArch64.MachineData)
    (h : AArch64Asm.Result .X0 v s s') : s'.regs.SP = s.regs.SP := h.2.2.2
example : (AArch64Asm.Select.gpr .EQ .W64 .X0 .X1).prog.length = 1 := rfl
example : (AArch64Asm.Select.csel .NE .W32 .X0 .X1 .X2).prog.length = 1 := rfl
example (l : Kraken.WellFormedLayout (AArch64Asm.Select.gpr .EQ .W32 .X0 .X1).prog)
    (s s' : Kraken.AArch64.MachineData) :
    (AArch64Asm.Select.gpr .EQ .W32 .X0 .X1).post l () s s' =
      AArch64Asm.Result .X0 (AArch64Asm.Select.gprValue .EQ .W32 .X0 .X1 s) s s' := rfl
example : (AArch64Asm.Const.movImm .W64 .X0 0).prog.length = 1 := by decide

-- The stated contracts of milestone 17, proved (steps 19.11–19.16).
example (c : AArch64Asm.Frame.CheckedFrameConfig) (parts : List AArch64Asm.Frame.FnPart) :
    AArch64Asm.Frame.FunctionContract c parts :=
  AArch64Asm.Frame.function_correct c parts
example (c : AArch64Asm.Frame.CheckedFrameConfig) : AArch64Asm.Frame.EnterContract c :=
  AArch64Asm.Frame.enter_correct c
example (c : AArch64Asm.Frame.CheckedFrameConfig) : AArch64Asm.Frame.LeaveContract c :=
  AArch64Asm.Frame.leave_correct c
example (cfg : AArch64Asm.Frame.FrameConfig) (h : cfg.record = true) :
    AArch64Asm.Frame.CallRule cfg :=
  AArch64Asm.Frame.callRule_correct cfg h
example : AArch64Asm.CallCorrectAligned := AArch64Asm.call_correct_aligned
example (s : AArch64Asm.Varargs.Start) (o : AArch64Asm.Varargs.StartOps) :
    AArch64Asm.Frame.StartContract s o :=
  AArch64Asm.Frame.start_correct s o
example (cfg : AArch64Asm.Frame.FrameConfig)
    (v : AArch64Asm.Frame.VaStart (AArch64Asm.Frame.geometry cfg)) :
    AArch64Asm.Frame.FrameStartContract cfg v :=
  AArch64Asm.Frame.frameStart_correct cfg v

-- The trace-level frame contracts (step 20.14b), proved: the call rule and the function's
-- contract over raw runs.
example (cfg : AArch64Asm.Frame.FrameConfig) (h : cfg.record = true) :
    AArch64Asm.Frame.CallRuleP cfg :=
  AArch64Asm.Frame.callRuleP_correct cfg h
example (c : AArch64Asm.Frame.CheckedFrameConfig) (parts : List AArch64Asm.Frame.FnPart) :
    AArch64Asm.Frame.FunctionContractP c parts :=
  AArch64Asm.Frame.functionP_correct c parts
-- A body with dynamic-area scopes, composed part by part into both contracts (step 21.5b).
example := @AArch64Asm.Frame.body_scope
example := @AArch64Asm.Frame.always_of_part
example := @AArch64Asm.Frame.always_of_part_inv
example := @AArch64Asm.Frame.body_seg
example := @AArch64Asm.Frame.step1_descK
example := @AArch64Asm.Frame.DynScopeExample.exs_correct
example := @AArch64Asm.Frame.DynScopeExample.exs_traps
example := @AArch64Asm.Frame.DynScopeExample.exs_correctP
-- A call in a dynamic body, with `x29` tracked through the parts (step 21.5b).
example := @AArch64Asm.Frame.body_callP
example := @AArch64Asm.Frame.EntersValidCalleePD.of_bl
example := @AArch64Asm.Frame.step1_fpInv
-- Probe coverage (step 21.6): the touches of raw paths, the stride and the caller's guard.
example := @VerifiedAsm.Writes.Touches
example := @VerifiedAsm.Stride.gaps
example := @VerifiedAsm.Stride.chain
example := @VerifiedAsm.ReachT.induct_reach
example := @AArch64Asm.Frame.Touch.probe_touches
example := @AArch64Asm.Frame.dynAlloc_touches
example := @AArch64Asm.Frame.probedAlloc_touches
example := @AArch64Asm.Frame.realign_touches
example := @AArch64Asm.Frame.proOps_spaced
example := @AArch64Asm.Frame.fits_enter
example := @AArch64Asm.Frame.enter_touches
example := @AArch64Asm.Frame.enter_gaps
example := @AArch64Asm.Frame.callerGuard_static
example := @AArch64Asm.Frame.callerGuard_dynAlloc
example := @VerifiedAsm.Writes.Touches.next
example := @VerifiedAsm.ReachA.of_reachT
example := @AArch64Asm.Frame.Touch.touchFree_noMem
example := @AArch64Asm.Frame.dynAlloc_attempts
example := @AArch64Asm.Frame.enter_states_free
example := @AArch64Asm.Frame.enter_attempts
example := @AArch64Asm.Frame.guard_trace
-- The caller's guard at every call of a checked dynamic body (step 21.6).
example := @AArch64Asm.Frame.body_callerGuard
example := @AArch64Asm.Frame.fn_callerGuard
example := @AArch64Asm.Frame.guard_body
example := @AArch64Asm.Frame.Nexts.op_frame
example := @AArch64Asm.Frame.path_frame
example := @AArch64Asm.Frame.path_call
example := @AArch64Asm.Frame.own_row
-- The guard's code checked at emission for every function (step 21.6), the static frames'
-- guard and the protector's failure call.
example := @AArch64Asm.Frame.guardCheck_sound
example := @AArch64Asm.Frame.function_guard
example := @AArch64Asm.Frame.fn_callerGuard_static
example := @AArch64Asm.Frame.guard_body_s
example := @AArch64Asm.Frame.own_callAt_record
example := @AArch64Asm.Frame.fnSP_failGuard
example := @AArch64Asm.Frame.enter_end_sp
example := @AArch64Asm.Frame.mem_brTargets
example := @VerifiedAsm.ReachT.reachO
example := @VerifiedAsm.ReachO.induct_reach
example (c : AArch64Asm.Frame.CheckedFrameConfig) (name : String)
    (parts : List AArch64Asm.Frame.FnPart) : Bool :=
  AArch64Asm.Frame.guardCheck c name parts
example (c : AArch64Asm.Frame.CheckedFrameConfig) (name : String)
    (parts : List AArch64Asm.Frame.FnPart) : Decidable (AArch64Asm.Frame.BodyRows c name parts) :=
  inferInstance
example (c : AArch64Asm.Frame.CheckedFrameConfig) (name : String)
    (parts : List AArch64Asm.Frame.FnPart) : Decidable (AArch64Asm.Frame.GuardCode c name parts) :=
  inferInstance
-- The contracts of a function with a dynamic frame (step 21.5b), proved.
example (c : AArch64Asm.Frame.CheckedFrameConfig) (parts : List AArch64Asm.Frame.FnPart) :
    AArch64Asm.Frame.FunctionContractD c parts :=
  AArch64Asm.Frame.function_correct_dyn c parts
example (c : AArch64Asm.Frame.CheckedFrameConfig) (parts : List AArch64Asm.Frame.FnPart) :
    AArch64Asm.Frame.FunctionContractPD c parts :=
  AArch64Asm.Frame.functionP_correct_dyn c parts
-- They unfold to their quantified statements, with their conclusions' shapes: a raw-run
-- guarantee and the trace decomposition.
example (c : AArch64Asm.Frame.CheckedFrameConfig) (parts : List AArch64Asm.Frame.FnPart)
    (h : AArch64Asm.Frame.FunctionContractP c parts) (before fl after : AArch64Asm.Code)
    [Kraken.WellFormedLayout (before ++ (fl ++ after))] (Rs : Kraken.AArch64.SymbolResolver)
    (e : Nat) (R R' : Mem 64 → Prop) (ra : Int64)
    (Q : Kraken.AArch64.MachineData → Kraken.AArch64.MachineData → Prop)
    (d : AArch64Asm.Clobbers) (t : Kraken.AArch64.MachineData) (name : String)
    (ValidEntry : Int64 → Prop)
    (Jb : Kraken.AArch64.MachineData → Kraken.AArch64.MachineState → Prop) : True := by
  -- Eleven premises, then the guarantee to the return and the trace decomposition.
  have _ : _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ →
      VerifiedAsm.Guarantee AArch64Asm.machine _ _ _ _ _ _ ∧
        AArch64Asm.Frame.FnSegments c parts _ _ _ _ _ _ _ _ _ _ _ _ :=
    h before fl after Rs e R R' ra Q d t name ValidEntry Jb
  trivial
example (cfg : AArch64Asm.Frame.FrameConfig) (h : AArch64Asm.Frame.CallRuleP cfg)
    (cm : VerifiedAsm.CodeModel) (nullable : Bool) (sym skip : Kraken.Label) (off : Int64)
    (before rest : AArch64Asm.Code)
    [Kraken.WellFormedLayout (AArch64Asm.Link.callUnit before cm nullable sym skip off rest)]
    (M : AArch64Asm.Link.LinkModel) (null : Kraken.Label → Bool) (a slot : Int64)
    (T : Kraken.Label → Int → Int → Option Int) (e : Nat) (args : List UInt8)
    (L L' R₀ R₀' : Mem 64 → Prop) (ra : Int64) (t : Kraken.AArch64.MachineData)
    (Stop Own K : Kraken.AArch64.MachineState → Prop) (Pre : Kraken.AArch64.MachineData → Prop)
    (Mres : Kraken.AArch64.MachineData → Kraken.AArch64.MachineData → Prop)
    (Jk Qk : Kraken.AArch64.MachineData → Kraken.AArch64.MachineState →
      Kraken.AArch64.MachineState → Kraken.AArch64.MachineState → Prop) : True := by
  -- Fifteen premises, then the guarantee and the call's trace from every call-site state.
  have _ : _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ →
      ∀ s, Pre s → VerifiedAsm.Guarantee AArch64Asm.machine _ _ Stop _ _ ⟨s, _⟩ ∧
        AArch64Asm.Frame.CallTrace _ _ Stop _ _ _ _ _ _ _ _ _ _ ⟨s, _⟩ :=
    h cm nullable sym skip off before rest M null a slot T e args L L' R₀ R₀' ra t Stop Own K Pre
      Mres Jk Qk
  trivial

/-! ## The milestone-20 entry points, from a downstream module (step 20.24)

The atomic and thread-local entry points of the parity table, and the differences its rows
record (`tests/parity.txt`, "Atomics" and "Thread-local access"), checked on each architecture:
the 16-byte default, the libatomic size, shape and argument-alias checks, the success flag's
width, zero-extension, the 16-byte store's result, the `FinFail` rely of AArch64's retry loops,
`Tls.model` under `pic` and the accesses it gives, their result register, and the initial-exec
flags clobber. -/

/-! ### x86-64 -/

-- The checked constructors: a 4-byte load is accepted; a 16-byte load is opt-in (`inline16`),
-- the default 16-byte access being the libatomic call.
example : (X86Asm.Atomic.load .W32 ⟨.rdi, 0⟩ .rax matches .ok _) = true := by decide
example : (X86Asm.Atomic.load16 ⟨.rdi, 0⟩ matches .error _) = true := by decide
example : (X86Asm.Atomic.load16 ⟨.rdi, 0⟩ (inline16 := true) matches .ok _) = true := by decide
-- A generic libatomic load of 3 bytes; the size check accepts `n = 0` and the inline sizes.
example : (X86Asm.Atomic.libCall (.load 3 ⟨.rsp, 0⟩ ⟨.rsp, 8⟩ .seqCst) matches .ok _) = true := by
  decide
example : ((X86Asm.Atomic.LibSpec.load 0 ⟨.rsp, 0⟩ ⟨.rsp, 8⟩ .seqCst).sizeOk,
    (X86Asm.Atomic.LibSpec.load 4 ⟨.rsp, 0⟩ ⟨.rsp, 8⟩ .seqCst).sizeOk) = (true, true) := by decide
-- The default 16-byte access: the libatomic call `__atomic_load_16`, accepted without opt-in.
example : (match X86Asm.Atomic.libCall (.load16 ⟨.rsp, 0⟩ .seqCst) with
    | .ok c => c.symbol.name == "__atomic_load_16" | .error _ => false) = true := by decide
-- The shape check (`shapeOk`): a buffer below `%rsp` passes, a displacement of `2^31` does not
-- fit the 32-bit field.
example : ((X86Asm.Atomic.LibSpec.load 3 ⟨.rsp, -8⟩ ⟨.rsp, 0⟩ .seqCst).shapeOk,
    (X86Asm.Atomic.LibSpec.load 3 ⟨.r10, 2 ^ 31⟩ ⟨.rsp, 0⟩ .seqCst).shapeOk) = (true, false) := by
  decide
-- The alias rule (`SetupOk`): no argument may read any argument register, so the object at
-- `%rsi`, the register its own address goes to, is refused.
example : (X86Asm.Atomic.libCall (.load 3 ⟨.rsi, 0⟩ ⟨.rsp, 8⟩ .seqCst) matches .error _) =
    true := by decide
-- A load merges the value into the destination's low bits (`mergeLow`).
example (w : Width) (a : X86Asm.Block.Addr) (dst : Reg64) (l) (g : X86Asm.Atomic.CellG w)
    (s s' : MachineData) (h : (X86Asm.Atomic.loadV w a dst).post l g s s') :
    s'.regs.get64 dst = X86Asm.mergeLow w (s.regs.get64 dst) g.v := h.1
-- Compare-exchange's flag is the result register's low byte (`setcc`).
example (w : Width) (a e : X86Asm.Block.Addr) (des res : Reg64) (d : Kraken.Label)
    (hr : X86Asm.Atomic.CasRegs a e des res) (l) (g : X86Asm.Atomic.CasG w) (s s' : MachineData)
    (h : (X86Asm.Atomic.casV w a e des res d hr).post l g s s') :
    ∃ ok : Bool, s'.regs.get64 res = X86Asm.mergeLow .W8 (s.regs.get64 res)
      (BitVec.ofNat 8 ok.toNat) := by
  obtain ⟨ok, _, h, _⟩ := h; exact ⟨ok, h⟩
-- The shared 16-byte store/exchange block also returns the old pair in `%rdx:%rax`.
example (a : X86Asm.Block.Addr) (r : Kraken.Label) (hr) (l) (g : X86Asm.Atomic.Cell16G)
    (s s' : MachineData) (h : (X86Asm.Atomic.store16V a r hr).post l g s s') :
    X86Asm.Atomic.pair (s'.regs.get64 .rdx) (s'.regs.get64 .rax) = g.v := h.2
-- The 16-byte compare-exchange's flag is also the result register's low byte.
example (a e : X86Asm.Block.Addr) (res : Reg64) (d : Kraken.Label) (hr) (l)
    (g : X86Asm.Atomic.Cas16G) (s s' : MachineData)
    (h : (X86Asm.Atomic.cas16V a e res d hr).post l g s s') :
    ∃ ok : Bool, s'.regs.get64 res = X86Asm.mergeLow .W8 (s.regs.get64 res)
      (BitVec.ofNat 8 ok.toNat) := by
  obtain ⟨ok, _, h, _⟩ := h; exact ⟨ok, h⟩
-- `Tls.model` under `pic`, for a name that is not preemptible: local-dynamic. A local-exec
-- access in a PIE, and an initial-exec one (an undefined, so preemptible, name), with no
-- scratch register.
example : X86Asm.Tls.model .pic [] "x" = .localDynamic := by decide
example : (match X86Asm.Tls.address .pie [] "x" .rax with
    | .ok a => a.model == .localExec && !a.isCall | .error _ => false) = true := by decide
-- Initial-exec's `addq` clobbers the flags.
example : (match X86Asm.Tls.address .pie [{ name := "x", type := .tlsObject }] "x" .rax with
    | .ok a => a.model == .initialExec && a.clobbers.gprs == [.rax] && a.clobbers.flags
    | .error _ => false) = true := by decide
-- The `pic` access itself: the local-dynamic call, which needs `__tls_get_addr` declared, and
-- returns in `%rax` whatever `dst` (here `%r10`).
example : (match X86Asm.Tls.address .pic [] "x" .r10 with
    | .ok a => a.isCall && a.result == .rax && a.symbols.map (·.name) == ["__tls_get_addr"]
    | .error _ => false) = true := by decide
example : (X86Asm.Tls.access .pic [] "x" .r10).code =
    X86Asm.Emit.tlsAddrSeq .localDynamic "x" .r10 := rfl

/-! ### AArch64 -/

-- A 16-byte load is inline on every path (`#guard`: `labelsOk`'s `String.startsWith` does not
-- reduce in a downstream module).
#guard (AArch64Asm.Atomic.inlineBlock .baseline
  (.load16 .seqCst .X0 ⟨.X2, .X3⟩ .X4 ".Lr")).toBool
#guard (AArch64Asm.Atomic.inlineBlock { lse := true }
  (.load16 .seqCst .X0 ⟨.X2, .X3⟩ .X4 ".Lr")).toBool
-- With `rcpc`, an acquire load is `ldapr`; without it, `ldar` (`Path.ofFeatures`).
example : (AArch64Asm.Atomic.InlineSpec.load .b4 .acquire .X1 .X0).prog
    (AArch64Asm.Atomic.Path.ofFeatures [.rcpc]) = [AArch64Asm.Atomic.ldaprW .b4 .X0 .X1] := rfl
example : (AArch64Asm.Atomic.InlineSpec.load .b4 .acquire .X1 .X0).prog
    (AArch64Asm.Atomic.Path.ofFeatures []) = [AArch64Asm.Atomic.ldarW .b4 .X0 .X1] := rfl
-- libatomic: a generic call is accepted, a `fetch_op` refused; the size check refuses `n = 0`
-- and the inline sizes.
example : (AArch64Asm.Atomic.libCall (.call (.load 3 ⟨.SP, 0⟩ ⟨.SP, 8⟩ .seqCst)) matches .ok _) =
    true := by decide
example : (AArch64Asm.Atomic.libCall (.fetchOp .add 3 ⟨.SP, 0⟩ ⟨.SP, 8⟩ ⟨.SP, 16⟩ .seqCst)
    matches .error _) = true := by decide
example : ((AArch64Asm.Atomic.LibSpec.load 0 ⟨.SP, 0⟩ ⟨.SP, 8⟩ .seqCst).sizeOk,
    (AArch64Asm.Atomic.LibSpec.load 4 ⟨.SP, 0⟩ ⟨.SP, 8⟩ .seqCst).sizeOk) = (false, false) := by
  decide
-- The shape check (`shapeOk`), against x86-64's: a buffer below `sp` fails (no red zone), a
-- displacement of `2^31` passes, and so does the call.
example : ((AArch64Asm.Atomic.LibSpec.load 3 ⟨.SP, -8⟩ ⟨.SP, 0⟩ .seqCst).shapeOk,
    (AArch64Asm.Atomic.LibSpec.load 3 ⟨.reg .X10, 2 ^ 31⟩ ⟨.SP, 0⟩ .seqCst).shapeOk) =
    (false, true) := by decide
example : (AArch64Asm.Atomic.libCall (.call (.load 3 ⟨.reg .X10, 2 ^ 31⟩ ⟨.SP, 0⟩ .seqCst))
    matches .ok _) = true := by decide
-- The alias rule (`SetupOk`, `readsOk`), against x86-64's: the object at `x1`, its own address's
-- register, is accepted, its setup a single `add x1, x1, #0` that reads it before writing.
example : (AArch64Asm.Atomic.libCall (.call (.load 3 ⟨.reg .X1, 0⟩ ⟨.SP, 8⟩ .seqCst))
    matches .ok _) = true := by decide
-- A load zero-extends the value (`LoadPost`).
example (p : AArch64Asm.Atomic.Path) (w : AArch64Asm.Atomic.Width) (o : AArch64Asm.Atomic.Order)
    (a dst : Kraken.AArch64.XReg) (hv) (l) (g : AArch64Asm.Atomic.CellG w.mem)
    (s s' : Kraken.AArch64.MachineData)
    (h : (AArch64Asm.Atomic.loadV p w o a dst hv).post l g s s') :
    AArch64Asm.Atomic.xval s' dst = g.v.setWidth 64 := h.1
-- Compare-exchange's flag is the whole result register, 0 or 1 (`CasPost`).
example (p : AArch64Asm.Atomic.Path) (hp : p.lse = true) (w : AArch64Asm.Atomic.Width)
    (so fo : AArch64Asm.Atomic.Order) (a e des exp obs st res : Kraken.AArch64.XReg)
    (r f d : Kraken.Label) (hv) (l) (g : AArch64Asm.Atomic.CasG w.mem)
    (s s' : Kraken.AArch64.MachineData)
    (h : (AArch64Asm.Atomic.casV p hp w so fo a e des exp obs st res r f d hv).post l g s s') :
    ∃ ok : Bool, AArch64Asm.Atomic.xval s' res = BitVec.ofNat 64 ok.toNat := by
  obtain ⟨ok, _, h, _⟩ := h; exact ⟨ok, h⟩
-- The weak compare-exchange admits a spurious failure: the expected value matches, the flag is
-- 0, and both cells keep the current value.
example (w : Kraken.AArch64.MemWidth) (A E : BitVec 64) (v d : BitVec w.bits) (F : DataMem → Prop)
    (m : DataMem)
    (h : m =⋆ AArch64Asm.Atomic.Cell w A v ⋆ AArch64Asm.Atomic.Cell w E v ⋆ F) :
    AArch64Asm.Atomic.CasResultWeak w A E v v d F false m :=
  .inr ⟨rfl, rfl, h⟩
-- The 16-byte compare-exchange's flag is the whole result register too (`Cas16Post`), on both
-- paths.
example (p : AArch64Asm.Atomic.Path) (hp : p.lse = true) (weak : Bool)
    (so fo : AArch64Asm.Atomic.Order) (a e : Kraken.AArch64.XReg)
    (des exp obs new : AArch64Asm.Atomic.Pair) (st res : Kraken.AArch64.XReg)
    (r d : Kraken.Label) (hv) (l) (g : AArch64Asm.Atomic.CasG .W128)
    (s s' : Kraken.AArch64.MachineData)
    (h : (AArch64Asm.Atomic.compareExchange16V p hp weak so fo a e des exp obs new st res r d
      hv).post l g s s') :
    ∃ ok : Bool, AArch64Asm.Atomic.xval s' res = BitVec.ofNat 64 ok.toNat := by
  obtain ⟨ok, _, h, _⟩ := h; exact ⟨ok, h⟩
example (p : AArch64Asm.Atomic.Path) (hp : p.lse = false) (weak : Bool)
    (so fo : AArch64Asm.Atomic.Order) (a e : Kraken.AArch64.XReg)
    (des exp obs new : AArch64Asm.Atomic.Pair) (st res : Kraken.AArch64.XReg)
    (r d : Kraken.Label) (hv) (l) (g : AArch64Asm.Atomic.CasG .W128)
    (s : Kraken.AArch64.MachineData) (t : Kraken.AArch64.MachineState)
    (h : (AArch64Asm.Atomic.compareExchange16P p hp weak so fo a e des exp obs new st res r d
      hv).post l g s t) :
    ∃ ok : Bool, AArch64Asm.Atomic.xval t.data res = BitVec.ofNat 64 ok.toNat := by
  obtain ⟨ok, _, h, _⟩ := h; exact ⟨ok, h⟩
-- The 16-byte store promises the update alone; the exchange also the old pair.
example (g : AArch64Asm.Atomic.CellG .W128) (a : Kraken.AArch64.XReg)
    (src res : AArch64Asm.Atomic.Pair) (s s' : Kraken.AArch64.MachineData) :
    AArch64Asm.Atomic.Store16Post g a src s s' =
      (s'.dmem =⋆ AArch64Asm.Atomic.Cell .W128 (AArch64Asm.Atomic.xval s a)
        (AArch64Asm.Atomic.pval s src) ⋆ g.F) ∧
    AArch64Asm.Atomic.Exchange16Post g a src res s s' =
      ((s'.dmem =⋆ AArch64Asm.Atomic.Cell .W128 (AArch64Asm.Atomic.xval s a)
        (AArch64Asm.Atomic.pval s src) ⋆ g.F) ∧ AArch64Asm.Atomic.pval s' res = g.v) :=
  ⟨rfl, rfl⟩
-- and the values' postconditions are those predicates, on both paths.
example (p : AArch64Asm.Atomic.Path) (hp : p.lse = true) (o : AArch64Asm.Atomic.Order)
    (a : Kraken.AArch64.XReg) (src obs cpy : AArch64Asm.Atomic.Pair) (st : Kraken.AArch64.XReg)
    (r : Kraken.Label) (hv) (l) (g : AArch64Asm.Atomic.CellG .W128)
    (s s' : Kraken.AArch64.MachineData) :
    (AArch64Asm.Atomic.store16V p hp o a src obs cpy st r hv).post l g s s' =
      AArch64Asm.Atomic.Store16Post g a src s s' := rfl
example (p : AArch64Asm.Atomic.Path) (hp : p.lse = false) (o : AArch64Asm.Atomic.Order)
    (a : Kraken.AArch64.XReg) (src res cpy : AArch64Asm.Atomic.Pair) (st : Kraken.AArch64.XReg)
    (r : Kraken.Label) (hv) (l) (g : AArch64Asm.Atomic.CellG .W128)
    (s : Kraken.AArch64.MachineData) (t : Kraken.AArch64.MachineState) :
    (AArch64Asm.Atomic.exchange16P p hp o a src res cpy st r hv).post l g s t =
      AArch64Asm.Atomic.Exchange16Post g a src res s t.data := rfl
example (p : AArch64Asm.Atomic.Path) (hp : p.lse = false) (o : AArch64Asm.Atomic.Order)
    (a : Kraken.AArch64.XReg) (src obs cpy : AArch64Asm.Atomic.Pair) (st : Kraken.AArch64.XReg)
    (r : Kraken.Label) (hv) (l) (g : AArch64Asm.Atomic.CellG .W128)
    (s : Kraken.AArch64.MachineData) (t : Kraken.AArch64.MachineState) :
    (AArch64Asm.Atomic.store16P p hp o a src obs cpy st r hv).post l g s t =
      AArch64Asm.Atomic.Store16Post g a src s t.data := rfl
example (p : AArch64Asm.Atomic.Path) (hp : p.lse = true) (o : AArch64Asm.Atomic.Order)
    (a : Kraken.AArch64.XReg) (src res cpy : AArch64Asm.Atomic.Pair) (st : Kraken.AArch64.XReg)
    (r : Kraken.Label) (hv) (l) (g : AArch64Asm.Atomic.CellG .W128)
    (s s' : Kraken.AArch64.MachineData) :
    (AArch64Asm.Atomic.exchange16V p hp o a src res cpy st r hv).post l g s s' =
      AArch64Asm.Atomic.Exchange16Post g a src res s s' := rfl
-- The baseline exchange is `Progressing`: every run whose store-exclusives fail finitely often
-- (`FinFail`, the rely) reaches its stop.
example (p : AArch64Asm.Atomic.Path) (hp : p.lse = false) (w : AArch64Asm.Atomic.Width)
    (o : AArch64Asm.Atomic.Order) (a src res st : Kraken.AArch64.XReg) (r : Kraken.Label) (hv)
    (R : VerifiedAsm.ResolverMachine.Resolver AArch64Asm.machine) (l)
    (g : AArch64Asm.Atomic.CellG w.mem) (s₀ : Kraken.AArch64.MachineData)
    (hs : (AArch64Asm.Atomic.exchangeP p hp w o a src res st r hv).pre l g s₀) :
    ∀ x : VerifiedAsm.Run AArch64Asm.machine R
        ((AArch64Asm.Atomic.exchangeP p hp w o a src res st r hv).exe l)
        ((AArch64Asm.Atomic.exchangeP p hp w o a src res st r hv).stop l g)
        ⟨s₀, VerifiedAsm.addrIn (AArch64Asm.Atomic.exchangeP p hp w o a src res st r hv).prog l 0⟩,
      x.FinFail →
        ∃ n, (AArch64Asm.Atomic.exchangeP p hp w o a src res st r hv).stop l g (x.st n) :=
  (AArch64Asm.Atomic.exchangeP p hp w o a src res st r hv).live (R := R) trivial l g hs
-- `Tls.model` under `pic`, for a name that is not preemptible: the descriptor (`model_pic`;
-- AArch64 has no local-dynamic sequence). A local-exec access in a PIE.
example : AArch64Asm.Tls.model .pic [] "x" = .generalDynamic := by decide
example : AArch64Asm.Tls.model .pic [] "x" = .generalDynamic :=
  (AArch64Asm.Tls.model_pic [] "x" false rfl).trans rfl
example : (match AArch64Asm.Tls.address .pie [] "x" .X0 .X1 with
    | .ok a => a.model == .localExec && !a.isCall | .error _ => false) = true := by decide
-- Initial-exec reads the thread pointer into the scratch `tmp`, a clobber, which must differ
-- from `dst`; its `add` leaves NZCV alone.
example : (match AArch64Asm.Tls.address .pie [{ name := "x", type := .tlsObject }] "x" .X0 .X1 with
    | .ok a => a.model == .initialExec && a.clobbers.xregs == [.X0, .X1] && !a.clobbers.nzcv
    | .error _ => false) = true := by decide
example : (AArch64Asm.Tls.address .pie [{ name := "x", type := .tlsObject }] "x" .X0 .X0
    matches .error _) = true := by decide
-- The `pic` access itself: the descriptor call (`blr` through `x1`, marked `.tlsdesccall x`),
-- with the address in `dst` (here `x10`); no helper symbol to declare.
example : (match AArch64Asm.Tls.address .pic [] "x" .X10 .X11 with
    | .ok a => a.model == .generalDynamic && a.isCall && a.result == .X10
    | .error _ => false) = true := by decide
example : (AArch64Asm.Tls.access .pic [] "x" .X10 .X11).seq.prog[3]? =
    some (AArch64Asm.Emit.blr .X1) := rfl
example : (AArch64Asm.Tls.access .pic [] "x" .X10 .X11).seq.tlsdescCalls = [(3, "x")] := rfl

/-! ### AArch64: the blocks' write matrices (step 20.22)

The raw-effect rows are AArch64's alone (`tests/parity.txt`, "Atomics: the blocks' writes").
The difference they record that a downstream module can decide: x86-64's `cmpxchg` never fails
spuriously, while AArch64's narrow weak compare-exchange off `lse` may. Stated on the exits'
flags alone, whatever their writes and monitor. An exit rules out a failure after a match (`Res`
0, Z set) when it forces `Res` 1 or Z clear; `AExit.Holds` leaves a `none` flag unconstrained, so
an exit with a `none` flag does not. Every exit of a narrow compare-exchange's write matrix rules
it out exactly when the request is not weak and off `lse`, for every path, width and pair of
orders, and every exit of a 16-byte one does (a failed `stxp` is retried). -/

example : (AArch64Asm.Atomic.Path.all.all fun p => AArch64Asm.Atomic.Width.all.all fun w =>
    [true, false].all fun weak =>
    VerifiedAsm.Atomic.Order.all.all fun so => VerifiedAsm.Atomic.Order.all.all fun fo =>
      ((AArch64Asm.Atomic.Effects.rowMatrix p (.compareExchange w weak so fo .X0 .X1 .X2 .X3 .X4
        .X5 .X6 ".Lr" ".Lf" ".Ld")).all fun x => x.res == some true || x.z == some false) ==
        !(weak && !p.lse)) = true := by
  decide
example : (AArch64Asm.Atomic.Path.all.all fun p => [true, false].all fun weak =>
    VerifiedAsm.Atomic.Order.all.all fun so => VerifiedAsm.Atomic.Order.all.all fun fo =>
      (AArch64Asm.Atomic.Effects.rowMatrix p (.compareExchange16 weak so fo .X0 .X1 ⟨.X2, .X3⟩
        ⟨.X4, .X5⟩ ⟨.X6, .X7⟩ ⟨.X8, .X9⟩ .X10 .X11 ".Lr" ".Ld")).all fun x =>
        x.res == some true || x.z == some false) = true := by
  decide
-- The spurious exit itself: the slot written, the monitor open, `Res` 0, Z set.
example : AArch64Asm.Atomic.Mapping.spuriousExit =
    { log := [.slot], mon := .opened, res := some false, z := some true } := rfl
-- A 16-byte slot is written as its two halves, low first.
example : AArch64Asm.Atomic.Mapping.slotWrs ⟨true, true, .wide⟩ = [.slotLo, .slotHi] := rfl

end ParityUse
