/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

-- The two public entry points, and nothing else: every name below must reach this downstream
-- module through `X86Asm` or `AArch64Asm` (the core's `VerifiedAsm.Call` among them).
public import X86Asm
public import AArch64Asm

/-!
# The shape test (milestone 17, step 17.11)

One consumer, written once: the body of `parity_consumer` is the same source text for both
architectures, instantiated as `parity_consumer X86Asm` and `parity_consumer AArch64Asm`. This
module imports the umbrella modules `X86Asm` and `AArch64Asm` only, so it elaborates only if each
entry point is exported by them (unlike `tests/ModuleUse.lean`, which also imports declaring
modules). Only the two one-instruction fragments, the three base registers and the scratch are
passed in, and for milestone 19's blocks a condition, a width, two registers and the jump table's
mode, whose types differ (`differs:` rows of `tests/parity.txt`): x86-64's `Form` and `Cet`,
AArch64's `Bti`. A difference between the architectures in an entry point's name, argument order,
argument types or constructor names makes one of the two instances fail to elaborate; the three
`Addr` arguments of `StartOps.check` have the same type, so the consumer also checks that the
operands it gets back are `va`, `save` and `cfa` in that order, from three distinct inputs.

Milestone 19 (step 19.23) adds a `Block.copy` between two of the base registers, a `Select.gpr`
and a two-case `Jump.table` whose cases are landing pads.

Milestone 20 (step 20.24) adds the C11 vocabulary through each instance's re-export, a generic
libatomic compare-exchange over three buffers at the base registers (its entry point, its buffers
in order and its checks) with the call it emits, the halves of a 16-byte value, and a local-exec
thread-local access. The libatomic constructor, the call it should emit and the TLS address
function are passed in: x86-64's `libCall` takes a `LibSpec` and AArch64's a `LibReq`, x86-64
calls `sym@PLT` and AArch64 branches with `bl sym`, and AArch64's `Tls.address` takes a scratch
register. AArch64's consumer is at Kraken's `PACFunction.unimplemented` (its verified code is
stated at a PAC algorithm, which the shape does not depend on).
-/

/-- The call layout in a classifier's result: x86-64's `Call.classify` returns a `CallLayout`,
AArch64's an `Except Unsupported CallLayout` (it refuses FP and HFA types until milestone 18). A
result of any other type, such as a partially applied classifier, has no instance. -/
class ParityShape.LayoutOf (α : Type) (β : outParam Type) where
  layout? : α → Option β

instance (β : Type) : ParityShape.LayoutOf β β := ⟨some⟩
instance (ε β : Type) : ParityShape.LayoutOf (Except ε β) β := ⟨Except.toOption⟩

set_option hygiene false in
/-- `parity_consumer ns f₁ f₂ b₁ b₂ b₃ scratch cc w r₁ r₂ lib call tls mode*`: the common consumer,
in namespace `Parity<ns>`, against the architecture namespace `ns`. -/
local macro "parity_consumer " ns:ident f₁:term:max f₂:term:max b₁:term:max b₂:term:max
    b₃:term:max sc:term:max cc:term:max w:term:max r₁:term:max r₂:term:max lib:term:max
    call:term:max tls:term:max mode:term:max* : command => do
  let nsFrame := Lean.mkIdent (ns.getId ++ `Frame)
  let here := Lean.mkIdent (.mkSimple s!"Parity{ns.getId}")
  `(namespace $here
    open $ns:ident $nsFrame:ident

    /-- One slot and one saved register. -/
    def cfg : FrameConfig := { slots := [{ size := 32 }], saved := CalleeSaved.all.take 1 }
    example : cfg.check.toBool = true := by decide
    example : (Frame.layout cfg).spOffsets.length = 1 := by decide

    def fn := Frame.function cfg "f" [.code $f₁, .earlyReturn, .code $f₂]
    example : fn.toBool = true := by decide +kernel

    def frameCode := match cfg.checked with
      | .ok c => (Frame.enter c ++ Frame.leave c ++ Frame.epilogue c (last := false)).prog.length
      | .error _ => 0
    example : (frameCode != 0) = true := by decide

    /-- `long f(long, ...)`. -/
    def sig : VerifiedAsm.Call.Signature :=
      { ret := some VerifiedAsm.Call.CType.long, params := [VerifiedAsm.Call.CType.long],
        variadic := true }
    /-- `sig` classified: it must give a layout. -/
    def callLayout : Option Call.CallLayout := ParityShape.LayoutOf.layout? (Call.classify sig)
    example : callLayout.isSome = true := by decide

    /-- The `va_list`, the save area and the CFA: three distinct addresses. -/
    def va : Varargs.Addr := ⟨$b₁, 0⟩
    def save : Varargs.Addr := ⟨$b₂, 8⟩
    def cfa : Varargs.Addr := ⟨$b₃, 16⟩
    example : (va ≠ save ∧ save ≠ cfa ∧ va ≠ cfa) := by decide

    def vaStart := (do
      let s ← Varargs.Start.ofSignature sig
      let o ← Varargs.StartOps.check va save cfa $sc
      let c : Clobbers := Varargs.StartOps.clobbers o
      return (Varargs.start s o, c, o.va, o.save, o.cfa) : Except String _)
    example : (match vaStart with | .ok (p, _) => !p.isEmpty | .error _ => false) = true := by
      decide
    -- The operands are the inputs, by position.
    example : (match vaStart with | .ok (_, _, a) => some a | .error _ => none) =
        some (va, save, cfa) := by
      decide

    /-- A 24-byte copy from `b₁` to `b₃ + 8`, with the default scratch registers. -/
    def copyLength := match Block.copy { n := 24, src := ⟨$b₁, 0⟩, dst := ⟨$b₃, 8⟩ } with
      | .ok f => f.prog.length
      | .error _ => 0
    example : (copyLength != 0) = true := by decide

    /-- `r₁ := cc ? r₂ : r₁`, one instruction. -/
    def select := Select.gpr $cc $w $r₁ $r₂
    example : select.prog.length = 1 := by decide

    /-- A two-case table, indexed by `r₁` through `r₂`, with its cases as landing pads. -/
    def jump := Jump.table $mode* ".LJT" [".Lc0", ".Lc1"] { idx := $r₁, tmp := $r₂ }
    example : (jump.prog.length != 0, jump.data.length, jump.landingPads) =
        (true, 1, [".Lc0", ".Lc1"]) := by decide

    -- The C11 vocabulary, through the instance's re-export (`ns.Atomic.Order`).
    example : Atomic.Order.casOk .seqCst .acquire = true := by decide

    /-- A 3-byte generic compare-exchange: the object at `b₁`, the expected value at `b₂ + 8`,
    the desired value at `b₃ + 16`. -/
    def libSpec : Atomic.LibSpec :=
      .compareExchange 3 ⟨$b₁, 0⟩ ⟨$b₂, 8⟩ ⟨$b₃, 16⟩ .seqCst .acquire
    example : libSpec.op = .compareExchange := by decide
    example : libSpec.op.symbol = "__atomic_compare_exchange" := by decide
    -- The buffers are the inputs, by position, and pass the checks.
    example : libSpec.addrs = [⟨$b₁, 0⟩, ⟨$b₂, 8⟩, ⟨$b₃, 16⟩] := by decide
    example : (libSpec.ordersOk, libSpec.overlap, libSpec.shapeOk) = (true, false, true) := by
      decide
    /-- The call is accepted, and its specification is the input. -/
    def libCallSpec := match ($lib libSpec : Except String Atomic.LibCall) with
      | .ok c => some c.spec
      | .error _ => none
    example : libCallSpec = some libSpec := rfl
    /-- The call it emits after the setup: to `__atomic_compare_exchange`, as each ABI calls an
    undefined function (`call`), and the symbol to declare. -/
    def libCallCode := match ($lib libSpec : Except String Atomic.LibCall) with
      | .ok c => some (c.call, c.symbol.name, c.prog.drop c.setup.prog.length)
      | .error _ => none
    example : libCallCode = some ($call, "__atomic_compare_exchange", $call) := rfl

    -- The 16-byte value's halves.
    example : (Atomic.hi (Atomic.pair 1 2), Atomic.lo (Atomic.pair 1 2)) = (1, 2) := by decide

    -- A thread-local address in a PIE, for a name that is not preemptible: local-exec, inline.
    example : Tls.model .pie [] "x" = .localExec := by decide
    example : (match ($tls .pie [] "x" : Except String Tls.Access) with
        | .ok a => a.model == .localExec && !a.isCall && !a.items.isEmpty
        | .error _ => false) = true := by
      -- AArch64's items interleave the markers through arrays (`Fragment.items`), which the
      -- kernel reduces but `decide`'s default transparency does not.
      decide +kernel

    end $here)

parity_consumer X86Asm { prog := [.instr (Instr.regular .W64 .W64 (.nop 1) false)] }
  { prog := [.instr (Instr.regular .W64 .W64 (.nop 1) false)] } .rsp .rsp .rsp .rax
  .z .w64 .rax .rcx (fun sp => X86Asm.Atomic.libCall sp)
  [X86Asm.Emit.callq (.sym .plt "__atomic_compare_exchange")]
  (fun cm syms sym => X86Asm.Tls.address cm syms sym .rax) .rel .endbr
-- AArch64's verified code is stated at a PAC algorithm (a `PACFunction` instance), which the
-- shape does not depend on: Kraken's `PACFunction.unimplemented`. x86-64 has none.
section
attribute [local instance] Kraken.AArch64.PACFunction.unimplemented
parity_consumer AArch64Asm { prog := [AArch64Asm.Emit.ins (.NOP (w := .W64))] }
  { prog := [AArch64Asm.Emit.ins (.NOP (w := .W64))] } .SP .SP (.reg .X29) ⟨.X9, .X10⟩
  .EQ .W64 .X0 .X1 (fun sp => AArch64Asm.Atomic.libCall (.call sp))
  [AArch64Asm.Emit.bl (.label "__atomic_compare_exchange")]
  (fun cm syms sym => AArch64Asm.Tls.address cm syms sym .X0 .X1) .on
end
