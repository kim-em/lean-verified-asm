/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Atomic

/-!
# Atomics: the vocabulary on AArch64

The C11 memory orders and read-modify-write operations are the core's (`VerifiedAsm.Atomic`).
This module re-exports them into `AArch64Asm.Atomic`, as `X86Asm.Atomic` does on x86-64, so that
`AArch64Asm.Atomic.Order` and the rest name them. The aliases cover the handwritten names;
`open VerifiedAsm.Atomic.Order` (or `RmwOp`) opens the namespaces themselves.
`tests/A64AtomicNames.lean` checks every alias through `import AArch64Asm` alone.
-/

@[expose] public section

namespace AArch64Asm.Atomic

export VerifiedAsm.Atomic (Order Order.relaxed Order.consume Order.acquire Order.release
  Order.acqRel Order.seqCst Order.all Order.toNat Order.loadOk Order.storeOk Order.loadRank
  Order.casOk Order.name RmwOp RmwOp.add RmwOp.sub RmwOp.and RmwOp.or RmwOp.xor RmwOp.nand
  RmwOp.all RmwOp.apply RmwOp.name)

end AArch64Asm.Atomic
