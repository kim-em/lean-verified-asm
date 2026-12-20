/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

/-!
# Atomics: the shared vocabulary

The C11 memory orders (`Order`) and read-modify-write operations (`RmwOp`), which every
architecture's atomic blocks take: which orders C11 allows for a load, a store and a
compare-exchange (C11 7.17.7), the `__ATOMIC_*` constants that GCC and libatomic use, and the
value a read-modify-write stores. Nothing here depends on an architecture. How an order maps to
code, and how a compare-exchange reports its result, is each instance's (`X86Asm.Atomic`).

Each instance re-exports these names into its own `Atomic` namespace, so that `X86Asm.Atomic.Order`
is this `Order` (`tests/AtomicNames.lean` checks every name through `import X86Asm` alone).
-/

@[expose] public section

namespace VerifiedAsm.Atomic

/-- The C11 memory orders (`memory_order_*`). -/
inductive Order where
  | relaxed | consume | acquire | release | acqRel | seqCst
  deriving DecidableEq, Repr, Inhabited

namespace Order

def all : List Order := [.relaxed, .consume, .acquire, .release, .acqRel, .seqCst]

/-- The `__ATOMIC_*` constant (GCC's and libatomic's encoding). -/
def toNat : Order → Nat
  | .relaxed => 0 | .consume => 1 | .acquire => 2 | .release => 3 | .acqRel => 4 | .seqCst => 5

/-- The orders C11 allows for a load (7.17.7.2): not release, not acq_rel. -/
def loadOk : Order → Bool
  | .release | .acqRel => false
  | _ => true

/-- The orders C11 allows for a store (7.17.7.1): relaxed, release, seq_cst. -/
def storeOk : Order → Bool
  | .relaxed | .release | .seqCst => true
  | _ => false

/-- The strength of an order's load side, for comparing a compare-exchange's failure order
with its success order: relaxed and release 0, consume 1, acquire and acq_rel 2, seq_cst 3. -/
def loadRank : Order → Nat
  | .relaxed | .release => 0
  | .consume => 1
  | .acquire | .acqRel => 2
  | .seqCst => 3

/-- The order pairs C11 allows for a compare-exchange (7.17.7.4): the failure order is neither
release nor acq_rel, and no stronger than the success order. -/
def casOk (success failure : Order) : Bool :=
  failure.loadOk && decide (failure.loadRank ≤ success.loadRank)

/-- The C name. -/
def name : Order → String
  | .relaxed => "relaxed" | .consume => "consume" | .acquire => "acquire"
  | .release => "release" | .acqRel => "acq_rel" | .seqCst => "seq_cst"

end Order

/-- The read-modify-write operations of C11 (`atomic_fetch_*`) and GCC's `nand`. -/
inductive RmwOp where
  | add | sub | and | or | xor | nand
  deriving DecidableEq, Repr, Inhabited

namespace RmwOp

def all : List RmwOp := [.add, .sub, .and, .or, .xor, .nand]

/-- The new value of the object, from the old one `old` and the operand `x`. -/
def apply {n : Nat} : RmwOp → BitVec n → BitVec n → BitVec n
  | .add, old, x => old + x
  | .sub, old, x => old - x
  | .and, old, x => old &&& x
  | .or, old, x => old ||| x
  | .xor, old, x => old ^^^ x
  | .nand, old, x => ~~~(old &&& x)

/-- The C name (`atomic_fetch_NAME`). -/
def name : RmwOp → String
  | .add => "add" | .sub => "sub" | .and => "and" | .or => "or" | .xor => "xor"
  | .nand => "nand"

end RmwOp

end VerifiedAsm.Atomic
