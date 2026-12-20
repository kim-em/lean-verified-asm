/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

-- The x86-64 umbrella alone: every name below must reach this downstream module through it.
public import X86Asm

/-!
# The atomic vocabulary through `X86Asm` (milestone 20, step 20.13)

The C11 memory orders and read-modify-write operations moved to the core (`VerifiedAsm.Atomic`),
and `X86Asm.Atomic` re-exports them. This module imports `X86Asm` alone and uses every moved
public name under its x86-64 name: `X86Asm.Atomic.Order` and its constructors, `Order.all`,
`toNat`, `loadOk`, `storeOk`, `loadRank`, `casOk` and `name`, and `RmwOp`, its constructors,
`RmwOp.all`, `apply` and `name`.

* Each `#check` (under `#guard_msgs`) shows that the x86-64 name resolves to the core's
  declaration itself, not to a copy: the message names the constant it found.
* The theorems use the x86-64 names in terms, patterns and dot notation, and pin the values the
  blocks and libatomic calls rely on: the `__ATOMIC_*` constants, the orders C11 allows for each
  operation, and the compare-exchange order pairs (all 36 pairs, by their table).
* `open_core` opens the core's namespaces, the way to use the names unqualified (the aliases
  are names, not namespaces).
* `plainStore` and `hasLockedForm` stay x86-64's (what an order or an operation means for the
  x86-64 code), over the core's types.
-/

/-- info: VerifiedAsm.Atomic.Order : Type -/
#guard_msgs in
#check X86Asm.Atomic.Order

/-- info: VerifiedAsm.Atomic.Order.relaxed : VerifiedAsm.Atomic.Order -/
#guard_msgs in
#check X86Asm.Atomic.Order.relaxed

/-- info: VerifiedAsm.Atomic.Order.consume : VerifiedAsm.Atomic.Order -/
#guard_msgs in
#check X86Asm.Atomic.Order.consume

/-- info: VerifiedAsm.Atomic.Order.acquire : VerifiedAsm.Atomic.Order -/
#guard_msgs in
#check X86Asm.Atomic.Order.acquire

/-- info: VerifiedAsm.Atomic.Order.release : VerifiedAsm.Atomic.Order -/
#guard_msgs in
#check X86Asm.Atomic.Order.release

/-- info: VerifiedAsm.Atomic.Order.acqRel : VerifiedAsm.Atomic.Order -/
#guard_msgs in
#check X86Asm.Atomic.Order.acqRel

/-- info: VerifiedAsm.Atomic.Order.seqCst : VerifiedAsm.Atomic.Order -/
#guard_msgs in
#check X86Asm.Atomic.Order.seqCst

/-- info: VerifiedAsm.Atomic.Order.all : List VerifiedAsm.Atomic.Order -/
#guard_msgs in
#check X86Asm.Atomic.Order.all

/-- info: VerifiedAsm.Atomic.Order.toNat : VerifiedAsm.Atomic.Order → Nat -/
#guard_msgs in
#check X86Asm.Atomic.Order.toNat

/-- info: VerifiedAsm.Atomic.Order.loadOk : VerifiedAsm.Atomic.Order → Bool -/
#guard_msgs in
#check X86Asm.Atomic.Order.loadOk

/-- info: VerifiedAsm.Atomic.Order.storeOk : VerifiedAsm.Atomic.Order → Bool -/
#guard_msgs in
#check X86Asm.Atomic.Order.storeOk

/-- info: VerifiedAsm.Atomic.Order.loadRank : VerifiedAsm.Atomic.Order → Nat -/
#guard_msgs in
#check X86Asm.Atomic.Order.loadRank

/-- info: VerifiedAsm.Atomic.Order.casOk (success failure : VerifiedAsm.Atomic.Order) : Bool -/
#guard_msgs in
#check X86Asm.Atomic.Order.casOk

/-- info: VerifiedAsm.Atomic.Order.name : VerifiedAsm.Atomic.Order → String -/
#guard_msgs in
#check X86Asm.Atomic.Order.name

/-- info: VerifiedAsm.Atomic.RmwOp : Type -/
#guard_msgs in
#check X86Asm.Atomic.RmwOp

/-- info: VerifiedAsm.Atomic.RmwOp.add : VerifiedAsm.Atomic.RmwOp -/
#guard_msgs in
#check X86Asm.Atomic.RmwOp.add

/-- info: VerifiedAsm.Atomic.RmwOp.sub : VerifiedAsm.Atomic.RmwOp -/
#guard_msgs in
#check X86Asm.Atomic.RmwOp.sub

/-- info: VerifiedAsm.Atomic.RmwOp.and : VerifiedAsm.Atomic.RmwOp -/
#guard_msgs in
#check X86Asm.Atomic.RmwOp.and

/-- info: VerifiedAsm.Atomic.RmwOp.or : VerifiedAsm.Atomic.RmwOp -/
#guard_msgs in
#check X86Asm.Atomic.RmwOp.or

/-- info: VerifiedAsm.Atomic.RmwOp.xor : VerifiedAsm.Atomic.RmwOp -/
#guard_msgs in
#check X86Asm.Atomic.RmwOp.xor

/-- info: VerifiedAsm.Atomic.RmwOp.nand : VerifiedAsm.Atomic.RmwOp -/
#guard_msgs in
#check X86Asm.Atomic.RmwOp.nand

/-- info: VerifiedAsm.Atomic.RmwOp.all : List VerifiedAsm.Atomic.RmwOp -/
#guard_msgs in
#check X86Asm.Atomic.RmwOp.all

/-- info: VerifiedAsm.Atomic.RmwOp.apply {n : Nat} : VerifiedAsm.Atomic.RmwOp → BitVec n → BitVec n → BitVec n -/
#guard_msgs in
#check X86Asm.Atomic.RmwOp.apply

/-- info: VerifiedAsm.Atomic.RmwOp.name : VerifiedAsm.Atomic.RmwOp → String -/
#guard_msgs in
#check X86Asm.Atomic.RmwOp.name

/-- info: X86Asm.Atomic.plainStore : VerifiedAsm.Atomic.Order → Bool -/
#guard_msgs in
#check X86Asm.Atomic.plainStore

/-- info: X86Asm.Atomic.hasLockedForm : VerifiedAsm.Atomic.RmwOp → Bool -/
#guard_msgs in
#check X86Asm.Atomic.hasLockedForm

@[expose] public section

namespace AtomicNames

open X86Asm.Atomic

/-- Every order, once, in the `__ATOMIC_*` order. -/
theorem order_all :
    Order.all = [Order.relaxed, Order.consume, Order.acquire, Order.release, Order.acqRel,
      Order.seqCst] := rfl

theorem order_mem_all (o : Order) : o ∈ Order.all := by cases o <;> decide

/-- The `__ATOMIC_*` constants: `Order.all` numbered 0 to 5. -/
theorem order_toNat : Order.all.map Order.toNat = [0, 1, 2, 3, 4, 5] := rfl

/-- C11 7.17.7.2: a load may not be release or acq_rel. -/
theorem order_loadOk :
    Order.all.filter Order.loadOk = [.relaxed, .consume, .acquire, .seqCst] := rfl

/-- C11 7.17.7.1: a store is relaxed, release or seq_cst. -/
theorem order_storeOk : Order.all.filter Order.storeOk = [.relaxed, .release, .seqCst] := rfl

theorem order_loadRank : Order.all.map Order.loadRank = [0, 1, 2, 0, 2, 3] := rfl

/-- C11 7.17.7.4, as a table: row `success`, column `failure`, in `Order.all`'s order. -/
theorem order_casOk :
    Order.all.map (fun s => Order.all.map (fun f => s.casOk f)) =
      [[true, false, false, false, false, false],
       [true, true, false, false, false, false],
       [true, true, true, false, false, false],
       [true, false, false, false, false, false],
       [true, true, true, false, false, false],
       [true, true, true, false, false, true]] := rfl

/-- A compare-exchange's failure order is one a load allows, no stronger than its success order. -/
theorem casOk_iff (s f : Order) :
    s.casOk f = true ↔ f.loadOk = true ∧ f.loadRank ≤ s.loadRank := by
  cases s <;> cases f <;> decide

theorem order_name :
    Order.all.map Order.name =
      ["relaxed", "consume", "acquire", "release", "acq_rel", "seq_cst"] := rfl

/-- Patterns over the x86-64 constructor names. -/
def isRelease : Order → Bool
  | Order.release | Order.acqRel | Order.seqCst => true
  | Order.relaxed | Order.consume | Order.acquire => false

theorem isRelease_all : Order.all.filter isRelease = [.release, .acqRel, .seqCst] := rfl

theorem rmwOp_all :
    RmwOp.all = [RmwOp.add, RmwOp.sub, RmwOp.and, RmwOp.or, RmwOp.xor, RmwOp.nand] := rfl

theorem rmwOp_mem_all (op : RmwOp) : op ∈ RmwOp.all := by cases op <;> decide

theorem rmwOp_name : RmwOp.all.map RmwOp.name = ["add", "sub", "and", "or", "xor", "nand"] :=
  rfl

/-- The new values at 8 bits, from the old value `0b1100` and the operand `0b1010`. -/
theorem rmwOp_apply :
    RmwOp.all.map (fun op => op.apply (0b1100#8) (0b1010#8)) =
      [0b10110#8, 0b10#8, 0b1000#8, 0b1110#8, 0b0110#8, 0b11110111#8] := by decide

/-- x86-64's own: relaxed and release stores are a plain `mov`. -/
theorem plainStore_all : Order.all.filter plainStore = [.relaxed, .release] := rfl

/-- x86-64's own: every operation but nand has a locked instruction. -/
theorem hasLockedForm_all :
    RmwOp.all.filter hasLockedForm = [.add, .sub, .and, .or, .xor] := rfl

section Open

open VerifiedAsm.Atomic.Order
open VerifiedAsm.Atomic.RmwOp (apply)

/-- The namespaces to open are the core's: unqualified constructors and functions. -/
theorem open_core : casOk seqCst acquire = true ∧ loadRank acqRel = 2 ∧
    name relaxed = "relaxed" ∧ apply .xor (5#4) (3#4) = 6#4 := by decide

end Open

end AtomicNames
