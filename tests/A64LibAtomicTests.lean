/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Atomic.Lib
import A64LinkTests

/-!
# Unit tests of the AArch64 libatomic calls

`#guard`s, run at build time (`lake build A64LibAtomicTests`), on `AArch64Asm.Atomic.Lib`
(milestone 20, step 20.19a), through the checked constructor `libCall` alone:

* the emitted text of each of the four generic calls, with each form of address setup (a 12-bit
  displacement added or subtracted, a `movz`/`movk` displacement and an extended `add`, an `sp`
  base) and the size and orders as `movz`/`movk` immediates;
* every refusal, each by its exact message, after a clean twin on the same operands is shown to
  be accepted: `fetch_op` and the read-modify-writes, `n = 0`, `n = 2 ^ 64`, every inline size
  for every operation, every pair of buffers that must be separate overlapping (from above, from
  below, exactly, and across the `2 ^ 64` wrap), every `sp`-based buffer below `sp`, a
  displacement out of range, every disallowed order (and pair), and every register as every
  buffer's base (refused exactly for the registers already written; its own destination only
  beyond the single `add`/`sub` form, at both sides of that boundary);
* the sizes accepted, at the boundaries (3, 15, 17), and the largest whose buffers fit the
  untagged address space (`2 ^ 56` bytes) together, with one more refused; the largest `size_t` as an immediate, apart
  from any call;
* that every accepted call's setup writes exactly the registers it declares (`setupV`'s clobbers,
  the first `k` argument registers), never `sp`, and that the whole call passes `check` under
  every code model.
-/

open VerifiedAsm AArch64Asm AArch64Asm.Atomic Kraken.AArch64 A64LinkTests
open Block (Addr)
open VerifiedAsm.Atomic.Order

namespace A64LibAtomicTests

/-- The result of `libCall`: `"ok"`, or the refusal's message. -/
def msg (r : LibReq) : String :=
  match libCall r with
  | .ok _ => "ok"
  | .error e => e

def accepted (r : LibReq) : Bool := msg r == "ok"

/-- The printed call, or the refusal. -/
def code (r : LibReq) : List String :=
  match libCall r with
  | .ok c => text c.prog
  | .error e => ["error: " ++ e]

/-- `[r, #d]`. -/
def xa (r : XReg) (d : Int := 0) : Addr := ⟨.reg r, d⟩

/-! ## The emitted code -/

#guard code (.call (.load 3 (xa .X9 16) ⟨.SP, 8⟩ .acquire)) ==
  ["movz x0, #3, lsl #0", "add x1, x9, #16", "add x2, sp, #8", "movz x3, #2, lsl #0",
   "bl __atomic_load"]
#guard code (.call (.store 5 (xa .X9) (xa .X10 4095) .release)) ==
  ["movz x0, #5, lsl #0", "add x1, x9, #0", "add x2, x10, #4095", "movz x3, #3, lsl #0",
   "bl __atomic_store"]
#guard code (.call (.exchange 17 (xa .X19) (xa .X20 (-1)) (xa .X21 (-4095)) .acqRel)) ==
  ["movz x0, #17, lsl #0", "add x1, x19, #0", "sub x2, x20, #1", "sub x3, x21, #4095",
   "movz x4, #4, lsl #0", "bl __atomic_exchange"]
-- Displacements beyond 12 bits: `movz`/`movk` into the destination, then an extended `add`
-- (`-2 ^ 63` is `0x8000…0`, one `movk` at bit 48); the size as a multi-halfword immediate.
#guard code (.call (.compareExchange 0x10003 (xa .X9 (-4096)) (xa .X10 0x12345678)
    (xa .X11 (-2^63)) .seqCst .acquire)) ==
  ["movz x0, #3, lsl #0", "movk x0, #1, lsl #16",
   "movz x1, #61440, lsl #0", "movk x1, #65535, lsl #16", "movk x1, #65535, lsl #32",
   "movk x1, #65535, lsl #48", "add x1, x9, x1, uxtx #0",
   "movz x2, #22136, lsl #0", "movk x2, #4660, lsl #16", "add x2, x10, x2, uxtx #0",
   "movz x3, #0, lsl #0", "movk x3, #32768, lsl #48", "add x3, x11, x3, uxtx #0",
   "movz x4, #5, lsl #0", "movz x5, #2, lsl #0", "bl __atomic_compare_exchange"]
-- The largest `size_t`, `2 ^ 64 - 1`, as an immediate: four halfwords. (No call accepts it as
-- its size, since two buffers of that size cannot be disjoint; see "Sizes".)
#guard text (setupProg [(.X0, .imm (2 ^ 64 - 1))]) ==
  ["movz x0, #65535, lsl #0", "movk x0, #65535, lsl #16", "movk x0, #65535, lsl #32",
   "movk x0, #65535, lsl #48"]
-- The largest load: `2 ^ 55` bytes, one halfword at bit 48.
#guard code (.call (.load (2 ^ 55) (xa .X9) (xa .X10) .relaxed)) ==
  ["movz x0, #0, lsl #0", "movk x0, #128, lsl #48", "add x1, x9, #0", "add x2, x10, #0",
   "movz x3, #0, lsl #0", "bl __atomic_load"]
-- A base that is the argument's own destination, with a 12-bit displacement: one `add` or
-- `sub`, which reads `x1` before writing it.
#guard code (.call (.load 3 (xa .X1 8) (xa .X2 (-16)) .acquire)) ==
  ["movz x0, #3, lsl #0", "add x1, x1, #8", "sub x2, x2, #16", "movz x3, #2, lsl #0",
   "bl __atomic_load"]
-- A base register written later in the setup may be read: the object's address goes into `x1`
-- before the order goes into `x3`.
#guard code (.call (.load 3 (xa .X3) (xa .X9) .seqCst)) ==
  ["movz x0, #3, lsl #0", "add x1, x3, #0", "add x2, x9, #0", "movz x3, #5, lsl #0",
   "bl __atomic_load"]

/-! ## The operations

Each operation in a fixed shape: `n` bytes at the buffers `bs` (the object first), every order
`o` (and `f`, a compare-exchange's failure order). -/

def mk (op : LibOp) (n : Nat) (bs : List Addr) (o : Order := .seqCst) (f : Order := .seqCst) :
    LibSpec :=
  match op, bs with
  | .load, [a, b] => .load n a b o
  | .store, [a, b] => .store n a b o
  | .exchange, [a, b, c] => .exchange n a b c o
  | .compareExchange, [a, b, c] => .compareExchange n a b c o f
  | _, _ => .load 0 default default o

/-- The number of buffers of each operation (from the signatures). -/
def nbufs : LibOp → Nat
  | .load | .store => 2
  | .exchange | .compareExchange => 3

/-- The number of arguments of each operation (from the signatures). -/
def nargs : LibOp → Nat
  | .load | .store => 4
  | .exchange => 5
  | .compareExchange => 6

def ops : List LibOp := [.load, .store, .exchange, .compareExchange]
#guard ops.length == 4 && ops.Nodup

/-- Separate buffers: `bufs i` at `x9 + n·i`, adjacent. -/
def sepBufs (op : LibOp) (n : Nat) : List Addr :=
  (List.range (nbufs op)).map fun i => xa .X9 ((n * i : Nat) : Int)

-- The entry points, and the argument registers each call writes.
#guard ops.all fun op => match libCall (.call (mk op 3 (sepBufs op 3))) with
  | .ok c => c.op == op && c.spec.args.map Prod.fst == argRegs.take (nargs op) &&
      (text c.call == ["bl " ++ op.symbol])
  | .error _ => false
#guard ops.map LibOp.symbol ==
  ["__atomic_load", "__atomic_store", "__atomic_exchange", "__atomic_compare_exchange"]

/-! ## Refusals: operations without a generic entry point -/

-- Every `RmwOp` (`fetch_op` and the read-modify-write), at a size the generic calls serve,
-- with separate buffers that a load at the same size accepts (the clean twin).
#guard accepted (.call (.load 3 (xa .X9) (xa .X9 3) .seqCst))
#guard RmwOp.all.length == 6
#guard RmwOp.all.all fun op =>
  msg (.fetchOp op 3 (xa .X9) (xa .X9 3) (xa .X9 6) .seqCst) ==
    s!"__atomic_fetch_{op.name} (3 bytes): libatomic has no generic fetch_op; fetch_op is inline only, at 1, 2, 4, 8 and 16 bytes" &&
  msg (.rmw op 3 (xa .X9) (xa .X9 3) .seqCst) ==
    s!"atomic {op.name} (3 bytes): libatomic has no generic read-modify-write; it is inline only, at 1, 2, 4, 8 and 16 bytes"
#guard msg (.fetchOp .nand 24 (xa .X9) (xa .X9 24) (xa .X9 48) .relaxed) ==
  "__atomic_fetch_nand (24 bytes): libatomic has no generic fetch_op; fetch_op is inline only, at 1, 2, 4, 8 and 16 bytes"

/-! ## Sizes -/

-- Accepted: the sizes around the inline ones, and large ones every operation's buffers fit.
def okSizes : List Nat := [3, 5, 6, 7, 9, 15, 17, 24, 32, 4096, 2 ^ 40, 2 ^ 50]
-- The refused sizes, with their messages' reasons.
def inlineSizes : List Nat := [1, 2, 4, 8, 16]
#guard okSizes.Nodup && inlineSizes.Nodup && inlineSizes.all (!okSizes.contains ·)

-- Separate buffers for the large sizes: different base registers (adjacency would wrap).
def farBufs (op : LibOp) : List Addr :=
  ((List.range (nbufs op)).map fun i => xa ([XReg.X9, .X10, .X11].getD i .X9))

#guard ops.all fun op => okSizes.all fun n => accepted (.call (mk op n (farBufs op)))
#guard ops.all fun op => inlineSizes.all fun n =>
  msg (.call (mk op n (farBufs op))) ==
    s!"{op.symbol}: {n} bytes is an inline size (1, 2, 4, 8 or 16): use the inline block"
-- The largest size whose buffers can all be disjoint in the untagged address space (`2 ^ 56`
-- bytes), written out by hand: `2 ^ 55` for the two buffers of a load or store, `⌊2 ^ 56 / 3⌋`
-- for the three of an exchange or compare-exchange. Accepted; one more is refused, whatever the
-- bases, and so are `2 ^ 63` and `2 ^ 64 - 1`.
def maxSize : LibOp → Nat
  | .load | .store => 36028797018963968
  | .exchange | .compareExchange => 24019198012642645
#guard maxSize .load == 2 ^ 55 && 3 * maxSize .exchange == 2 ^ 56 - 1
def fitMsg (op : LibOp) (n : Nat) : String :=
  s!"{op.symbol}: {nbufs op} disjoint buffers of {n} bytes do not fit in the 2^56-byte untagged address space"
#guard ops.all fun op =>
  accepted (.call (mk op (maxSize op) (farBufs op))) &&
  msg (.call (mk op (maxSize op + 1) (farBufs op))) == fitMsg op (maxSize op + 1) &&
  msg (.call (mk op (2 ^ 63) (farBufs op))) == fitMsg op (2 ^ 63) &&
  msg (.call (mk op (2 ^ 64 - 1) (farBufs op))) == fitMsg op (2 ^ 64 - 1)
#guard fitMsg .load (2 ^ 55 + 1) ==
  "__atomic_load: 2 disjoint buffers of 36028797018963969 bytes do not fit in the 2^56-byte untagged address space"
-- The example of round 1: a `2 ^ 63`-byte compare-exchange on three bases.
#guard msg (.call (.compareExchange (2 ^ 63) (xa .X9) (xa .X10) (xa .X11) .seqCst .seqCst)) ==
  "__atomic_compare_exchange: 3 disjoint buffers of 9223372036854775808 bytes do not fit in the 2^56-byte untagged address space"
#guard ops.all fun op =>
  msg (.call (mk op 0 (farBufs op))) == s!"{op.symbol}: size 0 (no object)" &&
  msg (.call (mk op (2 ^ 64) (farBufs op))) ==
    s!"{op.symbol}: the size 18446744073709551616 does not fit size_t" &&
  msg (.call (mk op (2 ^ 70) (farBufs op))) ==
    s!"{op.symbol}: the size 1180591620717411303424 does not fit size_t"

/-! ## Overlapping buffers

Every pair of buffers that must be separate, for every operation: the object with each operand
buffer, and the operand buffers with each other. -/

def pairs : List (LibOp × Nat × Nat) :=
  [(.load, 0, 1), (.store, 0, 1), (.exchange, 0, 1), (.exchange, 0, 2), (.exchange, 1, 2),
   (.compareExchange, 0, 1), (.compareExchange, 0, 2), (.compareExchange, 1, 2)]
-- Two pairs per two-buffer operation's one pair, three per three-buffer one: 1 + 1 + 3 + 3.
#guard pairs.length == 8 && pairs.Nodup &&
  ops.all fun op => (pairs.filter (·.1 == op)).length == (nbufs op) * (nbufs op - 1) / 2
#guard pairs.all fun (_, i, j) => i < j

/-- The separate buffers (`sepBufs`), with buffer `j` moved to buffer `i`'s displacement plus
`δ`. -/
def moved (op : LibOp) (n i j : Nat) (δ : Int) : List Addr :=
  (sepBufs op n).set j (xa .X9 (((n * i : Nat) : Int) + δ))

#guard ops.all fun op => ([3, 24] : List Nat).all fun n => accepted (.call (mk op n (sepBufs op n)))
-- Overlapping from above (`+ (n - 1)`), from below (`- (n - 1)`), and exactly (`+ 0`); each
-- refused for its overlap. Adjacent from above (`+ n`) or below (`- n`) is accepted, unless the
-- moved buffer then lands on a third one.
#guard pairs.all fun (op, i, j) => ([3, 24] : List Nat).all fun n =>
  [(n : Int) - 1, 1 - n, 0].all fun δ =>
    msg (.call (mk op n (moved op n i j δ))) ==
      s!"{op.symbol}: two operand buffers overlap (they must be disjoint)"
#guard pairs.all fun (op, i, j) => ([3, 24] : List Nat).all fun n =>
  [(n : Int), -n].all fun δ =>
    let bs := moved op n i j δ
    let clash := (List.range (nbufs op)).any fun k => k != j && bs[k]? == bs[j]?
    clash || accepted (.call (mk op n bs))
-- `sp` bases are compared like any other; different bases are never visibly overlapping.
#guard msg (.call (.store 3 ⟨.SP, 0⟩ ⟨.SP, 2⟩ .seqCst)) ==
  "__atomic_store: two operand buffers overlap (they must be disjoint)"
#guard accepted (.call (.store 3 ⟨.SP, 0⟩ ⟨.SP, 3⟩ .seqCst))
#guard accepted (.call (.store 3 ⟨.SP, 0⟩ (xa .X9 0) .seqCst))

/-! ## Spans on one base

The buffers on one base must fit the untagged `2 ^ 56` bytes together (`LibSpec.spanOk`): from
the lowest displacement to the end of the highest buffer for a register base, from `sp` to the
end of each buffer for `sp`. Each boundary is tested on both sides. -/

def spanMsg (op : LibOp) : String :=
  s!"{op.symbol}: the buffers on one base span more than the 2^56-byte untagged address space"
-- A register base, in both orders and at negative displacements.
#guard accepted (.call (.load 3 (xa .X9) (xa .X9 (2 ^ 56 - 3)) .seqCst))
#guard msg (.call (.load 3 (xa .X9) (xa .X9 (2 ^ 56 - 2)) .seqCst)) == spanMsg .load
#guard accepted (.call (.load 3 (xa .X9 (2 ^ 56 - 3)) (xa .X9) .seqCst))
#guard msg (.call (.load 3 (xa .X9 (2 ^ 56 - 2)) (xa .X9) .seqCst)) == spanMsg .load
#guard accepted (.call (.store 24 (xa .X9 (-2 ^ 56 + 24)) (xa .X9) .seqCst))
#guard msg (.call (.store 24 (xa .X9 (-2 ^ 56 + 23)) (xa .X9) .seqCst)) == spanMsg .store
#guard msg (.call (.load 3 (xa .X9) (xa .X9 (2 ^ 56)) .seqCst)) == spanMsg .load
-- The same span on two different bases is not refused here: that is `LibSpec.BuffersOk`'s.
#guard accepted (.call (.load 3 (xa .X9) (xa .X10 (2 ^ 56)) .seqCst))
-- `sp`: a buffer ends at most `2 ^ 56` above `sp`.
#guard accepted (.call (.store 3 ⟨.SP, 2 ^ 56 - 3⟩ (xa .X9) .seqCst))
#guard msg (.call (.store 3 ⟨.SP, 2 ^ 56 - 2⟩ (xa .X9) .seqCst)) == spanMsg .store
#guard msg (.call (.store 3 ⟨.SP, 2 ^ 56⟩ (xa .X9) .seqCst)) == spanMsg .store
#guard accepted (.call (.load 3 ⟨.SP, 0⟩ ⟨.SP, 2 ^ 56 - 3⟩ .seqCst))
#guard msg (.call (.load 3 ⟨.SP, 0⟩ ⟨.SP, 2 ^ 56 - 2⟩ .seqCst)) == spanMsg .load
-- Every operation, every buffer after the first moved to the far end of the span (the others
-- adjacent from `[x9]`), at 3 and 24 bytes.
#guard ops.all fun op => ([3, 24] : List Nat).all fun n =>
  (List.range (nbufs op)).all fun k => k == 0 ||
    accepted (.call (mk op n ((sepBufs op n).set k (xa .X9 (2 ^ 56 - n))))) &&
    msg (.call (mk op n ((sepBufs op n).set k (xa .X9 (2 ^ 56 - n + 1))))) == spanMsg op
-- The largest sizes fit on one base too: two `2 ^ 55`-byte buffers adjacent from `[x9]`.
#guard accepted (.call (.load (2 ^ 55) (xa .X9) (xa .X9 (2 ^ 55)) .seqCst))
#guard msg (.call (.load (2 ^ 55) (xa .X9) (xa .X9 (2 ^ 55 + 1)) .seqCst)) == spanMsg .load
-- Limit: a layout that fits only by wrapping is refused. `[x9, #(2^63 - 3)]` and `[x9, #-2^63]`
-- are adjacent 3-byte buffers when `x9` is `2 ^ 63 + 3` (at 0 and 3), but `2 ^ 64` apart as
-- integers.
#guard msg (.call (.load 3 (xa .X9 (2 ^ 63 - 3)) (xa .X9 (-2 ^ 63)) .seqCst)) == spanMsg .load
#guard msg (.call (.load 3 (xa .X9 (-2 ^ 63)) (xa .X9 (2 ^ 63 - 3)) .seqCst)) == spanMsg .load
-- Limit: placement across bases is the run-time premise's. This exchange is accepted, but its
-- third buffer fits neither between the first two (`2 ^ 54 - 1` bytes) nor outside them (as
-- many), so no state satisfies `LibSpec.BuffersOk` for it.
#guard accepted (.call (.exchange (2 ^ 54 + 1) (xa .X9) (xa .X9 (2 ^ 55)) (xa .X10) .seqCst))

/-! ## Displacements -/

#guard accepted (.call (.load 3 (xa .X9 (2 ^ 63 - 3)) (xa .X10 (-2 ^ 63)) .seqCst))
#guard msg (.call (.load 3 (xa .X9 (2 ^ 63)) (xa .X10 0) .seqCst)) ==
  "__atomic_load: a displacement does not fit 64 bits"
#guard msg (.call (.exchange 3 (xa .X9 0) (xa .X10 0) (xa .X11 (-2 ^ 63 - 1)) .seqCst)) ==
  "__atomic_exchange: a displacement does not fit 64 bits"

/-! ## Orders -/

-- Every order, for every operation but the compare-exchange: a load refuses release and
-- acq_rel, a store consume, acquire and acq_rel, an exchange nothing.
def loadOrders : List Order := [.relaxed, .consume, .acquire, .seqCst]
def storeOrders : List Order := [.relaxed, .release, .seqCst]
#guard Order.all.length == 6
#guard Order.all.all fun o =>
  let ord := s!"memory orders C11 does not allow for this operation"
  (msg (.call (mk .load 3 (sepBufs .load 3) o)) ==
    if loadOrders.contains o then "ok" else s!"__atomic_load: {ord}") &&
  (msg (.call (mk .store 3 (sepBufs .store 3) o)) ==
    if storeOrders.contains o then "ok" else s!"__atomic_store: {ord}") &&
  accepted (.call (mk .exchange 3 (sepBufs .exchange 3) o))
-- Every pair for the compare-exchange: as `Order.casOk` (whose 36 entries
-- `tests/A64AtomicNames.lean` pins). Counted by hand: a failure order is relaxed, consume,
-- acquire or seq_cst, no stronger than the success order's load side, so relaxed and release
-- allow 1, consume 2, acquire and acq_rel 3, seq_cst 4: 14 pairs.
#guard (Order.all.flatMap fun o => Order.all.map fun f => (o, f)).all fun (o, f) =>
  msg (.call (mk .compareExchange 3 (sepBufs .compareExchange 3) o f)) ==
    if Order.casOk o f then "ok"
    else "__atomic_compare_exchange: memory orders C11 does not allow for this operation"
#guard ((Order.all.flatMap fun o => Order.all.map fun f => (o, f)).filter fun (o, f) =>
  accepted (.call (mk .compareExchange 3 (sepBufs .compareExchange 3) o f))).length == 14
-- The orders' constants, in the order registers.
#guard code (.call (.compareExchange 3 (xa .X9) (xa .X9 3) (xa .X9 6) .acqRel .consume)) ==
  ["movz x0, #3, lsl #0", "add x1, x9, #0", "add x2, x9, #3", "add x3, x9, #6",
   "movz x4, #4, lsl #0", "movz x5, #1, lsl #0", "bl __atomic_compare_exchange"]

/-! ## Base registers -/

-- Every buffer of every operation, based on every register, at displacement 0. Buffer `k` is
-- argument `k + 1`, set up into `x(k+1)` after `x0`, …, `xk`: it is refused exactly when its
-- base is one of those, and accepted for its own destination (one `add`, which reads it first)
-- and for a register written later.
def baseMsg (op : LibOp) : String :=
  s!"{op.symbol}: an operand's base register is an argument register the setup has already written"
#guard ops.all fun op => (List.range (nbufs op)).all fun k => xregs.all fun r =>
  let bs := (farBufs op).set k (xa r 0)
  let clash := (List.range (nbufs op)).any fun k' => k' != k && bs[k']? == bs[k]?
  let written := (argRegs.take (k + 1)).contains r
  clash || (msg (.call (mk op 3 bs)) == if written then baseMsg op else "ok")
-- Directed: a load's object on `x1` (its own), `x2` or `x3` (written later), accepted; its
-- result on `x1` (written earlier), refused, on `x2` (its own) or `x3`, accepted. An exchange's
-- result on `x4` (written later) is accepted, on `x2` (earlier) refused.
#guard accepted (.call (.load 3 (xa .X1) (xa .X9) .seqCst))
#guard accepted (.call (.load 3 (xa .X2) (xa .X9) .seqCst))
#guard accepted (.call (.load 3 (xa .X3) (xa .X9) .seqCst))
#guard msg (.call (.load 3 (xa .X9) (xa .X1) .seqCst)) == baseMsg .load
#guard accepted (.call (.load 3 (xa .X9) (xa .X2) .seqCst))
#guard accepted (.call (.load 3 (xa .X9) (xa .X3) .seqCst))
#guard accepted (.call (.exchange 3 (xa .X9) (xa .X10) (xa .X4) .seqCst))
#guard msg (.call (.exchange 3 (xa .X9) (xa .X10) (xa .X2) .seqCst)) == baseMsg .exchange
-- Its own destination, at the boundary of the single-instruction form: −4095 and 4095 are one
-- `sub` or `add` (accepted); −4096 and 4096 are `movz`/`movk` into the destination, then an
-- `add` reading the base (refused). A register written later is accepted at every displacement.
#guard [(4095 : Int), -4095, 0, 1, -1].all fun d => accepted (.call (.load 3 (xa .X1 d) (xa .X9) .seqCst))
#guard [(4096 : Int), -4096, 0x12345, -2 ^ 63].all fun d =>
  msg (.call (.load 3 (xa .X1 d) (xa .X9) .seqCst)) == baseMsg .load &&
  accepted (.call (.load 3 (xa .X2 d) (xa .X9) .seqCst))
#guard text (Block.setup (xa .X1 4096) .X1) ==
  ["movz x1, #4096, lsl #0", "add x1, x1, x1, uxtx #0"]
#guard text (Block.setup (xa .X1 4095) .X1) == ["add x1, x1, #4095"]
#guard text (Block.setup (xa .X1 (-4095)) .X1) == ["sub x1, x1, #4095"]

/-! ## Buffers below `sp`

AAPCS64 has no red zone: an `sp`-based buffer with a negative displacement is in the callee's
stack space. Every buffer of every operation, at `[sp, #-8]` for 24 bytes (and `[sp, #-1]` for
3), is refused; the clean twin at `[sp, #0]` is accepted. -/

def belowMsg (op : LibOp) : String :=
  s!"{op.symbol}: an sp-based buffer starts below sp, in the callee's stack space (AAPCS64 has no red zone)"
#guard ops.all fun op => (List.range (nbufs op)).all fun k =>
  accepted (.call (mk op 24 ((farBufs op).set k ⟨.SP, 0⟩))) &&
  msg (.call (mk op 24 ((farBufs op).set k ⟨.SP, -8⟩))) == belowMsg op &&
  msg (.call (mk op 3 ((farBufs op).set k ⟨.SP, -1⟩))) == belowMsg op
-- The review's case: a 24-byte load into `[sp, #-8]`.
#guard msg (.call (.load 24 (xa .X9) ⟨.SP, -8⟩ .seqCst)) == belowMsg .load
-- A register base below `sp` cannot be seen statically: `LibSpec.BuffersOk` is the premise.
#guard accepted (.call (.load 24 (xa .X9) (xa .X10 (-8)) .seqCst))

/-! ## The first reason wins -/

-- A request wrong in several ways is refused for the first, in the order of `LibSpec.reason?`.
#guard msg (.call (.load 0 (xa .X0) (xa .X0) .release)) == "__atomic_load: size 0 (no object)"
#guard msg (.call (.load 8 (xa .X0) (xa .X0) .release)) ==
  "__atomic_load: 8 bytes is an inline size (1, 2, 4, 8 or 16): use the inline block"
#guard msg (.call (.load 3 (xa .X0) (xa .X0) .release)) ==
  "__atomic_load: two operand buffers overlap (they must be disjoint)"
#guard msg (.call (.load 3 (xa .X0) (xa .X0 3) .release)) ==
  "__atomic_load: memory orders C11 does not allow for this operation"

/-! ## Clobbers and the checker -/

/-- Accepted calls of every operation, size class, base form and order. -/
def cases : List LibSpec :=
  ops.flatMap fun op =>
    [mk op 3 (sepBufs op 3), mk op 24 (sepBufs op 24), mk op (maxSize op) (farBufs op),
     mk op 17 ((farBufs op).set 0 ⟨.SP, 8⟩), mk op 5 ((farBufs op).map fun a => { a with
       disp := 0x123456789 }), mk op 3 ((farBufs op).map fun a => { a with disp := -5000 }),
     mk op 9 (farBufs op) .relaxed .relaxed]
#guard cases.length == 28

/-- Whether two register lists hold the same registers. -/
def sameRegs (a b : List XReg) : Bool := a.all b.contains && b.all a.contains

/-- The general-purpose registers the instructions of `c` write (`Frame.Writes.ofInstr`). -/
def written (c : Code) : List XReg :=
  (c.flatMap fun
    | .instr i => (Frame.Writes.ofInstr i).xregs
    | _ => []).eraseDups

-- The setup writes exactly its declared clobbers, the first `k` argument registers, and never
-- `sp`; the whole call passes `check` under every code model, with the entry point declared.
#guard cases.all fun sp => match libCall (.call sp) with
  | .ok c =>
    sameRegs c.setup.clobbers.xregs (written c.setup.prog) &&
    c.setup.clobbers.xregs == argRegs.take (nargs c.op) && !c.setup.clobbers.sp &&
    !c.setup.clobbers.nzcv &&
    (c.setup.prog.filterMap fun
      | .instr i => some (Frame.Writes.ofInstr i).sp
      | _ => none).all (!·) &&
    cms.all fun cm => ok (tgt cm) (prog c.items (more := [c.symbol]))
  | .error _ => false
-- The call is `CodeModel.call` for a name that is not nullable, under every code model.
#guard cases.all fun sp => match libCall (.call sp) with
  | .ok c => cms.all fun cm => text c.call == text (CodeModel.call cm false c.op.symbol ".Lskip")
  | .error _ => false
#guard match cases.map fun sp => libCall (.call sp) with
  | .ok c :: _ => c.symbol == { name := "__atomic_load", binding := .global, type := .function }
  | _ => false

/-! ## The buffers' premise is satisfiable

`LibSpec.BuffersOk` is not vacuous: a concrete state in which it holds, for an accepted
compare-exchange (the operation with three buffers). `sp` is `0x10000` (16-byte aligned), the
stack's limit is `0x8000`, so the inactive stack is `[0x8000, 0x10000)`; the callee's
reservation is the 4096 bytes below `sp`, inside it; and the three 24-byte buffers are at
`[sp]`, `[sp, #24]` and `[sp, #48]`, above it. Memory is the reservation and the buffers, one
contiguous span from `sp − 4096`, all of it untagged. The reservation is owned beside the
buffers' 72 bytes (`Owned.split`), which are the rest of memory `R`. -/

section NonVacuity
open Kraken.Stack

def nvSpec : LibSpec := .compareExchange 24 ⟨.SP, 0⟩ ⟨.SP, 24⟩ ⟨.SP, 48⟩ .seqCst .acquire
#guard accepted (.call nvSpec)

def nvSp : BitVec 64 := 0x10000

def nvState : MachineData :=
  { regs := { SP := 0x10000 },
    dmem := (List.replicate (4096 + 72) (0 : UInt8)).At (nvSp - BitVec.ofNat 64 4096) }

theorem nv_buffersOk : nvSpec.BuffersOk nvState 0x8000 4096 (Owned 72 nvSp) where
  untagged := by decide
  stackUntagged := by decide
  fits := by decide
  separate := by unfold SpanApart; decide
  stackApart := by unfold SpanApart; decide
  aligned := by decide
  reserved := by
    show (Reserve 4096 nvSp ⋆ Owned 72 nvSp) nvState.dmem
    have e : nvSp - BitVec.ofNat 64 4096 + BitVec.ofNat 64 4096 = nvSp := by decide
    rw [Reserve, ← congrArg (Owned 72) e, ← Owned.split 4096 72 _ (by decide)]
    exact ⟨_, List.length_replicate, rfl⟩

end NonVacuity

/-! ## The characterisation, on examples -/

example : ∀ c, libCall (.fetchOp .add 3 (xa .X9) (xa .X9 3) (xa .X9 6) .seqCst) ≠ .ok c :=
  libCall_fetchOp _ _ _ _ _ _
example : ∀ c, libCall (.call (.load 8 (xa .X9) (xa .X10) .seqCst)) ≠ .ok c :=
  libCall_inline rfl
example : ∀ c, libCall (.call (.load 24 (xa .X9) ⟨.SP, -8⟩ .seqCst)) ≠ .ok c :=
  libCall_belowSp rfl
example : ∀ c, libCall (.call (.compareExchange (2 ^ 63) (xa .X9) (xa .X10) (xa .X11) .seqCst
    .seqCst)) ≠ .ok c :=
  libCall_too_big (by decide)
example : ∀ c, libCall (.call (.load 3 (xa .X9) (xa .X9 (2 ^ 56)) .seqCst)) ≠ .ok c :=
  libCall_span (by decide)
example : ∃ c, libCall (.call (.load 3 (xa .X9) (xa .X9 3) .seqCst)) = .ok c :=
  (libCall_isOk_iff _).mpr ⟨_, rfl, by unfold LibSpec.Valid; decide⟩

end A64LibAtomicTests
