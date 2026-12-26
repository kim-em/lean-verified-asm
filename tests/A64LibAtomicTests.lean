/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Atomic.Lib
import AArch64Asm.Link.LibAtomic
import AArch64Asm.Atomic.Route
import A64LinkTests

/-!
# Unit tests of the AArch64 libatomic calls

`#guard`s and theorems, checked at build time (`lake build A64LibAtomicTests`), on
`AArch64Asm.Atomic.Lib` (milestone 20, step 20.19a), through the checked constructor `libCall`
alone, and on the call-boundary theorems of `AArch64Asm.Link.LibAtomic` (step 20.19b):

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
  every code model;
* that the buffers' premise `BuffersOk` is satisfiable, and a compare-exchange through
  libatomic end to end (`Link.cas_through`, then `Link.casRet_exists` at the entry it reaches),
  in a concrete layout with a direct binding and no veneer: 24 bytes in `nv_buffersOk`'s layout,
  never widened, so with no padding, once with equal and once with unequal inputs (the flag is
  `true` and the object gets the desired value, or `false` and the expected buffer gets the
  object's value), and from `nvState` itself;
* two 12-byte calls in a row (`cas_twice`), for every build whose compare-exchange widths are
  among 4, 8 and 16 (`CasWidths`, which `gcc14And15Widths` meets): the object widened where the
  widths parameter lets a compare-exchange widen to 16 bytes (a model fixture; neither measured
  build does), with the padding next to it, and an aligned desired
  buffer with no bytes around it; the second call's premises, padding and thread pointer
  included, met from the first call's return alone;
* the widths, per entry point and build (`Link.widenWidth`, `Link.gcc14And15Widths`), on examples;
* a 3-byte load through libatomic end to end (`load_end_to_end`, `Link.load_through` then
  `Link.loadRet_exists`), for every build whose load tries 4 bytes first (`LoadWidths`, which
  `gcc14And15Widths` meets): libatomic widens it to its aligned 4-byte word, so the padding is the
  one byte up to `obj + 4`, with UNKNOWN memory right after it, and every part of the contract's
  memory (the reservation, the buffers, the padding, the runtime's footprint and the caller's
  frame) is non-empty and disjoint from the others (`ld_parts`, through `Link.frame_parts`);
* the libatomic route (`Atomic.libRoute`, step 20.20a) with every premise met, for the 24-byte
  compare-exchange (`route_nv`).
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

/-! ## Compare-exchanges through libatomic, end to end

`Link.cas_through` and `Link.casRet_exists` instantiated together, from a state with `sp` as in
`nvState` (`0x10000`), the stack's limit `0x8000` and a 4096-byte reservation, through
`cf_cas`, for two compare-exchanges:

* **24 bytes, no padding** (`nvCall`, `nvSpec`, with `nv_buffersOk`'s layout): the buffers at
  `[sp]`, `[sp, #24]` and `[sp, #48]`. A call of 17 bytes or more takes libatomic's lock and
  copies exactly (`Link.widenWidth`), in every build, so the padding `pd` is empty
  (`PadOk.of_size`), and so are
  the runtime's footprint and `F` here: memory is exactly `nv_buffersOk`'s, the reservation
  and the 72 bytes of buffers. The unit is the call alone (`LibCall.unit [] 0xFE8 []`), laid out
  from `0x1000` at 4 bytes an instruction: six setup instructions, then the `bl` at `0x1018`, to
  `0x2000`. The flag is the one the inputs determine: `true` when the expected value equals the
  object (`cas_end_to_end_equal`), `false` when it does not (`cas_end_to_end_unequal`), and
  `cas_nvState` starts from `nvState` itself.
* **12 bytes, with padding, two calls in a row** (`twCall`, `twSpec`): the object at `[sp]`, the
  expected value at `[sp, #16]` and the desired value at `[sp, #32]`, for every build `CasWidths`
  allows. Where the widths parameter lets the compare-exchange widen to 16 bytes (a model fixture,
  not a measured build), the model widens the object to its aligned 16-byte word (`Link.widenWidth`:
  12 bytes fit in no aligned 4- or 8-byte word), and `[sp + 12, sp + 16)` is the padding `twPd`,
  next to the object. Where it does not (`gcc14And15Widths`), the call copies exactly, and `twPd` is
  the caller's bytes beside the object, framed exactly all the same. Only the object is widened: the
  desired buffer is aligned too, and memory ends with it, at `sp + 44`, with no bytes around it. The
  runtime's footprint is the 4 bytes at `sp + 28`, owned with any contents, and its thread pointer
  `nvState`'s `TPIDR_EL0`.
  The unit is two calls: the first sees it as `LibCall.unit [] 0xFE8 rest`, the second as
  `LibCall.unit pre 0xFCC []`, the same code (`twUnit2_eq`). In `cas_twice`, from every return
  of the first call, the second call's premises (`BuffersOk`, `LibReady`, `MemApart`) are met
  from the memory that return gives back, padding included, and its `sp` and `TPIDR_EL0`; the
  second call reaches its entry, can return, and every return is back after the second `bl`, at
  `0x1038`.

The link model binds every name directly to `0x2000` (`cfModel`), every site resolves there
(`Call26At`), and there is no veneer (`Veneer.refl`). There is no UNKNOWN byte. -/

/-- `BuffersOk` but for `reserved` depends on `sp` alone when every buffer is `sp`-based, so it
carries over to a state with the same `sp` and other memory. -/
theorem _root_.AArch64Asm.Atomic.LibSpec.BuffersOk.of_sp {sp : LibSpec} {s s' : MachineData}
    {lim A : Nat} {R R' : Mem 64 → Prop} (h : sp.BuffersOk s lim A R)
    (hb : ∀ a ∈ sp.addrs, a.base = .SP) (hsp : s'.regs.SP = s.regs.SP)
    (hm : s'.dmem =⋆ Kraken.Stack.Reserve A s'.regs.SP.toBitVec ⋆ R') :
    sp.BuffersOk s' lim A R' := by
  have hv : ∀ a ∈ sp.addrs, a.val s' = a.val s := fun a ha => by
    simp only [Addr.val, hb a ha, getRegOrSp64_sp, hsp]
  exact { untagged := fun a ha => hv a ha ▸ h.untagged a ha
          stackUntagged := by rw [hsp]; exact h.stackUntagged
          fits := by rw [hsp]; exact h.fits
          separate := h.separate.imp_of_mem fun ha hb' hab => by rw [hv _ ha, hv _ hb']; exact hab
          stackApart := fun a ha => by rw [hv a ha, hsp]; exact h.stackApart a ha
          aligned := by rw [hsp]; exact h.aligned
          reserved := hm }

section CasEndToEnd
open Kraken.Stack AArch64Asm.Link
open Std.ExtHashMap (emp)

local instance : Std.Associative (α := Mem 64 → Prop) (· ⋆ ·) := ⟨Std.ExtHashMap.sep_assoc⟩

-- The library build's widths (`LibRuntime.widths`): every fixture below holds for every build
-- it can, under a hypothesis on `ws` where it needs one.
variable {ws : LibOp → List Nat}

/-- Every name bound directly to the callee at `0x2000`. -/
def cfModel : LinkModel where
  pre _ := false
  localDef _ := some { addr := 0x2000 }
  sel _ := some { addr := 0x2000 }
  got _ := none
  plt _ := none

theorem own_zeros {n : Nat} {a : BitVec 64} (m : Mem 64)
    (h : Eq ((List.replicate n (0 : UInt8)).At a) m) : Owned n a m :=
  ⟨_, List.length_replicate, h⟩

/-- **One compare-exchange through libatomic**, for any call `c` on three `sp`-based buffers
(at `O`, `E` and `D` in every state whose `sp` is `nvState`'s) whose premise, but for memory,
holds in `nvState`: from a state with that `sp`, memory the reservation, the three buffers, the
padding `pd`, the runtime's private memory and `F`, and no byte both known and UNKNOWN, for any
place of the call in a unit (`pre`, `off`, `rest`) whose `bl` resolves to `0x2000`. -/
theorem cf_cas (c : LibCall) {n : Nat} {d0 d1 d2 : Int}
    (hc : c.spec = .compareExchange n ⟨.SP, d0⟩ ⟨.SP, d1⟩ ⟨.SP, d2⟩ .seqCst .acquire)
    {O E D : BitVec 64} (hO : (⟨.SP, d0⟩ : Addr).val nvState = O)
    (hE : (⟨.SP, d1⟩ : Addr).val nvState = E) (hD : (⟨.SP, d2⟩ : Addr).val nvState = D)
    {cur ex de : List UInt8} (h1 : cur.length = n) (h2 : ex.length = n) (h3 : de.length = n)
    (rt : LibRuntime) (pd : Mem 64) (F : Mem 64 → Prop) {R0 : Mem 64 → Prop}
    (tmpl : c.spec.BuffersOk nvState 0x8000 4096 R0)
    (hrd : LibReady rt .compareExchange 4096 O [E, D] n pd nvState)
    (pre rest : Code) (off : Int64) [l : Kraken.WellFormedLayout (c.unit pre off rest)]
    (h4 : A64Layout (c.unit pre off rest)) (T : Kraken.Label → Int → Int → Option Int)
    (hsite : cfModel.Call26At (fun _ => false) T
      ((c.unit pre off rest).toExecutable.addrOf (pre ++ setupProg c.args).length)
      c.op.symbol off)
    (hP : (c.unit pre off rest).toExecutable.addrOf (pre ++ setupProg c.args).length + off =
      0x2000)
    (s : MachineData) (hsp : s.regs.SP = nvState.regs.SP)
    (htp : s.tpidrEL0 = nvState.tpidrEL0)
    (hm : s.dmem =⋆ Reserve 4096 nvSp ⋆
      (Eq (cur.At O) ⋆ Eq (ex.At E) ⋆ Eq (de.At D) ⋆ (Eq pd ⋆ (rt.state ⋆ F))))
    (hap : MemApart s) :
    let U := c.unit pre off rest
    let ra := U.toExecutable.addrOf (pre ++ setupProg c.args).length + 4
    Eventually (step1 (Executable.withResolver U.toExecutable cfModel.resolver))
      (fun st => (∃ t', CasRet rt pd 4096 cur ex de F ra st t') ∧
        ∀ t', CasRet rt pd 4096 cur ex de F ra st t' →
          ∃ ok, RetFlag t'.data ok ∧
            LibBack 4096 (CasBytes O E D cur ex de (Eq pd ⋆ (rt.state ⋆ F)) ok)
              (U.toExecutable.addrOf ((pre ++ setupProg c.args).length + 1)) s t')
      ⟨s, U.toExecutable.addrOf pre.length⟩ := by
  intro U ra
  have hv : ∀ d : Int, (⟨.SP, d⟩ : Addr).val s = (⟨.SP, d⟩ : Addr).val nvState := fun d => by
    simp only [Addr.val, getRegOrSp64_sp, hsp]
  have hb : c.spec.BuffersOk s 0x8000 4096
      (Eq (cur.At O) ⋆ Eq (ex.At E) ⋆ Eq (de.At D) ⋆ (Eq pd ⋆ (rt.state ⋆ F))) :=
    tmpl.of_sp (by rw [hc]; simp [LibSpec.addrs]) hsp (by rw [hsp]; exact hm)
  have h := cas_through c pre rest off h4 (fun _ => false) rfl (M := cfModel) (a := 0x2000)
    rfl (by decide) T hsite rt pd (lim := 0x8000) n ⟨.SP, d0⟩ ⟨.SP, d1⟩ ⟨.SP, d2⟩ .seqCst
    .acquire hc cur ex de h1 h2 h3 F s
    (by rw [hv, hv, hv, hO, hE, hD]; exact hb)
    (by rw [hv, hv, hv, hO, hE, hD]; exact hrd.of_tpidr htp) hap
    (by rw [hP]; exact Veneer.refl _ _ _)
  dsimp only at h
  refine eventually_weaken _ _ _ _ (fun st hst => ?_) h
  obtain ⟨he, _, hrd', hback⟩ := hst
  rw [hv, hv, hv, hO, hE, hD] at hback
  exact ⟨casRet_exists (c := c) (s := s) hc h1 h2 h3 he hrd', hback⟩

/-! ### 24 bytes: no padding -/

def nvCall : LibCall := { spec := nvSpec, ok := by decide, orders := rfl, shape := rfl }

abbrev nvUnit : Code := nvCall.unit [] 0xFE8 []

@[instance_reducible]
def nvLayout : Kraken.WellFormedLayout nvUnit where
  start := 0x1000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

attribute [local instance] nvLayout

-- The setup is six instructions; the `bl` is the seventh, and last.
#guard (setupProg nvCall.args).length == 6 && nvUnit.length == 7

theorem nvUnit_a64 : A64Layout nvUnit :=
  ⟨fun _ _ _ => rfl, fun j _ hj => by
    have hlt : j < 7 := (List.getElem?_eq_some_iff.mp hj).1
    rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> first | decide +kernel | omega⟩

theorem nv_site : cfModel.Call26At (fun _ => false) (fun _ _ _ => some 0x2000)
    (nvUnit.toExecutable.addrOf ([] ++ setupProg nvCall.args).length) nvCall.op.symbol 0xFE8 := by
  refine ⟨0x2000, ?_, by decide, by decide⟩
  simp [LinkModel.relocSym, Encode.RelocKind.veneered, Encode.RelocKind.targetClass]

/-- The runtime, with its private memory elsewhere (none of it in this state), for any build's
widths `ws`. -/
def nvRt (ws : LibOp → List Nat) : LibRuntime :=
  { stack := 4096, state := emp, tp := 0, widths := ws }

/-- Memory: `nv_buffersOk`'s, the reservation, then the object `cur`, the expected value `ex`
and the desired value `de`. -/
def nvMem (cur ex de : List UInt8) : Mem 64 :=
  (List.replicate 4096 0 ++ cur ++ ex ++ de).At (nvSp - BitVec.ofNat 64 4096)

def nvSt (cur ex de : List UInt8) : MachineData := { nvState with dmem := nvMem cur ex de }

/-- With zero buffers, the state is `nvState`. -/
theorem nvSt_zero : nvSt (List.replicate 24 0) (List.replicate 24 0) (List.replicate 24 0) =
    nvState := by
  simp only [nvSt, nvMem, nvState, List.replicate_append_replicate]

/-- No padding: a 24-byte call is never widened, in any build. -/
theorem nv_ready :
    LibReady (nvRt ws) .compareExchange 4096 nvSp [nvSp + 24, nvSp + 48] 24 ∅ nvState :=
  ⟨Nat.le_refl _, PadOk.of_size ∅ (by decide), rfl⟩

section
variable {cur ex de : List UInt8} (h1 : cur.length = 24) (h2 : ex.length = 24)
  (h3 : de.length = 24)
include h1 h2 h3

theorem nvMem_sep : nvMem cur ex de =⋆ Reserve 4096 nvSp ⋆
    (Eq (cur.At nvSp) ⋆ Eq (ex.At (nvSp + 24)) ⋆ Eq (de.At (nvSp + 48)) ⋆
      (Eq ∅ ⋆ ((nvRt ws).state ⋆ emp))) := by
  have h : Eq ((List.replicate 4096 0 ++ cur ++ ex ++ de).At (nvSp - BitVec.ofNat 64 4096))
      (nvMem cur ex de) := rfl
  rw [Mem.At_append_sep _ _ _
      (by simp only [List.length_append, List.length_replicate, h1, h2, h3]; omega),
    Mem.At_append_sep _ _ _
      (by simp only [List.length_append, List.length_replicate, h1, h2]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_replicate, h1]; omega)] at h
  simp only [List.length_append, List.length_replicate, h1, h2] at h
  rw [show nvSp - BitVec.ofNat 64 4096 + BitVec.ofNat 64 4096 = nvSp by decide,
    show nvSp - BitVec.ofNat 64 4096 + BitVec.ofNat 64 (4096 + 24) = nvSp + 24 by decide,
    show nvSp - BitVec.ofNat 64 4096 + BitVec.ofNat 64 (4096 + 24 + 24) = nvSp + 48 by
      decide] at h
  have he : (Eq (∅ : Mem 64) ⋆ ((nvRt ws).state ⋆ emp)) = emp := by
    rw [show Eq (∅ : Mem 64) = emp from funext fun _ => propext eq_comm]
    simp only [nvRt, Std.ExtHashMap.sep_emp]
  rw [he, Std.ExtHashMap.sep_emp]
  have e : Reserve 4096 nvSp ⋆ (Eq (cur.At nvSp) ⋆ Eq (ex.At (nvSp + 24)) ⋆
      Eq (de.At (nvSp + 48))) =
      Reserve 4096 nvSp ⋆ Eq (cur.At nvSp) ⋆ Eq (ex.At (nvSp + 24)) ⋆ Eq (de.At (nvSp + 48)) := by
    ac_rfl
  rw [e]
  exact Std.ExtHashMap.sep_mono (fun _ hx => Std.ExtHashMap.sep_mono (fun _ hx =>
    Std.ExtHashMap.sep_mono (fun _ hx => own_zeros _ hx) (fun _ hx => hx) hx)
    (fun _ hx => hx) hx) (fun _ hx => hx) h

/-- **The 24-byte compare-exchange, end to end**: from the state before the setup, at `0x1000`,
the call reaches an entry at `0x2000` from which some return meets `CasRet`, with no padding,
and every such return is back at `0x101c` with the flag `ex = cur` and the outcome
`CasBytes`. -/
theorem cas_end_to_end :
    Eventually (step1 (Executable.withResolver nvUnit.toExecutable cfModel.resolver))
      (fun st => (∃ t', CasRet (nvRt ws) ∅ 4096 cur ex de emp 0x101c st t') ∧
        ∀ t', CasRet (nvRt ws) ∅ 4096 cur ex de emp 0x101c st t' →
          RetFlag t'.data (decide (ex = cur)) ∧
          LibBack 4096 (CasBytes nvSp (nvSp + 24) (nvSp + 48) cur ex de
            (Eq ∅ ⋆ ((nvRt ws).state ⋆ emp)) (decide (ex = cur))) 0x101c (nvSt cur ex de) t')
      ⟨nvSt cur ex de, 0x1000⟩ := by
  refine eventually_weaken _ _ _ _ ?_
    (cf_cas nvCall rfl rfl rfl rfl h1 h2 h3 (nvRt ws) ∅ emp nv_buffersOk nv_ready [] [] 0xFE8
      nvUnit_a64 _ nv_site (by decide) (nvSt cur ex de) rfl rfl (nvMem_sep h1 h2 h3)
      (memApart_of_isEmpty rfl))
  rintro st ⟨hx, hall⟩
  refine ⟨hx, fun t' hr => ?_⟩
  obtain ⟨ok, hok, hb⟩ := hall t' hr
  have : ok = decide (ex = cur) := by
    obtain ⟨_, _, _, _, _, hy⟩ := hb.2.2.1
    unfold CasBytes at hy
    by_cases hq : ex = cur
    · rw [ite_eq_left hq] at hy; simp [hq, hy.1]
    · rw [ite_eq_right hq] at hy; simp [hq, hy.1]
  subst this
  exact ⟨hok, hb⟩

end

/-- **The libatomic route's premises, met** (`Atomic.libRoute` at `nvCall`): the named memory
(`LibSpec.Before`), readiness and lengths of the 24-byte compare-exchange hold of `nvSt`, so the
route reaches an entry at `0x2000` where the named callee contract (`LibSpec.Callee`, here
`CasRet`) can be met, and every return meeting it has the named outcome (`LibSpec.After`). -/
theorem route_nv {cur ex de : List UInt8} (h1 : cur.length = 24) (h2 : ex.length = 24)
    (h3 : de.length = 24) :
    let g : nvCall.spec.Ghost := (cur, ex, de, emp)
    Eventually (step1 (Executable.withResolver nvUnit.toExecutable cfModel.resolver))
      (fun st => st.pc = 0x2000 ∧ (∃ t', nvCall.spec.Callee (nvRt ws) ∅ 4096 g 0x101c st t') ∧
        ∀ t', nvCall.spec.Callee (nvRt ws) ∅ 4096 g 0x101c st t' →
          nvCall.spec.After (nvRt ws) ∅ 4096 g (nvSt cur ex de) 0x101c t')
      ⟨nvSt cur ex de, 0x1000⟩ := by
  intro g
  have hb : nvCall.spec.BuffersOk (nvSt cur ex de) 0x8000 4096
      (nvCall.spec.Before (nvRt ws) ∅ g (nvSt cur ex de)) :=
    nv_buffersOk.of_sp (by simp [nvSpec, LibSpec.addrs]) rfl (nvMem_sep h1 h2 h3)
  have h := Atomic.libRoute nvCall [] [] 0xFE8 nvUnit_a64 (fun _ => false) rfl (M := cfModel)
    (a := 0x2000) rfl (by decide) _ nv_site (nvRt ws) ∅ (lim := 0x8000) g ⟨h1, h2, h3⟩
    (nvSt cur ex de) hb (nv_ready.of_tpidr rfl) (memApart_of_isEmpty rfl)
    (by
      have hP : (nvCall.unit [] 0xFE8 []).toExecutable.addrOf
          ([] ++ setupProg nvCall.args).length + 0xFE8 = (0x2000 : Int64) := by decide
      exact Eq.subst (motive := fun x => Veneer _ x _ _) hP.symm (Veneer.refl _ _ _))
  exact eventually_weaken _ _ _ _ (fun _ hst => ⟨hst.1.1, hst.2⟩) h

/-- From `nvState` itself, the state `nv_buffersOk` is about (all buffers zero, so equal). -/
theorem cas_nvState :
    Eventually (step1 (Executable.withResolver nvUnit.toExecutable cfModel.resolver))
      (fun st => ∃ t', CasRet (nvRt ws) ∅ 4096 (List.replicate 24 0) (List.replicate 24 0)
        (List.replicate 24 0) emp 0x101c st t')
      ⟨nvState, 0x1000⟩ := by
  have h := cas_end_to_end (ws := ws) (cur := List.replicate 24 0) (ex := List.replicate 24 0)
    (de := List.replicate 24 0) List.length_replicate List.length_replicate List.length_replicate
  rw [nvSt_zero] at h
  exact eventually_weaken _ _ _ _ (fun _ hst => hst.1) h

/-- Equal inputs: the flag is `true`, and the object gets the desired value. -/
theorem cas_end_to_end_equal :
    let cur := List.replicate 24 (7 : UInt8)
    let de := List.replicate 24 9
    Eventually (step1 (Executable.withResolver nvUnit.toExecutable cfModel.resolver))
      (fun st => (∃ t', CasRet (nvRt ws) ∅ 4096 cur cur de emp 0x101c st t') ∧
        ∀ t', CasRet (nvRt ws) ∅ 4096 cur cur de emp 0x101c st t' → RetFlag t'.data true ∧
          (t'.data.dmem =⋆ Reserve 4096 nvSp ⋆ (Eq (de.At nvSp) ⋆ Eq (cur.At (nvSp + 24)) ⋆
            Eq (de.At (nvSp + 48)) ⋆ (Eq ∅ ⋆ ((nvRt ws).state ⋆ emp)))))
      ⟨nvSt cur cur de, 0x1000⟩ := by
  intro cur de
  refine eventually_weaken _ _ _ _ (fun st ⟨hx, hall⟩ => ⟨hx, fun t' hr => ?_⟩)
    (cas_end_to_end (cur := cur) (ex := cur) (de := de) rfl rfl rfl)
  obtain ⟨hok, hb⟩ := hall t' hr
  simp only [decide_true] at hok hb
  refine ⟨hok, ?_⟩
  obtain ⟨x, y, hu, hd, hx', hy⟩ := hb.2.2.1
  unfold CasBytes at hy
  rw [ite_eq_left rfl] at hy
  exact ⟨x, y, hu, hd, hx', hy.2⟩

/-- Unequal inputs: the flag is `false`, and the expected buffer gets the object's value. -/
theorem cas_end_to_end_unequal :
    let cur := List.replicate 24 (7 : UInt8)
    let ex := List.replicate 24 8
    let de := List.replicate 24 9
    Eventually (step1 (Executable.withResolver nvUnit.toExecutable cfModel.resolver))
      (fun st => (∃ t', CasRet (nvRt ws) ∅ 4096 cur ex de emp 0x101c st t') ∧
        ∀ t', CasRet (nvRt ws) ∅ 4096 cur ex de emp 0x101c st t' → RetFlag t'.data false ∧
          (t'.data.dmem =⋆ Reserve 4096 nvSp ⋆ (Eq (cur.At nvSp) ⋆ Eq (cur.At (nvSp + 24)) ⋆
            Eq (de.At (nvSp + 48)) ⋆ (Eq ∅ ⋆ ((nvRt ws).state ⋆ emp)))))
      ⟨nvSt cur ex de, 0x1000⟩ := by
  intro cur ex de
  have hne : ex ≠ cur := by decide
  refine eventually_weaken _ _ _ _ (fun st ⟨hx, hall⟩ => ⟨hx, fun t' hr => ?_⟩)
    (cas_end_to_end (cur := cur) (ex := ex) (de := de) rfl rfl rfl)
  obtain ⟨hok, hb⟩ := hall t' hr
  simp only [hne, decide_false] at hok hb
  refine ⟨hok, ?_⟩
  obtain ⟨x, y, hu, hd, hx', hy⟩ := hb.2.2.1
  unfold CasBytes at hy
  rw [ite_eq_right hne] at hy
  exact ⟨x, y, hu, hd, hx', hy.2⟩

/-! ### 12 bytes, with padding: two calls in a row -/

def twSpec : LibSpec := .compareExchange 12 ⟨.SP, 0⟩ ⟨.SP, 16⟩ ⟨.SP, 32⟩ .seqCst .acquire
#guard accepted (.call twSpec)

-- A widths parameter whose compare-exchange may widen to 16 bytes (a model fixture; neither
-- measured build has it) widens the object, at `sp`. The desired buffer, at `sp + 32`, is as
-- aligned, but only the object is ever widened, so it needs no bytes around it.
-- `gcc14And15Widths` never widens a compare-exchange to 16 bytes (an exact aligned 16-byte one is
-- lock-free, but this object has 12), so the call copies the object exactly.
#guard widenWidth [4, 8, 16] nvSp 12 == some 16 && widenWidth [4, 8, 16] (nvSp + 32) 12 == some 16
#guard widenWidth (gcc14And15Widths .compareExchange) nvSp 12 == none

/-- The widths parameters the 12-byte fixture holds for: the compare-exchange's widths are among 4,
8 and 16. The measured `gcc14And15Widths` (4 and 8) is one; 16 is a model fixture, a width neither
measured build widens a compare-exchange to. -/
def CasWidths (ws : LibOp → List Nat) : Prop := ∀ N ∈ ws .compareExchange, N = 4 ∨ N = 8 ∨ N = 16

example : CasWidths gcc14And15Widths := by unfold CasWidths gcc14And15Widths; decide
example : CasWidths fun _ => [4, 8, 16] := by unfold CasWidths; decide

theorem tw_buffersOk : twSpec.BuffersOk nvState 0x8000 4096 (Owned 72 nvSp) where
  untagged := by decide
  stackUntagged := by decide
  fits := by decide
  separate := by unfold SpanApart; decide
  stackApart := by unfold SpanApart; decide
  aligned := by decide
  reserved := nv_buffersOk.reserved

def twCall : LibCall := { spec := twSpec, ok := by decide, orders := rfl, shape := rfl }

/-- The second call, after the first. -/
abbrev twRest : Code := setupProg twCall.args ++ (Seq.blRel 0xFCC ++ [])

/-- The two calls, as the first call's unit. -/
abbrev twUnit : Code := twCall.unit [] 0xFE8 twRest

/-- The first call, before the second. -/
abbrev twPre2 : Code := ([] ++ setupProg twCall.args) ++ Seq.blRel 0xFE8

/-- The two calls, as the second call's unit. -/
abbrev twUnit2 : Code := twCall.unit twPre2 0xFCC []

theorem twUnit2_eq : twUnit2 = twUnit := by simp only [List.append_assoc]

@[instance_reducible]
def twLayout : Kraken.WellFormedLayout twUnit where
  start := 0x1000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

attribute [local instance] twLayout

/-- The same layout, for the second call's view of the same code. -/
@[instance_reducible]
def twLayout2 : Kraken.WellFormedLayout twUnit2 where
  start := 0x1000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

-- Each setup is six instructions; the `bl`s are the seventh and the fourteenth, and last.
#guard (setupProg twCall.args).length == 6 && twUnit.length == 14

theorem twUnit_a64 : A64Layout twUnit :=
  ⟨fun _ _ _ => rfl, fun j _ hj => by
    have hlt : j < 14 := (List.getElem?_eq_some_iff.mp hj).1
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;>
      first | decide +kernel | omega⟩

theorem twUnit2_a64 : @A64Layout twUnit2 twLayout2.toLayout :=
  ⟨fun _ _ _ => rfl, fun j _ hj => by
    have hlt : j < 14 := (List.getElem?_eq_some_iff.mp hj).1
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;>
      first | decide +kernel | omega⟩

theorem tw_site1 : cfModel.Call26At (fun _ => false) (fun _ _ _ => some 0x2000)
    (twUnit.toExecutable.addrOf ([] ++ setupProg twCall.args).length) twCall.op.symbol 0xFE8 := by
  refine ⟨0x2000, ?_, by decide, by decide⟩
  simp [LinkModel.relocSym, Encode.RelocKind.veneered, Encode.RelocKind.targetClass]

theorem tw_site2 : cfModel.Call26At (fun _ => false) (fun _ _ _ => some 0x2000)
    ((List.toExecutable (l := twLayout2.toLayout) twUnit2).addrOf
      (twPre2 ++ setupProg twCall.args).length) twCall.op.symbol 0xFCC := by
  refine ⟨0x2000, ?_, by decide, by decide⟩
  simp [LinkModel.relocSym, Encode.RelocKind.veneered, Encode.RelocKind.targetClass]

/-- The runtime's footprint: the 4 bytes at `sp + 28` (a lock word, say), owned, with any
contents. -/
abbrev twSt : Mem 64 → Prop := Owned 4 (nvSp + 28)

/-- The runtime: 4096 bytes of stack, its footprint `twSt`, the thread pointer `nvState`'s, and
the build's widths `ws`. -/
def twRt (ws : LibOp → List Nat) : LibRuntime :=
  { stack := 4096, state := twSt, tp := 0, widths := ws }

/-- The padding: the 4 bytes at `sp + 12`, between the object's end and the end of its aligned
16-byte word, which the widened access reads and writes back where the widths parameter widens it (a
model fixture). Where it does not (`gcc14And15Widths`, the measured widths), they are the caller's
bytes beside the object, framed and returned exactly all the same. -/
def twPd : Mem 64 := (List.replicate 4 0).At (nvSp + 12)

/-- The frame after the buffers; the caller's other memory `F` is empty. -/
abbrev twG : Mem 64 → Prop := Eq twPd ⋆ (twSt ⋆ emp)

/-- Memory: the reservation, the object `cur`, the padding, the expected value `ex`, the
runtime's 4 bytes, and the desired value `de` at `sp + 32`, aligned, with nothing after it. -/
def twMem (cur ex de : List UInt8) : Mem 64 :=
  (List.replicate 4096 0 ++ cur ++ List.replicate 4 0 ++ ex ++ List.replicate 4 0 ++ de).At
    (nvSp - BitVec.ofNat 64 4096)

def twState (cur ex de : List UInt8) : MachineData := { nvState with dmem := twMem cur ex de }

/-- The object's footprint is within the object and the padding, in every build `CasWidths`
allows: the aligned 16-byte word if the build widens it, the object alone if not. -/
theorem tw_ready (hw : CasWidths ws) :
    LibReady (twRt ws) .compareExchange 4096 nvSp [nvSp + 16, nvSp + 32] 12 twPd nvState := by
  refine ⟨Nat.le_refl _, fun k hk => ?_, rfl⟩
  change WideSpan (ws .compareExchange) nvSp 12 k at hk
  have hk' : 0x10000 ≤ k.toNat ∧ k.toNat < 0x10010 := by
    unfold WideSpan at hk
    split at hk
    · rename_i N hN
      unfold widenWidth at hN
      split at hN
      · cases hN
      have hp := List.find?_some hN
      rcases hw N (List.mem_of_find?_eq_some hN) with rfl | rfl | rfl <;>
        simp [nvSp] at hp hk ⊢ <;> omega
    · simp [nvSp] at hk; omega
  by_cases ha : k.toNat < 0x1000c
  · refine .inl ?_
    rw [BitVec.toNat_sub]; simp [nvSp]; omega
  refine .inr (.inr ?_)
  rw [twPd, mem_At_iff]
  refine ⟨k.toNat - 0x1000c, by simp; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (nvSp + 12).toNat = 0x1000c by decide]
  omega

theorem twMem_sep {cur ex de : List UInt8} (h1 : cur.length = 12) (h2 : ex.length = 12)
    (h3 : de.length = 12) : twMem cur ex de =⋆ Reserve 4096 nvSp ⋆
    (Eq (cur.At nvSp) ⋆ Eq (ex.At (nvSp + 16)) ⋆ Eq (de.At (nvSp + 32)) ⋆ twG) := by
  have h : Eq ((List.replicate 4096 0 ++ cur ++ List.replicate 4 0 ++ ex ++ List.replicate 4 0 ++
      de).At (nvSp - BitVec.ofNat 64 4096)) (twMem cur ex de) := rfl
  rw [Mem.At_append_sep _ _ _
      (by simp only [List.length_append, List.length_replicate, h1, h2, h3]; omega),
    Mem.At_append_sep _ _ _
      (by simp only [List.length_append, List.length_replicate, h1, h2]; omega),
    Mem.At_append_sep _ _ _
      (by simp only [List.length_append, List.length_replicate, h1, h2]; omega),
    Mem.At_append_sep _ _ _
      (by simp only [List.length_append, List.length_replicate, h1]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_replicate, h1]; omega)] at h
  simp only [List.length_append, List.length_replicate, h1, h2] at h
  rw [show nvSp - BitVec.ofNat 64 4096 + BitVec.ofNat 64 4096 = nvSp by decide,
    show nvSp - BitVec.ofNat 64 4096 + BitVec.ofNat 64 (4096 + 12) = nvSp + 12 by decide,
    show nvSp - BitVec.ofNat 64 4096 + BitVec.ofNat 64 (4096 + 12 + 4) = nvSp + 16 by decide,
    show nvSp - BitVec.ofNat 64 4096 + BitVec.ofNat 64 (4096 + 12 + 4 + 12) = nvSp + 28 by
      decide,
    show nvSp - BitVec.ofNat 64 4096 + BitVec.ofNat 64 (4096 + 12 + 4 + 12 + 4) = nvSp + 32 by
      decide] at h
  show _ =⋆ Reserve 4096 nvSp ⋆ (Eq (cur.At nvSp) ⋆ Eq (ex.At (nvSp + 16)) ⋆
      Eq (de.At (nvSp + 32)) ⋆ (Eq twPd ⋆ (twSt ⋆ emp)))
  rw [Std.ExtHashMap.sep_emp]
  have e : Reserve 4096 nvSp ⋆ (Eq (cur.At nvSp) ⋆ Eq (ex.At (nvSp + 16)) ⋆
      Eq (de.At (nvSp + 32)) ⋆ (Eq twPd ⋆ twSt)) =
      Reserve 4096 nvSp ⋆ Eq (cur.At nvSp) ⋆ Eq twPd ⋆ Eq (ex.At (nvSp + 16)) ⋆ twSt ⋆
        Eq (de.At (nvSp + 32)) := by ac_rfl
  rw [e]
  open Std.ExtHashMap in
  exact sep_mono (fun _ hx => sep_mono (fun _ hx => sep_mono (fun _ hx => sep_mono
    (fun _ hx => sep_mono (fun _ hx => own_zeros _ hx) (fun _ hx => hx) hx) (fun _ hx => hx) hx)
    (fun _ hx => hx) hx) (fun _ hx => own_zeros _ hx) hx) (fun _ hx => hx) h

/-- **Two compare-exchanges in a row.** Every return of the first call meeting its contract is
back at `0x101c` (`LibBack`), and from there, with only what that return gives (the
reservation, the buffers as `CasBytes` leaves them, the padding `twPd` next to the object
unchanged, the runtime's footprint holding again, with whatever bytes the runtime left there;
`sp` and `TPIDR_EL0` unchanged; `MemApart`), the second call
reaches its entry, a return meeting its contract exists, and every such return is back at
`0x1038`, after the second `bl`. -/
theorem cas_twice (hw : CasWidths ws) {cur ex de : List UInt8} (h1 : cur.length = 12)
    (h2 : ex.length = 12)
    (h3 : de.length = 12) :
    Eventually (step1 (Executable.withResolver twUnit.toExecutable cfModel.resolver))
      (fun st => ∀ t', CasRet (twRt ws) twPd 4096 cur ex de emp 0x101c st t' →
        ∃ cur2 ex2 : List UInt8,
          Eventually (step1 (Executable.withResolver twUnit.toExecutable cfModel.resolver))
            (fun st2 => (∃ t'', CasRet (twRt ws) twPd 4096 cur2 ex2 de emp 0x1038 st2 t'') ∧
              ∀ t'', CasRet (twRt ws) twPd 4096 cur2 ex2 de emp 0x1038 st2 t'' →
                ∃ ok, RetFlag t''.data ok ∧
                  LibBack 4096 (CasBytes nvSp (nvSp + 16) (nvSp + 32) cur2 ex2 de twG ok)
                    0x1038 t'.data t'')
            t')
      ⟨twState cur ex de, 0x1000⟩ := by
  refine eventually_weaken _ _ _ _ (fun st ⟨_, hall⟩ t' hr => ?_)
    (cf_cas twCall rfl rfl rfl rfl h1 h2 h3 (twRt ws) twPd emp tw_buffersOk (tw_ready hw) []
      twRest 0xFE8 twUnit_a64 _ tw_site1 (by decide) (twState cur ex de) rfl rfl (twMem_sep h1 h2 h3)
      (memApart_of_isEmpty rfl))
  obtain ⟨_, _, hb⟩ := hall t' hr
  obtain ⟨hpc, hag, hmem, hap⟩ := hb
  -- What the first return gives the second call.
  obtain ⟨cur2, ex2, hl1, hl2, hm⟩ : ∃ cur2 ex2 : List UInt8, cur2.length = 12 ∧
      ex2.length = 12 ∧ (t'.data.dmem =⋆ Reserve 4096 nvSp ⋆
        (Eq (cur2.At nvSp) ⋆ Eq (ex2.At (nvSp + 16)) ⋆ Eq (de.At (nvSp + 32)) ⋆ twG)) := by
    obtain ⟨x, y, hu, hd, hx, hy⟩ := hmem
    unfold CasBytes at hy
    by_cases hq : ex = cur
    · rw [ite_eq_left hq] at hy; exact ⟨de, ex, h3, h2, x, y, hu, hd, hx, hy.2⟩
    · rw [ite_eq_right hq] at hy; exact ⟨cur, cur, h1, h1, x, y, hu, hd, hx, hy.2⟩
  have hsp : t'.data.regs.SP = nvState.regs.SP := hag.2.1 rfl
  have htp : t'.data.tpidrEL0 = nvState.tpidrEL0 := hag.2.2.2.2.2.2
  refine ⟨cur2, ex2, ?_⟩
  obtain ⟨d, pc⟩ := t'
  simp only at hpc hsp htp hm hap ⊢
  subst hpc
  exact cf_cas twCall rfl rfl rfl rfl hl1 hl2 h3 (twRt ws) twPd emp tw_buffersOk (tw_ready hw)
    twPre2 [] 0xFCC (l := twLayout2) twUnit2_a64 _ tw_site2 (by decide) d hsp htp hm hap

/-! ### A 3-byte load: every part of the frame non-empty, UNKNOWN memory after the padding

`ldCall` loads the 3 bytes at `[sp]` into `[sp, #8]`, in every build whose load tries 4 bytes
first (`LoadWidths`; `gcc14And15Widths` does). libatomic serves it with the aligned 4-byte
word at `sp` (`widenWidth [4, 8, 16] nvSp 3 = some 4`), so the padding `ldPd` is exactly the
one byte at `sp + 3`, up to `obj + 4`. The 4 bytes right after it, at `sp + 4`, are UNKNOWN: in
`unknownMem` and not in the known memory, so `MemApart` holds. Every part of the contract's
memory is non-empty: the 4096-byte reservation, the object and the result buffer, the padding,
the runtime's footprint (the byte at `sp + 11`) and the caller's frame `ldF` (the 4 bytes at
`sp + 12`), and `Link.frame_parts` makes them pairwise disjoint. `load_end_to_end` takes the call
to its entry, a return meeting `LoadRet` exists, and every such return is back after the `bl`
with the result buffer holding the object's bytes, the padding and `ldF` as they were, the
runtime's byte owned again (its value is the runtime's to change), and the UNKNOWN bytes
unchanged. -/

def ldSpec : LibSpec := .load 3 ⟨.SP, 0⟩ ⟨.SP, 8⟩ .acquire
#guard accepted (.call ldSpec)

-- The aligned 4-byte word at a multiple of 4; the 8-byte word when the 3 bytes cross a 4-byte
-- boundary but not an 8-byte one; the 16-byte word when they cross that too.
#guard widenWidth [4, 8, 16] nvSp 3 == some 4 && widenWidth [4, 8, 16] (nvSp + 2) 3 == some 8 &&
  widenWidth [4, 8, 16] (nvSp + 6) 3 == some 16 && widenWidth [4, 8, 16] (nvSp + 15) 3 == none
-- A model fixture, not a measured build: with the widths `[8, 16]` the model widens the same
-- load to 8 bytes, over the UNKNOWN bytes.
#guard widenWidth [8, 16] nvSp 3 == some 8

/-- The builds the 3-byte load fixture holds for: the load tries 4 bytes first, as
`gcc14And15Widths` does. -/
def LoadWidths (ws : LibOp → List Nat) : Prop := ∃ r, ws .load = 4 :: r

example : LoadWidths gcc14And15Widths := ⟨_, rfl⟩

/-- The widened word ends at `obj + 4`: the 16-byte rule of the aligned block would have reached
the UNKNOWN bytes at `sp + 4`. -/
example : ¬ WideSpan [4, 8, 16] nvSp 3 (nvSp + 4) := by simp [WideSpan, widenWidth, nvSp]

theorem ld_buffersOk : ldSpec.BuffersOk nvState 0x8000 4096 (Owned 72 nvSp) where
  untagged := by decide
  stackUntagged := by decide
  fits := by decide
  separate := by unfold SpanApart; decide
  stackApart := by unfold SpanApart; decide
  aligned := by decide
  reserved := nv_buffersOk.reserved

def ldCall : LibCall := { spec := ldSpec, ok := by decide, orders := rfl, shape := rfl }

abbrev ldUnit : Code := ldCall.unit [] 0xFF0 []

@[instance_reducible]
def ldLayout : Kraken.WellFormedLayout ldUnit where
  start := 0x1000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

attribute [local instance] ldLayout

-- The setup is four instructions; the `bl` is the fifth, and last, at `0x1010`.
#guard (setupProg ldCall.args).length == 4 && ldUnit.length == 5

theorem ldUnit_a64 : A64Layout ldUnit :=
  ⟨fun _ _ _ => rfl, fun j _ hj => by
    have hlt : j < 5 := (List.getElem?_eq_some_iff.mp hj).1
    rcases j with _ | _ | _ | _ | _ | j <;> first | decide +kernel | omega⟩

theorem ld_site : cfModel.Call26At (fun _ => false) (fun _ _ _ => some 0x2000)
    (ldUnit.toExecutable.addrOf ([] ++ setupProg ldCall.args).length) ldCall.op.symbol 0xFF0 := by
  refine ⟨0x2000, ?_, by decide, by decide⟩
  simp [LinkModel.relocSym, Encode.RelocKind.veneered, Encode.RelocKind.targetClass]

/-- The runtime's footprint: the byte at `sp + 11`, owned, with any contents. -/
abbrev ldSt : Mem 64 → Prop := Owned 1 (nvSp + 11)

/-- The runtime, for the build's widths `ws`. -/
def ldRt (ws : LibOp → List Nat) : LibRuntime :=
  { stack := 4096, state := ldSt, tp := 0, widths := ws }

/-- The padding: the one byte at `sp + 3`, between the object's end and the end of its aligned
4-byte word. -/
def ldPd : Mem 64 := [0].At (nvSp + 3)

/-- The caller's frame: the 4 bytes at `sp + 12`. -/
abbrev ldF : Mem 64 → Prop := Eq ((List.replicate 4 0).At (nvSp + 12))

/-- The UNKNOWN bytes: the 4 at `sp + 4`, right after the padding. -/
def ldUnk : Mem 64 := (List.replicate 4 0).At (nvSp + 4)

/-- Two disjoint spans, side by side in that order, are separate. -/
theorem At_union_sep {x y : List UInt8} {a b : BitVec 64} (hx : a.toNat + x.length ≤ b.toNat)
    (hy : b.toNat + y.length ≤ 2 ^ 64) :
    (x.At a).union (y.At b) =⋆ Eq (x.At a) ⋆ Eq (y.At b) := by
  refine ⟨_, _, rfl, ?_, rfl, rfl⟩
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff, mem_At_iff, mem_At_iff] at hk
  obtain ⟨⟨i, hi, rfl⟩, ⟨j, hj, hij⟩⟩ := hk
  have e := congrArg BitVec.toNat hij
  have hb := b.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e
  omega

/-- Known memory: the reservation, the object `bs` and the padding byte, then, past the UNKNOWN
bytes, the result buffer, the runtime's byte and the caller's 4 bytes. -/
def ldMem (bs : List UInt8) : Mem 64 :=
  ((List.replicate 4096 0 ++ bs ++ List.replicate 1 0).At (nvSp - BitVec.ofNat 64 4096)).union
    ((List.replicate 3 (0 : UInt8) ++ List.replicate 1 0 ++ List.replicate 4 0).At (nvSp + 8))

def ldState (bs : List UInt8) : MachineData :=
  { nvState with dmem := ldMem bs, unknownMem := ldUnk }

/-- The object's widened word is the object and the padding byte, and no more. -/
theorem ld_ready (hw : LoadWidths ws) :
    LibReady (ldRt ws) .load 4096 nvSp [nvSp + 8] 3 ldPd nvState := by
  refine ⟨Nat.le_refl _, fun k hk => ?_, rfl⟩
  obtain ⟨r, hr⟩ := hw
  change WideSpan (ws .load) nvSp 3 k at hk
  rw [hr] at hk
  have hk' : 0x10000 ≤ k.toNat ∧ k.toNat < 0x10004 := by
    simp [WideSpan, widenWidth, nvSp] at hk; omega
  by_cases ha : k.toNat < 0x10003
  · refine .inl ?_
    rw [BitVec.toNat_sub]; simp [nvSp]; omega
  refine .inr (.inr ?_)
  rw [ldPd, mem_At_iff]
  refine ⟨0, by simp, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (nvSp + 3).toNat = 0x10003 by decide]
  omega

/-- No UNKNOWN byte is known. -/
theorem ld_apart {bs : List UInt8} (h1 : bs.length = 3) : MemApart (ldState bs) := by
  intro k hk hm
  simp only [ldState, ldUnk, mem_At_iff] at hk
  simp only [ldState, ldMem, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
    mem_At_iff] at hm
  obtain ⟨i, hi, rfl⟩ := hk
  simp only [List.length_append, List.length_replicate, h1] at hi hm
  rcases hm with ⟨j, hj, e⟩ | ⟨j, hj, e⟩ <;>
    · have := congrArg BitVec.toNat e
      simp [nvSp, BitVec.toNat_add] at this
      omega

theorem ldMem_sep {bs : List UInt8} (h1 : bs.length = 3) : ldMem bs =⋆ Reserve 4096 nvSp ⋆
    (Eq (bs.At nvSp) ⋆ Owned 3 (nvSp + 8) ⋆ (Eq ldPd ⋆ (ldSt ⋆ ldF))) := by
  have h := At_union_sep (x := List.replicate 4096 (0 : UInt8) ++ bs ++ List.replicate 1 0)
    (y := List.replicate 3 (0 : UInt8) ++ List.replicate 1 0 ++ List.replicate 4 0)
    (a := nvSp - BitVec.ofNat 64 4096) (b := nvSp + 8)
    (by simp only [List.length_append, List.length_replicate, h1]; decide)
    (by simp only [List.length_append, List.length_replicate]; decide)
  rw [Mem.At_append_sep _ _ _
      (by simp only [List.length_append, List.length_replicate, h1]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_replicate, h1]; omega),
    Mem.At_append_sep (List.replicate 3 0 ++ List.replicate 1 0) _ _
      (by simp only [List.length_append, List.length_replicate]; omega),
    Mem.At_append_sep (List.replicate 3 0) _ _
      (by simp only [List.length_replicate]; omega)] at h
  simp only [List.length_append, List.length_replicate, h1] at h
  rw [show nvSp - BitVec.ofNat 64 4096 + BitVec.ofNat 64 4096 = nvSp by decide,
    show nvSp - BitVec.ofNat 64 4096 + BitVec.ofNat 64 (4096 + 3) = nvSp + 3 by decide,
    show nvSp + 8 + BitVec.ofNat 64 3 = nvSp + 11 by decide,
    show nvSp + 8 + BitVec.ofNat 64 (3 + 1) = nvSp + 12 by decide] at h
  show _ =⋆ Reserve 4096 nvSp ⋆ (Eq (bs.At nvSp) ⋆ Owned 3 (nvSp + 8) ⋆
    (Eq ldPd ⋆ (Owned 1 (nvSp + 11) ⋆ Eq ((List.replicate 4 0).At (nvSp + 12)))))
  have e : Reserve 4096 nvSp ⋆ (Eq (bs.At nvSp) ⋆ Owned 3 (nvSp + 8) ⋆
      (Eq ldPd ⋆ (Owned 1 (nvSp + 11) ⋆ Eq ((List.replicate 4 0).At (nvSp + 12))))) =
      Reserve 4096 nvSp ⋆ Eq (bs.At nvSp) ⋆ Eq ldPd ⋆ (Owned 3 (nvSp + 8) ⋆
        Owned 1 (nvSp + 11) ⋆ Eq ((List.replicate 4 0).At (nvSp + 12))) := by ac_rfl
  rw [e]
  refine Std.ExtHashMap.sep_mono ?_ ?_ h <;> intro _ hx
  · exact Std.ExtHashMap.sep_mono (fun _ hx => Std.ExtHashMap.sep_mono
      (fun _ hx => own_zeros _ hx) (fun _ hx => hx) hx) (fun _ hx => hx) hx
  · exact Std.ExtHashMap.sep_mono (fun _ hx => Std.ExtHashMap.sep_mono
      (fun _ hx => own_zeros _ hx) (fun _ hx => own_zeros _ hx) hx) (fun _ hx => hx) hx

/-- **Every part of the frame holds a byte**: the load's entry memory splits into the five
pairwise disjoint parts of `frame_parts`, the reservation, the buffers, the padding, the
runtime's footprint and the caller's frame, and none is empty. -/
theorem ld_parts {bs : List UInt8} (h1 : bs.length = 3) :
    ∃ r b s f, List.Pairwise Disj [r, b, ldPd, s, f] ∧
      nvSp - 1 ∈ r ∧ nvSp ∈ b ∧ nvSp + 3 ∈ ldPd ∧ nvSp + 11 ∈ s ∧ nvSp + 12 ∈ f := by
  obtain ⟨r, b, s, f, hr, hb, hs, hf, hd, -⟩ := frame_parts (ldMem_sep h1)
  rw [Reserve] at hr
  obtain ⟨xr, hxr, rfl⟩ := hr
  obtain ⟨xs, hxs, rfl⟩ : Owned 1 (nvSp + 11) s := hs
  subst hf
  refine ⟨_, b, _, _, hd, ?_, mem_of_sep hb (fun _ e => e.symm) ?_, ?_, ?_, ?_⟩ <;>
    simp only [ldPd, mem_At_iff]
  · exact ⟨4095, by omega, by decide⟩
  · exact ⟨0, by omega, by decide⟩
  · exact ⟨0, by simp, by decide⟩
  · exact ⟨0, by omega, by decide⟩
  · exact ⟨0, by simp, by decide⟩

/-- **The 3-byte load, end to end**, from the state before the setup, at `0x1000`: the call
reaches an entry at `0x2000` from which some return meets `LoadRet`, and every such return is back
at `0x1014` with the result buffer holding the object's bytes, the padding and the caller's frame
as they were, the runtime's byte owned again with whatever value the runtime left, and the
UNKNOWN bytes unchanged. -/
theorem load_end_to_end (hw : LoadWidths ws) {bs : List UInt8} (h1 : bs.length = 3) :
    Eventually (step1 (Executable.withResolver ldUnit.toExecutable cfModel.resolver))
      (fun st => (∃ t', LoadRet (ldRt ws) ldPd 4096 bs ldF 0x1014 st t') ∧
        ∀ t', LoadRet (ldRt ws) ldPd 4096 bs ldF 0x1014 st t' →
          LibBack 4096 (Eq (bs.At nvSp) ⋆ Eq (bs.At (nvSp + 8)) ⋆ (Eq ldPd ⋆ (ldSt ⋆ ldF)))
            0x1014 (ldState bs) t' ∧ t'.data.unknownMem = ldUnk)
      ⟨ldState bs, 0x1000⟩ := by
  have hv : ∀ d : Int, (⟨.SP, d⟩ : Addr).val (ldState bs) = (⟨.SP, d⟩ : Addr).val nvState :=
    fun d => by simp only [Addr.val, getRegOrSp64_sp, ldState]
  have hO : (⟨.SP, 0⟩ : Addr).val nvState = nvSp := rfl
  have hR : (⟨.SP, 8⟩ : Addr).val nvState = nvSp + 8 := rfl
  have hb : ldSpec.BuffersOk (ldState bs) 0x8000 4096
      (Eq (bs.At nvSp) ⋆ Owned 3 (nvSp + 8) ⋆ (Eq ldPd ⋆ (ldSt ⋆ ldF))) :=
    ld_buffersOk.of_sp (by simp [ldSpec, LibSpec.addrs]) rfl (ldMem_sep h1)
  have h := load_through ldCall [] [] 0xFF0 ldUnit_a64 (fun _ => false) rfl (M := cfModel)
    (a := 0x2000) rfl (by decide) _ ld_site (ldRt ws) ldPd (lim := 0x8000) 3 ⟨.SP, 0⟩ ⟨.SP, 8⟩
    .acquire rfl bs h1 ldF (ldState bs)
    (by rw [hv, hv, hO, hR]; exact hb)
    (by rw [hv, hv, hO, hR]; exact (ld_ready hw).of_tpidr rfl) (ld_apart h1)
    (by rw [show (0x2000 : Int64) = (ldCall.unit [] 0xFF0 []).toExecutable.addrOf
      ([] ++ setupProg ldCall.args).length + 0xFF0 by decide]; exact Veneer.refl _ _ _)
  dsimp only at h
  refine eventually_weaken _ _ _ _ (fun st hst => ?_) h
  obtain ⟨he, _, hrd', hback⟩ := hst
  rw [hv, hv, hO, hR] at hback
  refine ⟨loadRet_exists (c := ldCall) (s := ldState bs) rfl h1 he hrd', fun t' hr => ?_⟩
  have hb' := hback t' hr
  exact ⟨hb', hb'.2.1.2.2.2.2.1 rfl⟩

end CasEndToEnd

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
