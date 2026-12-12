/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Block.Code

/-!
# Atomics: the code

The C11 atomic operations on x86-64, at 1, 2, 4 and 8 bytes (Kraken's `Width`), on an object
at the memory operand `disp(%base)` (`Block.Addr`). The contracts are in
`LeanX86Asm.Atomic.Spec`, and `docs/ASM.md` ("Atomics") gives the mapping and its limits.

| operation                         | code                                                     |
|-----------------------------------|----------------------------------------------------------|
| load (every order)                | `mov (a), %dst`                                          |
| store, relaxed or release         | `mov %src, (a)`                                          |
| store, any other order            | `xchg %src, (a)`                                         |
| add/sub/and/or/xor, result unused | `lock add/sub/and/or/xor %src, (a)`                      |
| fetch_add                         | `lock xadd %src, (a)`                                    |
| fetch_sub                         | `neg %src; lock xadd %src, (a)`                          |
| exchange                          | `xchg %src, (a)`                                         |
| fetch_and/or/xor/nand             | the `cmpxchg` loop `loopProg` (old value in `%rax`)      |
| compare_exchange (strong, weak)   | `casProg`                                                |
| fence, seq_cst                    | `mfence`                                                 |
| fence, any other order            | nothing                                                  |

`xchg` with a memory operand is locked without the prefix (SDM Vol. 2B, `XCHG`), so none is
emitted. The memory order only changes the code of stores and fences: on x86-64 (x86-TSO) plain
loads are acquire loads and plain stores release stores, every locked instruction is a full
barrier, and only a store followed by a load needs one (the seq_cst store is an `xchg`, so a
seq_cst load needs nothing).

The `cmpxchg` loop for `fetch_op` (`op` one of and/or/xor/nand, `%acc` the accumulator at width
`w`, `%tmp` a scratch register, `retry` a fresh local label):

    mov (a), %acc
  retry:
    mov %acc, %tmp
    op %src, %tmp          (nand: and %src, %tmp; not %tmp)
    lock cmpxchg %tmp, (a)
    jnz retry

Compare-exchange (`%exp` the expected slot `e`, `%des` the desired value, `%res` gets the success
flag in its low byte, `done` a fresh local label):

    mov (e), %acc
    lock cmpxchg %des, (a)
    sete %res_8
    jz done
    mov %acc, (e)
  done:

The strong and weak forms are the same code: `cmpxchg` does not fail spuriously.
-/

@[expose] public section

namespace LeanX86Asm.Atomic

open Block (Addr)

/-- The C11 memory orders (`memory_order_*`). -/
inductive Order where
  | relaxed | consume | acquire | release | acqRel | seqCst
  deriving DecidableEq, Repr, Inhabited

namespace Order

def all : List Order := [.relaxed, .consume, .acquire, .release, .acqRel, .seqCst]

/-- The `__ATOMIC_*` constant (GCC's and libatomic's encoding). -/
def toNat : Order → Nat
  | .relaxed => 0 | .consume => 1 | .acquire => 2 | .release => 3 | .acqRel => 4 | .seqCst => 5

/-- A store with this order needs no barrier: a plain `mov` (relaxed and release). The orders
C11 does not allow for stores (consume, acquire, acq_rel) get the seq_cst code. -/
def plainStore : Order → Bool
  | .relaxed | .release => true
  | _ => false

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

def name : RmwOp → String
  | .add => "add" | .sub => "sub" | .and => "and" | .or => "or" | .xor => "xor"
  | .nand => "nand"

/-- The operations with a locked instruction of their own (`lock op %src, (a)`). -/
def hasLockedForm : RmwOp → Bool
  | .nand => false
  | _ => true

end RmwOp

/-! ## Instructions -/

/-- An instruction at 64-bit address size and operand width `w`, locked or not. -/
def ins (w : Width) (op : Operation w) (lock : Bool := false) : Directive :=
  .instr (.regular .W64 w op lock)

/-- The memory operand `disp(%base)`. -/
abbrev _root_.LeanX86Asm.Block.Addr.op (a : Addr) : AddrExpr := a.at 0

/-- `%r` at width `w`. -/
abbrev reg (w : Width) (r : Reg64) : Reg w := .low r w

/-- The accumulator. -/
abbrev acc : Reg64 := .rax

/-- `mov (a), %dst`. -/
def loadIns (w : Width) (a : Addr) (dst : Reg64) : Directive :=
  ins w (.mov (.reg (reg w dst)) (.regOrMem (.mem a.op)))

/-- `mov %src, (a)`. -/
def storeIns (w : Width) (a : Addr) (src : Reg64) : Directive :=
  ins w (.mov (.mem a.op) (.regOrMem (.reg (reg w src))))

/-- `xchg %src, (a)` (implicitly locked). -/
def xchgIns (w : Width) (a : Addr) (src : Reg64) : Directive :=
  ins w (.xchg (.mem a.op) (reg w src))

/-- `mov %src, %dst` between registers. -/
def movRR (w : Width) (dst src : Reg64) : Directive :=
  ins w (.mov (.reg (reg w dst)) (.regOrMem (.reg (reg w src))))

/-- The two-operand ALU instruction of a lockable operation (`nand` has none: `and`). -/
def aluOp (w : Width) (op : RmwOp) (d : Dst w) (src : Operand w) : Operation w :=
  match op with
  | .add => .add d src
  | .sub => .sub d src
  | .and | .nand => .and d src
  | .or => .or d src
  | .xor => .xor d src

/-- `lock cmpxchg %src, (a)`. -/
def cmpxchgIns (w : Width) (a : Addr) (src : Reg64) : Directive :=
  ins w (.cmpxchg (.mem a.op) (reg w src)) true

/-! ## Programs -/

/-- `atomic_load`: `mov (a), %dst`, for every order. -/
def loadProg (w : Width) (a : Addr) (dst : Reg64) : _root_.Program := [loadIns w a dst]

/-- `atomic_store`: `mov %src, (a)` for relaxed and release, else `xchg %src, (a)`. -/
def storeProg (w : Width) (ord : Order) (a : Addr) (src : Reg64) : _root_.Program :=
  if ord.plainStore then [storeIns w a src] else [xchgIns w a src]

/-- `atomic_exchange`: `xchg %src, (a)`; `src` gets the old value. -/
def exchangeProg (w : Width) (a : Addr) (src : Reg64) : _root_.Program := [xchgIns w a src]

/-- A read-modify-write whose result is not used: `lock op %src, (a)` (add, sub, and, or,
xor; see `RmwOp.hasLockedForm`). -/
def rmwProg (w : Width) (op : RmwOp) (a : Addr) (src : Reg64) : _root_.Program :=
  [ins w (aluOp w op (.mem a.op) (.regOrMem (.reg (reg w src)))) true]

/-- `atomic_fetch_add`: `lock xadd %src, (a)`; `src` gets the old value. -/
def fetchAddProg (w : Width) (a : Addr) (src : Reg64) : _root_.Program :=
  [ins w (.xadd (.mem a.op) (reg w src)) true]

/-- `atomic_fetch_sub`: `neg %src; lock xadd %src, (a)`; `src` gets the old value. -/
def fetchSubProg (w : Width) (a : Addr) (src : Reg64) : _root_.Program :=
  [ins w (.neg (.reg (reg w src))), ins w (.xadd (.mem a.op) (reg w src)) true]

/-- The operation of the `cmpxchg` loop on `%tmp`: `op %src, %tmp`, and `not %tmp` for nand. -/
def loopOp (w : Width) (op : RmwOp) (src tmp : Reg64) : _root_.Program :=
  [ins w (aluOp w op (.reg (reg w tmp)) (.regOrMem (.reg (reg w src))))] ++
    (if op = .nand then [ins w (.not (.reg (reg w tmp)))] else [])

/-- `atomic_fetch_op` by a `cmpxchg` loop (see the module documentation): the old value ends
up in `%rax`. -/
def loopProg (w : Width) (op : RmwOp) (a : Addr) (src tmp : Reg64) (retry : Kraken.Label) :
    _root_.Program :=
  [loadIns w a acc, .label retry, movRR w tmp acc] ++ loopOp w op src tmp ++
    [cmpxchgIns w a tmp, ins .W64 (.jcc .nz retry)]

/-- `atomic_compare_exchange_{strong,weak}` (see the module documentation). -/
def casProg (w : Width) (a e : Addr) (des res : Reg64) (done : Kraken.Label) : _root_.Program :=
  [loadIns w e acc, cmpxchgIns w a des, ins .W8 (.setcc .z (.reg (reg .W8 res))),
    ins .W64 (.jcc .z done), storeIns w e acc, .label done]

/-- `atomic_thread_fence`: `mfence` for seq_cst, nothing otherwise. (`atomic_signal_fence` is
always nothing.) -/
def fenceProg (ord : Order) : _root_.Program :=
  if ord = .seqCst then [ins .W64 .mfence] else []

end LeanX86Asm.Atomic
