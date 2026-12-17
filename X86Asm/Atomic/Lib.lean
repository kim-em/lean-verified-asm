/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Atomic.Spec
public import X86Asm.Program.CodeModel

/-!
# Atomics: libatomic calls

Objects the inline blocks do not cover (sizes other than 1, 2, 4 and 8, and every 16-byte object
unless the inline `cmpxchg16b` blocks are explicitly opted into, `Atomic.requireInline16`) go
through libatomic, called like any C function (SysV psABI calling convention, the caller's
`%rsp` 16-byte aligned at the call). The generic entry points take the operands by address:

| operation        | call                                                                   |
|------------------|------------------------------------------------------------------------|
| load             | `void __atomic_load(size_t n, void *obj, void *ret, int order)`        |
| store            | `void __atomic_store(size_t n, void *obj, void *val, int order)`       |
| exchange         | `void __atomic_exchange(size_t n, void *obj, void *val, void *ret, int order)` |
| compare_exchange | `bool __atomic_compare_exchange(size_t n, void *obj, void *exp, void *des, int success, int failure)` |

and the 16-byte ones take and return values in register pairs (low half first):

| operation        | call                                                                   |
|------------------|------------------------------------------------------------------------|
| load             | `__int128 __atomic_load_16(void *obj, int order)`                      |
| store            | `void __atomic_store_16(void *obj, __int128 val, int order)`           |
| exchange         | `__int128 __atomic_exchange_16(void *obj, __int128 val, int order)`    |
| compare_exchange | `bool __atomic_compare_exchange_16(void *obj, void *exp, __int128 des, int success, int failure)` |
| fetch_op         | `__int128 __atomic_fetch_<op>_16(void *obj, __int128 val, int order)`  |

The orders are the `__ATOMIC_*` constants (`Order.toNat`). These signatures are what `gcc -O2`
emits for `_Atomic` objects of such sizes (observed as a black box, `tests/atomics/compare.sh`);
an object and every access to it must agree on going through libatomic (libatomic may use a
lock for it), which the C side does for the same sizes: GCC calls libatomic for every 16-byte
access.

**Read-only objects.** A 16-byte atomic load through libatomic is not guaranteed to leave memory
unwritten: on `cx16` targets `__atomic_load_16` may itself use `lock cmpxchg16b`, which writes
the object (with its own value) and faults on read-only pages. So the object of every 16-byte
atomic load, inline or not, must be in writable memory, unless the runtime is known not to
write.

The block is the argument setup (`setupV`, a `Verified` fragment: afterwards `%rdi`, `%rsi`, …
hold the arguments in the psABI's order) followed by `call sym@PLT` (`LibCall.call`; a
libatomic entry point is never defined in the unit). `X86Asm.Link.LibAtomic` proves the
whole call at the call boundary, with each entry point's behaviour an explicit callee contract.
-/

@[expose] public section

open Kraken (WellFormedLayout)
open Kraken.X64

open VerifiedAsm
namespace X86Asm.Atomic

open Block (Addr get64_set64_self get64_set64_ne agree_gprs)

/-! ## Argument setup -/

/-- An argument: an immediate (`movabsq $v, %r`), an address (`leaq disp(%base), %r`) or a
register's value (`movq %x, %r`). -/
inductive Arg where
  | imm (v : Int64)
  | addr (a : Addr)
  | reg (x : Reg64)
  deriving Repr, Inhabited

namespace Arg

/-- The argument's value in state `s`. -/
def val : Arg → MachineData → BitVec 64
  | .imm v, _ => v.toBitVec
  | .addr a, s => a.val s
  | .reg x, s => s.regs.get64 x

/-- The registers the argument's value depends on. -/
def reads : Arg → List Reg64
  | .imm _ => []
  | .addr a => [a.base]
  | .reg x => [x]

/-- The instruction that puts the argument in `r`. -/
def ins (r : Reg64) : Arg → Directive
  | .imm v => Block.movImm v r
  | .addr a => Block.leaInstr a r
  | .reg x => Block.movReg x r

theorem val_congr (x : Arg) {s s' : MachineData}
    (h : ∀ b ∈ x.reads, s'.regs.get64 b = s.regs.get64 b) : x.val s' = x.val s := by
  cases x with
  | imm => rfl
  | addr a => simp only [val, Addr.val, h a.base (by simp [reads])]
  | reg x => exact h x (by simp [reads])

theorem ins_spec (r : Reg64) (x : Arg) [l : WellFormedLayout [x.ins r]] :
    FragmentSpec [x.ins r] (fun _ => True)
      (fun s s' => s'.regs.get64 r = x.val s ∧ s'.dmem = s.dmem ∧
        ({ gprs := [r] } : Clobbers).Agree s s') := by
  cases x with
  | imm v => exact @Block.movImm_spec v r l
  | addr a => exact @Block.lea_spec a r l
  | reg x => exact @Block.movReg_spec x r l

end Arg

/-- The setup code: one instruction per argument, in order. -/
def setupProg (args : List (Reg64 × Arg)) : _root_.Program :=
  args.map fun (r, x) => x.ins r

/-- The arguments can be set up in order: distinct destination registers, and no argument reads
a destination register. -/
def SetupOk (args : List (Reg64 × Arg)) : Prop :=
  (args.map Prod.fst).Nodup ∧ ∀ p ∈ args, ∀ b ∈ p.2.reads, ∀ d ∈ args.map Prod.fst, b ≠ d

instance (args : List (Reg64 × Arg)) : Decidable (SetupOk args) := by
  unfold SetupOk; infer_instance

theorem usedLabels_setupProg (args : List (Reg64 × Arg)) : (setupProg args).usedLabels = [] := by
  induction args with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨r, x⟩ := p
    have : setupProg ((r, x) :: rest) = [x.ins r] ++ setupProg rest := rfl
    rw [this, Block.usedLabels_append', ih]
    cases x <;> rfl

theorem closed_setupProg (args : List (Reg64 × Arg)) :
    (setupProg args).usedLabels ⊆ Kraken.Program.labels (setupProg args) := by
  rw [usedLabels_setupProg]; intro _ h; cases h

/-- **The argument setup**: afterwards every destination register holds its argument's value
(in the initial state), memory is unchanged, and only the destination registers changed. -/
theorem setup_spec : ∀ (args : List (Reg64 × Arg)) (_ : SetupOk args)
    [WellFormedLayout (setupProg args)],
    FragmentSpec (setupProg args) (fun _ => True)
      (fun s s' => (∀ p ∈ args, s'.regs.get64 p.1 = p.2.val s) ∧ s'.dmem = s.dmem ∧
        ({ gprs := args.map Prod.fst } : Clobbers).Agree s s') := by
  intro args
  induction args with
  | nil =>
    intro _ l
    refine FragmentSpec.weaken (M := X86Asm.machine) (@FragmentSpec.nil X86Asm.machine l _) (fun _ h => h) ?_
    intro s s' _ e
    subst e
    exact ⟨fun _ h => (nomatch h), rfl, Clobbers.Agree.refl _ _⟩
  | cons p rest ih =>
    intro h _
    obtain ⟨r, x⟩ := p
    obtain ⟨hnd, hrd⟩ := h
    have hnd' : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    have hr : r ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
    have hok : SetupOk rest := ⟨hnd', fun p hp b hb d hd =>
      hrd p (List.mem_cons_of_mem _ hp) b hb d (List.mem_cons_of_mem _ hd)⟩
    have heq : setupProg ((r, x) :: rest) = [x.ins r] ++ setupProg rest := rfl
    refine FragmentSpec.of_eq (M := X86Asm.machine) heq ?_
    intro l
    refine FragmentSpec.seq (M := X86Asm.machine) (by cases x <;> exact closed_nil rfl) (closed_setupProg rest)
      (@Arg.ins_spec r x (layoutLeft l)) ?_
    intro s _
    refine FragmentSpec.weaken (M := X86Asm.machine) (@ih hok (layoutRight l)) (fun _ _ => trivial) ?_
    intro s₁ s₃ ⟨h₁, hm₁, ha₁⟩ ⟨h₃, hm₃, ha₃⟩
    have hs₁ : ∀ b, b ≠ r → s₁.regs.get64 b = s.regs.get64 b := fun b hb =>
      ha₁.1 b (by simpa using hb)
    refine ⟨fun p hp => ?_, hm₃.trans hm₁, Clobbers.Agree.trans ha₁ ha₃⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (ha₃.1 _ hr).trans h₁
    · rw [h₃ p hp]
      exact Arg.val_congr p.2 fun b hb =>
        hs₁ b (hrd p (List.mem_cons_of_mem _ hp) b hb r List.mem_cons_self)

/-- The setup as a `Verified` fragment. -/
def setupV (args : List (Reg64 × Arg)) (h : SetupOk args) : Verified Unit where
  prog := setupProg args
  clobbers := { gprs := args.map Prod.fst }
  pre _ _ _ := True
  post _ _ s s' := (∀ p ∈ args, s'.regs.get64 p.1 = p.2.val s) ∧ s'.dmem = s.dmem
  closed := closed_setupProg args
  spec _ _ s hs := FragmentSpec.weaken (M := X86Asm.machine) (Q' := fun s s' =>
      ((∀ p ∈ args, s'.regs.get64 p.1 = p.2.val s) ∧ s'.dmem = s.dmem) ∧
        ({ gprs := args.map Prod.fst } : Clobbers).Agree s s')
    (setup_spec args h) (fun _ h => h) (fun _ _ _ ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂⟩, h₃⟩) s hs

/-! ## The calls -/

/-- The libatomic operations: the generic entry points (any size `n`, operands by address) and
the 16-byte ones (values in register pairs, low half first). -/
inductive LibOp where
  | load | store | exchange | compareExchange
  | load16 | store16 | exchange16 | compareExchange16
  | fetch16 (op : RmwOp)
  deriving DecidableEq, Repr, Inhabited

/-- The entry point. -/
def LibOp.symbol : LibOp → Kraken.Label
  | .load => "__atomic_load" | .store => "__atomic_store" | .exchange => "__atomic_exchange"
  | .compareExchange => "__atomic_compare_exchange"
  | .load16 => "__atomic_load_16" | .store16 => "__atomic_store_16"
  | .exchange16 => "__atomic_exchange_16" | .compareExchange16 => "__atomic_compare_exchange_16"
  | .fetch16 op => s!"__atomic_fetch_{op.name}_16"

/-- The integer argument registers of the psABI, in order. -/
def argRegs : List Reg64 := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

def ordArg (o : Order) : Arg := .imm (Int64.ofNat o.toNat)

/-- The arguments of a generic entry point: the size, the operand addresses, the orders. -/
def genericArgs (n : Nat) (addrs : List Addr) (ords : List Order) : List (Reg64 × Arg) :=
  argRegs.zip (.imm (Int64.ofNat n) :: addrs.map .addr ++ ords.map ordArg)

/-- The arguments of `__atomic_load_16(obj, order)`. -/
def load16Args (obj : Addr) (o : Order) : List (Reg64 × Arg) :=
  [(.rdi, .addr obj), (.rsi, ordArg o)]

/-- The arguments of `__atomic_{store,exchange,fetch_op}_16(obj, val, order)`, `val = %hi:%lo`
for `val = (lo, hi)`. -/
def rmw16Args (obj : Addr) (val : Reg64 × Reg64) (o : Order) : List (Reg64 × Arg) :=
  [(.rdi, .addr obj), (.rsi, .reg val.1), (.rdx, .reg val.2), (.rcx, ordArg o)]

/-- The arguments of `__atomic_compare_exchange_16(obj, exp, des, success, failure)`. -/
def cas16Args (obj exp : Addr) (des : Reg64 × Reg64) (o f : Order) : List (Reg64 × Arg) :=
  [(.rdi, .addr obj), (.rsi, .addr exp), (.rdx, .reg des.1), (.rcx, .reg des.2), (.r8, ordArg o),
    (.r9, ordArg f)]

/-- **What a libatomic call does**: the operation and its operands. The entry point
(`LibSpec.op`), the arguments (`LibSpec.args`) and the theorems of `X86Asm.Link.LibAtomic`
all come from it, so a call and the contract it is proved against cannot disagree.

* generic entry points, for an `n`-byte object, operands by address: `load n obj ret`,
  `store n obj val`, `exchange n obj val ret`, `compareExchange n obj exp des` (the flag in
  `%al`);
* 16-byte entry points, values in register pairs `(lo, hi)`: `load16 obj` (the value in
  `%rdx:%rax`), `store16 obj val`, `exchange16 obj val` and `fetch16 op obj val` (the old value
  in `%rdx:%rax`), `compareExchange16 obj exp des` (`exp` the expected slot's address, required;
  the flag in `%al`).

**Separation.** The operand buffers of a call must be pairwise disjoint: the `n` bytes at each
of `obj` and `ret` (`load`), `obj` and `val` (`store`), `obj`, `val` and `ret` (`exchange`),
`obj`, `exp` and `des` (`compareExchange`), and the 16 bytes at `obj` and `exp`
(`compareExchange16`). The contracts of `X86Asm.Link.LibAtomic` require this (`⋆`); an
exchange whose result buffer is the object, say, cannot deliver the old value. `libCall`
rejects the overlaps it can see (`LibSpec.overlap`: the same base register); overlap through
different base registers is the caller's obligation. -/
inductive LibSpec where
  | load (n : Nat) (obj ret : Addr) (o : Order)
  | store (n : Nat) (obj val : Addr) (o : Order)
  | exchange (n : Nat) (obj val ret : Addr) (o : Order)
  | compareExchange (n : Nat) (obj exp des : Addr) (success failure : Order)
  | load16 (obj : Addr) (o : Order)
  | store16 (obj : Addr) (val : Reg64 × Reg64) (o : Order)
  | exchange16 (obj : Addr) (val : Reg64 × Reg64) (o : Order)
  | fetch16 (op : RmwOp) (obj : Addr) (val : Reg64 × Reg64) (o : Order)
  | compareExchange16 (obj exp : Addr) (des : Reg64 × Reg64) (success failure : Order)
  deriving Repr

namespace LibSpec

def op : LibSpec → LibOp
  | .load .. => .load | .store .. => .store | .exchange .. => .exchange
  | .compareExchange .. => .compareExchange
  | .load16 .. => .load16 | .store16 .. => .store16 | .exchange16 .. => .exchange16
  | .fetch16 op .. => .fetch16 op | .compareExchange16 .. => .compareExchange16

def args : LibSpec → List (Reg64 × Arg)
  | .load n obj ret o => genericArgs n [obj, ret] [o]
  | .store n obj val o => genericArgs n [obj, val] [o]
  | .exchange n obj val ret o => genericArgs n [obj, val, ret] [o]
  | .compareExchange n obj exp des o f => genericArgs n [obj, exp, des] [o, f]
  | .load16 obj o => load16Args obj o
  | .store16 obj val o | .exchange16 obj val o | .fetch16 _ obj val o => rmw16Args obj val o
  | .compareExchange16 obj exp des o f => cas16Args obj exp des o f

/-- The memory operands' addresses. -/
def addrs : LibSpec → List Addr
  | .load _ obj ret _ => [obj, ret]
  | .store _ obj val _ => [obj, val]
  | .exchange _ obj val ret _ => [obj, val, ret]
  | .compareExchange _ obj exp des _ _ => [obj, exp, des]
  | .load16 obj _ | .store16 obj _ _ | .exchange16 obj _ _ | .fetch16 _ obj _ _ => [obj]
  | .compareExchange16 obj exp _ _ _ => [obj, exp]

/-- The memory orders are a combination C11 allows: a load's not release or acq_rel, a store's
relaxed, release or seq_cst, a compare-exchange's failure order neither release nor acq_rel and
no stronger than its success order (`Order.loadOk`, `storeOk`, `casOk`). -/
def ordersOk : LibSpec → Bool
  | .load _ _ _ o | .load16 _ o => o.loadOk
  | .store _ _ _ o | .store16 _ _ o => o.storeOk
  | .exchange .. | .exchange16 .. | .fetch16 .. => true
  | .compareExchange _ _ _ _ o f | .compareExchange16 _ _ _ o f => Order.casOk o f

/-- The `n` bytes at `a` and at `b` visibly overlap: the same base register, and the
displacements, taken modulo `2 ^ 64` as the address computation does (`Addr.val`), less than `n`
apart in either direction (so displacements 0 and `2^64` overlap). -/
def visiblyOverlap (a b : Addr) (n : Nat) : Bool :=
  let δ := (BitVec.ofInt 64 a.disp - BitVec.ofInt 64 b.disp).toNat
  a.base == b.base && (decide (δ < n) || decide (2 ^ 64 - δ < n))

/-- The operand buffers that must be pairwise disjoint (see `LibSpec`), with the size each
spans: every generic operand (`n` bytes), and the object and expected slot of
`compareExchange16` (16 bytes). The other 16-byte calls have a single memory operand. -/
def separate : LibSpec → Nat × List Addr
  | .load n obj ret _ => (n, [obj, ret])
  | .store n obj val _ => (n, [obj, val])
  | .exchange n obj val ret _ => (n, [obj, val, ret])
  | .compareExchange n obj exp des _ _ => (n, [obj, exp, des])
  | .compareExchange16 obj exp _ _ _ => (16, [obj, exp])
  | .load16 .. | .store16 .. | .exchange16 .. | .fetch16 .. => (0, [])

/-- Some pair of elements of the list satisfies `f`. -/
def anyPair (f : Addr → Addr → Bool) : List Addr → Bool
  | [] => false
  | a :: rest => rest.any (f a) || anyPair f rest

/-- Two operand buffers that must be disjoint (`separate`) visibly overlap (`visiblyOverlap`):
for example `exchange n obj val obj`, or a compare-exchange whose expected slot overlaps the
object. Overlap through different base registers cannot be seen here; the contracts require the
buffers separate (`⋆`). -/
def overlap (sp : LibSpec) : Bool :=
  anyPair (fun a b => visiblyOverlap a b sp.separate.1) sp.separate.2

/-- The size of a generic entry point fits `size_t` (the call passes it in `%rdi`): `n < 2^64`. -/
def sizeOk : LibSpec → Bool
  | .load n .. | .store n .. | .exchange n .. | .compareExchange n .. => decide (n < 2 ^ 64)
  | _ => true

/-- The operands are well-formed: every displacement fits the 32-bit field (`Addr.dispOk`), a
generic size fits `size_t` (`sizeOk`), and no two operand buffers that must be disjoint visibly
overlap (`overlap`). -/
def shapeOk (sp : LibSpec) : Bool :=
  sp.addrs.all (·.dispOk 0) && sp.sizeOk && !sp.overlap

end LibSpec

/-- A libatomic call: its specification, with the arguments set up in order (`SetupOk`), valid
memory orders and well-formed operands (`LibSpec.shapeOk`); the setup, and the call `call sym@PLT` (a libatomic entry point is never
defined in the unit, so it is preemptible and called through the PLT under every code model).
The call clobbers every caller-saved register. -/
structure LibCall where
  spec : LibSpec
  ok : SetupOk spec.args
  orders : spec.ordersOk = true
  shape : spec.shapeOk = true

abbrev LibCall.op (c : LibCall) : LibOp := c.spec.op

abbrev LibCall.args (c : LibCall) : List (Reg64 × Arg) := c.spec.args

def LibCall.setup (c : LibCall) : Verified Unit := setupV c.args c.ok

def LibCall.call (c : LibCall) : Code := [Emit.callq (.sym .plt c.op.symbol)]

/-- The symbol to declare: an undefined global function. -/
def LibCall.symbol (c : LibCall) : Symbol :=
  { name := c.op.symbol, binding := .global, type := .function }

def LibCall.items (c : LibCall) : List Item := c.setup.items ++ Emit.items c.call

/-- The whole call's code. -/
def LibCall.prog (c : LibCall) : Code := setupProg c.args ++ c.call

/-- **A libatomic call** for the specification `spec`. Rejected: a displacement out of range,
a generic size of `2^64` or more (`sizeOk`), two operand buffers that visibly overlap
(`LibSpec.overlap`; the buffers must be pairwise disjoint, see `LibSpec`), an invalid combination of memory orders
(`LibSpec.ordersOk`), or an operand whose base or value register is an argument register
(`SetupOk`). -/
def libCall (spec : LibSpec) : Except String LibCall := do
  let sym := spec.op.symbol
  for a in spec.addrs do checkAddr sym a
  unless spec.sizeOk do .error s!"{sym}: the size does not fit size_t"
  if hs : spec.shapeOk = true then
    if ho : spec.ordersOk = true then
      if h : SetupOk spec.args then .ok { spec, ok := h, orders := ho, shape := hs }
      else .error s!"{sym}: an operand's base or value register is an argument register"
    else .error s!"{sym}: memory orders C11 does not allow for this operation"
  else .error s!"{sym}: two operand buffers overlap (they must be disjoint)"

end X86Asm.Atomic
