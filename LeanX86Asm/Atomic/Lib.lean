/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Atomic.Spec
public import LeanX86Asm.Program.CodeModel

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
libatomic entry point is never defined in the unit). `LeanX86Asm.Link.LibAtomic` proves the
whole call at the call boundary, with each entry point's behaviour an explicit callee contract.
-/

@[expose] public section

open Kraken (WellFormedLayout)
open Kraken.X64

namespace LeanX86Asm.Atomic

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
    refine FragmentSpec.weaken (@FragmentSpec.nil l _) (fun _ h => h) ?_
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
    refine FragmentSpec.of_eq heq ?_
    intro l
    refine FragmentSpec.seq (by cases x <;> exact closed_nil rfl) (closed_setupProg rest)
      (@Arg.ins_spec r x (layoutLeft l)) ?_
    intro s _
    refine FragmentSpec.weaken (@ih hok (layoutRight l)) (fun _ _ => trivial) ?_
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
  spec _ _ s hs := FragmentSpec.weaken (Q' := fun s s' =>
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

/-- A libatomic call: the arguments (`SetupOk`), their setup, and the call `call sym@PLT` (a
libatomic entry point is never defined in the unit, so it is preemptible and called through the
PLT under every code model). The call clobbers every caller-saved register. -/
structure LibCall where
  op : LibOp
  args : List (Reg64 × Arg)
  ok : SetupOk args

def LibCall.setup (c : LibCall) : Verified Unit := setupV c.args c.ok

def LibCall.call (c : LibCall) : Code := [Emit.callq (.sym .plt c.op.symbol)]

/-- The symbol to declare: an undefined global function. -/
def LibCall.symbol (c : LibCall) : Symbol :=
  { name := c.op.symbol, binding := .global, type := .function }

def LibCall.items (c : LibCall) : List (Item x86_64) := c.setup.items ++ Emit.items c.call

/-- The whole call's code. -/
def LibCall.prog (c : LibCall) : Code := setupProg c.args ++ c.call

def ordArg (o : Order) : Arg := .imm (Int64.ofNat o.toNat)

def mkLibCall (op : LibOp) (args : List (Reg64 × Arg)) : Except String LibCall :=
  if h : SetupOk args then .ok { op, args, ok := h }
  else .error s!"{op.symbol}: an operand's base or value register is an argument register"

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

/-- **A libatomic call, generic entry point**, for an `n`-byte object:
* `load`: `addrs = [obj, ret]`, `ords = [order]`;
* `store`: `addrs = [obj, val]`, `ords = [order]`;
* `exchange`: `addrs = [obj, val, ret]`, `ords = [order]`;
* `compareExchange`: `addrs = [obj, expected, desired]`, `ords = [success, failure]`; the
  result (the success flag) is in `%al`.
Rejected: another operation, a wrong number of operands, a displacement out of range, or an
operand based on an argument register. -/
def libCall (op : LibOp) (n : Nat) (addrs : List Addr) (ords : List Order) :
    Except String LibCall := do
  let (na, no) ← match op with
    | .load | .store => pure (2, 1) | .exchange => pure (3, 1) | .compareExchange => pure (3, 2)
    | _ => .error s!"{op.symbol}: not a generic entry point (use lib16Call)"
  if addrs.length ≠ na ∨ ords.length ≠ no then
    .error s!"{op.symbol}: expects {na} operands and {no} orders"
  for a in addrs do checkAddr op.symbol a
  mkLibCall op (genericArgs n addrs ords)

/-- **A libatomic call, 16-byte entry point** (the default for every 16-byte access), on the
object at `obj`:
* `load16 ord`: `__atomic_load_16(obj, ord)`, the value returned in `%rdx:%rax`;
* `store16`, `exchange16`, `fetch16 op`: `(obj, val, ord)` with `val = (lo, hi)` registers;
  exchange and fetch return the old value in `%rdx:%rax`;
* `compareExchange16`: `(obj, exp, des, success, failure)`, `exp` the expected slot's address,
  `des = (lo, hi)`; the success flag in `%al`.
`ords` is `[order]` (`[success, failure]` for compare-exchange). Rejected: a wrong number of
orders, a displacement out of range, or a base or value register that is an argument register. -/
def lib16Call (op : LibOp) (obj : Addr) (exp : Addr := obj) (val : Reg64 × Reg64 := (.r10, .r11))
    (ords : List Order) : Except String LibCall := do
  checkAddr op.symbol obj
  match op, ords with
  | .load16, [o] => mkLibCall op (load16Args obj o)
  | .store16, [o] | .exchange16, [o] | .fetch16 _, [o] => mkLibCall op (rmw16Args obj val o)
  | .compareExchange16, [o, f] =>
    checkAddr op.symbol exp
    mkLibCall op (cas16Args obj exp val o f)
  | _, _ => .error s!"{op.symbol}: not a 16-byte entry point, or the wrong number of orders"

end LeanX86Asm.Atomic
