/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Atomic.Spec
public import LeanX86Asm.Program.CodeModel

/-!
# Atomics: libatomic calls

Objects the inline blocks do not cover (sizes other than 1, 2, 4, 8 and 16, and 16 bytes
without `cx16`) go through libatomic's generic entry points, called like any C function (SysV
psABI calling convention, the caller's `%rsp` 16-byte aligned at the call):

| operation        | call                                                                   |
|------------------|------------------------------------------------------------------------|
| load             | `void __atomic_load(size_t n, void *obj, void *ret, int order)`        |
| store            | `void __atomic_store(size_t n, void *obj, void *val, int order)`       |
| exchange         | `void __atomic_exchange(size_t n, void *obj, void *val, void *ret, int order)` |
| compare_exchange | `bool __atomic_compare_exchange(size_t n, void *obj, void *exp, void *des, int success, int failure)` |

The orders are the `__ATOMIC_*` constants (`Order.toNat`). These signatures are what `gcc -O2`
emits for `_Atomic` objects of such sizes (observed as a black box, `tests/atomics/compare.sh`);
an object and every access to it must agree on going through libatomic (libatomic may use a
lock for it), which the C side does for the same sizes.

The block is the argument setup, a `Verified` fragment (`setupV`) whose contract is the call
boundary: afterwards `%rdi`, `%rsi`, … hold the size, the operand addresses and the orders, in
the psABI's order. The call itself is `CodeModel.call` (direct, or through the PLT for a
preemptible symbol), placed by the consumer where its frame has `%rsp` aligned (`Frame.call` in a
frame body); what libatomic does is its documented contract, not proved here.
-/

@[expose] public section

open Kraken (WellFormedLayout)
open Kraken.X64

namespace LeanX86Asm.Atomic

open Block (Addr get64_set64_self get64_set64_ne agree_gprs)

/-! ## Argument setup -/

/-- An argument: an immediate (`movabsq $v, %r`) or an address (`leaq disp(%base), %r`). -/
inductive Arg where
  | imm (v : Int64)
  | addr (a : Addr)
  deriving Repr, Inhabited

namespace Arg

/-- The argument's value in state `s`. -/
def val : Arg → MachineData → BitVec 64
  | .imm v, _ => v.toBitVec
  | .addr a, s => a.val s

/-- The registers the argument's value depends on. -/
def reads : Arg → List Reg64
  | .imm _ => []
  | .addr a => [a.base]

/-- The instruction that puts the argument in `r`. -/
def ins (r : Reg64) : Arg → Directive
  | .imm v => Block.movImm v r
  | .addr a => Block.leaInstr a r

theorem val_congr (x : Arg) {s s' : MachineData}
    (h : ∀ b ∈ x.reads, s'.regs.get64 b = s.regs.get64 b) : x.val s' = x.val s := by
  cases x with
  | imm => rfl
  | addr a => simp only [val, Addr.val, h a.base (by simp [reads])]

theorem ins_spec (r : Reg64) (x : Arg) [l : WellFormedLayout [x.ins r]] :
    FragmentSpec [x.ins r] (fun _ => True)
      (fun s s' => s'.regs.get64 r = x.val s ∧ s'.dmem = s.dmem ∧
        ({ gprs := [r] } : Clobbers).Agree s s') := by
  cases x with
  | imm v => exact @Block.movImm_spec v r l
  | addr a => exact @Block.lea_spec a r l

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

/-- The libatomic operations. -/
inductive LibOp where
  | load | store | exchange | compareExchange
  deriving DecidableEq, Repr, Inhabited

/-- The generic entry point. -/
def LibOp.symbol : LibOp → Kraken.Label
  | .load => "__atomic_load" | .store => "__atomic_store" | .exchange => "__atomic_exchange"
  | .compareExchange => "__atomic_compare_exchange"

/-- The integer argument registers of the psABI, in order. -/
def argRegs : List Reg64 := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- A libatomic call: the argument setup, the call, the symbol to declare (an undefined global
function), and what the whole may change (every caller-saved register, as for any call). -/
structure LibCall where
  op : LibOp
  setup : Verified Unit
  call : Code
  symbol : Symbol

def LibCall.items (c : LibCall) : List (Item x86_64) := c.setup.items ++ Emit.items c.call

/-- The arguments of the call, after the size: operand addresses, then orders. -/
def libArgs (n : Nat) (addrs : List Addr) (ords : List Order) : List (Reg64 × Arg) :=
  argRegs.zip (.imm (Int64.ofNat n) :: addrs.map .addr ++ ords.map fun o => .imm (Int64.ofNat o.toNat))

/-- **A libatomic call** for an `n`-byte object.
* `load`: `addrs = [obj, ret]`, `ords = [order]`;
* `store`: `addrs = [obj, val]`, `ords = [order]`;
* `exchange`: `addrs = [obj, val, ret]`, `ords = [order]`;
* `compareExchange`: `addrs = [obj, expected, desired]`, `ords = [success, failure]`; the
  result (the success flag) is in `%al`.
`pre` is whether the symbol is preemptible (PLT call under `pic`). Rejected: a wrong number of
operands, a displacement out of range, or an operand based on an argument register. -/
def libCall (cm : CodeModel) (pre : Bool) (op : LibOp) (n : Nat) (addrs : List Addr)
    (ords : List Order) : Except String LibCall := do
  let (na, no) := match op with
    | .load | .store => (2, 1) | .exchange => (3, 1) | .compareExchange => (3, 2)
  if addrs.length ≠ na ∨ ords.length ≠ no then
    .error s!"{op.symbol}: expects {na} operands and {no} orders"
  for a in addrs do checkAddr op.symbol a
  let args := libArgs n addrs ords
  if h : SetupOk args then
    return { op, setup := setupV args h, call := cm.call pre op.symbol,
             symbol := { name := op.symbol, binding := .global, type := .function } }
  else .error s!"{op.symbol}: an operand's base register is an argument register"

end LeanX86Asm.Atomic
