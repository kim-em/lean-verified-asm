/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Block.Spec
public import AArch64Asm.Atomic.Vocab
public import AArch64Asm.Linked
public import AArch64Asm.Program.CodeModel

/-!
# Atomics on AArch64: libatomic calls

Atomic objects of a size `n` the inline blocks do not cover, `0 < n < 2 ^ 64` other than 1, 2, 4,
8 and 16, go through libatomic's generic entry points, called like any C function (AAPCS64: the
arguments in `x0`–`x5`, `n` as a `size_t` in `x0`, the orders as the `__ATOMIC_*` constants,
`Order.toNat`). The entry points take the operands by address:

| operation        | call                                                                   |
|------------------|------------------------------------------------------------------------|
| load             | `void __atomic_load(size_t n, void *obj, void *ret, int order)`        |
| store            | `void __atomic_store(size_t n, void *obj, void *val, int order)`       |
| exchange         | `void __atomic_exchange(size_t n, void *obj, void *val, void *ret, int order)` |
| compare_exchange | `bool __atomic_compare_exchange(size_t n, void *obj, void *exp, void *des, int success, int failure)` (the flag in the low byte of `w0`) |

**The compare-exchange's flag** is a C `bool`, which AAPCS64 returns in the low byte of `w0`
only: bits 8 and up of `x0` are unspecified, so a caller must test the low byte (`tst w0, #0xff`
or `uxtb`), not all of `w0`. The return theorem of step 20.19b says the same.

Unlike x86-64 (`X86Asm.Atomic.LibOp`), there are no 16-byte entry points: AArch64's 16-byte
operations are always inline. The sizes 1, 2, 4, 8 and 16 are the inline blocks', and an object
and every access to it must agree on going through libatomic, which may use a lock for it.

**What is refused** (`libCall`, characterised by `libCall_isOk_iff`):

* `fetch_op` and the read-modify-writes (`LibReq.fetchOp`, `LibReq.rmw`): libatomic's generic
  interface has no such entry point, and C defines them only on integer types, whose sizes are
  inline;
* `n = 0`, `n ≥ 2 ^ 64` (it does not fit `size_t`), and the inline sizes (`LibSpec.sizeOk`);
* buffers that cannot all be disjoint: `k` buffers of `n` bytes with `k · n > 2 ^ 64`
  (`LibSpec.fitsB`), whatever their bases;
* a displacement outside the signed 64-bit range (`Block.Addr.dispOk`);
* an `sp`-based buffer with a negative displacement (`LibSpec.belowSp`): AAPCS64 has no red
  zone, so it lies in stack space the callee may use;
* two operand buffers that visibly overlap (`LibSpec.overlap`). The `n`-byte buffers the
  postcondition distinguishes must be pairwise separate, and separate from the object: `obj, ret`
  (load), `obj, val` (store), `obj, val, ret` (exchange), and `obj, exp, des`
  (compare-exchange). An exchange with `val = ret` could not both keep the input and return the
  old value there. Overlap through different base registers cannot be seen here; the
  call-boundary contracts require the buffers separate (`⋆`), as flat, untagged addresses, and
  clear of the callee's stack space (`LibSpec.BuffersOk`, "The buffers' run-time premises"
  below);
* memory orders C11 does not allow for the operation (`LibSpec.ordersOk`);
* an operand whose base register is an argument register the setup has already written when
  the operand's address is computed: an earlier argument's, or its own (`SetupOk`). A register
  written later may be a base: a load's object may be based on `x3`, which the order is
  written to after the object's address is in `x1`.

**The block** is the argument setup (`setupV`, a `Verified` fragment: afterwards `x0`, `x1`, …
hold the arguments in AAPCS64's order, `setup_spec`) followed by `bl sym` (`LibCall.call`, the
`Emit.callSeq` of a name that is not nullable; a libatomic entry point is never defined in the
unit). Each argument is one of:

* an immediate (`Arg.imm`: the size and the orders), by `movz`/`movk` (`Frame.movInto`);
* an address `[base, #disp]` (`Arg.addr`), by `add`/`sub` of a 12-bit displacement, or
  `movz`/`movk` of the displacement and an extended `add` (`Block.setup`), with `sp` allowed as
  the base.

The setup is straight-line, label-free and resolver-free (`resolverFreeB_setupProg`), writes
only its destination registers, and leaves memory, `sp` and NZCV unchanged. The call-boundary
theorems, through the linked call (`Link.linkedCall`, `Call26At` and `Veneer`) and libatomic's
contracts, are step 20.19b's (`AArch64Asm.Link.LibAtomic`).
-/

@[expose] public section

open Kraken (WellFormedLayout)
open Kraken.AArch64
open VerifiedAsm

namespace AArch64Asm.Atomic

open Block (Addr)

/-! ## Argument setup -/

/-- An argument: an immediate (`movz`/`movk`), or an address (`add`/`sub`, or `movz`/`movk`
and `add`). -/
inductive Arg where
  | imm (v : Nat)
  | addr (a : Addr)
  deriving DecidableEq, Repr, Inhabited

namespace Arg

/-- The argument's value in state `s`: an immediate modulo `2 ^ 64`, or the address. -/
def val : Arg → MachineData → BitVec 64
  | .imm v, _ => BitVec.ofNat 64 v
  | .addr a, s => a.val s

/-- The general-purpose registers the argument's value depends on (an `sp` base is not one). -/
def reads : Arg → List XReg
  | .imm _ => []
  | .addr a => match a.base with
    | .reg r => [r]
    | .SP => []

/-- The code that puts the argument in `r`. -/
def ins (r : XReg) : Arg → Code
  | .imm v => Frame.movInto r v
  | .addr a => Block.setup a r

theorem val_congr (x : Arg) {s s' : MachineData}
    (h : ∀ b ∈ x.reads, s'.regs.getXReg b = s.regs.getXReg b) (hsp : s'.regs.SP = s.regs.SP) :
    x.val s' = x.val s := by
  cases x with
  | imm => rfl
  | addr a =>
    simp only [val, Block.Addr.val]
    rcases hb : a.base with r | _
    · simp only [reads, hb, List.mem_singleton, forall_eq] at h
      simp [h]
    · simp [hsp]

theorem base_ne {a : Addr} {r : XReg} (h : r ∉ (Arg.addr a).reads) : a.base ≠ .reg r := by
  intro hb
  simp [reads, hb] at h

theorem usedLabels_ins (r : XReg) (x : Arg) : (x.ins r).flatMap Directive.usedLabels = [] := by
  cases x with
  | imm v => exact Block.usedLabels_movInto r v
  | addr a => exact Block.usedLabels_setup a r

theorem resolverFreeB_movInto (r : XReg) (n : Nat) : resolverFreeB (Frame.movInto r n) = true := by
  unfold Frame.movInto
  split
  · rfl
  · simp only [resolverFreeB, List.all_cons, List.all_map, Bool.and_eq_true, List.all_eq_true]
    exact ⟨rfl, fun _ _ => rfl⟩

theorem resolverFreeB_ins (r : XReg) (x : Arg) : resolverFreeB (x.ins r) = true := by
  cases x with
  | imm v => exact resolverFreeB_movInto r v
  | addr a =>
    simp only [ins, Block.setup]
    split
    · rfl
    split
    · rfl
    simp only [resolverFreeB, List.all_append, Bool.and_eq_true]
    exact ⟨resolverFreeB_movInto r _, rfl⟩

/-- **One argument**: `r` holds its value, memory is unchanged, and only `r` changed. `r` must not
be the base of an address. -/
theorem ins_spec (r : XReg) (x : Arg) (hx : r ∉ x.reads) [l : WellFormedLayout (x.ins r)] :
    Kraken.FragmentSpec step1 (x.ins r) (fun _ => True)
      (fun s s' => (s'.regs.getXReg r).toBitVec = x.val s ∧ s'.dmem = s.dmem ∧
        ({ xregs := [r] } : Clobbers).Agree s s') := by
  cases x with
  | imm v => exact @Block.movInto_spec r v l
  | addr a => exact @Block.setup_spec a r (base_ne hx) l

end Arg

/-- The setup code: each argument's code, in order. -/
def setupProg (args : List (XReg × Arg)) : Code :=
  args.flatMap fun (r, x) => x.ins r

theorem setupProg_cons (r : XReg) (x : Arg) (rest : List (XReg × Arg)) :
    setupProg ((r, x) :: rest) = x.ins r ++ setupProg rest := rfl

/-- No argument reads a register the setup has already written when its code runs: neither a
register of `w` (written before it) nor its own destination, which `Block.setup` and
`movInto` may write before reading the base. A register written later is read before it
changes, so it may be read. -/
def readsOk : List XReg → List (XReg × Arg) → Bool
  | _, [] => true
  | w, (r, x) :: rest =>
    x.reads.all (fun b => decide (b ≠ r) && w.all fun d => decide (b ≠ d)) && readsOk (r :: w) rest

theorem readsOk_cons {w : List XReg} {r : XReg} {x : Arg} {rest : List (XReg × Arg)} :
    readsOk w ((r, x) :: rest) = true ↔
      (∀ b ∈ x.reads, b ≠ r ∧ ∀ d ∈ w, b ≠ d) ∧ readsOk (r :: w) rest = true := by
  simp [readsOk, List.all_eq_true]

theorem readsOk_mono : ∀ {args : List (XReg × Arg)} {w w' : List XReg},
    readsOk w args = true → (∀ d ∈ w', d ∈ w) → readsOk w' args = true
  | [], _, _, _, _ => rfl
  | (r, x) :: rest, w, w', h, hw => by
    obtain ⟨h₁, h₂⟩ := readsOk_cons.mp h
    refine readsOk_cons.mpr ⟨fun b hb => ⟨(h₁ b hb).1, fun d hd => (h₁ b hb).2 d (hw d hd)⟩,
      readsOk_mono h₂ fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hw d hd)

theorem readsOk_avoid : ∀ {args : List (XReg × Arg)} {w : List XReg},
    readsOk w args = true → ∀ p ∈ args, ∀ b ∈ p.2.reads, ∀ d ∈ w, b ≠ d
  | [], _, _, p, hp => nomatch hp
  | (r, x) :: rest, w, h, p, hp => by
    obtain ⟨h₁, h₂⟩ := readsOk_cons.mp h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact fun b hb => (h₁ b hb).2
    · exact fun b hb d hd => readsOk_avoid h₂ p hp b hb d (List.mem_cons_of_mem _ hd)

/-- The arguments can be set up in order: distinct destination registers, and no argument reads
a register written before its own code, or its own destination (`readsOk`). -/
def SetupOk (args : List (XReg × Arg)) : Prop :=
  (args.map Prod.fst).Nodup ∧ readsOk [] args = true

instance (args : List (XReg × Arg)) : Decidable (SetupOk args) := by
  unfold SetupOk; infer_instance

theorem usedLabels_setupProg (args : List (XReg × Arg)) :
    (setupProg args).flatMap Directive.usedLabels = [] := by
  induction args with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨r, x⟩ := p
    rw [setupProg_cons, List.flatMap_append, Arg.usedLabels_ins, ih]; rfl

theorem closed_setupProg (args : List (XReg × Arg)) : machine.Closed (setupProg args) :=
  Block.usedLabels_nil (usedLabels_setupProg args)

/-- The setup reads no relocation (`resolverFreeB`), so it runs alike under every resolver
(`resolverFree_of_resolverFreeB`). -/
theorem resolverFreeB_setupProg (args : List (XReg × Arg)) :
    resolverFreeB (setupProg args) = true := by
  induction args with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨r, x⟩ := p
    rw [setupProg_cons]
    simp only [resolverFreeB, List.all_append, Bool.and_eq_true] at ih ⊢
    exact ⟨Arg.resolverFreeB_ins r x, ih⟩

/-- **The argument setup**: afterwards every destination register holds its argument's value
(in the initial state), memory is unchanged, and only the destination registers changed (so
`sp`, NZCV, the pointer-authentication state and `TPIDR_EL0` are as they were). -/
theorem setup_spec : ∀ (args : List (XReg × Arg)) (_ : SetupOk args)
    [WellFormedLayout (setupProg args)],
    Kraken.FragmentSpec step1 (setupProg args) (fun _ => True)
      (fun s s' => (∀ p ∈ args, (s'.regs.getXReg p.1).toBitVec = p.2.val s) ∧
        s'.dmem = s.dmem ∧ ({ xregs := args.map Prod.fst } : Clobbers).Agree s s') := by
  intro args
  induction args with
  | nil =>
    intro _ l
    refine FragmentSpec.weaken machine (@FragmentSpec.nil machine l _) (fun _ h => h) ?_
    intro s s' _ e
    subst e
    exact ⟨fun _ h => (nomatch h), rfl, Clobbers.Agree.refl _ _⟩
  | cons p rest ih =>
    intro h _
    obtain ⟨r, x⟩ := p
    obtain ⟨hnd, hrd⟩ := h
    have hnd' : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    have hr : r ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
    obtain ⟨hx₁, hrd'⟩ := readsOk_cons.mp hrd
    have hok : SetupOk rest := ⟨hnd', readsOk_mono hrd' fun _ h => nomatch h⟩
    have hx : r ∉ x.reads := fun hb => (hx₁ r hb).1 rfl
    refine FragmentSpec.of_eq machine (setupProg_cons r x rest) ?_
    intro l
    refine Block.seq' (l := l) (Block.usedLabels_nil (Arg.usedLabels_ins r x))
      (closed_setupProg rest) (@Arg.ins_spec r x hx (layoutLeft l)) (fun _ _ => trivial) ?_
    intro s _
    refine FragmentSpec.weaken machine (@ih hok (layoutRight l)) (fun _ _ => trivial) ?_
    intro s₁ s₃ ⟨h₁, hm₁, ha₁⟩ ⟨h₃, hm₃, ha₃⟩
    refine ⟨fun p hp => ?_, hm₃.trans hm₁, Block.agree_trans_xregs ha₁ ha₃ (fun b hb => ?_)⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · rw [ha₃.1 _ hr]; exact h₁
      · rw [h₃ p hp]
        exact Arg.val_congr p.2
          (fun b hb => ha₁.1 b fun hm => readsOk_avoid hrd' p hp b hb r List.mem_cons_self
            (List.mem_singleton.mp hm))
          (ha₁.2.1 rfl)
    · rcases hb with hb | hb
      · rw [List.mem_singleton.mp hb]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hb

/-- The setup as a `Verified` fragment (`setup_spec`). -/
def setupV (args : List (XReg × Arg)) (h : SetupOk args) : Verified Unit where
  prog := setupProg args
  clobbers := { xregs := args.map Prod.fst }
  pre _ _ _ := True
  post _ _ s s' := (∀ p ∈ args, (s'.regs.getXReg p.1).toBitVec = p.2.val s) ∧ s'.dmem = s.dmem
  closed := closed_setupProg args
  spec _ _ s hs := FragmentSpec.weaken machine (Q' := fun s s' =>
      ((∀ p ∈ args, (s'.regs.getXReg p.1).toBitVec = p.2.val s) ∧ s'.dmem = s.dmem) ∧
        ({ xregs := args.map Prod.fst } : Clobbers).Agree s s')
    (setup_spec args h) (fun _ h => h) (fun _ _ _ ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂⟩, h₃⟩) s hs

/-! ## The calls -/

/-- The generic libatomic operations. -/
inductive LibOp where
  | load | store | exchange | compareExchange
  deriving DecidableEq, Repr, Inhabited

/-- The entry point. -/
def LibOp.symbol : LibOp → Kraken.Label
  | .load => "__atomic_load" | .store => "__atomic_store" | .exchange => "__atomic_exchange"
  | .compareExchange => "__atomic_compare_exchange"

/-- The integer argument registers the generic entry points use, in AAPCS64's order. -/
def argRegs : List XReg := [.X0, .X1, .X2, .X3, .X4, .X5]

/-- An order as an argument: its `__ATOMIC_*` constant. -/
def ordArg (o : Order) : Arg := .imm o.toNat

/-- The arguments of a generic entry point: the size, the operand addresses, the orders. -/
def genericArgs (n : Nat) (addrs : List Addr) (ords : List Order) : List (XReg × Arg) :=
  argRegs.zip (.imm n :: addrs.map .addr ++ ords.map ordArg)

/-- The sizes the inline blocks serve, and libatomic's generic entry points do not. -/
def inlineSize (n : Nat) : Bool := n == 1 || n == 2 || n == 4 || n == 8 || n == 16

/-- **What a libatomic call does**: the operation, the size `n` and the operands. The entry
point (`LibSpec.op`), the arguments (`LibSpec.args`) and the call-boundary theorems all come
from it, so a call and the contract it is proved against cannot disagree:
`load n obj ret`, `store n obj val`, `exchange n obj val ret`, and `compareExchange n obj exp
des` (the flag in the low byte of `w0`). -/
inductive LibSpec where
  | load (n : Nat) (obj ret : Addr) (o : Order)
  | store (n : Nat) (obj val : Addr) (o : Order)
  | exchange (n : Nat) (obj val ret : Addr) (o : Order)
  | compareExchange (n : Nat) (obj exp des : Addr) (success failure : Order)
  deriving DecidableEq, Repr

namespace LibSpec

/-- The entry point's operation. -/
def op : LibSpec → LibOp
  | .load .. => .load | .store .. => .store | .exchange .. => .exchange
  | .compareExchange .. => .compareExchange

/-- The object's size in bytes, the size of every operand buffer. -/
def size : LibSpec → Nat
  | .load n .. | .store n .. | .exchange n .. | .compareExchange n .. => n

/-- The operand buffers, the object first: the `n`-byte buffers that must be pairwise
separate. -/
def addrs : LibSpec → List Addr
  | .load _ obj ret _ => [obj, ret]
  | .store _ obj val _ => [obj, val]
  | .exchange _ obj val ret _ => [obj, val, ret]
  | .compareExchange _ obj exp des _ _ => [obj, exp, des]

/-- The memory orders, in argument order. -/
def orders : LibSpec → List Order
  | .load _ _ _ o | .store _ _ _ o | .exchange _ _ _ _ o => [o]
  | .compareExchange _ _ _ _ o f => [o, f]

/-- The arguments, in `x0`, `x1`, …: the size, the buffers' addresses, the orders. -/
def args (sp : LibSpec) : List (XReg × Arg) := genericArgs sp.size sp.addrs sp.orders

/-- The memory orders are a combination C11 allows: a load's not release or acq_rel, a store's
relaxed, release or seq_cst, a compare-exchange's failure order neither release nor acq_rel and
no stronger than its success order (`Order.loadOk`, `storeOk`, `casOk`). -/
def ordersOk : LibSpec → Bool
  | .load _ _ _ o => o.loadOk
  | .store _ _ _ o => o.storeOk
  | .exchange .. => true
  | .compareExchange _ _ _ _ o f => Order.casOk o f

/-- The size is one libatomic's generic entry points serve here: `0 < n < 2 ^ 64` (`n` is a
`size_t`), and not an inline size (`inlineSize`). -/
def sizeOk (sp : LibSpec) : Bool :=
  decide (0 < sp.size) && decide (sp.size < 2 ^ 64) && !inlineSize sp.size

/-- The `n` bytes at `a` and at `b` visibly overlap: the same base register, and the
displacements, taken modulo `2 ^ 64` as the address computation does (`Addr.val`), less than `n`
apart in either direction. -/
def visiblyOverlap (n : Nat) (a b : Addr) : Bool :=
  let δ := (BitVec.ofInt 64 a.disp - BitVec.ofInt 64 b.disp).toNat
  decide (a.base = b.base) && (decide (δ < n) || decide (2 ^ 64 - δ < n))

/-- Some pair of elements of the list satisfies `f`. -/
def anyPair (f : Addr → Addr → Bool) : List Addr → Bool
  | [] => false
  | a :: rest => rest.any (f a) || anyPair f rest

/-- Two operand buffers visibly overlap (`visiblyOverlap`): for example `exchange n obj val
val`, or a compare-exchange whose expected buffer overlaps the object. -/
def overlap (sp : LibSpec) : Bool := anyPair (visiblyOverlap sp.size) sp.addrs

/-- The buffers can be pairwise disjoint at all: `k` buffers of `n` bytes need `k · n` bytes,
at most the `2 ^ 64` of the address space. A compare-exchange of `2 ^ 63` bytes, say, cannot
have three disjoint buffers whatever their bases. -/
def fitsB (sp : LibSpec) : Bool := decide (sp.addrs.length * sp.size ≤ 2 ^ 64)

/-- An `sp`-based buffer starts below `sp` (a negative displacement): it reaches into the
stack space the callee may use, since AAPCS64 has no red zone. The run-time premise is
`LibSpec.StackApart`; this is the part a static check can see. -/
def belowSp (sp : LibSpec) : Bool :=
  sp.addrs.any fun a => decide (a.base = .SP) && decide (a.disp < 0)

/-- The operands are well-formed: the size (`sizeOk`), the buffers able to fit (`fitsB`), every
displacement a signed 64-bit number (`Addr.dispOk`), no `sp`-based buffer below `sp`
(`belowSp`), and no two operand buffers visibly overlapping (`overlap`). -/
def shapeOk (sp : LibSpec) : Bool :=
  sp.sizeOk && sp.fitsB && sp.addrs.all (·.dispOk) && !sp.belowSp && !sp.overlap

/-- Why `libCall` refuses `sp` (the first reason), or `none`. -/
def reason? (sp : LibSpec) : Option String :=
  let sym := sp.op.symbol
  let n := sp.size
  if n = 0 then some s!"{sym}: size 0 (no object)"
  else if 2 ^ 64 ≤ n then some s!"{sym}: the size {n} does not fit size_t"
  else if inlineSize n then
    some s!"{sym}: {n} bytes is an inline size (1, 2, 4, 8 or 16): use the inline block"
  else if !sp.fitsB then
    some s!"{sym}: {sp.addrs.length} disjoint buffers of {n} bytes do not fit in the 2^64-byte address space"
  else if !sp.addrs.all (·.dispOk) then
    some s!"{sym}: a displacement does not fit 64 bits"
  else if sp.belowSp then
    some s!"{sym}: an sp-based buffer starts below sp, in the callee's stack space (AAPCS64 has no red zone)"
  else if sp.overlap then some s!"{sym}: two operand buffers overlap (they must be disjoint)"
  else if !sp.ordersOk then some s!"{sym}: memory orders C11 does not allow for this operation"
  else if ¬SetupOk sp.args then
    some s!"{sym}: an operand's base register is an argument register the setup has already written"
  else none

@[simp] theorem size_load (n : Nat) (obj ret : Addr) (o : Order) :
    (LibSpec.load n obj ret o).size = n := rfl
@[simp] theorem size_store (n : Nat) (obj val : Addr) (o : Order) :
    (LibSpec.store n obj val o).size = n := rfl
@[simp] theorem size_exchange (n : Nat) (obj val ret : Addr) (o : Order) :
    (LibSpec.exchange n obj val ret o).size = n := rfl
@[simp] theorem size_compareExchange (n : Nat) (obj exp des : Addr) (o f : Order) :
    (LibSpec.compareExchange n obj exp des o f).size = n := rfl

/-- The load's arguments: `x0 = n`, `x1 = obj`, `x2 = ret`, `x3 = order`. -/
theorem args_load (n : Nat) (obj ret : Addr) (o : Order) :
    (LibSpec.load n obj ret o).args =
      [(.X0, .imm n), (.X1, .addr obj), (.X2, .addr ret), (.X3, ordArg o)] := rfl

/-- The store's arguments: `x0 = n`, `x1 = obj`, `x2 = val`, `x3 = order`. -/
theorem args_store (n : Nat) (obj val : Addr) (o : Order) :
    (LibSpec.store n obj val o).args =
      [(.X0, .imm n), (.X1, .addr obj), (.X2, .addr val), (.X3, ordArg o)] := rfl

/-- The exchange's arguments: `x0 = n`, `x1 = obj`, `x2 = val`, `x3 = ret`, `x4 = order`. -/
theorem args_exchange (n : Nat) (obj val ret : Addr) (o : Order) :
    (LibSpec.exchange n obj val ret o).args =
      [(.X0, .imm n), (.X1, .addr obj), (.X2, .addr val), (.X3, .addr ret), (.X4, ordArg o)] :=
  rfl

/-- The compare-exchange's arguments: `x0 = n`, `x1 = obj`, `x2 = exp`, `x3 = des`,
`x4 = success`, `x5 = failure`. -/
theorem args_compareExchange (n : Nat) (obj exp des : Addr) (o f : Order) :
    (LibSpec.compareExchange n obj exp des o f).args =
      [(.X0, .imm n), (.X1, .addr obj), (.X2, .addr exp), (.X3, .addr des), (.X4, ordArg o),
        (.X5, ordArg f)] := rfl

/-- Every argument goes in an argument register (`argRegs`). -/
theorem args_argRegs (sp : LibSpec) : ∀ p ∈ sp.args, p.1 ∈ argRegs := by
  cases sp <;>
    simp [args_load, args_store, args_exchange, args_compareExchange, argRegs]

/-- The registers the setup writes: the first `1 + #buffers + #orders` argument registers (so
`genericArgs`'s `zip` drops no argument). -/
theorem args_fst (sp : LibSpec) :
    sp.args.map Prod.fst = argRegs.take (1 + sp.addrs.length + sp.orders.length) := by
  cases sp <;> rfl

theorem reason?_eq_none_iff (sp : LibSpec) :
    sp.reason? = none ↔ sp.ordersOk = true ∧ sp.shapeOk = true ∧ SetupOk sp.args := by
  unfold reason?
  by_cases h0 : sp.size = 0
  · simp [h0, shapeOk, sizeOk]
  by_cases h1 : 2 ^ 64 ≤ sp.size
  · have : ¬sp.size < 2 ^ 64 := by omega
    simp [h0, h1, this, shapeOk, sizeOk]
  have h1' : sp.size < 2 ^ 64 := by omega
  have h0' : 0 < sp.size := by omega
  by_cases h2 : inlineSize sp.size = true
  · simp [h0, h1, h2, shapeOk, sizeOk]
  by_cases h7 : sp.fitsB = true
  rotate_left
  · simp [h0, h1, h2, h7, shapeOk, sizeOk]
  by_cases h3 : sp.addrs.all (·.dispOk) = true
  rotate_left
  · simp [h0, h1, h2, h3, h7, shapeOk, sizeOk]
  by_cases h8 : sp.belowSp = true
  · simp [h0, h1, h2, h3, h7, h8, shapeOk, sizeOk]
  by_cases h4 : sp.overlap = true
  · simp [h0, h1, h2, h3, h4, h7, h8, shapeOk, sizeOk]
  by_cases h5 : sp.ordersOk = true
  · by_cases h6 : SetupOk sp.args <;>
      simp [h0, h1, h0', h1', h2, h3, h4, h5, h6, h7, h8, shapeOk, sizeOk]
  · simp [h0, h1, h2, h3, h4, h5, h7, h8, shapeOk, sizeOk]

end LibSpec

/-- **A request for an atomic operation on an object of a size libatomic serves**: one of the
four generic calls (`call`), or a `fetch_op` (`fetchOp op n obj val ret o`: the old value to
`ret`) or a read-modify-write (`rmw op n obj val o`), which have no generic entry point and are
refused (`libCall`). -/
inductive LibReq where
  | call (sp : LibSpec)
  | fetchOp (op : RmwOp) (n : Nat) (obj val ret : Addr) (o : Order)
  | rmw (op : RmwOp) (n : Nat) (obj val : Addr) (o : Order)
  deriving Repr

/-- A libatomic call: its specification, with the arguments set up in order (`SetupOk`), valid
memory orders and well-formed operands (`LibSpec.shapeOk`). The setup changes only the argument
registers it writes (`setupV`'s clobbers); the call itself may change whatever an AAPCS64 callee
may, which the call-boundary summary of step 20.19b states. -/
structure LibCall where
  spec : LibSpec
  ok : SetupOk spec.args
  orders : spec.ordersOk = true
  shape : spec.shapeOk = true

namespace LibCall

variable (c : LibCall)

abbrev op : LibOp := c.spec.op

abbrev args : List (XReg × Arg) := c.spec.args

/-- The argument setup, as a `Verified` fragment. -/
def setup : Verified Unit := setupV c.args c.ok

/-- The call: `bl sym` (`Emit.callSeq` of a name that is not nullable). -/
def call : Code := Emit.callSeq .branch c.op.symbol c.op.symbol

/-- The call is `CodeModel.call`'s for a name that is not nullable, under every code model and
for every skip label (which the `bl` form does not use): the sequence the linked-call
lowering (`Link.call_correct`) is about. -/
theorem call_eq (cm : CodeModel) (skip : Kraken.Label) :
    c.call = CodeModel.call cm false c.op.symbol skip := rfl

/-- The whole call's code. -/
def prog : Code := setupProg c.args ++ c.call

theorem prog_eq : c.prog = c.setup.prog ++ c.call := rfl

/-- The symbol to declare: an undefined global function. -/
def symbol : Symbol := { name := c.op.symbol, binding := .global, type := .function }

/-- The call's code as program items. -/
def items : List Item := Emit.items c.prog

end LibCall

/-- **A libatomic call** for the request `r`. Refused, with the reason (`LibSpec.reason?`): a
`fetch_op` or read-modify-write; a size of 0, of `2 ^ 64` or more, or an inline size (1, 2, 4,
8 or 16); a displacement out of range; two operand buffers that visibly overlap; memory orders
C11 does not allow; or an operand whose base register is an argument register. Characterised
by `libCall_eq_ok_iff` and `libCall_isOk_iff`. -/
def libCall : LibReq → Except String LibCall
  | .fetchOp op n .. =>
    .error s!"__atomic_fetch_{op.name} ({n} bytes): libatomic has no generic fetch_op; fetch_op is inline only, at 1, 2, 4, 8 and 16 bytes"
  | .rmw op n .. =>
    .error s!"atomic {op.name} ({n} bytes): libatomic has no generic read-modify-write; it is inline only, at 1, 2, 4, 8 and 16 bytes"
  | .call sp =>
    if h : sp.ordersOk = true ∧ sp.shapeOk = true ∧ SetupOk sp.args then
      .ok { spec := sp, ok := h.2.2, orders := h.1, shape := h.2.1 }
    else .error (sp.reason?.getD s!"{sp.op.symbol}: refused")

/-! ## The refusals' characterisation -/

/-- **What `libCall` returns is its request's call**, and every valid call is accepted: the
result determines the request, and the request the result. -/
theorem libCall_eq_ok_iff {r : LibReq} {c : LibCall} : libCall r = .ok c ↔ r = .call c.spec := by
  constructor
  · intro h
    cases r with
    | fetchOp => simp [libCall] at h
    | rmw => simp [libCall] at h
    | call sp =>
      simp only [libCall] at h
      split at h
      · cases h; rfl
      · cases h
  · rintro rfl
    simp [libCall, c.orders, c.shape, c.ok]

/-- The conditions `libCall` checks, spelled out (`LibSpec.shapeOk` and the rest). -/
def LibSpec.Valid (sp : LibSpec) : Prop :=
  0 < sp.size ∧ sp.size < 2 ^ 64 ∧ inlineSize sp.size = false ∧
    sp.addrs.length * sp.size ≤ 2 ^ 64 ∧ sp.addrs.all (·.dispOk) = true ∧
    sp.belowSp = false ∧ sp.overlap = false ∧ sp.ordersOk = true ∧ SetupOk sp.args

theorem LibSpec.valid_iff (sp : LibSpec) :
    sp.Valid ↔ sp.ordersOk = true ∧ sp.shapeOk = true ∧ SetupOk sp.args := by
  simp only [Valid, shapeOk, sizeOk, fitsB, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · rintro ⟨h0, h1, h2, h7, h3, h8, h4, h5, h6⟩
    exact ⟨h5, ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h7⟩, h3⟩, h8⟩, h4⟩, h6⟩
  · rintro ⟨h5, ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h7⟩, h3⟩, h8⟩, h4⟩, h6⟩
    exact ⟨h0, h1, h2, h7, h3, h8, h4, h5, h6⟩

theorem LibCall.valid (c : LibCall) : c.spec.Valid :=
  (LibSpec.valid_iff _).mpr ⟨c.orders, c.shape, c.ok⟩

/-- **The characterisation**: `libCall` accepts exactly the generic calls whose size is
`0 < n < 2 ^ 64` and not inline, whose buffers fit the address space together, whose
displacements are signed 64-bit numbers, with no `sp`-based buffer below `sp`, whose operand
buffers do not visibly overlap, whose orders C11 allows, and whose arguments can be set up in
order (`LibSpec.Valid`). -/
theorem libCall_isOk_iff (r : LibReq) :
    (∃ c, libCall r = .ok c) ↔ ∃ sp, r = .call sp ∧ sp.Valid := by
  constructor
  · rintro ⟨c, h⟩
    exact ⟨c.spec, libCall_eq_ok_iff.mp h, c.valid⟩
  · rintro ⟨sp, rfl, hv⟩
    obtain ⟨h5, hs, h6⟩ := (LibSpec.valid_iff sp).mp hv
    exact ⟨{ spec := sp, ok := h6, orders := h5, shape := hs }, libCall_eq_ok_iff.mpr rfl⟩

/-- A refused call's message is the first reason `LibSpec.reason?` gives. -/
theorem libCall_call_error {sp : LibSpec} {e : String} (h : sp.reason? = some e) :
    libCall (.call sp) = .error e := by
  have hn : ¬(sp.ordersOk = true ∧ sp.shapeOk = true ∧ SetupOk sp.args) := fun hv => by
    rw [(LibSpec.reason?_eq_none_iff sp).mpr hv] at h; cases h
  simp [libCall, hn, h]

theorem libCall_refused {r : LibReq} (h : ∀ sp, r = .call sp → ¬sp.Valid) (c : LibCall) :
    libCall r ≠ .ok c := fun hc => by
  obtain ⟨sp, hr, hv⟩ := (libCall_isOk_iff r).mp ⟨c, hc⟩
  exact h sp hr hv

/-- `fetch_op` is refused at every size libatomic would serve. -/
theorem libCall_fetchOp (op : RmwOp) (n : Nat) (obj val ret : Addr) (o : Order) (c : LibCall) :
    libCall (.fetchOp op n obj val ret o) ≠ .ok c :=
  libCall_refused (fun _ h => by cases h) c

/-- So is a read-modify-write. -/
theorem libCall_rmw (op : RmwOp) (n : Nat) (obj val : Addr) (o : Order) (c : LibCall) :
    libCall (.rmw op n obj val o) ≠ .ok c :=
  libCall_refused (fun _ h => by cases h) c

/-- A size of 0 is refused. -/
theorem libCall_size_zero {sp : LibSpec} (h : sp.size = 0) (c : LibCall) :
    libCall (.call sp) ≠ .ok c :=
  libCall_refused (fun _ e hv => by cases e; unfold LibSpec.Valid at hv; have := hv.1; omega) c

/-- A size that does not fit `size_t` is refused. -/
theorem libCall_size_large {sp : LibSpec} (h : 2 ^ 64 ≤ sp.size) (c : LibCall) :
    libCall (.call sp) ≠ .ok c :=
  libCall_refused (fun _ e hv => by cases e; unfold LibSpec.Valid at hv; have := hv.2.1; omega) c

/-- An inline size (1, 2, 4, 8 or 16) is refused: the inline blocks serve it. -/
theorem libCall_inline {sp : LibSpec} (h : inlineSize sp.size = true) (c : LibCall) :
    libCall (.call sp) ≠ .ok c :=
  libCall_refused (fun _ e hv => by cases e; unfold LibSpec.Valid at hv; rw [h] at hv; exact Bool.noConfusion hv.2.2.1) c

/-- Buffers that cannot all be disjoint (`k · n > 2 ^ 64`) are refused. -/
theorem libCall_too_big {sp : LibSpec} (h : 2 ^ 64 < sp.addrs.length * sp.size) (c : LibCall) :
    libCall (.call sp) ≠ .ok c :=
  libCall_refused (fun _ e hv => by cases e; unfold LibSpec.Valid at hv; have := hv.2.2.2.1; omega) c

/-- An `sp`-based buffer below `sp` is refused. -/
theorem libCall_belowSp {sp : LibSpec} (h : sp.belowSp = true) (c : LibCall) :
    libCall (.call sp) ≠ .ok c :=
  libCall_refused (fun _ e hv => by
    cases e; unfold LibSpec.Valid at hv; rw [h] at hv; exact Bool.noConfusion hv.2.2.2.2.2.1) c

/-- Visibly overlapping operand buffers are refused. -/
theorem libCall_overlap {sp : LibSpec} (h : sp.overlap = true) (c : LibCall) :
    libCall (.call sp) ≠ .ok c :=
  libCall_refused (fun _ e hv => by
    cases e; unfold LibSpec.Valid at hv; rw [h] at hv; exact Bool.noConfusion hv.2.2.2.2.2.2.1) c

/-- Memory orders C11 does not allow are refused. -/
theorem libCall_orders {sp : LibSpec} (h : sp.ordersOk = false) (c : LibCall) :
    libCall (.call sp) ≠ .ok c :=
  libCall_refused (fun _ e hv => by
    cases e; unfold LibSpec.Valid at hv; rw [h] at hv; exact Bool.noConfusion hv.2.2.2.2.2.2.2.1) c

/-- An accepted call's size is one libatomic's generic entry points serve here, and its buffers
fit the address space together. -/
theorem LibCall.size_ok (c : LibCall) :
    0 < c.spec.size ∧ c.spec.size < 2 ^ 64 ∧ inlineSize c.spec.size = false ∧
      c.spec.addrs.length * c.spec.size ≤ 2 ^ 64 :=
  ⟨c.valid.1, c.valid.2.1, c.valid.2.2.1, c.valid.2.2.2.1⟩

/-- An accepted call has no `sp`-based buffer below `sp`, and its operand buffers do not visibly
overlap. -/
theorem LibCall.no_overlap (c : LibCall) : c.spec.belowSp = false ∧ c.spec.overlap = false :=
  ⟨c.valid.2.2.2.2.2.1, c.valid.2.2.2.2.2.2.1⟩

/-! ## The buffers' run-time premises

What the static checks cannot see, the call-boundary contracts (step 20.19b) take as premises,
about the state `s` the block starts in (the setup changes neither `sp` nor the bases):

* **Flat, untagged addresses** (`LibSpec.Untagged`). Every buffer's bytes have a zero top byte.
  With Top Byte Ignore, as in Linux user space, a tagged pointer reaches the address with its
  top byte cleared, so `[x9]` and `[x9, #(2^56 + 1)]` would overlap after translation although
  they are far apart as 64-bit values. The model does not translate addresses: it compares them
  flat, as 64-bit values modulo `2 ^ 64`, and requiring untagged buffers makes that comparison
  the translated one. The pairwise separation of the buffers (`⋆` in the contracts) is stated on
  these flat addresses.
* **Clear of the callee's stack** (`LibSpec.StackApart s A`). AAPCS64 has no red zone, so the
  callee may use the `A` bytes below `sp` for its own frame. No buffer may overlap them, or
  libatomic's result copy could overwrite the callee's data (or its frame the operands). The
  allowance `A` is a parameter, like the TLS resolver's. `libCall` refuses the case it can see,
  an `sp`-based buffer with a negative displacement (`LibSpec.belowSp`). -/

/-- The `m` bytes at `x` and the `k` bytes at `y` are disjoint, as flat 64-bit addresses
(modulo `2 ^ 64`). -/
def Apart (x : BitVec 64) (m : Nat) (y : BitVec 64) (k : Nat) : Prop :=
  ∀ i < m, ∀ j < k, x + BitVec.ofNat 64 i ≠ y + BitVec.ofNat 64 j

namespace LibSpec

/-- Every buffer is untagged in `s`: its `n` bytes lie below `2 ^ 56`, so their top byte is
zero and the flat addresses are the translated ones. -/
def Untagged (sp : LibSpec) (s : MachineData) : Prop :=
  ∀ a ∈ sp.addrs, (a.val s).toNat + sp.size ≤ 2 ^ 56

/-- No buffer overlaps the `A` bytes below `sp` in `s`, the callee's stack space. -/
def StackApart (sp : LibSpec) (s : MachineData) (A : Nat) : Prop :=
  ∀ a ∈ sp.addrs, Apart (a.val s) sp.size (s.regs.SP.toBitVec - BitVec.ofNat 64 A) A

/-- **The call's buffer premise**: the buffers untagged and clear of the callee's stack
space. Their pairwise separation is the contracts' `⋆`. -/
def BuffersOk (sp : LibSpec) (s : MachineData) (A : Nat) : Prop :=
  sp.Untagged s ∧ sp.StackApart s A

end LibSpec

end AArch64Asm.Atomic
