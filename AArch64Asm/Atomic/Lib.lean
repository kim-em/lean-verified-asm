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
or `uxtb`), not all of `w0`. The return contract (`Link.CasRet`, in `AArch64Asm.Link.LibAtomic`)
says the same (`Link.RetFlag`).

Unlike x86-64 (`X86Asm.Atomic.LibOp`), there are no 16-byte entry points: AArch64's 16-byte
operations are always inline. The sizes 1, 2, 4, 8 and 16 are the inline blocks', and an object
and every access to it must agree on going through libatomic, which may use a lock for it.

**What is refused** (`libCall`, characterised by `libCall_isOk_iff`):

* `fetch_op` and the read-modify-writes (`LibReq.fetchOp`, `LibReq.rmw`): libatomic's generic
  interface has no such entry point, and C defines them only on integer types, whose sizes are
  inline;
* `n = 0`, `n ≥ 2 ^ 64` (it does not fit `size_t`), and the inline sizes (`LibSpec.sizeOk`);
* buffers that cannot all be disjoint: `k` buffers of `n` bytes with `k · n > 2 ^ 56`, the
  untagged address space every buffer must lie in (`LibSpec.fitsB`), whatever their bases;
* a displacement outside the signed 64-bit range (`Block.Addr.dispOk`);
* an `sp`-based buffer with a negative displacement (`LibSpec.belowSp`). The API rule: an
  `sp`-based buffer is at or above `sp`, since below it is stack space the callee may use
  (AAPCS64 has no red zone); a buffer below the stack goes through a general-purpose register;
* buffers on one base that can never all be untagged (`LibSpec.spanOk`): for a register base,
  more than `2 ^ 56` from the lowest displacement to the end of the highest buffer; for `sp`, a
  buffer ending more than `2 ^ 56` above `sp`. Displacements are compared as integers, so a
  layout that fits only by wrapping the 64-bit addition is refused;
* two operand buffers that visibly overlap (`LibSpec.overlap`). The `n`-byte buffers the
  postcondition distinguishes must be pairwise separate, and separate from the object: `obj, ret`
  (load), `obj, val` (store), `obj, val, ret` (exchange), and `obj, exp, des`
  (compare-exchange). An exchange with `val = ret` could not both keep the input and return the
  old value there. Overlap through different base registers cannot be seen here; the
  call-boundary contracts require the buffers separate, untagged and clear of the inactive
  stack `[lim, sp)` (`LibSpec.BuffersOk`, "The buffers' run-time premises" below);
* memory orders C11 does not allow for the operation (`LibSpec.ordersOk`);
* an operand whose base register is an argument register the setup has already written when
  the operand's address is computed (`SetupOk`): an earlier argument's, or its own unless the
  address is a single `add` or `sub` (a displacement from −4095 to 4095), which reads the base
  before it writes. A register written later may be a base: a load's object may be based on
  `x3`, which the order is written to after the object's address is in `x1`.

**The block** is the argument setup (`setupV`, a `Verified` fragment: afterwards `x0`, `x1`, …
hold the arguments in AAPCS64's order, `setup_spec`) followed by `bl sym` (`LibCall.call`, the
`Emit.callSeq` of a name that is not nullable; a libatomic entry point is never defined in the
unit). Each argument is one of:

* an immediate (`Arg.imm`: the size and the orders), by `movz`/`movk` (`Frame.movInto`);
* an address `[base, #disp]` (`Arg.addr`), by `add`/`sub` of a 12-bit displacement, or
  `movz`/`movk` of the displacement and an extended `add` (`Block.setup`), with `sp` allowed as
  the base.

The setup is straight-line, label-free and resolver-free (`resolverFreeB_setupProg`), writes
only its destination registers, and leaves memory (the known and the UNKNOWN bytes, `memory`),
`sp`, NZCV and the exclusive monitor unchanged. The call-boundary
theorems, through the linked call (`Link.linkedCall`, `Call26At` and `Veneer`) and libatomic's
contracts, are in `AArch64Asm.Link.LibAtomic` (`Link.libCall_through` and the `*_through`
theorems).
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

/-- The argument's code is at most one instruction that reads before it writes: an immediate
(which reads nothing), or an address whose displacement is within 12 bits (`Block.setup`'s
single `add` or `sub`, from −4095 to 4095). Such an argument may be based on its own
destination; the `movz`/`movk` form writes the destination before it reads the base. -/
def short : Arg → Bool
  | .imm _ => true
  | .addr a => decide (-4096 < a.disp ∧ a.disp < 4096)

theorem base_short {a : Addr} {r : XReg} (h : r ∈ (Arg.addr a).reads → (Arg.addr a).short = true) :
    a.base = .reg r → -4096 < a.disp ∧ a.disp < 4096 := by
  intro hb
  have := h (by simp [reads, hb])
  simpa [short] using this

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

/-- **`t := base + disp`** (`Block.setup`) when the base may be `t` itself: then the
displacement is within 12 bits, and the single `add` or `sub` reads the base before it writes
`t`. Otherwise `Block.setup_spec`. -/
theorem setup_spec_self (a : Addr) (t : XReg)
    (hb : a.base = .reg t → -4096 < a.disp ∧ a.disp < 4096) [l : WellFormedLayout (Block.setup a t)] :
    Kraken.FragmentSpec step1 (Block.setup a t) (fun _ => True)
      (fun s s' => (s'.regs.getXReg t).toBitVec = a.val s ∧ memory s' = memory s ∧
        ({ xregs := [t] } : Clobbers).Agree s s') := by
  by_cases hbt : a.base = .reg t
  rotate_left
  · exact Block.setup_spec a t hbt
  have hd := hb hbt
  have hag : ∀ (s : MachineData) (v : BitVec 64),
      ({ xregs := [t] } : Clobbers).Agree s { s with regs := s.regs.setXReg t v } :=
    fun s v => Block.agree_xregs (fun r hr => getXReg_setXReg_ne _ _
      (fun h => hr (h ▸ List.mem_singleton_self _))) (SP_setXReg ..) rfl rfl rfl rfl rfl
  by_cases h1 : 0 ≤ a.disp ∧ a.disp < 4096
  · refine FragmentSpec.of_eq machine
      (show Block.setup a t = _ by unfold Block.setup; rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]) ?_
    intro l
    apply Block.spec_of_run
    intro s _
    refine Step.add_imm (k := 0) rfl (.done _ ⟨rfl, ?_, rfl, ?_⟩)
    · simp only [Frame.xs, setRegOrSp_low_reg, getXReg_setXReg_self, UInt64.toBitVec_ofBitVec,
        BitVec.setWidth_eq, Bool.false_eq_true, ite_false, immValue_S0, Block.Addr.baseOp,
        Block.getRegOrSp_low, Block.Addr.val]
      rw [Block.ofInt_int64_ofNat]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
      omega
    · simp only [Frame.xs, setRegOrSp_low_reg]; exact hag _ _
  · have h2 : -4096 < a.disp ∧ a.disp < 0 := by omega
    refine FragmentSpec.of_eq machine
      (show Block.setup a t = _ by
        unfold Block.setup
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]) ?_
    intro l
    apply Block.spec_of_run
    intro s _
    refine Step.sub_imm (k := 0) rfl (.done _ ⟨rfl, ?_, rfl, ?_⟩)
    · simp only [Frame.xs, setRegOrSp_low_reg, getXReg_setXReg_self, UInt64.toBitVec_ofBitVec,
        BitVec.setWidth_eq, Bool.false_eq_true, ite_false, immValue_S0, Block.Addr.baseOp,
        Block.getRegOrSp_low, Block.Addr.val]
      rw [Block.ofInt_int64_ofNat]
      have e : BitVec.ofInt 64 a.disp = - BitVec.ofNat 64 (-a.disp).toNat := by
        have hd : a.disp = -(((-a.disp).toNat : Nat) : Int) := by omega
        conv => lhs; rw [hd]
        rw [BitVec.ofInt_neg, BitVec.ofInt_natCast]
      rw [e, BitVec.sub_eq_add_neg]
    · simp only [Frame.xs, setRegOrSp_low_reg]; exact hag _ _

/-- **One argument**: `r` holds its value, memory is unchanged, and only `r` changed. `r` may be
the base of an address only for a short argument (`short`: one `add` or `sub`). -/
theorem ins_spec (r : XReg) (x : Arg) (hx : r ∈ x.reads → x.short = true)
    [l : WellFormedLayout (x.ins r)] :
    Kraken.FragmentSpec step1 (x.ins r) (fun _ => True)
      (fun s s' => (s'.regs.getXReg r).toBitVec = x.val s ∧ memory s' = memory s ∧
        ({ xregs := [r] } : Clobbers).Agree s s') := by
  cases x with
  | imm v => exact @Block.movInto_spec r v l
  | addr a => exact @setup_spec_self a r (base_short hx) l

end Arg

/-- The setup code: each argument's code, in order. -/
def setupProg (args : List (XReg × Arg)) : Code :=
  args.flatMap fun (r, x) => x.ins r

theorem setupProg_cons (r : XReg) (x : Arg) (rest : List (XReg × Arg)) :
    setupProg ((r, x) :: rest) = x.ins r ++ setupProg rest := rfl

/-- No argument reads a register the setup has already written when its code runs: no register
of `w` (written before it), and its own destination only when its code is a single `add` or
`sub` (`Arg.short`), which reads the base before writing; the `movz`/`movk` form writes the
destination first. A register written later is read before it changes, so it may be read. -/
def readsOk : List XReg → List (XReg × Arg) → Bool
  | _, [] => true
  | w, (r, x) :: rest =>
    x.reads.all (fun b => (decide (b ≠ r) || x.short) && w.all fun d => decide (b ≠ d)) &&
      readsOk (r :: w) rest

theorem readsOk_cons {w : List XReg} {r : XReg} {x : Arg} {rest : List (XReg × Arg)} :
    readsOk w ((r, x) :: rest) = true ↔
      (∀ b ∈ x.reads, (b ≠ r ∨ x.short = true) ∧ ∀ d ∈ w, b ≠ d) ∧
        readsOk (r :: w) rest = true := by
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
(in the initial state), memory is unchanged (`memory`: the known and the UNKNOWN bytes), and
only the destination registers changed (so `sp`, NZCV, the exclusive monitor, the
pointer-authentication state and `TPIDR_EL0` are as they were). -/
theorem setup_spec : ∀ (args : List (XReg × Arg)) (_ : SetupOk args)
    [WellFormedLayout (setupProg args)],
    Kraken.FragmentSpec step1 (setupProg args) (fun _ => True)
      (fun s s' => (∀ p ∈ args, (s'.regs.getXReg p.1).toBitVec = p.2.val s) ∧
        memory s' = memory s ∧ ({ xregs := args.map Prod.fst } : Clobbers).Agree s s') := by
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
    have hx : r ∈ x.reads → x.short = true := fun hb => (hx₁ r hb).1.resolve_left (· rfl)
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
  post _ _ s s' := (∀ p ∈ args, (s'.regs.getXReg p.1).toBitVec = p.2.val s) ∧ memory s' = memory s
  closed := closed_setupProg args
  spec _ _ s hs := FragmentSpec.weaken machine (Q' := fun s s' =>
      ((∀ p ∈ args, (s'.regs.getXReg p.1).toBitVec = p.2.val s) ∧ memory s' = memory s) ∧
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
at most the `2 ^ 56` of the untagged address space every buffer must lie in
(`LibSpec.BuffersOk`). A load of more than `2 ^ 55` bytes, say, cannot have two disjoint
untagged buffers whatever their bases. -/
def fitsB (sp : LibSpec) : Bool := decide (sp.addrs.length * sp.size ≤ 2 ^ 56)

/-- An `sp`-based buffer starts below `sp` (a negative displacement). **The API rule**: an
`sp`-based buffer must be at or above `sp`. Below `sp` is the stack space the callee may use
(AAPCS64 has no red zone); memory below the stack, such as an allocation under a fixed-size
stack's limit, is passed through a general-purpose register base, and its separation from the
inactive stack is the run-time premise (`LibSpec.BuffersOk`). -/
def belowSp (sp : LibSpec) : Bool :=
  sp.addrs.any fun a => decide (a.base = .SP) && decide (a.disp < 0)

/-- **The per-base span rule**: the buffers on one base can all be untagged at once. Their
addresses are the base's value plus fixed displacements, so for a register base the span from
the lowest displacement to the end of the highest buffer (`b.disp + n − a.disp`, over every
pair on the same base) must be at most `2 ^ 56`; and since `sp` is itself at least 0, an
`sp`-based buffer must end within `2 ^ 56` of `sp` (`a.disp + n ≤ 2 ^ 56`). `[x9]` with
`[x9, #2^56]`, or `[sp, #2^56]`, can never be untagged. Displacements are compared as integers,
so a layout that fits only because the 64-bit address addition wraps is refused. The rule is
sound per base (`LibCall.base_realisable`), and without wrapping it refuses only layouts no
base value realises; buffers on different bases are placed by the run-time premise
(`LibSpec.BuffersOk`). -/
def spanOk (sp : LibSpec) : Bool :=
  sp.addrs.all (fun a => sp.addrs.all fun b =>
    decide (a.base = b.base → b.disp + sp.size - a.disp ≤ 2 ^ 56)) &&
  sp.addrs.all fun a => decide (a.base = .SP → a.disp + sp.size ≤ 2 ^ 56)

/-- The operands are well-formed: the size (`sizeOk`), the buffers able to fit (`fitsB`), every
displacement a signed 64-bit number (`Addr.dispOk`), no `sp`-based buffer below `sp`
(`belowSp`), each base's buffers within the untagged span (`spanOk`), and no two operand
buffers visibly overlapping (`overlap`). -/
def shapeOk (sp : LibSpec) : Bool :=
  sp.sizeOk && sp.fitsB && sp.addrs.all (·.dispOk) && !sp.belowSp && sp.spanOk && !sp.overlap

/-- Why `libCall` refuses `sp` (the first reason), or `none`. -/
def reason? (sp : LibSpec) : Option String :=
  let sym := sp.op.symbol
  let n := sp.size
  if n = 0 then some s!"{sym}: size 0 (no object)"
  else if 2 ^ 64 ≤ n then some s!"{sym}: the size {n} does not fit size_t"
  else if inlineSize n then
    some s!"{sym}: {n} bytes is an inline size (1, 2, 4, 8 or 16): use the inline block"
  else if !sp.fitsB then
    some s!"{sym}: {sp.addrs.length} disjoint buffers of {n} bytes do not fit in the 2^56-byte untagged address space"
  else if !sp.addrs.all (·.dispOk) then
    some s!"{sym}: a displacement does not fit 64 bits"
  else if sp.belowSp then
    some s!"{sym}: an sp-based buffer starts below sp, in the callee's stack space (AAPCS64 has no red zone)"
  else if !sp.spanOk then
    some s!"{sym}: the buffers on one base span more than the 2^56-byte untagged address space"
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
  by_cases h9 : sp.spanOk = true
  rotate_left
  · simp [h0, h1, h2, h3, h7, h8, h9, shapeOk, sizeOk]
  by_cases h4 : sp.overlap = true
  · simp [h0, h1, h2, h3, h4, h7, h8, h9, shapeOk, sizeOk]
  by_cases h5 : sp.ordersOk = true
  · by_cases h6 : SetupOk sp.args <;>
      simp [h0, h1, h0', h1', h2, h3, h4, h5, h6, h7, h8, h9, shapeOk, sizeOk]
  · simp [h0, h1, h2, h3, h4, h5, h7, h8, h9, shapeOk, sizeOk]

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
may (`Link.libClobbers`), which `Link.libCall_through` states. -/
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

/-- **A libatomic call** for the request `r`. Refused, with the first reason
(`LibSpec.reason?`), in this order: a `fetch_op` or read-modify-write; a size of 0, of `2 ^ 64`
or more, or an inline size (1, 2, 4, 8 or 16); `k` buffers of `n` bytes with `k · n > 2 ^ 56`,
the untagged capacity (`fitsB`); a displacement out of the signed 64-bit range; an `sp`-based
buffer with a negative displacement (`belowSp`); buffers on one base spanning more than
`2 ^ 56` (`spanOk`); two operand buffers that visibly overlap (`overlap`); memory orders C11
does not allow (`ordersOk`); or an operand whose base register the setup has already written
(`SetupOk`): an earlier argument's register, or its own destination unless its address is a
single `add` or `sub` (displacement −4095 to 4095). A register written later may be a base.
The module documentation lists the rules with their reasons; `libCall_eq_ok_iff` and
`libCall_isOk_iff` (through `LibSpec.Valid`) characterise acceptance. -/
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
    sp.addrs.length * sp.size ≤ 2 ^ 56 ∧ sp.addrs.all (·.dispOk) = true ∧
    sp.belowSp = false ∧ sp.spanOk = true ∧ sp.overlap = false ∧ sp.ordersOk = true ∧
    SetupOk sp.args

theorem LibSpec.valid_iff (sp : LibSpec) :
    sp.Valid ↔ sp.ordersOk = true ∧ sp.shapeOk = true ∧ SetupOk sp.args := by
  simp only [Valid, shapeOk, sizeOk, fitsB, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · rintro ⟨h0, h1, h2, h7, h3, h8, h9, h4, h5, h6⟩
    exact ⟨h5, ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h7⟩, h3⟩, h8⟩, h9⟩, h4⟩, h6⟩
  · rintro ⟨h5, ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h7⟩, h3⟩, h8⟩, h9⟩, h4⟩, h6⟩
    exact ⟨h0, h1, h2, h7, h3, h8, h9, h4, h5, h6⟩

theorem LibCall.valid (c : LibCall) : c.spec.Valid :=
  (LibSpec.valid_iff _).mpr ⟨c.orders, c.shape, c.ok⟩

/-- **The characterisation**: `libCall` accepts exactly the generic calls whose size is
`0 < n < 2 ^ 64` and not inline, whose buffers fit the untagged address space together, whose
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

/-- Buffers that cannot all be disjoint in the untagged address space (`k · n > 2 ^ 56`) are
refused. -/
theorem libCall_too_big {sp : LibSpec} (h : 2 ^ 56 < sp.addrs.length * sp.size) (c : LibCall) :
    libCall (.call sp) ≠ .ok c :=
  libCall_refused (fun _ e hv => by cases e; unfold LibSpec.Valid at hv; have := hv.2.2.2.1; omega) c

/-- An `sp`-based buffer below `sp` is refused. -/
theorem libCall_belowSp {sp : LibSpec} (h : sp.belowSp = true) (c : LibCall) :
    libCall (.call sp) ≠ .ok c :=
  libCall_refused (fun _ e hv => by
    cases e; unfold LibSpec.Valid at hv; rw [h] at hv; exact Bool.noConfusion hv.2.2.2.2.2.1) c

/-- Buffers on one base that span more than the untagged address space are refused. -/
theorem libCall_span {sp : LibSpec} (h : sp.spanOk = false) (c : LibCall) :
    libCall (.call sp) ≠ .ok c :=
  libCall_refused (fun _ e hv => by
    cases e; unfold LibSpec.Valid at hv; rw [h] at hv; exact Bool.noConfusion hv.2.2.2.2.2.2.1) c

/-- Visibly overlapping operand buffers are refused. -/
theorem libCall_overlap {sp : LibSpec} (h : sp.overlap = true) (c : LibCall) :
    libCall (.call sp) ≠ .ok c :=
  libCall_refused (fun _ e hv => by
    cases e; unfold LibSpec.Valid at hv; rw [h] at hv; exact Bool.noConfusion hv.2.2.2.2.2.2.2.1) c

/-- Memory orders C11 does not allow are refused. -/
theorem libCall_orders {sp : LibSpec} (h : sp.ordersOk = false) (c : LibCall) :
    libCall (.call sp) ≠ .ok c :=
  libCall_refused (fun _ e hv => by
    cases e; unfold LibSpec.Valid at hv; rw [h] at hv
    exact Bool.noConfusion hv.2.2.2.2.2.2.2.2.1) c

/-- An accepted call's size is one libatomic's generic entry points serve here, and its buffers
fit the address space together. -/
theorem LibCall.size_ok (c : LibCall) :
    0 < c.spec.size ∧ c.spec.size < 2 ^ 64 ∧ inlineSize c.spec.size = false ∧
      c.spec.addrs.length * c.spec.size ≤ 2 ^ 56 :=
  ⟨c.valid.1, c.valid.2.1, c.valid.2.2.1, c.valid.2.2.2.1⟩

/-- An accepted call has no `sp`-based buffer below `sp`, its buffers on each base fit the
untagged span, and its operand buffers do not visibly overlap. -/
theorem LibCall.no_overlap (c : LibCall) :
    c.spec.belowSp = false ∧ c.spec.spanOk = true ∧ c.spec.overlap = false :=
  ⟨c.valid.2.2.2.2.2.1, c.valid.2.2.2.2.2.2.1, c.valid.2.2.2.2.2.2.2.1⟩

/-! ## The buffers' run-time premises

What the static checks cannot see, the call-boundary theorems (`AArch64Asm.Link.LibAtomic`) take
as one premise, `LibSpec.BuffersOk sp s lim A R`, about the flat, untagged region the call uses:

* **When it is evaluated.** In the state `s` **before** the setup. The setup does not preserve
  every base register (a load's object based on `x3` is put in `x1`, then `x3` is overwritten
  with the order), so the premise is not about the bases at the callee's entry. It reaches the
  callee through `setup_spec`'s argument-value equalities: at the `bl`, each argument register
  holds `Arg.val` of its argument in `s`, so `x1`, `x2`, … hold exactly the addresses the
  premise describes. The setup and the `bl` leave `sp` unchanged, so the reservation below `sp`
  in `s` is the one below the callee's entry `sp`.
* **Flat and untagged.** Every buffer, and the inactive stack `[lim, sp)`, lies below `2 ^ 56`
  without wrapping: its top byte is zero. With Top Byte Ignore, as in Linux user
  space, a tagged pointer reaches the address with its top byte cleared, so two pointers far
  apart as 64-bit values (`[x9]` and `[x9, #(2^56 + 1)]`) may name overlapping memory. The model
  does not translate addresses; it compares them flat, and requiring the whole region untagged
  makes that comparison the translated one, for the stack as for the buffers.
* **Disjoint.** The buffers pairwise, and each buffer from the whole inactive stack `[lim, sp)`,
  where `lim` is the stack's limit (the lowest address the stack may grow to). AAPCS64 has no
  red zone and says the memory between the stack limit and `sp` is the inactive stack, which any
  code may overwrite at any time: not only the callee's own frame but a signal handler run on
  the thread's stack. So a buffer anywhere in `[lim, sp)`, not just in the `A` bytes the callee
  uses, can be overwritten. Memory below `lim` (an allocation under a fixed-size stack, say) is
  not stack, and a buffer may lie there, through a general-purpose register base.
* **The callee's stack.** `sp` is 16-byte aligned, the callee's `A` bytes fit in the inactive
  stack (`A ≤ sp − lim`), and their reservation is owned by the caller
  (`Kraken.Stack.Reserve A sp ⋆ R`): writable stack memory the callee may use. The allowance `A`
  is a parameter, like the TLS resolver's.

**Platform assumption: a generic load's object is writable.** GCC's libatomic serves a generic
`__atomic_load` of 9 to 15 bytes whose object fits in an aligned 16-byte word (and a smaller one
whose smallest aligned word holding it is 16 bytes) with a 16-byte access to that word. Measured
black box under `qemu-aarch64` (step 20.20b, GCC 14's and GCC 15.2's builds, `Link.widenWidth`), on
the CPU models without LSE2 other than `neoverse-n1` (`cortex-a53`, `-a55`, `-a57`, `-a72`, `-a76`
and `a64fx`) that access is `ldaxp` then `stxp` of the word, and an object on a read-only page
faults, although the call only reads it. On a core with LSE2, and on `neoverse-n1`, it is `ldar`
then `ldp`, and only reads. Kraken has no page permissions (`Owned` says only that the bytes exist),
so this is the caller's obligation on hardware, for every generic load (the simple and honest rule):
the object must be in writable memory. The load contract (`Link.LoadRet`) carries it, as x86-64's
16-byte loads do. -/

/-- The `m` bytes from `a` and the `k` bytes from `b` are disjoint, as flat untagged addresses
(`Nat`s below `2 ^ 56`, so no wrap); an empty span is disjoint from everything. -/
def SpanApart (a m b k : Nat) : Prop := m = 0 ∨ k = 0 ∨ a + m ≤ b ∨ b + k ≤ a

namespace LibSpec

/-- **The call's buffer premise**, in the state `s` before the setup, for a stack whose limit is
`lim`, a callee whose stack reservation is `A` bytes below `sp`, and the rest of memory `R`
(which holds the buffers): see "The buffers' run-time premises". -/
structure BuffersOk (sp : LibSpec) (s : MachineData) (lim A : Nat) (R : Mem 64 → Prop) :
    Prop where
  /-- Every buffer is untagged and does not wrap. -/
  untagged : ∀ a ∈ sp.addrs, (a.val s).toNat + sp.size ≤ 2 ^ 56
  /-- So is the inactive stack `[lim, sp)`. -/
  stackUntagged : lim ≤ s.regs.SP.toBitVec.toNat ∧ s.regs.SP.toBitVec.toNat ≤ 2 ^ 56
  /-- The callee's reservation lies in the inactive stack. -/
  fits : A ≤ s.regs.SP.toBitVec.toNat - lim
  /-- The buffers are pairwise disjoint. -/
  separate : sp.addrs.Pairwise fun a b =>
    SpanApart (a.val s).toNat sp.size (b.val s).toNat sp.size
  /-- No buffer overlaps the inactive stack. -/
  stackApart : ∀ a ∈ sp.addrs,
    SpanApart (a.val s).toNat sp.size lim (s.regs.SP.toBitVec.toNat - lim)
  /-- `sp` is 16-byte aligned. -/
  aligned : s.regs.SP.toBitVec.toNat % 16 = 0
  /-- The reservation is owned by the caller, beside the rest of memory. -/
  reserved : s.dmem =⋆ (Kraken.Stack.Reserve A s.regs.SP.toBitVec ⋆ R)

/-! ### Soundness of the per-base span rule

What `spanOk`, `belowSp` and `overlap` accept, one base can realise: for every base, some value
of it (16-byte aligned for `sp`) puts every buffer on that base untagged and pairwise disjoint
(`LibCall.base_realisable`). Conversely, a pair `spanOk` refuses spans more than `2 ^ 56` as
integers, so no base value puts both below `2 ^ 56` without wrapping; the boundary tests show
both sides. **Limits.** The check is per base: whether buffers on
different bases can be placed together, beside the stack, is left to the run-time premise
(`BuffersOk`), so a call can be accepted whose premise no state satisfies: an exchange of
`2 ^ 54 + 1` bytes at `[x9]`, `[x9, #2^55]` and `[x10]` leaves `2 ^ 54 − 1` bytes between the
first two and as many outside them, no room for the third. And displacements are compared as
integers, so a layout that fits only because the 64-bit addition wraps is refused: `[x9, #(2^63
− 3)]` and `[x9, #−2^63]` are adjacent 3-byte buffers when `x9` is `2 ^ 63 + 3`, but `2 ^ 64`
apart as integers. -/

/-- No pair satisfies `f`, so all pairs fail it. -/
theorem pairwise_of_anyPair {f : Addr → Addr → Bool} :
    ∀ {l : List Addr}, anyPair f l = false → l.Pairwise fun a b => f a b = false
  | [], _ => .nil
  | a :: rest, h => by
    simp only [anyPair, Bool.or_eq_false_iff, List.any_eq_false] at h
    exact List.pairwise_cons.2 ⟨fun b hb => by simpa using h.1 b hb, pairwise_of_anyPair h.2⟩

/-- Some displacement bounds every buffer on the base `b` from below and puts the buffers within
the untagged span; for `sp`, the displacement 0. -/
theorem exists_low (sp : LibSpec) (hb : sp.belowSp = false) (hs : sp.spanOk = true)
    (b : XRegOrSp) : ∃ L : Int, (b = .SP → L = 0) ∧
      ∀ a ∈ sp.addrs, a.base = b → L ≤ a.disp ∧ a.disp + sp.size - L ≤ 2 ^ 56 := by
  simp only [belowSp, Bool.eq_false_iff, ne_eq, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, not_exists, not_and] at hb
  simp only [spanOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  by_cases hsp : b = .SP
  · subst hsp
    refine ⟨0, fun _ => rfl, fun a ha e => ⟨?_, ?_⟩⟩
    · have := hb a ha e; omega
    · have := hs.2 a ha e; omega
  · cases hm : ((sp.addrs.filter (·.base = b)).map (·.disp)).min? with
    | none =>
      refine ⟨0, fun h => absurd h hsp, fun a ha e => ?_⟩
      have : a.disp ∈ (sp.addrs.filter (·.base = b)).map (·.disp) :=
        List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simp [e]⟩, rfl⟩
      simp_all
    | some m =>
      refine ⟨m, fun h => absurd h hsp, fun a ha e => ⟨?_, ?_⟩⟩
      · exact (List.le_min?_iff hm).1 (Int.le_refl m) a.disp
          (List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simp [e]⟩, rfl⟩)
      · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 (List.min?_mem hm)
        obtain ⟨ha', e'⟩ := List.mem_filter.1 ha'
        exact hs.1 a' ha' a ha (by simp at e'; rw [e', e])

/-- A buffer at displacement `d ≥ L` from a base holding `−L` is at `d − L`. -/
theorem val_toNat_of_low {a : Addr} {s : MachineData} {L : Int}
    (hv : s.regs.getRegOrSp64 a.base = BitVec.ofInt 64 (-L)) (h1 : L ≤ a.disp)
    (h2 : a.disp - L < 2 ^ 64) : (a.val s).toNat = (a.disp - L).toNat := by
  unfold Addr.val
  rw [hv, BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  omega

end LibSpec

/-- **Soundness of the per-base checks**: for every base `b` of an accepted call there is a value
(16-byte aligned for `sp`, as AAPCS64 requires) such that, in any state where `b` holds it, every
buffer on `b` is untagged and the buffers on `b` are pairwise disjoint: the `untagged` and
`separate` parts of `LibSpec.BuffersOk`, restricted to one base. -/
theorem LibCall.base_realisable (c : LibCall) (b : XRegOrSp) :
    ∃ v : BitVec 64, (b = .SP → v.toNat % 16 = 0) ∧ ∀ s : MachineData,
      s.regs.getRegOrSp64 b = v →
      (∀ a ∈ c.spec.addrs, a.base = b → (a.val s).toNat + c.spec.size ≤ 2 ^ 56) ∧
      (c.spec.addrs.filter (·.base = b)).Pairwise fun a a' =>
        SpanApart (a.val s).toNat c.spec.size (a'.val s).toNat c.spec.size := by
  obtain ⟨hb, hs, ho⟩ := c.no_overlap
  obtain ⟨L, hL0, hL⟩ := LibSpec.exists_low c.spec hb hs b
  refine ⟨BitVec.ofInt 64 (-L), fun e => by rw [hL0 e]; rfl, fun s hv => ?_⟩
  have hval : ∀ a ∈ c.spec.addrs, a.base = b → (a.val s).toNat = (a.disp - L).toNat := by
    intro a ha e
    have := hL a ha e
    exact LibSpec.val_toNat_of_low (e ▸ hv) this.1 (by omega)
  refine ⟨fun a ha e => by have := hL a ha e; rw [hval a ha e]; omega, ?_⟩
  refine ((LibSpec.pairwise_of_anyPair ho).filter _).imp_of_mem fun {a a'} ha ha' hno => ?_
  obtain ⟨ha, e⟩ := List.mem_filter.1 ha
  obtain ⟨ha', e'⟩ := List.mem_filter.1 ha'
  simp only [decide_eq_true_eq] at e e'
  have h1 := hL a ha e
  have h2 := hL a' ha' e'
  rw [hval a ha e, hval a' ha' e']
  simp only [LibSpec.visiblyOverlap, e, e', decide_true, Bool.true_and, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofInt] at hno
  unfold SpanApart
  omega

end AArch64Asm.Atomic
