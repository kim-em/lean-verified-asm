/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Link.CallOut
public import X86Asm.Atomic.Wide
public import X86Asm.Linked
import all Kraken.Separation

/-!
# libatomic calls, through the return

A libatomic call (`Atomic.LibCall`: the argument setup, then `call sym@PLT`) runs into code that
is not in the unit, so, as for `__tls_get_addr` (`X86Asm.Link.Tls`), it is proved at the
call boundary (`X86Asm.Link.CallOut`):

* `libCall_through`: from `AtCall`, the setup and the call reach the entry point in a state
  `LibEntry` (`SysV.Call`, every argument register holding its argument's value, the callee-saved
  registers and the thread pointer the caller's), such that every return state satisfying the
  System V part of a contract (`LibRet`) is back in the caller's frame (`LibBack`);
* for each entry point, its behaviour as a **callee contract** (`Load16Ret`, `Store16Ret`,
  `Exchange16Ret`, `Cas16Ret`, `Fetch16Ret`, and the generic `LoadRet`, `StoreRet`,
  `ExchangeRet`, `CasRet`): a relation between the entry state and the return state, stated
  with the argument registers of the entry state. The theorems (`load16_through`, …) say: for
  every return state satisfying the contract, the caller's object and results are what the
  operation specifies, in terms of the caller's state.

The contracts are never hypotheses of the theorems, only premises of the inner implication: the
statements hold whatever libatomic does, and say what follows if it does what its documentation
says. Each contract starts with what the entry point requires of its arguments (the 16-byte
object aligned, `Wide16Pre`; the generic operands as long as the size in `%rdi`, `GenericPre`),
which each theorem shows the call establishes. Each theorem is about calls whose specification
`c.spec` is its operation, which fixes both the entry point and the arguments.
`load16Ret_exists` shows the load contract can be met from every aligned entry state (the others
change memory and are met the same way by an implementation that does).
That the C side's libatomic does meet them is tested (`tests/atomics`), not proved.
-/

@[expose] public section

-- The `EquivBEq`/`LawfulBEq (BitVec 64)` instances in the statements (under `⋆`) as elaborated
-- before this file was a `module` (issue #31), so that every statement is unchanged.
attribute [local instance high] Std.LawfulBEqOrd.equivBEq Std.LawfulBEqOrd.lawfulBEq

open VerifiedAsm
namespace X86Asm.Link

open Kraken (WellFormedLayout)
open Kraken.X64.Stack Kraken.X64.SysV
open X86Asm.Atomic
open Block (Addr)

/-! ## The call boundary -/

/-- The entry state `t` of the libatomic entry point that the call `c` from `s` reaches: the
System V entry conditions with the return address `ra` pushed, the arguments in place, the
callee-saved registers and the segment bases `s`'s. -/
def LibEntry (c : LibCall) (d : Nat) (R : DataMem → Prop) (ra : Int64) (s t : MachineData) :
    Prop :=
  Kraken.X64.SysV.Call d R ra t ∧ (∀ p ∈ c.args, t.regs.get64 p.1 = p.2.val s) ∧
    t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ SavedRegs s t ∧
    t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase

/-- The System V part of every libatomic contract: `SysV.Ret` with the rest of memory `R'`, and
the segment bases kept. -/
def LibRet (d : Nat) (R' : DataMem → Prop) (ra : Int64) (t t' : MachineData) : Prop :=
  Kraken.X64.SysV.Ret d R' ra t t' ∧ t'.fsBase = t.fsBase ∧ t'.gsBase = t.gsBase

/-- Back in the caller (whose state before the call was `s`): the stack pointer, the
callee-saved registers, DF and the segment bases as before, memory the return-address slot and
the reservation (owned again) and `R'`. -/
def LibBack (d : Nat) (R' : DataMem → Prop) (s t' : MachineData) : Prop :=
  t'.regs.rsp = s.regs.rsp ∧ SavedRegs s t' ∧ t'.df = false ∧ t'.fsBase = s.fsBase ∧
    t'.gsBase = s.gsBase ∧
    (t'.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ (Reserve d (s.regs.rsp.toBitVec - 8) ⋆ R'))

theorem setupProg_resolverFree (args : List (Reg64 × Arg)) :
    ResolverFree machine (setupProg args) := by
  intro d hd L R₁ R₂
  obtain ⟨⟨r, x⟩, -, rfl⟩ := List.mem_map.mp hd
  cases x <;> rfl

theorem getElem?_call (c : LibCall) (rest : Code) :
    (setupProg c.args ++ (c.call ++ rest))[c.args.length]? =
      some (Emit.callq (.sym .plt c.op.symbol)) := by
  rw [List.getElem?_append_right (by simp [setupProg])]
  simp [setupProg, LibCall.call]

theorem savedRegs_of_get64 {s t : MachineData}
    (h : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], t.regs.get64 r = s.regs.get64 r) :
    SavedRegs s t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt64.toBitVec_inj.mp
  · exact h .rbx (by simp)
  · exact h .rbp (by simp)
  · exact h .r12 (by simp)
  · exact h .r13 (by simp)
  · exact h .r14 (by simp)
  · exact h .r15 (by simp)

/-- **A libatomic call, at the call boundary.** In the unit `setupProg c.args ++ (c.call ++
rest)` (that is, `c.prog ++ rest`) linked against `M`, from `AtCall d R`, the setup and `call
sym@PLT` reach the entry point `f = bind sym` in a state `LibEntry` for the return address
`addrOf (n + 1)` (the end of the call), such that every return state satisfying `LibRet d R'`
is back in the caller (`LibBack d R'`). The argument registers must be the psABI's (`hd`). -/
theorem libCall_through (c : LibCall) (rest : Code)
    [l : WellFormedLayout (setupProg c.args ++ (c.call ++ rest))] {M : LinkModel} {f : Int64}
    (hf : M.bind c.op.symbol = some f) (hd : ∀ p ∈ c.args, p.1 ∈ argRegs) {d : Nat}
    {R : DataMem → Prop} (s : MachineData) (hs : AtCall d R s) :
    let E := (setupProg c.args ++ (c.call ++ rest)).toExecutable
    Eventually (step1 (E.withResolver M.resolver))
      (fun st => st.pc = f ∧ LibEntry c d R (E.addrOf (c.args.length + 1)) s st.data ∧
        ∀ R' t', LibRet d R' (E.addrOf (c.args.length + 1)) st.data t' → LibBack d R' s t')
      ⟨s, E.startAddr⟩ := by
  intro E
  have hnd : ∀ r ∈ [Reg64.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15], r ∉ c.args.map Prod.fst := by
    intro r hr hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    have := hd p hp
    simp only [argRegs, List.mem_cons, List.mem_nil_iff, or_false] at this hr
    rcases hr with h | h | h | h | h | h | h <;> rw [h] at this <;>
      rcases this with h' | h' | h' | h' | h' | h' <;> exact absurd h' (by decide)
  have hsetup := ((c.setup).toLinked (setupProg_resolverFree c.args)).spec_start M.resolver trivial
    (c.call ++ rest) (l := l) (fun _ => 0) () (fun _ h => nomatch h) s trivial
  refine eventually_trans _ _ _ _ hsetup ?_
  rintro ⟨s1, pc⟩ ⟨⟨hpc, hargs, hmem⟩, hag⟩
  dsimp only at hpc hargs hmem hag ⊢
  have hpc' : pc = E.addrOf c.args.length := by
    rw [hpc]
    have := Linked.addrIn_left (setupProg c.args) (c.call ++ rest) l (setupProg c.args).length
      (Nat.le_refl _)
    have hlen : (setupProg c.args).length = c.args.length := by simp [setupProg]
    show addrIn (setupProg c.args) (layoutLeft l) (setupProg c.args).length = _
    rw [this, hlen]
  subst hpc'
  have hkeep : ∀ r ∈ [Reg64.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15],
      s1.regs.get64 r = s.regs.get64 r := fun r hr => hag.1 r (hnd r hr)
  have hrsp : s1.regs.rsp = s.regs.rsp :=
    UInt64.toBitVec_inj.mp (hkeep .rsp (by simp))
  have hs1 : AtCall d R s1 := by
    obtain ⟨hal, hdf, hm⟩ := hs
    refine ⟨?_, ?_, ?_⟩
    · rw [hrsp]; exact hal
    · rw [hag.2.2.2.1 rfl]; exact hdf
    · rw [hrsp, hmem]; exact hm
  refine pltCall_out _ c.args.length c.op.symbol (getElem?_call c rest) hf R s1 hs1 ?_
  intro t hcall hregs _ _ hfs hgs
  have hsaved : SavedRegs s t := savedRegs_of_get64 fun r hr => by
    rw [hregs, Regs.get64_set64_ne _ _ (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> rw [h] <;> decide)]
    exact hkeep r (List.mem_cons_of_mem _ hr)
  refine ⟨rfl, ⟨hcall, fun p hp => ?_, ?_, hsaved, hfs.trans hag.2.2.2.2.1,
    hgs.trans hag.2.2.2.2.2⟩, fun R' t' hr => ?_⟩
  · have hne : p.1 ≠ .rsp := fun h => hnd .rsp (by simp) (h ▸ List.mem_map_of_mem hp)
    rw [hregs, Regs.get64_set64_ne _ _ hne]
    exact hargs p hp
  · rw [hregs]; show s1.regs.rsp.toBitVec - 8 = _; rw [hrsp]
  · obtain ⟨⟨hrsp', hdf', hsv', hm'⟩, hfs', hgs'⟩ := hr
    have htrsp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 := by
      rw [hregs]; show s1.regs.rsp.toBitVec - 8 = _; rw [hrsp]
    refine ⟨?_, ?_, hdf', ?_, ?_, ?_⟩
    · apply UInt64.toBitVec_inj.mp
      rw [hrsp', htrsp]
      exact BitVec.sub_add_cancel _ _
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsaved
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv'
      exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩
    · exact hfs'.trans (hfs.trans hag.2.2.2.2.1)
    · exact hgs'.trans (hgs.trans hag.2.2.2.2.2)
    · rw [htrsp] at hm'; exact hm'

/-! ## The 16-byte entry points

Each contract starts with what the entry point requires of its arguments (`Wide16Pre`: the
object at `%rdi` 16-byte aligned, as `cmpxchg16b` needs), and each theorem shows the call
establishes it at the entry. Each theorem is about calls whose specification (`c.spec`) is that
operation: the specification gives both the entry point called and the arguments, so a call and
the contract it is proved against cannot disagree. -/

/-- The low byte of `%rax` is the flag `ok`. -/
abbrev RetFlag (t' : MachineData) (ok : Bool) : Prop :=
  (t'.regs.get64 .rax).setWidth 8 = BitVec.ofNat 8 ok.toNat

/-- What every 16-byte entry point requires: the object (at `%rdi`) 16-byte aligned. -/
def Wide16Pre (t : MachineData) : Prop := isAligned 16 (t.regs.get64 .rdi) = true

/-- **`__atomic_load_16(obj, order)`**: with the object at `%rdi` aligned and holding `v` (and
the rest of memory `F`), it returns `v` in `%rdx:%rax`, memory unchanged. -/
def Load16Ret (d : Nat) (v : BitVec 128) (F : DataMem → Prop) (ra : Int64) (t t' : MachineData) :
    Prop :=
  Wide16Pre t ∧ LibRet d (Cell16 (t.regs.get64 .rdi) v ⋆ F) ra t t' ∧
    pair (t'.regs.get64 .rdx) (t'.regs.get64 .rax) = v

/-- **`__atomic_store_16(obj, val, order)`**: the object at `%rdi` holds `val = %rdx:%rsi`
afterwards. -/
def Store16Ret (d : Nat) (F : DataMem → Prop) (ra : Int64) (t t' : MachineData) : Prop :=
  Wide16Pre t ∧
    LibRet d (Cell16 (t.regs.get64 .rdi) (pair (t.regs.get64 .rdx) (t.regs.get64 .rsi)) ⋆ F) ra t t'

/-- **`__atomic_exchange_16(obj, val, order)`**: as the store, returning the old value `v`. -/
def Exchange16Ret (d : Nat) (v : BitVec 128) (F : DataMem → Prop) (ra : Int64)
    (t t' : MachineData) : Prop :=
  Store16Ret d F ra t t' ∧ pair (t'.regs.get64 .rdx) (t'.regs.get64 .rax) = v

/-- **`__atomic_fetch_<op>_16(obj, val, order)`**: the object holds `op.apply v val`, the old
value `v` returned. -/
def Fetch16Ret (op : RmwOp) (d : Nat) (v : BitVec 128) (F : DataMem → Prop) (ra : Int64)
    (t t' : MachineData) : Prop :=
  Wide16Pre t ∧ LibRet d (Cell16 (t.regs.get64 .rdi)
      (op.apply v (pair (t.regs.get64 .rdx) (t.regs.get64 .rsi))) ⋆ F) ra t t' ∧
    pair (t'.regs.get64 .rdx) (t'.regs.get64 .rax) = v

/-- **`__atomic_compare_exchange_16(obj, exp, des, success, failure)`**: the object at `%rdi`
holding `cur`, the expected slot at `%rsi` (separate from the object) holding `exp`, the desired
value `%rcx:%rdx`; the outcome `CasResult16`, the flag in `%al`. -/
def Cas16Ret (d : Nat) (cur exp : BitVec 128) (F : DataMem → Prop) (ra : Int64)
    (t t' : MachineData) : Prop :=
  Wide16Pre t ∧ ∃ ok, LibRet d (CasResult16 (t.regs.get64 .rdi) (t.regs.get64 .rsi) cur exp
      (pair (t.regs.get64 .rcx) (t.regs.get64 .rdx)) F ok) ra t t' ∧ RetFlag t' ok

/-- The entry's argument registers hold the arguments. -/
theorem entry_arg {c : LibCall} {d : Nat} {R : DataMem → Prop} {ra : Int64} {s t : MachineData}
    (he : LibEntry c d R ra s t) {r : Reg64} {x : Arg} (h : (r, x) ∈ c.args) :
    t.regs.get64 r = x.val s :=
  he.2.1 _ h

theorem args_of_spec {c : LibCall} {sp : LibSpec} (hc : c.spec = sp) : c.args = sp.args := by
  simp only [LibCall.args, hc]

theorem spec_hd (sp : LibSpec) : ∀ p ∈ sp.args, p.1 ∈ argRegs := by
  cases sp <;> first
    | (intro p hp; exact (List.of_mem_zip hp).1)
    | simp [LibSpec.args, load16Args, rmw16Args, cas16Args, argRegs]

theorem hd_of_spec {c : LibCall} {sp : LibSpec} (hc : c.spec = sp) :
    ∀ p ∈ c.args, p.1 ∈ argRegs := by
  rw [args_of_spec hc]; exact spec_hd sp

section Through

variable (c : LibCall) (rest : Code) [l : WellFormedLayout (setupProg c.args ++ (c.call ++ rest))]
  {M : LinkModel} {f : Int64} (hf : M.bind c.op.symbol = some f) {d : Nat}
include hf

/-- **16-byte load through libatomic** (`c.spec = .load16 obj o`): the entry has the object
aligned, and every return state satisfying `Load16Ret` has the object's value `v` in
`%rdx:%rax`, and the caller's frame and memory back. -/
theorem load16_through (obj : Addr) (o : Order) (hc : c.spec = .load16 obj o)
    (v : BitVec 128) (F : DataMem → Prop) (s : MachineData) (hal : isAligned 16 (obj.val s))
    (hs : AtCall d (Cell16 (obj.val s) v ⋆ F) s) :
    let E := (setupProg c.args ++ (c.call ++ rest)).toExecutable
    Eventually (step1 (E.withResolver M.resolver))
      (fun st => st.pc = f ∧ LibEntry c d (Cell16 (obj.val s) v ⋆ F)
          (E.addrOf (c.args.length + 1)) s st.data ∧ Wide16Pre st.data ∧
        ∀ t', Load16Ret d v F (E.addrOf (c.args.length + 1)) st.data t' →
          pair (t'.regs.get64 .rdx) (t'.regs.get64 .rax) = v ∧
          LibBack d (Cell16 (obj.val s) v ⋆ F) s t')
      ⟨s, E.startAddr⟩ := by
  intro E
  refine eventually_weaken _ _ _ _ ?_ (libCall_through c rest hf (hd_of_spec hc) s hs)
  rintro st ⟨hpc, he, hb⟩
  have ha := entry_arg he (r := .rdi) (x := .addr obj)
    (by rw [args_of_spec hc]; simp [LibSpec.args, load16Args])
  refine ⟨hpc, he, by rw [Wide16Pre, ha]; exact hal, fun t' ⟨_, hr, hv⟩ => ⟨hv, ?_⟩⟩
  rw [ha] at hr
  exact hb _ t' hr

/-- **16-byte store through libatomic** of `%hi:%lo` (`c.spec = .store16 obj (lo, hi) o`). -/
theorem store16_through (obj : Addr) (val : Reg64 × Reg64) (o : Order)
    (hc : c.spec = .store16 obj val o) (v : BitVec 128) (F : DataMem → Prop) (s : MachineData)
    (hal : isAligned 16 (obj.val s)) (hs : AtCall d (Cell16 (obj.val s) v ⋆ F) s) :
    let E := (setupProg c.args ++ (c.call ++ rest)).toExecutable
    Eventually (step1 (E.withResolver M.resolver))
      (fun st => st.pc = f ∧ LibEntry c d (Cell16 (obj.val s) v ⋆ F)
          (E.addrOf (c.args.length + 1)) s st.data ∧ Wide16Pre st.data ∧
        ∀ t', Store16Ret d F (E.addrOf (c.args.length + 1)) st.data t' →
          LibBack d (Cell16 (obj.val s) (pair (s.regs.get64 val.2) (s.regs.get64 val.1)) ⋆ F)
            s t')
      ⟨s, E.startAddr⟩ := by
  intro E
  refine eventually_weaken _ _ _ _ ?_ (libCall_through c rest hf (hd_of_spec hc) s hs)
  rintro st ⟨hpc, he, hb⟩
  have hm : ∀ p ∈ rmw16Args obj val o, p ∈ c.args := fun p hp => by
    rw [args_of_spec hc]; exact hp
  have h1 := entry_arg he (r := .rdi) (x := .addr obj) (hm _ (by simp [rmw16Args]))
  have h2 := entry_arg he (r := .rsi) (x := .reg val.1) (hm _ (by simp [rmw16Args]))
  have h3 := entry_arg he (r := .rdx) (x := .reg val.2) (hm _ (by simp [rmw16Args]))
  refine ⟨hpc, he, by rw [Wide16Pre, h1]; exact hal, fun t' ⟨_, hr⟩ => ?_⟩
  simp only [h1, h2, h3, Arg.val] at hr
  exact hb _ t' hr

/-- **16-byte exchange through libatomic** (`c.spec = .exchange16 obj (lo, hi) o`): as the
store, `%rdx:%rax` the old value. -/
theorem exchange16_through (obj : Addr) (val : Reg64 × Reg64) (o : Order)
    (hc : c.spec = .exchange16 obj val o) (v : BitVec 128) (F : DataMem → Prop) (s : MachineData)
    (hal : isAligned 16 (obj.val s)) (hs : AtCall d (Cell16 (obj.val s) v ⋆ F) s) :
    let E := (setupProg c.args ++ (c.call ++ rest)).toExecutable
    Eventually (step1 (E.withResolver M.resolver))
      (fun st => st.pc = f ∧ LibEntry c d (Cell16 (obj.val s) v ⋆ F)
          (E.addrOf (c.args.length + 1)) s st.data ∧ Wide16Pre st.data ∧
        ∀ t', Exchange16Ret d v F (E.addrOf (c.args.length + 1)) st.data t' →
          pair (t'.regs.get64 .rdx) (t'.regs.get64 .rax) = v ∧
          LibBack d (Cell16 (obj.val s) (pair (s.regs.get64 val.2) (s.regs.get64 val.1)) ⋆ F)
            s t')
      ⟨s, E.startAddr⟩ := by
  intro E
  refine eventually_weaken _ _ _ _ ?_ (libCall_through c rest hf (hd_of_spec hc) s hs)
  rintro st ⟨hpc, he, hb⟩
  have hm : ∀ p ∈ rmw16Args obj val o, p ∈ c.args := fun p hp => by
    rw [args_of_spec hc]; exact hp
  have h1 := entry_arg he (r := .rdi) (x := .addr obj) (hm _ (by simp [rmw16Args]))
  have h2 := entry_arg he (r := .rsi) (x := .reg val.1) (hm _ (by simp [rmw16Args]))
  have h3 := entry_arg he (r := .rdx) (x := .reg val.2) (hm _ (by simp [rmw16Args]))
  refine ⟨hpc, he, by rw [Wide16Pre, h1]; exact hal, fun t' ⟨⟨_, hr⟩, hv⟩ => ⟨hv, ?_⟩⟩
  simp only [h1, h2, h3, Arg.val] at hr
  exact hb _ t' hr

/-- **16-byte `fetch_op` through libatomic** with the operand `%hi:%lo`
(`c.spec = .fetch16 op obj (lo, hi) o`: the entry point is `__atomic_fetch_<op>_16` for this
`op`). -/
theorem fetch16_through (op : RmwOp) (obj : Addr) (val : Reg64 × Reg64) (o : Order)
    (hc : c.spec = .fetch16 op obj val o) (v : BitVec 128) (F : DataMem → Prop) (s : MachineData)
    (hal : isAligned 16 (obj.val s)) (hs : AtCall d (Cell16 (obj.val s) v ⋆ F) s) :
    let E := (setupProg c.args ++ (c.call ++ rest)).toExecutable
    Eventually (step1 (E.withResolver M.resolver))
      (fun st => st.pc = f ∧ LibEntry c d (Cell16 (obj.val s) v ⋆ F)
          (E.addrOf (c.args.length + 1)) s st.data ∧ Wide16Pre st.data ∧
        ∀ t', Fetch16Ret op d v F (E.addrOf (c.args.length + 1)) st.data t' →
          pair (t'.regs.get64 .rdx) (t'.regs.get64 .rax) = v ∧
          LibBack d (Cell16 (obj.val s)
            (op.apply v (pair (s.regs.get64 val.2) (s.regs.get64 val.1))) ⋆ F) s t')
      ⟨s, E.startAddr⟩ := by
  intro E
  refine eventually_weaken _ _ _ _ ?_ (libCall_through c rest hf (hd_of_spec hc) s hs)
  rintro st ⟨hpc, he, hb⟩
  have hm : ∀ p ∈ rmw16Args obj val o, p ∈ c.args := fun p hp => by
    rw [args_of_spec hc]; exact hp
  have h1 := entry_arg he (r := .rdi) (x := .addr obj) (hm _ (by simp [rmw16Args]))
  have h2 := entry_arg he (r := .rsi) (x := .reg val.1) (hm _ (by simp [rmw16Args]))
  have h3 := entry_arg he (r := .rdx) (x := .reg val.2) (hm _ (by simp [rmw16Args]))
  refine ⟨hpc, he, by rw [Wide16Pre, h1]; exact hal, fun t' ⟨_, hr, hv⟩ => ⟨hv, ?_⟩⟩
  simp only [h1, h2, h3, Arg.val] at hr
  exact hb _ t' hr

/-- **16-byte compare-exchange through libatomic**, the desired value `%hi:%lo`
(`c.spec = .compareExchange16 obj exp (lo, hi) o fo`; the expected slot separate from the
object, `⋆` in the precondition): in every return state satisfying `Cas16Ret`, the outcome is
`CasResult16` and `%al` the flag. -/
theorem cas16_through (obj exp : Addr) (des : Reg64 × Reg64) (o fo : Order)
    (hc : c.spec = .compareExchange16 obj exp des o fo) (cur e : BitVec 128) (F : DataMem → Prop)
    (s : MachineData) (hal : isAligned 16 (obj.val s))
    (hs : AtCall d (Cell16 (obj.val s) cur ⋆ Slot16 (exp.val s) e ⋆ F) s) :
    let E := (setupProg c.args ++ (c.call ++ rest)).toExecutable
    Eventually (step1 (E.withResolver M.resolver))
      (fun st => st.pc = f ∧ LibEntry c d (Cell16 (obj.val s) cur ⋆ Slot16 (exp.val s) e ⋆ F)
          (E.addrOf (c.args.length + 1)) s st.data ∧ Wide16Pre st.data ∧
        ∀ t', Cas16Ret d cur e F (E.addrOf (c.args.length + 1)) st.data t' →
          ∃ ok, RetFlag t' ok ∧
          LibBack d (CasResult16 (obj.val s) (exp.val s) cur e
            (pair (s.regs.get64 des.2) (s.regs.get64 des.1)) F ok) s t')
      ⟨s, E.startAddr⟩ := by
  intro E
  refine eventually_weaken _ _ _ _ ?_ (libCall_through c rest hf (hd_of_spec hc) s hs)
  rintro st ⟨hpc, he, hb⟩
  have hm : ∀ p ∈ cas16Args obj exp des o fo, p ∈ c.args := fun p hp => by
    rw [args_of_spec hc]; exact hp
  have h1 := entry_arg he (r := .rdi) (x := .addr obj) (hm _ (by simp [cas16Args]))
  have h2 := entry_arg he (r := .rsi) (x := .addr exp) (hm _ (by simp [cas16Args]))
  have h3 := entry_arg he (r := .rdx) (x := .reg des.1) (hm _ (by simp [cas16Args]))
  have h4 := entry_arg he (r := .rcx) (x := .reg des.2) (hm _ (by simp [cas16Args]))
  refine ⟨hpc, he, by rw [Wide16Pre, h1]; exact hal, fun t' ⟨_, ok, hr, hok⟩ => ⟨ok, hok, ?_⟩⟩
  simp only [h1, h2, h3, h4, Arg.val] at hr
  exact hb _ t' hr

end Through

/-! ## The generic entry points

The objects are byte strings: `Eq (bs.At a)` is the object at `a` holding the bytes `bs`. Each
contract requires every operand to be `n` bytes long, `n` the size the call passes in `%rdi`
(`GenericPre`), and each theorem shows the call passes the operands' length there. -/

/-- The size argument `%rdi` is the length of each of the byte strings `bss`. -/
def GenericPre (t : MachineData) (bss : List (List UInt8)) : Prop :=
  ∀ bs ∈ bss, bs.length = (t.regs.get64 .rdi).toNat

/-- **`__atomic_load(n, obj, ret, order)`**: the object at `%rsi` holding `bs` (`n` bytes), the
`n` bytes at `%rdx` get `bs`. -/
def LoadRet (d : Nat) (bs : List UInt8) (F : DataMem → Prop) (ra : Int64) (t t' : MachineData) :
    Prop :=
  GenericPre t [bs] ∧
    LibRet d (Eq (bs.At (t.regs.get64 .rsi)) ⋆ Eq (bs.At (t.regs.get64 .rdx)) ⋆ F) ra t t'

/-- **`__atomic_store(n, obj, val, order)`**: the value at `%rdx` holding `bs` (`n` bytes), the
object at `%rsi` gets `bs`. -/
def StoreRet (d : Nat) (bs : List UInt8) (F : DataMem → Prop) (ra : Int64) (t t' : MachineData) :
    Prop :=
  GenericPre t [bs] ∧
    LibRet d (Eq (bs.At (t.regs.get64 .rsi)) ⋆ Eq (bs.At (t.regs.get64 .rdx)) ⋆ F) ra t t'

/-- **`__atomic_exchange(n, obj, val, ret, order)`**: the object at `%rsi` (holding `old`) gets
the value at `%rdx` (`new`), and `ret` at `%rcx` gets `old`; both `n` bytes. -/
def ExchangeRet (d : Nat) (old new : List UInt8) (F : DataMem → Prop) (ra : Int64)
    (t t' : MachineData) : Prop :=
  GenericPre t [old, new] ∧
  LibRet d (Eq (new.At (t.regs.get64 .rsi)) ⋆ Eq (new.At (t.regs.get64 .rdx)) ⋆
    Eq (old.At (t.regs.get64 .rcx)) ⋆ F) ra t t'

/-- The outcome of a generic compare-exchange on the object at `A` (holding `cur`), the expected
value at `E` (`exp`), the desired value at `D` (`des`). -/
def CasBytes (A E D : BitVec 64) (cur exp des : List UInt8) (F : DataMem → Prop) (ok : Bool)
    (m : DataMem) : Prop :=
  if exp = cur then ok = true ∧ (m =⋆ Eq (des.At A) ⋆ Eq (exp.At E) ⋆ Eq (des.At D) ⋆ F)
  else ok = false ∧ (m =⋆ Eq (cur.At A) ⋆ Eq (cur.At E) ⋆ Eq (des.At D) ⋆ F)

/-- **`__atomic_compare_exchange(n, obj, exp, des, success, failure)`**: `CasBytes` for the
object at `%rsi`, the expected value at `%rdx` and the desired one at `%rcx` (all `n` bytes),
the flag in `%al`. -/
def CasRet (d : Nat) (cur exp des : List UInt8) (F : DataMem → Prop) (ra : Int64)
    (t t' : MachineData) : Prop :=
  GenericPre t [cur, exp, des] ∧
  ∃ ok, LibRet d (CasBytes (t.regs.get64 .rsi) (t.regs.get64 .rdx) (t.regs.get64 .rcx) cur exp
    des F ok) ra t t' ∧ RetFlag t' ok

theorem generic_mem {c : LibCall} {n : Nat} {addrs : List Addr} {ords : List Order}
    (ha : c.args = genericArgs n addrs ords) {p : Reg64 × Arg}
    (hp : p ∈ genericArgs n addrs ords) : p ∈ c.args := ha ▸ hp

/-- The call passes `n` in `%rdi`, so the operands' lengths are the size argument. -/
theorem generic_pre {c : LibCall} {d : Nat} {R : DataMem → Prop} {ra : Int64} {s t : MachineData}
    (he : LibEntry c d R ra s t) {n : Nat} (hn : n < 2 ^ 64)
    (hrdi : (Reg64.rdi, Arg.imm (Int64.ofNat n)) ∈ c.args) (bss : List (List UInt8))
    (hl : ∀ bs ∈ bss, bs.length = n) : GenericPre t bss := by
  intro bs hb
  rw [entry_arg he hrdi, hl bs hb]
  simp [Arg.val, Nat.mod_eq_of_lt hn]

theorem sizeOk_of_shape {sp : LibSpec} (h : sp.shapeOk = true) : sp.sizeOk = true := by
  simp only [LibSpec.shapeOk, Bool.and_eq_true] at h; exact h.1.2

/-- A generic call's size fits `size_t` (`LibCall.shape`). -/
theorem size_lt {c : LibCall} {n : Nat} (h : ∀ sp, c.spec = sp → sp.sizeOk = true → n < 2 ^ 64) :
    n < 2 ^ 64 :=
  h _ rfl (sizeOk_of_shape c.shape)

section ThroughGeneric

variable (c : LibCall) (rest : Code) [l : WellFormedLayout (setupProg c.args ++ (c.call ++ rest))]
  {M : LinkModel} {f : Int64} (hf : M.bind c.op.symbol = some f) {d : Nat}
include hf

/-- **Generic load through libatomic** (`c.spec = .load n obj ret o`, the object `bs` of `n`
bytes): `ret` gets the object's bytes. -/
theorem load_through (n : Nat) (obj ret : Addr) (o : Order) (hc : c.spec = .load n obj ret o)
    (bs : List UInt8) (hbs : bs.length = n) (F : DataMem → Prop) (s : MachineData)
    (hs : AtCall d (Eq (bs.At (obj.val s)) ⋆ Owned n (ret.val s) ⋆ F) s) :
    let E := (setupProg c.args ++ (c.call ++ rest)).toExecutable
    Eventually (step1 (E.withResolver M.resolver))
      (fun st => st.pc = f ∧ LibEntry c d (Eq (bs.At (obj.val s)) ⋆ Owned n (ret.val s) ⋆ F)
          (E.addrOf (c.args.length + 1)) s st.data ∧ GenericPre st.data [bs] ∧
        ∀ t', LoadRet d bs F (E.addrOf (c.args.length + 1)) st.data t' →
          LibBack d (Eq (bs.At (obj.val s)) ⋆ Eq (bs.At (ret.val s)) ⋆ F) s t')
      ⟨s, E.startAddr⟩ := by
  intro E
  have ha := args_of_spec hc
  have hn : n < 2 ^ 64 := size_lt fun sp h hs => by
    rw [← h, hc] at hs; simpa [LibSpec.sizeOk] using hs
  refine eventually_weaken _ _ _ _ ?_ (libCall_through c rest hf (hd_of_spec hc) s hs)
  rintro st ⟨hpc, he, hb⟩
  have h1 := entry_arg he (r := .rsi) (x := .addr obj) (generic_mem ha (by simp [genericArgs, argRegs]))
  have h2 := entry_arg he (r := .rdx) (x := .addr ret) (generic_mem ha (by simp [genericArgs, argRegs]))
  refine ⟨hpc, he, generic_pre he hn (generic_mem ha (by simp [genericArgs, argRegs])) _
    (by simpa using hbs), fun t' ⟨_, hr⟩ => ?_⟩
  simp only [h1, h2, Arg.val] at hr
  exact hb _ t' hr

/-- **Generic store through libatomic** (`c.spec = .store n obj val o`, `bs` of `n` bytes at
`val`): the object gets them. -/
theorem store_through (n : Nat) (obj val : Addr) (o : Order) (hc : c.spec = .store n obj val o)
    (bs : List UInt8) (hbs : bs.length = n) (F : DataMem → Prop) (s : MachineData)
    (hs : AtCall d (Owned n (obj.val s) ⋆ Eq (bs.At (val.val s)) ⋆ F) s) :
    let E := (setupProg c.args ++ (c.call ++ rest)).toExecutable
    Eventually (step1 (E.withResolver M.resolver))
      (fun st => st.pc = f ∧ LibEntry c d (Owned n (obj.val s) ⋆ Eq (bs.At (val.val s)) ⋆ F)
          (E.addrOf (c.args.length + 1)) s st.data ∧ GenericPre st.data [bs] ∧
        ∀ t', StoreRet d bs F (E.addrOf (c.args.length + 1)) st.data t' →
          LibBack d (Eq (bs.At (obj.val s)) ⋆ Eq (bs.At (val.val s)) ⋆ F) s t')
      ⟨s, E.startAddr⟩ := by
  intro E
  have ha := args_of_spec hc
  have hn : n < 2 ^ 64 := size_lt fun sp h hs => by
    rw [← h, hc] at hs; simpa [LibSpec.sizeOk] using hs
  refine eventually_weaken _ _ _ _ ?_ (libCall_through c rest hf (hd_of_spec hc) s hs)
  rintro st ⟨hpc, he, hb⟩
  have h1 := entry_arg he (r := .rsi) (x := .addr obj) (generic_mem ha (by simp [genericArgs, argRegs]))
  have h2 := entry_arg he (r := .rdx) (x := .addr val) (generic_mem ha (by simp [genericArgs, argRegs]))
  refine ⟨hpc, he, generic_pre he hn (generic_mem ha (by simp [genericArgs, argRegs])) _
    (by simpa using hbs), fun t' ⟨_, hr⟩ => ?_⟩
  simp only [h1, h2, Arg.val] at hr
  exact hb _ t' hr

/-- **Generic exchange through libatomic** (`c.spec = .exchange n obj val ret o`; `old` and
`new` of `n` bytes). -/
theorem exchange_through (n : Nat) (obj val ret : Addr) (o : Order)
    (hc : c.spec = .exchange n obj val ret o) (old new : List UInt8)
    (hold : old.length = n) (hnew : new.length = n) (F : DataMem → Prop) (s : MachineData)
    (hs : AtCall d (Eq (old.At (obj.val s)) ⋆ Eq (new.At (val.val s)) ⋆ Owned n (ret.val s) ⋆ F) s) :
    let E := (setupProg c.args ++ (c.call ++ rest)).toExecutable
    Eventually (step1 (E.withResolver M.resolver))
      (fun st => st.pc = f ∧
        LibEntry c d (Eq (old.At (obj.val s)) ⋆ Eq (new.At (val.val s)) ⋆ Owned n (ret.val s) ⋆ F)
          (E.addrOf (c.args.length + 1)) s st.data ∧ GenericPre st.data [old, new] ∧
        ∀ t', ExchangeRet d old new F (E.addrOf (c.args.length + 1)) st.data t' →
          LibBack d (Eq (new.At (obj.val s)) ⋆ Eq (new.At (val.val s)) ⋆
            Eq (old.At (ret.val s)) ⋆ F) s t')
      ⟨s, E.startAddr⟩ := by
  intro E
  have ha := args_of_spec hc
  have hn : n < 2 ^ 64 := size_lt fun sp h hs => by
    rw [← h, hc] at hs; simpa [LibSpec.sizeOk] using hs
  refine eventually_weaken _ _ _ _ ?_ (libCall_through c rest hf (hd_of_spec hc) s hs)
  rintro st ⟨hpc, he, hb⟩
  have h1 := entry_arg he (r := .rsi) (x := .addr obj) (generic_mem ha (by simp [genericArgs, argRegs]))
  have h2 := entry_arg he (r := .rdx) (x := .addr val) (generic_mem ha (by simp [genericArgs, argRegs]))
  have h3 := entry_arg he (r := .rcx) (x := .addr ret) (generic_mem ha (by simp [genericArgs, argRegs]))
  refine ⟨hpc, he, generic_pre he hn (generic_mem ha (by simp [genericArgs, argRegs])) _
    (by simp [hold, hnew]), fun t' ⟨_, hr⟩ => ?_⟩
  simp only [h1, h2, h3, Arg.val] at hr
  exact hb _ t' hr

/-- **Generic compare-exchange through libatomic** (`c.spec = .compareExchange n obj exp des o
fo`; `cur`, `e`, `de` of `n` bytes, the three operands separate): the outcome `CasBytes`, `%al`
the flag. -/
theorem cas_through (n : Nat) (obj exp des : Addr) (o fo : Order)
    (hc : c.spec = .compareExchange n obj exp des o fo) (cur e de : List UInt8)
    (hcur : cur.length = n) (he' : e.length = n) (hde : de.length = n)
    (F : DataMem → Prop) (s : MachineData)
    (hs : AtCall d (Eq (cur.At (obj.val s)) ⋆ Eq (e.At (exp.val s)) ⋆ Eq (de.At (des.val s)) ⋆ F)
      s) :
    let E := (setupProg c.args ++ (c.call ++ rest)).toExecutable
    Eventually (step1 (E.withResolver M.resolver))
      (fun st => st.pc = f ∧
        LibEntry c d (Eq (cur.At (obj.val s)) ⋆ Eq (e.At (exp.val s)) ⋆ Eq (de.At (des.val s)) ⋆ F)
          (E.addrOf (c.args.length + 1)) s st.data ∧ GenericPre st.data [cur, e, de] ∧
        ∀ t', CasRet d cur e de F (E.addrOf (c.args.length + 1)) st.data t' →
          ∃ ok, RetFlag t' ok ∧
            LibBack d (CasBytes (obj.val s) (exp.val s) (des.val s) cur e de F ok) s t')
      ⟨s, E.startAddr⟩ := by
  intro E
  have ha := args_of_spec hc
  have hn : n < 2 ^ 64 := size_lt fun sp h hs => by
    rw [← h, hc] at hs; simpa [LibSpec.sizeOk] using hs
  refine eventually_weaken _ _ _ _ ?_ (libCall_through c rest hf (hd_of_spec hc) s hs)
  rintro st ⟨hpc, hen, hb⟩
  have h1 := entry_arg hen (r := .rsi) (x := .addr obj) (generic_mem ha (by simp [genericArgs, argRegs]))
  have h2 := entry_arg hen (r := .rdx) (x := .addr exp) (generic_mem ha (by simp [genericArgs, argRegs]))
  have h3 := entry_arg hen (r := .rcx) (x := .addr des) (generic_mem ha (by simp [genericArgs, argRegs]))
  refine ⟨hpc, hen, generic_pre hen hn (generic_mem ha (by simp [genericArgs, argRegs])) _
    (by simp [hcur, he', hde]), fun t' ⟨_, ok, hr, hok⟩ => ⟨ok, hok, ?_⟩⟩
  simp only [h1, h2, h3, Arg.val] at hr
  exact hb _ t' hr

end ThroughGeneric

/-! ## The contracts can be met -/

/-- From every entry state of a 16-byte load with the object aligned (`Wide16Pre`, which
`load16_through` shows the call establishes), returning the object's value with memory
unchanged satisfies `Load16Ret`. -/
theorem load16Ret_exists {d : Nat} {v : BitVec 128} {F : DataMem → Prop} {ra : Int64}
    {t : MachineData} (hal : Wide16Pre t)
    (ht : Kraken.X64.SysV.Call d (Cell16 (t.regs.get64 .rdi) v ⋆ F) ra t) :
    ∃ t', Load16Ret d v F ra t t' := by
  obtain ⟨_, hdf, hm⟩ := ht
  refine ⟨{ t with
      regs := ((t.regs.set64 .rsp (t.regs.rsp.toBitVec + 8)).set64 .rax (lo v)).set64 .rdx (hi v) },
    hal, ⟨⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, rfl, rfl⟩, ?_⟩
  · obtain ⟨x, y, hu, hd, hx, hy⟩ := hm
    exact ⟨x, y, hu, hd, ⟨_, Int.toBytes_length _ _, hx⟩, hy⟩
  · simp only [Regs.get64_set64_self, Regs.get64_set64_ne _ _ (show Reg64.rax ≠ .rdx by decide)]
    exact pair_hi_lo v

/-- A concrete aligned instance: an object at `0x1000` (16-byte aligned) satisfies
`Wide16Pre`, so `load16Ret_exists` applies to it. -/
theorem wide16Pre_example (t : MachineData) (h : t.regs.get64 .rdi = 0x1000#64) : Wide16Pre t := by
  rw [Wide16Pre, h]; decide

end X86Asm.Link
