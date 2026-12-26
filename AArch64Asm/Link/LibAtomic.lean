/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.Lib
public import AArch64Asm.Link.Lowering
public import Kraken.AArch64.AAPCS64
import Kraken.SeparationMem
import all Kraken.Separation
import all Kraken.Mem

/-!
# libatomic calls on AArch64, through the return

A libatomic call (`Atomic.LibCall`: the argument setup `setupV`, then `bl sym`) runs into code that
is not in the unit, so, like the TLS descriptor call (`AArch64Asm.Link.Tls`), it is proved at the
call boundary. This is milestone 20, step 20.19b, the AArch64 counterpart of
`X86Asm.Link.LibAtomic`.

* `libCall_through`: from the state `s` before the setup, the setup and the linked `bl`
  (`Link.call_correct`, with the site's `Call26At` and `Veneer` premises) reach the entry point `a`
  in a state `LibEntry`. That is `AAPCS64.Call` with the argument registers holding the arguments,
  and everything else as in `s` except `x16`, `x17`, `x30` and NZCV. Every return state the
  AAPCS64 part of a contract allows (`LibRet`) is back in the caller at the block's end
  (`LibBack`).
* For each generic entry point, its behaviour as a **callee contract** (`LoadRet`, `StoreRet`,
  `ExchangeRet`, `CasRet`): a relation between the entry state and the return state, stated with
  the entry's argument registers. The theorems (`load_through`, …, `cas_through`) say that for
  every return state satisfying the contract, the caller's buffers hold what the operation
  specifies, in terms of the caller's state.
* `*_exists`: from every entry state a call reaches, for a runtime that is ready (`LibReady`),
  some return satisfies the contract. So no theorem's inner implication is vacuous.

The contracts are never hypotheses of the theorems, only premises of the inner implication. The
statements hold whatever libatomic does, and say what follows if it does what its documentation
says. That GCC's libatomic does meet them is tested in part, not proved: step 20.20b measured
the object's footprint and the exact copies of the other operands black box, and checked the
pairing of the exclusives in the ways listed below (`widenWidth` says how). The stack use and the
rest of the runtime's footprint remain to be measured.

**The clobbers** (`libClobbers`): `x0`–`x18`, `x30`, NZCV and the exclusive monitor. On Linux
`x18` is caller-saved, AAPCS64 §6.1.1.

* **The monitor is unconstrained** at the return. libatomic's lock-free paths use `ldxr`/`stxr`
  and `ldxp`/`stxp`, or LSE forms where the core has them, and its lock path takes a
  `pthread_mutex`. A path that exits after a failed compare in a load-exclusive loop leaves the
  monitor marked by libatomic's own access, and a successful store-exclusive opens it.
* **The UNKNOWN bytes are unchanged**, and no byte is both known and UNKNOWN before and after
  (`MemApart`). The contract asks this only of a callee whose whole write footprint is known
  memory at the entry (`LibReady`). Then a faithful libatomic, run in Kraken, meets it:
  * Kraken makes bytes UNKNOWN only at a store-exclusive whose reservation is not the
    store's exact access. "Exact" means the same address, size, number of registers (`pair`) and
    TagChecked property (`Reservation`). **Platform assumption, not proved:** every
    store-exclusive libatomic executes, in its lock-free paths and in the mutex code, follows its
    own load-exclusive in the same loop iteration, with the same base register, so the same
    address and TagChecked property, and the same size and register count (`ldxr`/`stxr`,
    `ldxp`/`stxp`). Step 20.20b checked parts of it black box, for the builds `gcc14And15Widths`
    names:
    * statically, in the disassembly of each build: every store-exclusive is preceded, in its
      function and with no memory access between, by a load-exclusive with the same base
      register, size and pair form. This does not show that every run-time path pairs them;
    * in the instruction traces (`widenWidth` gives their bounds), filtered to libatomic's code:
      every store-exclusive to the object had the address and width of the load-exclusive
      before it;
    * process-wide, glibc's mutex code included, for three calls only (a locked 24-byte store, a
      locked 12-byte compare-exchange and a 12-byte load), on `cortex-a57` and `neoverse-n2`,
      with the toolchain's glibc 2.42 under both builds: every store-exclusive had the address,
      size and pair form of the load-exclusive before it.
    No check observed the TagChecked property. The caller's reservation
    at entry, or an UNKNOWN monitor, is replaced by that load-exclusive before any
    store-exclusive. So every store-exclusive is the exact match, `exclusive_pass`, which stores
    known bytes or fails with no data change. LSE leaves the monitor alone.
  * Kraken removes an UNKNOWN byte only by a store to it (`MachineData.write`). libatomic writes
    only to:
    * its stack reservation (owned);
    * the runtime's footprint outside the stack, the buffers and the object's padding
      (`LibRuntime.state`, owned), which is also all it reads there: the lock table, the C
      library's state, the thread's descriptor found through `TPIDR_EL0` (`LibRuntime.tp`);
    * the buffers, with the bytes around the object that a widened access covers. An aligned
      object of 1, 2, 4, 8 or 16 bytes is accessed exactly, without the lock. Any other object of
      fewer than 16 bytes is accessed, without the lock, as the first aligned word that holds it
      among the widths the entry point tries in the build, in order (`LibRuntime.widths`: 4, 8
      and 16, less those it lacks; a 3-byte load at a multiple of 4 reads 4 bytes; a 9-byte load
      inside an aligned 16-byte word reads the word, and writes it back with `stxp` on the
      measured CPU models without LSE2 other than `neoverse-n1`; a store, an exchange or a
      successful compare-exchange writes the word back, and a failed compare-exchange only reads
      it). Every other call takes the lock and copies exactly the object's bytes. The
      other operands (expected, desired, value, result) are always read or written exactly. So
      the object's footprint (`WideSpan`) is that word where libatomic widens (`widenWidth`, the
      footprint measured black box in step 20.20b, with the widths of the build, which
      `gcc14And15Widths` gives for the builds measured), and the object alone otherwise, and
      every other operand's is the operand alone. `LibReady`
      requires each byte of the object's footprint to be in a buffer or in the padding `pd`
      (`PadOk`), which every contract's memory holds as `Eq pd`, so they are known. Where the
      object is not widened, `pd` may be empty (`PadOk.of_not_widens`, `PadOk.of_size`).

    Under `MemApart` no known byte is UNKNOWN, so each such write erases nothing. A widened write
    (where a path writes at all) stores back the bytes it read around the object, which the
    sequential model sees unchanged.

  **The caller owns the padding.** Where it widens, libatomic really does read and write the
  bytes around the object in its aligned block, so a contract that asked only for the object's
  `n` bytes would be false of it. The honest contract makes the caller own, and the model know,
  the whole `WideSpan`, padding included. The alternative, letting bytes inside the span become
  UNKNOWN (`unknown` a clobber), would weaken every caller's result for a behaviour libatomic
  never has: its store-exclusives always match exactly. On hardware the padding is on the
  object's page, so it is mapped whenever the object is.

  **The padding is its own frame, returned unchanged.** Every contract's memory is the buffers,
  then `Eq pd ⋆ (rt.state ⋆ F)`: the padding `pd` exactly, separate from the buffers, the stack
  reservation, the runtime's state and the caller's frame `F`. libatomic writes the padding back
  as it read it, so every return gives `Eq pd` back, and a caller can meet `LibReady` for the next
  call from the last one's result (`A64LibAtomicTests`, "Two calls in a row"). The five parts,
  the reservation, the buffers, `pd`, `rt.state` and `F`, are pairwise disjoint by definition,
  and together they are the whole memory (`frame_parts`, `LibRet.frame`), so `rt.state` never
  holds the padding. A test meets a contract with all five non-empty (`A64LibAtomicTests`, "A
  3-byte load").

  **The runtime's memory is an invariant.** `rt.state` holds again at every return, of whatever
  bytes the runtime leaves there: libatomic and the C library may change their lock words and
  bookkeeping, so nothing says those bytes come back as they were. The bytes the contracts keep
  exactly are those they frame by equality: the padding `pd`, the caller's frame `F` where the
  caller states it as an equality, the UNKNOWN bytes, and the buffers other than the outputs
  the operation writes.

**The linked image.** `libCall_through`'s run is in the model (`Link.call_correct`), and applying
it to an image needs what `call_correct` documents:

* The site target `T` must be the one decoded from the linked `bl` at `P`, `P + off`, with `off`
  read from its `imm26`. `Call26At` relates `off` only to the caller's `T`.
* `Veneer` must model the stub the call actually takes. A lazily bound PLT entry's first call runs
  the dynamic linker's resolver, which writes `.got.plt`, so `Veneer`, which keeps memory, does
  not describe it. The supported routing is a direct `bl`, a linker veneer, or a PLT entry whose
  slot is already resolved (`-z now`, or after the first call; not with `LD_BIND_NOT`). A PAC PLT
  (`-z pac-plt`) cannot be run in Kraken.
* `a` is `M.bind sym`. libatomic is a shared library, so in a non-PIC executable a canonical PLT
  entry can be the binding. Then `a` is the stub itself (`Veneer.refl`), and the code that must
  satisfy `LibRet` from `a` is the stub followed by the function, as one callee. In every case
  the contract is about the code that runs from `a` until control returns to `ra`.
-/

@[expose] public section

open Kraken (WellFormedLayout)
open Kraken.AArch64 Kraken.AArch64.Stack
open VerifiedAsm

namespace AArch64Asm.Atomic.LibCall

/-- The call's link unit: the code before the block (`pre`), the setup, the linked `bl` (a branch
by `off`, `Link.Seq.blRel`) and the rest of the unit. -/
abbrev unit (c : LibCall) (pre : Code) (off : Int64) (rest : Code) : Code :=
  (pre ++ setupProg c.args) ++ (Link.Seq.blRel off ++ rest)

/-- It is `Link.call_correct`'s unit, for every code model and skip label, since the call is not
nullable. -/
theorem unit_eq (c : LibCall) (pre : Code) (off : Int64) (rest : Code) (cm : CodeModel)
    (skip : Kraken.Label) :
    c.unit pre off rest =
      Link.callUnit (pre ++ setupProg c.args) cm false c.op.symbol skip off rest :=
  rfl

end AArch64Asm.Atomic.LibCall

namespace AArch64Asm.Link

open AArch64Asm.Atomic
open Block (Addr)

/-! ## The call boundary -/

/-- The registers an AAPCS64 callee may change: `x0`–`x18` (on Linux `x18` is caller-saved,
AAPCS64 §6.1.1) and `x30`. The veneer's `x16` and `x17`, the `bl`'s `x30` and the argument
registers `x0`–`x5` are among them. -/
def callerSaved : List XReg :=
  [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15, .X16,
   .X17, .X18, .X30]

/-- **What a libatomic call may change**: the caller-saved registers, NZCV and the exclusive
monitor. It may not change `sp`, `x19`–`x29` or the UNKNOWN bytes (see the module
documentation), and `pauth` and `tpidr_el0` never change (`Clobbers.Agree`). -/
def libClobbers : Clobbers := { xregs := callerSaved, nzcv := true, excl := true }

/-- An argument register's value in the state `t`. -/
abbrev argAt (t : MachineState) (r : XReg) : BitVec 64 := (t.data.regs.getXReg r).toBitVec

/-- **The entry point's entry state** `t`, reached from the state `s` before the setup, for the
callee's address `a`, the return address `ra`, the stack allowance `A` and the memory `R` beside
the reservation:

* control is at `a`, which is 4-aligned, and so is `ra`;
* `AAPCS64.Call`: `sp` 16-byte aligned, `x30 = ra`, and memory the reservation and `R`;
* each argument register holds its argument's value in `s`;
* everything else is as in `s`, except `x16`, `x17` (a veneer's), `x30` and NZCV. That includes
  `sp`, `x19`–`x29`, the monitor, the UNKNOWN bytes, `pauth` and `tpidr_el0`;
* memory, known and UNKNOWN, is as in `s`, and no byte is both known and UNKNOWN. -/
def LibEntry (c : LibCall) (A : Nat) (R : Mem 64 → Prop) (a ra : Int64) (s : MachineData)
    (t : MachineState) : Prop :=
  t.pc = a ∧ a.toBitVec.toNat % 4 = 0 ∧ ra.toBitVec.toNat % 4 = 0 ∧
    AAPCS64.Call A R ra t.data ∧
    (∀ p ∈ c.args, argAt t p.1 = p.2.val s) ∧
    ({ xregs := c.args.map Prod.fst ++ [.X16, .X17, .X30], nzcv := true } : Clobbers).Agree s
      t.data ∧
    memory t.data = memory s ∧ MemApart t.data

/-- **The AAPCS64 part of every libatomic contract**, from the entry `t` to the return `t'`:
control at `ra`; only `libClobbers` changed, so `sp`, `x19`–`x29`, the UNKNOWN bytes, `pauth`
and `tpidr_el0` are as at entry, and **the monitor is unconstrained**; memory is the
reservation, owned again with any contents, and `R'`; and no byte is both known and UNKNOWN. -/
def LibRet (A : Nat) (R' : Mem 64 → Prop) (ra : Int64) (t t' : MachineState) : Prop :=
  t'.pc = ra ∧ libClobbers.Agree t.data t'.data ∧
    (t'.data.dmem =⋆ Reserve A t.data.regs.SP.toBitVec ⋆ R') ∧ MemApart t'.data

/-- **Back in the caller** at the block's end `e`, from the state `s` before the setup: only
`libClobbers` changed since `s`, memory is the reservation and `R'`, and no byte is both known
and UNKNOWN. -/
def LibBack (A : Nat) (R' : Mem 64 → Prop) (e : Int64) (s : MachineData) (t' : MachineState) :
    Prop :=
  t'.pc = e ∧ libClobbers.Agree s t'.data ∧
    (t'.data.dmem =⋆ Reserve A s.regs.SP.toBitVec ⋆ R') ∧ MemApart t'.data

/-- A `LibRet` return is an AAPCS64 return. -/
theorem LibRet.aapcs {A : Nat} {R' : Mem 64 → Prop} {ra : Int64} {t t' : MachineState}
    (h : LibRet A R' ra t t') : AAPCS64.Ret A R' ra t.data t'.data := by
  obtain ⟨-, hag, hm, -⟩ := h
  have hk : ∀ r : XReg, r ∉ callerSaved → t'.data.regs.getXReg r = t.data.regs.getXReg r :=
    fun r hr => hag.1 r hr
  refine ⟨congrArg UInt64.toBitVec (hag.2.1 rfl), ?_, hm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact hk .X19 (by simp [callerSaved]) | exact hk .X20 (by simp [callerSaved])
    | exact hk .X21 (by simp [callerSaved]) | exact hk .X22 (by simp [callerSaved])
    | exact hk .X23 (by simp [callerSaved]) | exact hk .X24 (by simp [callerSaved])
    | exact hk .X25 (by simp [callerSaved]) | exact hk .X26 (by simp [callerSaved])
    | exact hk .X27 (by simp [callerSaved]) | exact hk .X28 (by simp [callerSaved])
    | exact hk .X29 (by simp [callerSaved])

/-- The argument registers are caller-saved. -/
theorem args_callerSaved (sp : LibSpec) : ∀ p ∈ sp.args, p.1 ∈ callerSaved := by
  intro p hp
  have := LibSpec.args_argRegs sp p hp
  simp only [argRegs, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h | h | h <;> rw [h] <;> simp [callerSaved]

/-- The argument registers are not the veneer's or the link register. -/
theorem args_not_ip (sp : LibSpec) : ∀ p ∈ sp.args, p.1 ∉ [XReg.X16, .X17, .X30] := by
  intro p hp
  have := LibSpec.args_argRegs sp p hp
  simp only [argRegs, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h | h | h <;> rw [h] <;> simp

theorem memApart_of_memory {s t : MachineData} (h : memory t = memory s) (hap : MemApart s) :
    MemApart t := by
  obtain ⟨hd, hu⟩ := memory_eq_iff.mp h
  intro a ha
  rw [hd]; rw [hu] at ha; exact hap a ha

/-- A state with no UNKNOWN bytes has `MemApart`. Every initial state does, and every Kraken step
keeps it. -/
theorem memApart_of_isEmpty {s : MachineData} (h : s.unknownMem = ∅) : MemApart s := by
  intro a ha
  rw [h] at ha
  exact absurd ha (Std.ExtHashMap.not_mem_empty)

theorem add4_aligned {P : Int64} (h : P.toBitVec.toNat % 4 = 0) :
    (P + 4).toBitVec.toNat % 4 = 0 := by
  rw [Int64.toBitVec_add, BitVec.toNat_add]
  have : (4 : Int64).toBitVec.toNat = 4 := rfl
  rw [this]
  omega

/-- **A libatomic call, at the call boundary.** In the unit `c.unit pre off rest` (the code
`pre`, the setup, the linked `bl` by `off`, and `rest`) linked against `M`, the call to `sym`
(not nullable) is resolved at its site to `off` (`hsite`), and from there reaches `sym`'s binding
`a` (`hV`). From the state `s` before the setup, whose buffers and stack satisfy
`BuffersOk` (with `R`, the memory beside the reservation) and with no byte both known and
UNKNOWN, the setup and the `bl` reach `a` in a state `LibEntry` for the return address
`ra = P + 4`, the block's end. Every return state satisfying `LibRet` is then back in the caller
there (`LibBack`).

What applying this to a linked image needs (`T` from the decoded branch, the routing `hV` models,
and the code that must satisfy `LibRet` from `a`) is in the module documentation. -/
theorem libCall_through (c : LibCall) (pre rest : Code) (off : Int64)
    [l : WellFormedLayout (c.unit pre off rest)] (h4 : A64Layout (c.unit pre off rest))
    {M : LinkModel} (null : Kraken.Label → Bool) (hnull : null c.op.symbol = false)
    {a : Int64} (hf : M.bind c.op.symbol = some a) (halign : a.toBitVec.toNat % 4 = 0)
    (T : Kraken.Label → Int → Int → Option Int)
    (hsite : M.Call26At null T
      ((c.unit pre off rest).toExecutable.addrOf (pre ++ setupProg c.args).length) c.op.symbol off)
    {lim A : Nat} {R : Mem 64 → Prop} (s : MachineData) (hb : c.spec.BuffersOk s lim A R)
    (hap : MemApart s)
    (hV : Veneer (Executable.withResolver (c.unit pre off rest).toExecutable M.resolver)
      ((c.unit pre off rest).toExecutable.addrOf (pre ++ setupProg c.args).length + off) a
      (Reserve A s.regs.SP.toBitVec ⋆ R)) :
    let U := c.unit pre off rest
    let P := U.toExecutable.addrOf (pre ++ setupProg c.args).length
    let ra := P + 4
    Eventually (step1 (Executable.withResolver U.toExecutable M.resolver))
      (fun st => LibEntry c A R a ra s st ∧
        ∀ R' t', LibRet A R' ra st t' →
          LibBack A R' (U.toExecutable.addrOf ((pre ++ setupProg c.args).length + 1)) s t')
      ⟨s, U.toExecutable.addrOf pre.length⟩ := by
  intro U P ra
  -- The setup, at `pre.length` in the unit.
  letI lpre : WellFormedLayout (pre ++ setupProg c.args) := layoutLeft l
  letI lset : WellFormedLayout (setupProg c.args) := layoutRight lpre
  have hsub : @Sub _ _ (setupProg c.args) lset.toLayout U l.toLayout pre.length :=
    (Sub.trans (Sub.right pre (setupProg c.args) (l := lpre))
      (Sub.left (pre ++ setupProg c.args) (Link.Seq.blRel off ++ rest) (l := l))).congr
      (Nat.zero_add _)
  have hrf := resolverFree_of_resolverFreeB (resolverFreeB_setupProg c.args)
  have hsetup := (c.setup.toLinked hrf).spec M.resolver trivial U pre.length lset hsub
    (fun _ => 0) () (fun _ h => nomatch h) s trivial
  refine eventually_trans _ _ _ _ hsetup ?_
  rintro ⟨s1, pc⟩ ⟨⟨hpc, hargs, hmem⟩, hag⟩
  dsimp only at hpc hargs hmem hag ⊢
  have hpc' : pc = P := by
    rw [hpc]
    show (setupProg c.args).toExecutable.addrOf (setupProg c.args).length = _
    rw [hsub.addr _ (Nat.le_refl _)]
    simp only [P, List.length_append]
  subst hpc'
  have hsp1 : s1.regs.SP = s.regs.SP := hag.2.1 rfl
  have hmem1 : s1.dmem =⋆ Reserve A s.regs.SP.toBitVec ⋆ R := by
    rw [dmem_of_memory hmem]; exact hb.reserved
  -- The call.
  have hval : M.addrValue null c.op.symbol = some a := by
    rw [M.addrValue_of_not_null hnull, hf]
  have hcall := call_correct (M := M) (sym := c.op.symbol) .nonPic false c.op.symbol off
    (pre ++ setupProg c.args) (rest := rest) (l := l) h4 null hnull a hval (fun _ => halign) T
    (fun _ => hsite) 0 (fun h => nomatch h) (Reserve A s.regs.SP.toBitVec ⋆ R) (fun _ => hV) s1
    hmem1
  refine eventually_weaken _ _ _ _ ?_ hcall
  rintro st hst
  simp only [Bool.false_eq_true, false_and, ite_false] at hst
  obtain ⟨hpca, hal, hx30, hk⟩ := hst
  have hP : P.toBitVec.toNat % 4 = 0 :=
    h4.2 (pre ++ setupProg c.args).length ⟨.W64, .BL (.int64 off)⟩
      (by simp [LibCall.unit, Link.Seq.blRel])
  have hra : ra.toBitVec.toNat % 4 = 0 := add4_aligned hP
  have hspst : st.data.regs.SP = s.regs.SP := hk.sp.trans hsp1
  have hmemst : memory st.data = memory s := hk.2.trans hmem
  -- Everything since `s`: the setup's registers, then the call's.
  have hagst : ({ xregs := c.args.map Prod.fst ++ [.X16, .X17, .X30], nzcv := true } :
      Clobbers).Agree s st.data :=
    (hag.trans hk.1).mono ⟨fun _ hr => hr, fun h => h, fun _ => rfl, fun h => h, fun h => h⟩
  refine ⟨⟨hpca, hal, hra, ⟨?_, ?_, ?_⟩, fun p hp => ?_, hagst, hmemst,
    memApart_of_memory hmemst hap⟩, fun R' t' hr => ?_⟩
  · show st.data.regs.SP.toBitVec.toNat % 16 = 0
    rw [hspst]; exact hb.aligned
  · show (st.data.regs.getXReg .X30).toBitVec = ra.toBitVec
    rw [hx30]; rfl
  · rw [hspst, dmem_of_memory hmemst]; exact hb.reserved
  · show (st.data.regs.getXReg p.1).toBitVec = _
    rw [hk.xreg (args_not_ip c.spec p hp)]
    exact hargs p hp
  · obtain ⟨hpc', hag', hm', hap'⟩ := hr
    refine ⟨?_, ?_, ?_, hap'⟩
    · rw [hpc']
      show P + 4 = _
      rw [addrOf_instr_succ h4.1 (ins := ⟨.W64, .BL (.int64 off)⟩)
        (by simp [LibCall.unit, Link.Seq.blRel])]
    · refine (hagst.trans hag').mono ⟨fun r hr => ?_, fun h => by simp [libClobbers] at h,
        fun _ => rfl, fun _ => rfl, fun h => by simp [libClobbers] at h⟩
      simp only [Clobbers.union_xregs, List.mem_append, List.mem_map] at hr
      rcases hr with (⟨p, hp, rfl⟩ | hr) | hr
      · exact args_callerSaved c.spec _ hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp [libClobbers, callerSaved]
      · exact hr
    · rw [← hspst]; exact hm'

/-! ## The libatomic runtime's readiness -/

/-- **The width of libatomic's widened access to the `n`-byte atomic object at `p`** (`mptr`), if
it widens, for an entry point that tries the widths `ws` in that order (`LibRuntime.widths`): the
first `N` of `ws` whose aligned `N`-byte word holds the whole object; `none` if it does not
widen, and the access is to the object's `n` bytes exactly. Only the object is ever widened:
every other operand is copied exactly.

This is the footprint measured black box in step 20.20b, for the two builds `gcc14And15Widths`
names, under `qemu-aarch64` on the CPU models `cortex-a57` (no LSE), `neoverse-n1` (LSE),
`neoverse-n2` (LSE2) and `max`, single-threaded, each run one sequentially consistent call of a
generic entry point (compare-exchange both succeeding and failing). Two sweeps:
* **instruction traces**: sizes 1 to 16, 17, 24 and 32, every address modulo 16, the object and
  the operands on writable pages, every executed instruction of libatomic's code with its
  registers, so every access to the object and the operands with its address and width;
* **fault, pattern and interposition sweep**: sizes 1 to 32, every address modulo 16, the object
  and the operands flush against or near `PROT_NONE` pages, the object also on a read-only page,
  pattern bytes around every buffer, and `pthread_mutex_lock`, `memcpy` and `memcmp` interposed.

What they showed, in both builds and on every CPU model:
* An aligned object of 1, 2, 4, 8 or 16 bytes is accessed exactly, without the lock (traces). An
  aligned 16-byte load, like a widened one below, writes its word back on `cortex-a57`.
* Any other object of fewer than 16 bytes, if some width of `ws` has an aligned word holding all
  of it (`r + n ≤ N`, `r = mptr % N`), is accessed as the first such word, without the lock
  (traces). A load only reads a 4- or 8-byte word. A 16-byte word it reads with `ldaxp` then
  `stxp`, so it writes the word back, on `cortex-a57`, and with `ldar` then `ldp`, so it only
  reads, on `neoverse-n1`, `neoverse-n2` and `max`. A store, an exchange or a successful
  compare-exchange reads the word and writes it back whole with `ldxr`/`stxr`; a failed
  compare-exchange only reads it. No pattern byte around the object changed (both sweeps), so
  each write back stored the bytes around the object as it read them.
* Every other call, including every call of 17 to 32 bytes, takes a `pthread_mutex` once and
  copies exactly the object's `n` bytes (`memcpy`, and `memcmp` for a compare-exchange: the
  sweep), with no instruction of libatomic's own touching the object (the traces, at the sizes
  traced).
* The other operands are read or written exactly (traces; no fault against `PROT_NONE` and no
  changed pattern byte in the sweep).
* An exchange called with the same pointer as result and value buffer went through a stack
  buffer, in the reservation (a separate run, locked 12- and 24-byte exchanges); with separate
  buffers, which the generic-call contract requires, it copies directly.

Which widths an entry point tries depends on the build and the entry point, so they are a
parameter, `ws`, which leaves out the widths the entry point does not try. The generic calls of
`Atomic.Lib` never have a size of 1, 2, 4, 8 or 16, but the definition covers them.

**Platform assumption, tested black box (step 20.20b) and not proved:** this case split is the
footprint of the real library, with `ws` the widths its build tries for the entry point. Every
traced call of both builds, on every CPU model, has the footprint this definition gives at
`gcc14And15Widths`. -/
def widenWidth (ws : List Nat) (p : BitVec 64) (n : Nat) : Option Nat :=
  if n = 0 ∨ 16 ≤ n ∨ ((n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) ∧ p.toNat % n = 0) then none
  else ws.find? fun N => p.toNat % N + n ≤ N

/-- **The bytes libatomic's access to the `n`-byte atomic object at `p` may touch** (`k` among
them), for an entry point that tries the widths `ws`: the aligned word of `widenWidth ws p n`
bytes holding the object where libatomic widens the access, and exactly the object's `n` bytes
otherwise. -/
def WideSpan (ws : List Nat) (p : BitVec 64) (n : Nat) (k : BitVec 64) : Prop :=
  match widenWidth ws p n with
  | some N => p.toNat / N * N ≤ k.toNat ∧ k.toNat < p.toNat / N * N + N
  | none => p.toNat ≤ k.toNat ∧ k.toNat < p.toNat + n

/-- **The widths measured for GCC 14's and GCC 15.2's libatomic on AArch64**, for each generic entry
point, in order: 4, 8 and 16 for a load, and 4 and 8 for a store, an exchange and a
compare-exchange, which take the lock where a load uses the 16-byte word (for an aligned 12-byte
object, say). Those three never widen a smaller object to 16 bytes, but an aligned 16-byte object
they access exactly, without the lock (a compare-exchange with `caspal` on an LSE core). The builds
are Ubuntu noble's `libatomic1` 14.2.0-4ubuntu2~24.04.2 (GCC 14, the hosted arm runner's) and the
Arm GNU Toolchain 15.2.rel1's (GCC 15.2). Step 20.20b measured both black box, under `qemu-aarch64`
on the CPU models `cortex-a57`, `neoverse-n1`, `neoverse-n2` and `max`, single-threaded
(`widenWidth`): the two builds agree on every CPU model. No theorem of this module depends on it; it
is one value of `LibRuntime.widths`. -/
def gcc14And15Widths : LibOp → List Nat
  | .load => [4, 8, 16]
  | .store | .exchange | .compareExchange => [4, 8]

/-- **The libatomic runtime** a call is proved against, a platform parameter (`docs/ASM-aarch64.md`,
"libatomic calls"): GCC's libatomic, on glibc, on AArch64 Linux.

* `stack`: the most stack, in bytes below `sp`, that a generic entry point uses, with what it
  calls.
* `state`: **the callee's whole footprint outside the stack, the buffers and the object's
  padding** (`pd`, `PadOk`), everything it reads or writes there, all of it known (so mapped)
  and held by `state` at the entry, in the caller's frame. The padding is not in `state`: the
  contracts frame it on its own, as `Eq pd`, apart from `state`. `state` is libatomic's lock
  table, each lock initialised and none held by the thread (the model is sequential: a lock held
  across the call would deadlock it); the C library
  state its locking reads and writes, including the calling thread's descriptor, which
  `pthread_mutex_lock` reads (the thread's `tid`) even for an uncontended normal mutex; and the
  data libatomic and the C library read, their relocated GOTs among them. **Internal linkage** is
  resolved: each call libatomic makes through its own PLT (to `pthread_mutex_lock`, say) has its
  slot bound already (`-z now`, or an earlier call), so no first call runs the dynamic linker's
  resolver, which reads and writes memory outside `state`.
* `tp`: the thread pointer, `TPIDR_EL0`, through which the C library finds the thread's
  descriptor in `state`. Readiness requires `TPIDR_EL0 = tp` at the entry (`LibReady`), and every
  call preserves it (`libClobbers` leaves `tpidr_el0`). It is the only system register the model
  has that the runtime reads, besides the PAuth keys, which a call also preserves and which need
  no particular value.

* `widths`: for each generic entry point, the widths `N` of the aligned words its lock-free
  paths may widen the object to, in the order it tries them (`widenWidth`). This depends on the
  build; `gcc14And15Widths` is the one measured for GCC 14's and GCC 15.2's (step 20.20b).

**`state` is an invariant, not fixed memory.** Every contract asks that `state` hold again at
the return, of whatever bytes the runtime leaves there then: the runtime may change them (a lock
word, the C library's bookkeeping), and nothing says it keeps them byte for byte. The contracts
keep bytes exactly only where they frame them by equality: the padding `pd`, the caller's frame
`F` where the caller states it as an equality, the UNKNOWN bytes, and the buffers other than the
outputs the operation writes.

The fields are parameters here, not values: step 20.20b must measure, for GCC's libatomic, the
stack an entry point uses (`stack`) and the memory it reads or writes outside the stack, the
buffers and the padding (`state`'s footprint, reads as well as writes), so that a caller can
choose `A` and the frame to meet `LibReady`. The widths each entry point widens to (`widths`) are
measured: `gcc14And15Widths`. -/
structure LibRuntime where
  /-- The most stack below `sp` an entry point uses. -/
  stack : Nat
  /-- The callee's whole footprint outside the stack, the buffers and the padding, read or
  written: an invariant, holding at the entry and again at every return, of bytes the runtime
  may change. -/
  state : Mem 64 → Prop
  /-- The thread pointer (`TPIDR_EL0`) that `state`'s thread descriptor is for. -/
  tp : UInt64
  /-- The widths each entry point tries, in order, for its widened access to the object. -/
  widths : LibOp → List Nat

/-- **The padding is framed**: every byte libatomic's access to the `n`-byte object at `obj` may
touch, for an entry point that tries the widths `ws` (`WideSpan`), is in the object, in one of
the other buffers at `ps`, or in the padding `pd`.
Only the object is ever widened: the other operands (the expected, desired, value and result
buffers) are read or written exactly, `n` bytes each (`widenWidth`). The padding is a separate part
of every contract's memory (`Eq pd`, beside the buffers, the reservation and the runtime's
state), returned unchanged, so a caller that met this for one call meets it for the next. -/
def PadOk (ws : List Nat) (obj : BitVec 64) (ps : List (BitVec 64)) (n : Nat) (pd : Mem 64) :
    Prop :=
  ∀ k, WideSpan ws obj n k → (k - obj).toNat < n ∨ (∃ q ∈ ps, (k - q).toNat < n) ∨ k ∈ pd

/-- Where libatomic does not widen the object's access, the footprint is the buffers themselves,
and the padding may be empty (or anything). -/
theorem PadOk.of_not_widens {ws : List Nat} {obj : BitVec 64} {ps : List (BitVec 64)} {n : Nat}
    (pd : Mem 64) (h : widenWidth ws obj n = none) : PadOk ws obj ps n pd := by
  intro k hk
  unfold WideSpan at hk
  rw [h] at hk
  refine .inl ?_
  rw [BitVec.toNat_sub]
  have := k.isLt
  omega

/-- A size of 16 or more is never widened (`widenWidth` is `none` for every `n ≥ 16`). In the
measured builds an aligned 16-byte object is accessed exactly without the lock, and every other
call of 16 to 32 bytes took the lock and copied exactly. -/
theorem PadOk.of_size {ws : List Nat} {obj : BitVec 64} {ps : List (BitVec 64)} {n : Nat}
    (pd : Mem 64) (h : 16 ≤ n) : PadOk ws obj ps n pd :=
  PadOk.of_not_widens pd (by simp [widenWidth, h])

/-- **The libatomic runtime is ready for a call** to the entry point `op` in the state `t`, with
the stack allowance `A`, the `n`-byte object at `obj`, the other buffers at `ps`, and the padding
`pd`: the allowance covers the runtime's stack use, the padding is framed for the widths `op`
tries (`PadOk` at `rt.widths op`), and the thread pointer is the
runtime's (`TPIDR_EL0 = rt.tp`). The contracts' memory holds the buffers, `Eq pd`, the runtime's
footprint `rt.state` and the caller's frame, so every byte a faithful libatomic reads or writes
outside its stack is known at the entry. Together with `MemApart`, this makes the contract's
"UNKNOWN bytes unchanged" true of it (module documentation). The bytes around the object in its
aligned word (`widenWidth`) are on the object's page, so on hardware they are mapped whenever
the object is.

Only the thread pointer is about the state, and every call preserves it (`LibReady.of_tpidr`):
the memory readiness relies on is in the contracts' frames. Every return gives back the padding
exactly and a memory where `rt.state` holds again. -/
def LibReady (rt : LibRuntime) (op : LibOp) (A : Nat) (obj : BitVec 64) (ps : List (BitVec 64))
    (n : Nat) (pd : Mem 64) (t : MachineData) : Prop :=
  rt.stack ≤ A ∧ PadOk (rt.widths op) obj ps n pd ∧ t.tpidrEL0 = rt.tp

theorem LibReady.of_tpidr {rt : LibRuntime} {op : LibOp} {A : Nat} {obj : BitVec 64}
    {ps : List (BitVec 64)} {n : Nat} {pd : Mem 64} {t t' : MachineData}
    (h : LibReady rt op A obj ps n pd t) (ht : t'.tpidrEL0 = t.tpidrEL0) :
    LibReady rt op A obj ps n pd t' :=
  ⟨h.1, h.2.1, ht ▸ h.2.2⟩

/-! ## The generic entry points' contracts

The objects are byte strings: `Eq (bs.At a)` is the `n` bytes at `a` holding `bs`. Each contract
starts with what the entry point requires: every operand `n` bytes long, `n` the size the call
passes in `x0` (`GenericPre`), and the runtime ready (`LibReady`, with the padding `pd`). The
theorems show that the call establishes both. Each contract's memory ends with
`Eq pd ⋆ (rt.state ⋆ F)`: the padding unchanged, `rt.state` holding again (of bytes the runtime
may have changed), and the caller's frame. The orders are not constrained, since the model is
sequential. -/

/-- The size argument `x0` is the length of each byte string in `bss`. -/
def GenericPre (t : MachineData) (bss : List (List UInt8)) : Prop :=
  ∀ bs ∈ bss, bs.length = (t.regs.getXReg .X0).toNat

/-- The C `bool` result `ok`: only the low byte of `w0`. AAPCS64 leaves bits 8 and up of `x0`
unspecified. -/
abbrev RetFlag (t' : MachineData) (ok : Bool) : Prop :=
  (t'.regs.getXReg .X0).toBitVec.setWidth 8 = BitVec.ofNat 8 ok.toNat

/-- **`__atomic_load(n, obj, ret, order)`**: with the object at `x1` holding `bs`, the `n` bytes at
`ret` (`x2`) get `bs`. The object stays owned, holding `bs`. **Platform assumption:** the object
must be in writable memory: on the measured CPU models without LSE2 other than `neoverse-n1`,
libatomic serves a load whose aligned word is 16 bytes with an `ldaxp`/`stxp` of that word, so on
a read-only page it faults; on `neoverse-n1` and those with LSE2 it only reads (measured black
box, step 20.20b; `Atomic.Lib`, "a generic load's object is writable"). The requirement holds for
every core, the portable rule. Ownership is the model's only notion of writability. -/
def LoadRet (rt : LibRuntime) (pd : Mem 64) (A : Nat) (bs : List UInt8)
    (F : Mem 64 → Prop) (ra : Int64)
    (t t' : MachineState) : Prop :=
  GenericPre t.data [bs] ∧ LibReady rt .load A (argAt t .X1) [argAt t .X2] bs.length pd t.data ∧
    LibRet A (Eq (bs.At (argAt t .X1)) ⋆ Eq (bs.At (argAt t .X2)) ⋆ (Eq pd ⋆ (rt.state ⋆ F)))
      ra t t'

/-- **`__atomic_store(n, obj, val, order)`**: with `val` (`x2`) holding `bs`, the object at `x1`
gets `bs`. -/
def StoreRet (rt : LibRuntime) (pd : Mem 64) (A : Nat) (bs : List UInt8)
    (F : Mem 64 → Prop) (ra : Int64)
    (t t' : MachineState) : Prop :=
  GenericPre t.data [bs] ∧ LibReady rt .store A (argAt t .X1) [argAt t .X2] bs.length pd t.data ∧
    LibRet A (Eq (bs.At (argAt t .X1)) ⋆ Eq (bs.At (argAt t .X2)) ⋆ (Eq pd ⋆ (rt.state ⋆ F)))
      ra t t'

/-- **`__atomic_exchange(n, obj, val, ret, order)`**: the object at `x1`, holding `old`, gets `new`
from `val` (`x2`), and `ret` (`x3`) gets `old`. -/
def ExchangeRet (rt : LibRuntime) (pd : Mem 64) (A : Nat) (old new : List UInt8) (F : Mem 64 → Prop)
    (ra : Int64) (t t' : MachineState) : Prop :=
  GenericPre t.data [old, new] ∧
    LibReady rt .exchange A (argAt t .X1) [argAt t .X2, argAt t .X3] old.length pd t.data ∧
    LibRet A (Eq (new.At (argAt t .X1)) ⋆ Eq (new.At (argAt t .X2)) ⋆ Eq (old.At (argAt t .X3)) ⋆
      (Eq pd ⋆ (rt.state ⋆ F))) ra t t'

/-- The outcome of a generic compare-exchange on the object at `O` (holding `cur`), with the
expected value at `E` (`exp`) and the desired one at `D` (`des`), as x86-64's `CasBytes`. On a
match the object gets `des`; otherwise the expected buffer gets `cur`. -/
def CasBytes (O E D : BitVec 64) (cur exp des : List UInt8) (F : Mem 64 → Prop) (ok : Bool)
    (m : Mem 64) : Prop :=
  if exp = cur then ok = true ∧ (m =⋆ Eq (des.At O) ⋆ Eq (exp.At E) ⋆ Eq (des.At D) ⋆ F)
  else ok = false ∧ (m =⋆ Eq (cur.At O) ⋆ Eq (cur.At E) ⋆ Eq (des.At D) ⋆ F)

/-- **`__atomic_compare_exchange(n, obj, exp, des, success, failure)`**: `CasBytes` for the object
at `x1`, the expected value at `x2` and the desired one at `x3`, all `n` bytes, with the flag in
the low byte of `w0` (`RetFlag`). -/
def CasRet (rt : LibRuntime) (pd : Mem 64) (A : Nat) (cur exp des : List UInt8)
    (F : Mem 64 → Prop) (ra : Int64)
    (t t' : MachineState) : Prop :=
  GenericPre t.data [cur, exp, des] ∧
    LibReady rt .compareExchange A (argAt t .X1) [argAt t .X2, argAt t .X3] cur.length pd t.data ∧
    ∃ ok, LibRet A (CasBytes (argAt t .X1) (argAt t .X2) (argAt t .X3) cur exp des
      (Eq pd ⋆ (rt.state ⋆ F)) ok) ra t t' ∧ RetFlag t'.data ok

/-! ### Facts about the entry -/

theorem args_of_spec {c : LibCall} {sp : LibSpec} (hc : c.spec = sp) : c.args = sp.args := by
  simp only [LibCall.args, hc]

/-- The entry's argument registers hold the arguments. -/
theorem LibEntry.arg {c : LibCall} {A : Nat} {R : Mem 64 → Prop} {a ra : Int64}
    {s : MachineData} {t : MachineState} (he : LibEntry c A R a ra s t) {r : XReg} {x : Arg}
    (h : (r, x) ∈ c.args) : argAt t r = x.val s :=
  he.2.2.2.2.1 _ h

/-- The setup and the call leave the thread pointer. -/
theorem LibEntry.tpidr {c : LibCall} {A : Nat} {R : Mem 64 → Prop} {a ra : Int64}
    {s : MachineData} {t : MachineState} (he : LibEntry c A R a ra s t) :
    t.data.tpidrEL0 = s.tpidrEL0 :=
  he.2.2.2.2.2.1.2.2.2.2.2.2

theorem LibEntry.memory_eq {c : LibCall} {A : Nat} {R : Mem 64 → Prop} {a ra : Int64}
    {s : MachineData} {t : MachineState} (he : LibEntry c A R a ra s t) :
    memory t.data = memory s :=
  he.2.2.2.2.2.2.1

/-- The call passes the size in `x0`, so each operand of `n` bytes is as long as the size
argument. -/
theorem LibEntry.generic {c : LibCall} {A : Nat} {R : Mem 64 → Prop} {a ra : Int64}
    {s : MachineData} {t : MachineState} (he : LibEntry c A R a ra s t) {n : Nat}
    (h0 : (XReg.X0, Arg.imm n) ∈ c.args) (hn : n < 2 ^ 64) (bss : List (List UInt8))
    (hl : ∀ bs ∈ bss, bs.length = n) : GenericPre t.data bss := by
  intro bs hb
  have := he.arg h0
  show bs.length = (t.data.regs.getXReg .X0).toBitVec.toNat
  rw [show (t.data.regs.getXReg .X0).toBitVec = _ from this, hl bs hb]
  simp [Arg.val, Nat.mod_eq_of_lt hn]

theorem size_lt_of_spec {c : LibCall} {n : Nat} (h : c.spec.size = n) : n < 2 ^ 64 :=
  h ▸ c.size_ok.2.1

/-! ### Separation and the known bytes -/

local instance : Std.Associative (α := Mem 64 → Prop) (· ⋆ ·) := ⟨Std.ExtHashMap.sep_assoc⟩
local instance : Std.Commutative (α := Mem 64 → Prop) (· ⋆ ·) := ⟨Std.ExtHashMap.sep_comm⟩

/-- Storing bytes over an owned span of the same length: the span then holds them. -/
theorem storeBytes_frame {m : Mem 64} {r : BitVec 64} {b0 bs : List UInt8} {K : Mem 64 → Prop}
    (hl : b0.length = bs.length) (h : m =⋆ Eq (b0.At r) ⋆ K) :
    Mem.storeBytes m r bs =⋆ Eq (bs.At r) ⋆ K :=
  Mem.storeBytes_sep r bs.length b0 bs K m ⟨h, hl, rfl⟩

/-- The keys of a part of a separated memory are keys of the memory. -/
theorem mem_of_sep {m : Mem 64} {P K : Mem 64 → Prop} (h : m =⋆ P ⋆ K) {x : Mem 64}
    (hP : ∀ y, P y → y = x) {k : BitVec 64} (hk : k ∈ x) : k ∈ m := by
  obtain ⟨y, z, hu, -, hy, -⟩ := h
  rw [← hu, hP y hy, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
  exact .inl hk

/-! ### The frame is pairwise disjoint

Every contract's memory is `Reserve A sp ⋆ (B ⋆ (Eq pd ⋆ (rt.state ⋆ F)))`, with `B` the
buffers. Separation makes the five parts pairwise disjoint by definition (`frame_parts`): the
reservation, the buffers, the padding, the runtime's footprint and the caller's frame never share
a byte, and together they are the whole memory. So `rt.state` cannot hold the padding (it is
`pd`), nor any byte of the stack or the buffers. -/

/-- Two memories share no key. -/
def Disj (a b : Mem 64) : Prop := ∀ k, k ∈ a → k ∉ b

/-- The two parts of a separated memory are disjoint, and their keys are its keys. -/
theorem sep_parts {m : Mem 64} {P Q : Mem 64 → Prop} (h : m =⋆ P ⋆ Q) :
    ∃ a b, P a ∧ Q b ∧ Disj a b ∧ ∀ k, k ∈ m ↔ k ∈ a ∨ k ∈ b := by
  obtain ⟨a, b, hu, hi, ha, hb⟩ := h
  refine ⟨a, b, ha, hb, fun k hka hkb => ?_, fun k => ?_⟩
  · have : k ∈ a.inter b := by
      rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hka, hkb⟩
    rw [hi] at this
    exact Std.ExtHashMap.not_mem_empty this
  · rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]

/-- **The contracts' frames are pairwise disjoint**: a memory of the contracts' shape splits into
the reservation `r`, the buffers `b`, the padding `pd`, the runtime's footprint `s` and the
caller's frame `f`, no two sharing a byte, with the memory's keys exactly theirs. -/
theorem frame_parts {m : Mem 64} {Rs B S F : Mem 64 → Prop} {pd : Mem 64}
    (h : m =⋆ Rs ⋆ (B ⋆ (Eq pd ⋆ (S ⋆ F)))) :
    ∃ r b s f, Rs r ∧ B b ∧ S s ∧ F f ∧ List.Pairwise Disj [r, b, pd, s, f] ∧
      ∀ k, k ∈ m ↔ k ∈ r ∨ k ∈ b ∨ k ∈ pd ∨ k ∈ s ∨ k ∈ f := by
  obtain ⟨r, x, hr, hx, drx, hm⟩ := sep_parts h
  obtain ⟨b, y, hb, hy, dby, hxk⟩ := sep_parts hx
  obtain ⟨p, z, rfl, hz, dpz, hyk⟩ := sep_parts hy
  obtain ⟨s, f, hs, hf, dsf, hzk⟩ := sep_parts hz
  refine ⟨r, b, s, f, hr, hb, hs, hf, ?_, fun k => by rw [hm, hxk, hyk, hzk]⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, dsf, fun _ h => h.elim⟩ <;> intro k hk hk' <;>
    first
    | exact drx k hk (by rw [hxk, hyk, hzk]; simp [hk'])
    | exact dby k hk (by rw [hyk, hzk]; simp [hk'])
    | exact dpz k hk (by rw [hzk]; simp [hk'])

/-- A contract's return memory splits into the five disjoint parts (`frame_parts`). -/
theorem LibRet.frame {A : Nat} {B S F : Mem 64 → Prop} {pd : Mem 64} {ra : Int64}
    {t t' : MachineState} (h : LibRet A (B ⋆ (Eq pd ⋆ (S ⋆ F))) ra t t') :
    ∃ r b s f, Reserve A t.data.regs.SP.toBitVec r ∧ B b ∧ S s ∧ F f ∧
      List.Pairwise Disj [r, b, pd, s, f] ∧
      ∀ k, k ∈ t'.data.dmem ↔ k ∈ r ∨ k ∈ b ∨ k ∈ pd ∨ k ∈ s ∨ k ∈ f :=
  frame_parts h.2.2.1

/-- Storing over owned bytes adds no key. -/
theorem mem_storeBytes {m : Mem 64} {r : BitVec 64} {b0 bs : List UInt8} {K : Mem 64 → Prop}
    (hl : b0.length = bs.length) (h : m =⋆ Eq (b0.At r) ⋆ K) {k : BitVec 64}
    (hk : k ∈ Mem.storeBytes m r bs) : k ∈ m := by
  unfold Mem.storeBytes at hk
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
  rcases hk with hk | hk
  · exact hk
  · refine mem_of_sep h (fun _ e => e.symm) ?_
    rw [mem_At_iff] at hk ⊢
    obtain ⟨i, hi, rfl⟩ := hk
    exact ⟨i, hl ▸ hi, rfl⟩

/-- `MemApart` survives a change of memory that adds no key, with the UNKNOWN bytes kept. -/
theorem memApart_of_sub {s t : MachineData} (hap : MemApart s) (hu : t.unknownMem = s.unknownMem)
    (hd : ∀ k, k ∈ t.dmem → k ∈ s.dmem) : MemApart t := by
  intro a ha hm
  rw [hu] at ha
  exact hap a ha (hd a hm)

/-- A return to `ra` with memory `m`, the monitor opened, `x0` set to `v`, and everything else as
at `t`, satisfies the AAPCS64 part of a contract for every `R'` that `m` meets. -/
theorem libRet_of {A : Nat} {R' : Mem 64 → Prop} {ra : Int64} {t : MachineState} {m : Mem 64}
    (v : BitVec 64) (hm : m =⋆ Reserve A t.data.regs.SP.toBitVec ⋆ R') (hap : MemApart t.data)
    (hk : ∀ k, k ∈ m → k ∈ t.data.dmem) :
    LibRet A R' ra t
      ⟨{ t.data with regs := t.data.regs.setXReg .X0 v, dmem := m, excl := .openAccess }, ra⟩ := by
  refine ⟨rfl, ⟨fun r hr => getXReg_setXReg_ne _ _
      (fun h => hr (h ▸ by simp [libClobbers, callerSaved])),
    fun _ => SP_setXReg .., fun _ => rfl, fun h => by simp [libClobbers] at h, fun _ => rfl, rfl,
    rfl⟩, ?_, memApart_of_sub hap rfl hk⟩
  show m =⋆ Reserve A (t.data.regs.setXReg .X0 v).SP.toBitVec ⋆ R'
  rw [SP_setXReg]; exact hm

/-! ### Through the call -/

section Through

variable (c : LibCall) (pre rest : Code) (off : Int64) [l : WellFormedLayout (c.unit pre off rest)]
  (h4 : A64Layout (c.unit pre off rest)) {M : LinkModel} (null : Kraken.Label → Bool)
  (hnull : null c.op.symbol = false) {a : Int64} (hf : M.bind c.op.symbol = some a)
  (halign : a.toBitVec.toNat % 4 = 0) (T : Kraken.Label → Int → Int → Option Int)
  (hsite : M.Call26At null T
    ((c.unit pre off rest).toExecutable.addrOf (pre ++ setupProg c.args).length) c.op.symbol off)
  (rt : LibRuntime) (pd : Mem 64) {lim A : Nat}
include h4 hnull hf halign hsite

/-- **Generic load through libatomic** (`c.spec = .load n obj ret o`, the object holding the `n`
bytes `bs`): the entry has the size in `x0` and the runtime ready, and every return satisfying
`LoadRet` has `ret` holding `bs`, with the caller's frame back. -/
theorem load_through (n : Nat) (obj ret : Addr) (o : Order) (hc : c.spec = .load n obj ret o)
    (bs : List UInt8) (hbs : bs.length = n) (F : Mem 64 → Prop) (s : MachineData)
    (hb : c.spec.BuffersOk s lim A
      (Eq (bs.At (obj.val s)) ⋆ Owned n (ret.val s) ⋆ (Eq pd ⋆ (rt.state ⋆ F))))
    (hrd : LibReady rt .load A (obj.val s) [ret.val s] n pd s) (hap : MemApart s)
    (hV : Veneer (Executable.withResolver (c.unit pre off rest).toExecutable M.resolver)
      ((c.unit pre off rest).toExecutable.addrOf (pre ++ setupProg c.args).length + off) a
      (Reserve A s.regs.SP.toBitVec ⋆
        (Eq (bs.At (obj.val s)) ⋆ Owned n (ret.val s) ⋆ (Eq pd ⋆ (rt.state ⋆ F))))) :
    let U := c.unit pre off rest
    let ra := U.toExecutable.addrOf (pre ++ setupProg c.args).length + 4
    Eventually (step1 (Executable.withResolver U.toExecutable M.resolver))
      (fun st => LibEntry c A
          (Eq (bs.At (obj.val s)) ⋆ Owned n (ret.val s) ⋆ (Eq pd ⋆ (rt.state ⋆ F)))
          a ra s st ∧
        GenericPre st.data [bs] ∧ LibReady rt .load A (argAt st .X1) [argAt st .X2] n pd st.data ∧
        ∀ t', LoadRet rt pd A bs F ra st t' →
          LibBack A (Eq (bs.At (obj.val s)) ⋆ Eq (bs.At (ret.val s)) ⋆ (Eq pd ⋆ (rt.state ⋆ F)))
            (U.toExecutable.addrOf ((pre ++ setupProg c.args).length + 1)) s t')
      ⟨s, U.toExecutable.addrOf pre.length⟩ := by
  intro U ra
  have ha := args_of_spec hc
  refine eventually_weaken _ _ _ _ ?_
    (libCall_through c pre rest off h4 null hnull hf halign T hsite s hb hap hV)
  rintro st ⟨he, hback⟩
  have h1 := he.arg (r := .X1) (x := .addr obj) (by rw [ha, LibSpec.args_load]; simp)
  have h2 := he.arg (r := .X2) (x := .addr ret) (by rw [ha, LibSpec.args_load]; simp)
  refine ⟨he, he.generic (n := n) (by rw [ha, LibSpec.args_load]; simp)
    (size_lt_of_spec (c := c) (by simp [hc])) _ (by simpa using hbs), ?_, fun t' ⟨_, _, hr⟩ => ?_⟩
  · rw [h1, h2]; exact hrd.of_tpidr he.tpidr
  · rw [h1, h2] at hr; exact hback _ t' hr

/-- **Generic store through libatomic** (`c.spec = .store n obj val o`, `val` holding the `n`
bytes `bs`): the object gets them. -/
theorem store_through (n : Nat) (obj val : Addr) (o : Order) (hc : c.spec = .store n obj val o)
    (bs : List UInt8) (hbs : bs.length = n) (F : Mem 64 → Prop) (s : MachineData)
    (hb : c.spec.BuffersOk s lim A
      (Owned n (obj.val s) ⋆ Eq (bs.At (val.val s)) ⋆ (Eq pd ⋆ (rt.state ⋆ F))))
    (hrd : LibReady rt .store A (obj.val s) [val.val s] n pd s) (hap : MemApart s)
    (hV : Veneer (Executable.withResolver (c.unit pre off rest).toExecutable M.resolver)
      ((c.unit pre off rest).toExecutable.addrOf (pre ++ setupProg c.args).length + off) a
      (Reserve A s.regs.SP.toBitVec ⋆
        (Owned n (obj.val s) ⋆ Eq (bs.At (val.val s)) ⋆ (Eq pd ⋆ (rt.state ⋆ F))))) :
    let U := c.unit pre off rest
    let ra := U.toExecutable.addrOf (pre ++ setupProg c.args).length + 4
    Eventually (step1 (Executable.withResolver U.toExecutable M.resolver))
      (fun st => LibEntry c A
          (Owned n (obj.val s) ⋆ Eq (bs.At (val.val s)) ⋆ (Eq pd ⋆ (rt.state ⋆ F)))
          a ra s st ∧
        GenericPre st.data [bs] ∧ LibReady rt .store A (argAt st .X1) [argAt st .X2] n pd st.data ∧
        ∀ t', StoreRet rt pd A bs F ra st t' →
          LibBack A (Eq (bs.At (obj.val s)) ⋆ Eq (bs.At (val.val s)) ⋆ (Eq pd ⋆ (rt.state ⋆ F)))
            (U.toExecutable.addrOf ((pre ++ setupProg c.args).length + 1)) s t')
      ⟨s, U.toExecutable.addrOf pre.length⟩ := by
  intro U ra
  have ha := args_of_spec hc
  refine eventually_weaken _ _ _ _ ?_
    (libCall_through c pre rest off h4 null hnull hf halign T hsite s hb hap hV)
  rintro st ⟨he, hback⟩
  have h1 := he.arg (r := .X1) (x := .addr obj) (by rw [ha, LibSpec.args_store]; simp)
  have h2 := he.arg (r := .X2) (x := .addr val) (by rw [ha, LibSpec.args_store]; simp)
  refine ⟨he, he.generic (n := n) (by rw [ha, LibSpec.args_store]; simp)
    (size_lt_of_spec (c := c) (by simp [hc])) _ (by simpa using hbs), ?_, fun t' ⟨_, _, hr⟩ => ?_⟩
  · rw [h1, h2]; exact hrd.of_tpidr he.tpidr
  · rw [h1, h2] at hr; exact hback _ t' hr

/-- **Generic exchange through libatomic** (`c.spec = .exchange n obj val ret o`; the object
holding `old` and `val` holding `new`, both `n` bytes): the object gets `new` and `ret` gets
`old`. -/
theorem exchange_through (n : Nat) (obj val ret : Addr) (o : Order)
    (hc : c.spec = .exchange n obj val ret o) (old new : List UInt8)
    (hold : old.length = n) (hnew : new.length = n) (F : Mem 64 → Prop) (s : MachineData)
    (hb : c.spec.BuffersOk s lim A
      (Eq (old.At (obj.val s)) ⋆ Eq (new.At (val.val s)) ⋆ Owned n (ret.val s) ⋆
        (Eq pd ⋆ (rt.state ⋆ F))))
    (hrd : LibReady rt .exchange A (obj.val s) [val.val s, ret.val s] n pd s) (hap : MemApart s)
    (hV : Veneer (Executable.withResolver (c.unit pre off rest).toExecutable M.resolver)
      ((c.unit pre off rest).toExecutable.addrOf (pre ++ setupProg c.args).length + off) a
      (Reserve A s.regs.SP.toBitVec ⋆ (Eq (old.At (obj.val s)) ⋆ Eq (new.At (val.val s)) ⋆
        Owned n (ret.val s) ⋆ (Eq pd ⋆ (rt.state ⋆ F))))) :
    let U := c.unit pre off rest
    let ra := U.toExecutable.addrOf (pre ++ setupProg c.args).length + 4
    Eventually (step1 (Executable.withResolver U.toExecutable M.resolver))
      (fun st => LibEntry c A (Eq (old.At (obj.val s)) ⋆ Eq (new.At (val.val s)) ⋆
          Owned n (ret.val s) ⋆ (Eq pd ⋆ (rt.state ⋆ F))) a ra s st ∧
        GenericPre st.data [old, new] ∧
        LibReady rt .exchange A (argAt st .X1) [argAt st .X2, argAt st .X3] n pd st.data ∧
        ∀ t', ExchangeRet rt pd A old new F ra st t' →
          LibBack A (Eq (new.At (obj.val s)) ⋆ Eq (new.At (val.val s)) ⋆
            Eq (old.At (ret.val s)) ⋆ (Eq pd ⋆ (rt.state ⋆ F)))
            (U.toExecutable.addrOf ((pre ++ setupProg c.args).length + 1)) s t')
      ⟨s, U.toExecutable.addrOf pre.length⟩ := by
  intro U ra
  have ha := args_of_spec hc
  refine eventually_weaken _ _ _ _ ?_
    (libCall_through c pre rest off h4 null hnull hf halign T hsite s hb hap hV)
  rintro st ⟨he, hback⟩
  have h1 := he.arg (r := .X1) (x := .addr obj) (by rw [ha, LibSpec.args_exchange]; simp)
  have h2 := he.arg (r := .X2) (x := .addr val) (by rw [ha, LibSpec.args_exchange]; simp)
  have h3 := he.arg (r := .X3) (x := .addr ret) (by rw [ha, LibSpec.args_exchange]; simp)
  refine ⟨he, he.generic (n := n) (by rw [ha, LibSpec.args_exchange]; simp)
    (size_lt_of_spec (c := c) (by simp [hc])) _ (by simp [hold, hnew]), ?_, fun t' ⟨_, _, hr⟩ => ?_⟩
  · rw [h1, h2, h3]; exact hrd.of_tpidr he.tpidr
  · rw [h1, h2, h3] at hr; exact hback _ t' hr

/-- **Generic compare-exchange through libatomic** (`c.spec = .compareExchange n obj exp des o
fo`; the object holding `cur`, `exp` holding `ex` and `des` holding `de`, all `n` bytes, the
three separate): the outcome is `CasBytes`, with the flag in the low byte of `w0`. -/
theorem cas_through (n : Nat) (obj exp des : Addr) (o fo : Order)
    (hc : c.spec = .compareExchange n obj exp des o fo) (cur ex de : List UInt8)
    (hcur : cur.length = n) (hex : ex.length = n) (hde : de.length = n)
    (F : Mem 64 → Prop) (s : MachineData)
    (hb : c.spec.BuffersOk s lim A
      (Eq (cur.At (obj.val s)) ⋆ Eq (ex.At (exp.val s)) ⋆ Eq (de.At (des.val s)) ⋆
        (Eq pd ⋆ (rt.state ⋆ F))))
    (hrd : LibReady rt .compareExchange A (obj.val s) [exp.val s, des.val s] n pd s)
    (hap : MemApart s)
    (hV : Veneer (Executable.withResolver (c.unit pre off rest).toExecutable M.resolver)
      ((c.unit pre off rest).toExecutable.addrOf (pre ++ setupProg c.args).length + off) a
      (Reserve A s.regs.SP.toBitVec ⋆ (Eq (cur.At (obj.val s)) ⋆ Eq (ex.At (exp.val s)) ⋆
        Eq (de.At (des.val s)) ⋆ (Eq pd ⋆ (rt.state ⋆ F))))) :
    let U := c.unit pre off rest
    let ra := U.toExecutable.addrOf (pre ++ setupProg c.args).length + 4
    Eventually (step1 (Executable.withResolver U.toExecutable M.resolver))
      (fun st => LibEntry c A (Eq (cur.At (obj.val s)) ⋆ Eq (ex.At (exp.val s)) ⋆
          Eq (de.At (des.val s)) ⋆ (Eq pd ⋆ (rt.state ⋆ F))) a ra s st ∧
        GenericPre st.data [cur, ex, de] ∧
        LibReady rt .compareExchange A (argAt st .X1) [argAt st .X2, argAt st .X3] n pd st.data ∧
        ∀ t', CasRet rt pd A cur ex de F ra st t' →
          ∃ ok, RetFlag t'.data ok ∧
            LibBack A
              (CasBytes (obj.val s) (exp.val s) (des.val s) cur ex de (Eq pd ⋆ (rt.state ⋆ F)) ok)
              (U.toExecutable.addrOf ((pre ++ setupProg c.args).length + 1)) s t')
      ⟨s, U.toExecutable.addrOf pre.length⟩ := by
  intro U ra
  have ha := args_of_spec hc
  refine eventually_weaken _ _ _ _ ?_
    (libCall_through c pre rest off h4 null hnull hf halign T hsite s hb hap hV)
  rintro st ⟨he, hback⟩
  have h1 := he.arg (r := .X1) (x := .addr obj) (by rw [ha, LibSpec.args_compareExchange]; simp)
  have h2 := he.arg (r := .X2) (x := .addr exp) (by rw [ha, LibSpec.args_compareExchange]; simp)
  have h3 := he.arg (r := .X3) (x := .addr des) (by rw [ha, LibSpec.args_compareExchange]; simp)
  refine ⟨he, he.generic (n := n) (by rw [ha, LibSpec.args_compareExchange]; simp)
    (size_lt_of_spec (c := c) (by simp [hc])) _ (by simp [hcur, hex, hde]), ?_,
    fun t' ⟨_, _, ok, hr, hok⟩ => ⟨ok, hok, ?_⟩⟩
  · rw [h1, h2, h3]; exact hrd.of_tpidr he.tpidr
  · rw [h1, h2, h3] at hr; exact hback _ t' hr

end Through

/-! ## The contracts can be met

From every entry state a call reaches (`LibEntry`, which the `*_through` theorems give) with the
runtime ready, some return satisfies the contract. So the inner implication of each theorem is
never vacuous for the call it is about. Each witness returns to `ra` with the monitor opened, as a
lock-free path ending in a store-exclusive leaves it, so the `excl` clobber is used. It writes the
result bytes over the owned buffers (`Mem.storeBytes`), which adds no key, and leaves the UNKNOWN
bytes, so `MemApart` is kept. -/

/-- The AAPCS64 part: returning with memory as at entry. -/
theorem libRet_exists {c : LibCall} {A : Nat} {R : Mem 64 → Prop} {a ra : Int64}
    {s : MachineData} {t : MachineState} (he : LibEntry c A R a ra s t) :
    ∃ t', LibRet A R ra t t' :=
  ⟨_, libRet_of (t.data.regs.getXReg .X0).toBitVec he.2.2.2.1.2.2 he.2.2.2.2.2.2.2
    fun _ h => h⟩

theorem loadRet_exists {c : LibCall} {n : Nat} {obj ret : Addr} {o : Order}
    (hc : c.spec = .load n obj ret o) {bs : List UInt8} (hbs : bs.length = n) {rt : LibRuntime}
    {pd : Mem 64} {A : Nat} {F : Mem 64 → Prop} {a ra : Int64} {s : MachineData} {t : MachineState}
    (he : LibEntry c A (Eq (bs.At (obj.val s)) ⋆ Owned n (ret.val s) ⋆
      (Eq pd ⋆ (rt.state ⋆ F))) a ra s t)
    (hrd : LibReady rt .load A (argAt t .X1) [argAt t .X2] n pd t.data) :
    ∃ t', LoadRet rt pd A bs F ra t t' := by
  have ha := args_of_spec hc
  have h1 := he.arg (r := .X1) (x := .addr obj) (by rw [ha, LibSpec.args_load]; simp)
  have h2 := he.arg (r := .X2) (x := .addr ret) (by rw [ha, LibSpec.args_load]; simp)
  have hm := he.2.2.2.1.2.2
  have e : ∀ Z : Mem 64 → Prop,
      Reserve A t.data.regs.SP.toBitVec ⋆ (Eq (bs.At (obj.val s)) ⋆ Z ⋆ (Eq pd ⋆ (rt.state ⋆ F))) =
        Z ⋆ (Reserve A t.data.regs.SP.toBitVec ⋆
          (Eq (bs.At (obj.val s)) ⋆ (Eq pd ⋆ (rt.state ⋆ F)))) :=
    fun _ => by ac_rfl
  rw [e] at hm
  obtain ⟨b0, hb0, hm0⟩ := Kraken.Stack.Owned.elim hm
  have hl : b0.length = bs.length := by rw [hb0, hbs]
  have hm' := storeBytes_frame (bs := bs) hl hm0
  rw [← e] at hm'
  have hpre := he.generic (n := n) (by rw [ha, LibSpec.args_load]; simp)
    (size_lt_of_spec (c := c) (by simp [hc])) [bs] (by simpa using hbs)
  unfold LoadRet
  rw [h1, h2] at hrd ⊢
  exact ⟨_, hpre, by rw [hbs]; exact hrd,
    libRet_of (t.data.regs.getXReg .X0).toBitVec hm' he.2.2.2.2.2.2.2 fun _ hk =>
      mem_storeBytes hl hm0 hk⟩

theorem storeRet_exists {c : LibCall} {n : Nat} {obj val : Addr} {o : Order}
    (hc : c.spec = .store n obj val o) {bs : List UInt8} (hbs : bs.length = n) {rt : LibRuntime}
    {pd : Mem 64} {A : Nat} {F : Mem 64 → Prop} {a ra : Int64} {s : MachineData} {t : MachineState}
    (he : LibEntry c A (Owned n (obj.val s) ⋆ Eq (bs.At (val.val s)) ⋆
      (Eq pd ⋆ (rt.state ⋆ F))) a ra s t)
    (hrd : LibReady rt .store A (argAt t .X1) [argAt t .X2] n pd t.data) :
    ∃ t', StoreRet rt pd A bs F ra t t' := by
  have ha := args_of_spec hc
  have h1 := he.arg (r := .X1) (x := .addr obj) (by rw [ha, LibSpec.args_store]; simp)
  have h2 := he.arg (r := .X2) (x := .addr val) (by rw [ha, LibSpec.args_store]; simp)
  have hm := he.2.2.2.1.2.2
  have e : ∀ Z : Mem 64 → Prop,
      Reserve A t.data.regs.SP.toBitVec ⋆ (Z ⋆ Eq (bs.At (val.val s)) ⋆ (Eq pd ⋆ (rt.state ⋆ F))) =
        Z ⋆ (Reserve A t.data.regs.SP.toBitVec ⋆
          (Eq (bs.At (val.val s)) ⋆ (Eq pd ⋆ (rt.state ⋆ F)))) :=
    fun _ => by ac_rfl
  rw [e] at hm
  obtain ⟨b0, hb0, hm0⟩ := Kraken.Stack.Owned.elim hm
  have hl : b0.length = bs.length := by rw [hb0, hbs]
  have hm' := storeBytes_frame (bs := bs) hl hm0
  rw [← e] at hm'
  have hpre := he.generic (n := n) (by rw [ha, LibSpec.args_store]; simp)
    (size_lt_of_spec (c := c) (by simp [hc])) [bs] (by simpa using hbs)
  unfold StoreRet
  rw [h1, h2] at hrd ⊢
  exact ⟨_, hpre, by rw [hbs]; exact hrd,
    libRet_of (t.data.regs.getXReg .X0).toBitVec hm' he.2.2.2.2.2.2.2 fun _ hk =>
      mem_storeBytes hl hm0 hk⟩

theorem exchangeRet_exists {c : LibCall} {n : Nat} {obj val ret : Addr} {o : Order}
    (hc : c.spec = .exchange n obj val ret o) {old new : List UInt8} (hold : old.length = n)
    (hnew : new.length = n) {rt : LibRuntime} {pd : Mem 64} {A : Nat} {F : Mem 64 → Prop}
    {a ra : Int64}
    {s : MachineData} {t : MachineState}
    (he : LibEntry c A (Eq (old.At (obj.val s)) ⋆ Eq (new.At (val.val s)) ⋆ Owned n (ret.val s) ⋆
      (Eq pd ⋆ (rt.state ⋆ F))) a ra s t)
    (hrd : LibReady rt .exchange A (argAt t .X1) [argAt t .X2, argAt t .X3] n pd t.data) :
    ∃ t', ExchangeRet rt pd A old new F ra t t' := by
  have ha := args_of_spec hc
  have h1 := he.arg (r := .X1) (x := .addr obj) (by rw [ha, LibSpec.args_exchange]; simp)
  have h2 := he.arg (r := .X2) (x := .addr val) (by rw [ha, LibSpec.args_exchange]; simp)
  have h3 := he.arg (r := .X3) (x := .addr ret) (by rw [ha, LibSpec.args_exchange]; simp)
  have hm := he.2.2.2.1.2.2
  let Rs := Reserve A t.data.regs.SP.toBitVec
  let G := Eq pd ⋆ (rt.state ⋆ F)
  -- First `ret` gets `old`, then the object gets `new`.
  have e1 : ∀ Z : Mem 64 → Prop,
      Rs ⋆ (Eq (old.At (obj.val s)) ⋆ Eq (new.At (val.val s)) ⋆ Z ⋆ G) =
        Z ⋆ (Rs ⋆ (Eq (old.At (obj.val s)) ⋆ Eq (new.At (val.val s)) ⋆ G)) :=
    fun _ => by ac_rfl
  rw [e1] at hm
  obtain ⟨b0, hb0, hm0⟩ := Kraken.Stack.Owned.elim hm
  have hl : b0.length = old.length := by rw [hb0, hold]
  have hm1 := storeBytes_frame (bs := old) hl hm0
  have e2 : ∀ Z : Mem 64 → Prop,
      Eq (old.At (ret.val s)) ⋆ (Rs ⋆ (Z ⋆ Eq (new.At (val.val s)) ⋆ G)) =
        Z ⋆ (Rs ⋆ (Eq (new.At (val.val s)) ⋆ Eq (old.At (ret.val s)) ⋆ G)) :=
    fun _ => by ac_rfl
  rw [e2] at hm1
  have hl' : old.length = new.length := by rw [hold, hnew]
  have hm2 := storeBytes_frame (bs := new) hl' hm1
  have e3 :
      Eq (new.At (obj.val s)) ⋆ (Rs ⋆ (Eq (new.At (val.val s)) ⋆ Eq (old.At (ret.val s)) ⋆ G)) =
      Rs ⋆ (Eq (new.At (obj.val s)) ⋆ Eq (new.At (val.val s)) ⋆ Eq (old.At (ret.val s)) ⋆ G) := by
    ac_rfl
  rw [e3] at hm2
  have hpre := he.generic (n := n) (by rw [ha, LibSpec.args_exchange]; simp)
    (size_lt_of_spec (c := c) (by simp [hc])) [old, new] (by simp [hold, hnew])
  unfold ExchangeRet
  rw [h1, h2, h3] at hrd ⊢
  exact ⟨_, hpre, by rw [hold]; exact hrd,
    libRet_of (t.data.regs.getXReg .X0).toBitVec hm2 he.2.2.2.2.2.2.2 fun _ hk =>
    mem_storeBytes hl hm0 (mem_storeBytes hl' hm1 hk)⟩

theorem casRet_exists {c : LibCall} {n : Nat} {obj exp des : Addr} {o fo : Order}
    (hc : c.spec = .compareExchange n obj exp des o fo) {cur ex de : List UInt8}
    (hcur : cur.length = n) (hex : ex.length = n) (hde : de.length = n) {rt : LibRuntime}
    {pd : Mem 64} {A : Nat} {F : Mem 64 → Prop} {a ra : Int64} {s : MachineData} {t : MachineState}
    (he : LibEntry c A (Eq (cur.At (obj.val s)) ⋆ Eq (ex.At (exp.val s)) ⋆ Eq (de.At (des.val s)) ⋆
      (Eq pd ⋆ (rt.state ⋆ F))) a ra s t)
    (hrd : LibReady rt .compareExchange A (argAt t .X1) [argAt t .X2, argAt t .X3] n pd t.data) :
    ∃ t', CasRet rt pd A cur ex de F ra t t' := by
  have ha := args_of_spec hc
  have h1 := he.arg (r := .X1) (x := .addr obj) (by rw [ha, LibSpec.args_compareExchange]; simp)
  have h2 := he.arg (r := .X2) (x := .addr exp) (by rw [ha, LibSpec.args_compareExchange]; simp)
  have h3 := he.arg (r := .X3) (x := .addr des) (by rw [ha, LibSpec.args_compareExchange]; simp)
  have hm := he.2.2.2.1.2.2
  let Rs := Reserve A t.data.regs.SP.toBitVec
  let G := Eq pd ⋆ (rt.state ⋆ F)
  have hpre := he.generic (n := n) (by rw [ha, LibSpec.args_compareExchange]; simp)
    (size_lt_of_spec (c := c) (by simp [hc])) [cur, ex, de] (by simp [hcur, hex, hde])
  have hflag : ∀ ok : Bool,
      RetFlag { t.data with regs := (t.data.regs.setXReg .X0 (BitVec.ofNat 64 ok.toNat)) } ok := by
    intro ok; simp only [RetFlag, getXReg_setXReg_self, UInt64.toBitVec_ofBitVec]; cases ok <;> rfl
  by_cases hq : ex = cur
  · -- The object gets `des`.
    have e1 : Rs ⋆ (Eq (cur.At (obj.val s)) ⋆ Eq (ex.At (exp.val s)) ⋆ Eq (de.At (des.val s)) ⋆ G) =
        Eq (cur.At (obj.val s)) ⋆ (Rs ⋆ (Eq (ex.At (exp.val s)) ⋆ Eq (de.At (des.val s)) ⋆ G)) := by
      ac_rfl
    rw [e1] at hm
    have hl : cur.length = de.length := by rw [hcur, hde]
    have hm1 := storeBytes_frame (bs := de) hl hm
    have e2 :
        Eq (de.At (obj.val s)) ⋆ (Rs ⋆ (Eq (ex.At (exp.val s)) ⋆ Eq (de.At (des.val s)) ⋆ G)) =
        Rs ⋆ (Eq (de.At (obj.val s)) ⋆ Eq (ex.At (exp.val s)) ⋆ Eq (de.At (des.val s)) ⋆ G) := by
      ac_rfl
    rw [e2] at hm1
    have hmR : Mem.storeBytes t.data.dmem (obj.val s) de =⋆
        Reserve A t.data.regs.SP.toBitVec ⋆
          CasBytes (obj.val s) (exp.val s) (des.val s) cur ex de G true := by
      obtain ⟨x, y, hu, hd, hx, hy⟩ := hm1
      refine ⟨x, y, hu, hd, hx, ?_⟩
      unfold CasBytes
      rw [ite_eq_left hq]
      exact ⟨rfl, hy⟩
    have hret := libRet_of (ra := ra) (BitVec.ofNat 64 (true : Bool).toNat) hmR he.2.2.2.2.2.2.2
      fun _ hk => mem_storeBytes hl hm hk
    unfold CasRet
    rw [h1, h2, h3] at hrd ⊢
    exact ⟨_, hpre, by rw [hcur]; exact hrd, true, hret, hflag true⟩
  · -- The expected buffer gets `cur`.
    have e1 : Rs ⋆ (Eq (cur.At (obj.val s)) ⋆ Eq (ex.At (exp.val s)) ⋆ Eq (de.At (des.val s)) ⋆ G) =
        Eq (ex.At (exp.val s)) ⋆ (Rs ⋆ (Eq (cur.At (obj.val s)) ⋆ Eq (de.At (des.val s)) ⋆ G)) := by
      ac_rfl
    rw [e1] at hm
    have hl : ex.length = cur.length := by rw [hcur, hex]
    have hm1 := storeBytes_frame (bs := cur) hl hm
    have e2 :
        Eq (cur.At (exp.val s)) ⋆ (Rs ⋆ (Eq (cur.At (obj.val s)) ⋆ Eq (de.At (des.val s)) ⋆ G)) =
        Rs ⋆ (Eq (cur.At (obj.val s)) ⋆ Eq (cur.At (exp.val s)) ⋆ Eq (de.At (des.val s)) ⋆ G) := by
      ac_rfl
    rw [e2] at hm1
    have hmR : Mem.storeBytes t.data.dmem (exp.val s) cur =⋆
        Reserve A t.data.regs.SP.toBitVec ⋆
          CasBytes (obj.val s) (exp.val s) (des.val s) cur ex de G false := by
      obtain ⟨x, y, hu, hd, hx, hy⟩ := hm1
      refine ⟨x, y, hu, hd, hx, ?_⟩
      unfold CasBytes
      rw [ite_eq_right hq]
      exact ⟨rfl, hy⟩
    have hret := libRet_of (ra := ra) (BitVec.ofNat 64 (false : Bool).toNat) hmR he.2.2.2.2.2.2.2
      fun _ hk => mem_storeBytes hl hm hk
    unfold CasRet
    rw [h1, h2, h3] at hrd ⊢
    exact ⟨_, hpre, by rw [hcur]; exact hrd, false, hret, hflag false⟩

end AArch64Asm.Link
