/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Atomic.Spec

/-!
# Atomics: 16 bytes with `cmpxchg16b` (opt-in)

The C11 atomic operations on a 16-byte object at `A = a.val`, 16-byte aligned, inline, for
targets with the `cx16` feature (`Feature.cx16`). The feature is enforced by the target-aware
checks, `checkInstr fs` (on each instruction, against the feature set `fs`) and the top-level
`X86Asm.check t` (which runs it with `t.features`); the structural `Program.check` takes no
feature set and does not reject `cmpxchg16b`, so a program it accepts can still fault (`#UD`)
on a CPU without CX16. Every block is built on `lock cmpxchg16b (a)` (SDM Vol. 2A, `CMPXCHG8B/CMPXCHG16B`), which
compares `%rdx:%rax` with the object, stores `%rcx:%rbx` on a match and otherwise loads the
object into `%rdx:%rax`; it faults (`#GP`) on an address that is not 16-byte aligned, and writes
the object either way.

**These blocks are opt-in** (`inline16 := true` on the checked constructors). The default for
every 16-byte access is the libatomic call (`X86Asm.Atomic.Lib`, `libCall` with a 16-byte
`LibSpec`), as GCC does. The opt-in is correct only when every access to the object, in every
unit and library, uses an atomic implementation compatible with the inline `lock cmpxchg16b`:
hardware accesses that are atomic at 16 bytes with respect to it (`lock cmpxchg16b` itself,
for one), not necessarily the same opcode. The incompatible case is a software lock that the
inline code does not take: libatomic may implement a 16-byte object with a lock, and an inline
access racing with a lock-based one can tear the object or lose an update.

| operation                       | code                                                          |
|---------------------------------|---------------------------------------------------------------|
| load (every order)              | `mov %rax, %rbx; mov %rdx, %rcx; lock cmpxchg16b (a)`         |
| store, exchange (every order)   | `retry: lock cmpxchg16b (a); jnz retry` (desired `%rcx:%rbx`) |
| compare_exchange (strong, weak) | `cas16Prog`                                                   |
| fetch_op (every order)          | load, then `retry: <op on copies>; lock cmpxchg16b (a); jnz retry` (`fetch16Prog`) |

Values are `BitVec 128` with the high half in `%rdx` (`%rcx`) and the low half in `%rax`
(`%rbx`): `pair hi lo = hi ++ lo`. The load writes the object (with its own value), so it needs
writable memory. The semantics is sequential, as for the narrower blocks: in it the store loop
runs at most twice (the first `cmpxchg16b` fails only by loading the current value, which the
second one then matches) and the fetch loop's body once, and their contracts are total
correctness on that basis; under concurrency they can retry any number of times. -/

@[expose] public section

open Kraken (WellFormedLayout)
open Kraken.X64

open VerifiedAsm
namespace X86Asm.Atomic

open Block (Addr get64_set64_self get64_set64_ne linear_at agree_gprs)

/-! ## Code -/

/-- `lock cmpxchg16b (a)`. -/
def cx16Ins (a : Addr) : Directive := ins .W64 (.cmpxchg16b a.op) true

/-- 16-byte `atomic_load`: the value ends up in `%rdx:%rax`. -/
def load16Prog (a : Addr) : _root_.Program :=
  [movRR .W64 .rbx .rax, movRR .W64 .rcx .rdx, cx16Ins a]

/-- 16-byte `atomic_store` and `atomic_exchange` of `%rcx:%rbx`: the old value ends up in
`%rdx:%rax`. -/
def store16Prog (a : Addr) (retry : Kraken.Label) : _root_.Program :=
  [.label retry, cx16Ins a, ins .W64 (.jcc .nz retry)]

/-- 16-byte `atomic_compare_exchange_{strong,weak}` with the expected value at `e` (two
quadwords, low first) and the desired value in `%rcx:%rbx`; `res`'s low byte gets the success
flag. -/
def cas16Prog (a e : Addr) (res : Reg64) (done : Kraken.Label) : _root_.Program :=
  [ins .W64 (.mov (.reg (reg .W64 .rax)) (.regOrMem (.mem (e.at 0)))),
    ins .W64 (.mov (.reg (reg .W64 .rdx)) (.regOrMem (.mem (e.at 8)))),
    cx16Ins a, ins .W8 (.setcc .z (.reg (reg .W8 res))), ins .W64 (.jcc .z done),
    ins .W64 (.mov (.mem (e.at 0)) (.regOrMem (.reg (reg .W64 .rax)))),
    ins .W64 (.mov (.mem (e.at 8)) (.regOrMem (.reg (reg .W64 .rdx)))), .label done]

/-! ## Cells and values -/

/-- The 16-byte object at `A` holds `v` (little-endian). -/
def Cell16 (A : BitVec 64) (v : BitVec 128) : Mem 64 → Prop :=
  Eq ((Int.toBytes 16 v.toInt).At A)

/-- The 128-bit value with high half `hi` and low half `lo`. -/
abbrev pair (hi lo : BitVec 64) : BitVec 128 := hi ++ lo

/-- The high half. -/
abbrev hi (v : BitVec 128) : BitVec 64 := v.extractLsb' 64 64

/-- The low half. -/
abbrev lo (v : BitVec 128) : BitVec 64 := v.extractLsb' 0 64

theorem pair_hi_lo (v : BitVec 128) : pair (hi v) (lo v) = v := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [BitVec.getElem_append]
  split
  · simp only [BitVec.getElem_extractLsb', Nat.zero_add, BitVec.getLsbD_eq_getElem hi]
  · simp only [BitVec.getElem_extractLsb']
    rw [show 64 + (i - 64) = i by omega, BitVec.getLsbD_eq_getElem hi]

theorem hi_pair (x y : BitVec 64) : hi (pair x y) = x := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  simp only [show ¬ (64 + i < 64) by omega, ite_false, Nat.add_sub_cancel_left,
    BitVec.getLsbD_eq_getElem hi]

theorem lo_pair (x y : BitVec 64) : lo (pair x y) = y := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append, Nat.zero_add]
  simp only [hi, ite_true, BitVec.getLsbD_eq_getElem hi]

theorem cell16_len (v : BitVec 128) : (Int.toBytes 16 v.toInt).length = 16 :=
  Int.toBytes_length _ _

theorem cell16_val (v : BitVec 128) :
    BitVec.ofInt 128 (Int.ofBytes (Int.toBytes 16 v.toInt)) = v :=
  BitVec.ofInt_ofBytes_toBytes 128 16 rfl v

theorem loadAvx_cell {s : MachineData} {m : Mem 64} {A : BitVec 64} {v : BitVec 128}
    {F : Mem 64 → Prop} (hm : m =⋆ Cell16 A v ⋆ F) (hal : isAligned 16 A) (hs : s.dmem = m)
    (ret : AvxWidth.W128.type → MachineData → Effects) (post : MachineState → Prop) :
    (s.loadAvx A .W128 ret true).All post = (ret v s).All post := by
  subst hs
  have h := Mem.loadInt_sep _ A 16 F s.dmem hm (cell16_len v) (by decide)
  unfold MachineData.loadAvx
  simp only [AvxWidth.bytes, hal, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
    Kraken.Effects.All_require_read_access, h]
  rw [cell16_val]

theorem storeAvx_cell {s : MachineData} {m : Mem 64} {A : BitVec 64} {v : BitVec 128}
    {F : Mem 64 → Prop} (hm : m =⋆ Cell16 A v ⋆ F) (hal : isAligned 16 A) (hs : s.dmem = m)
    (x : AvxWidth.W128.type) (ret : MachineData → Effects) (post : MachineState → Prop) :
    (s.storeAvx A x ret true).All post =
      (ret { s with dmem := Mem.storeInt m A 16 x.toInt }).All post := by
  subst hs
  have h := Mem.loadInt_sep _ A 16 F s.dmem hm (cell16_len v) (by decide)
  unfold MachineData.storeAvx
  simp only [AvxWidth.bytes, hal, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
    Kraken.Effects.All_require_write_access, h]

theorem cell16_store {m : Mem 64} {A : BitVec 64} {v : BitVec 128} {F : Mem 64 → Prop}
    (hm : m =⋆ Cell16 A v ⋆ F) (x : BitVec 128) :
    Mem.storeInt m A 16 x.toInt =⋆ Cell16 A x ⋆ F :=
  Mem.storeInt_sep _ _ _ _ _ ⟨hm, cell16_len v⟩ x.toInt

/-- The operand `(a)` with registers `regs`, at offset `o`. -/
theorem linear_at' {L : Kraken.Labels} {R : SymbolResolver} (s : MachineData) (a : Addr)
    (regs : Reg64s) (o : Nat) (p : Std.Rco Int64) :
    @MachineData.linear ⟨.W64⟩ s (a.at o).seg (@AddrExpr.interp L R ⟨.W64⟩ (a.at o) regs p) =
      regs.get64 a.base + BitVec.ofInt 64 a.disp + BitVec.ofNat 64 o :=
  linear_at (L := L) (R := R) { s with regs := regs } a o p

macro "interp16" : tactic => `(tactic| simp only [Directive.interp, Instr.interp,
  Kraken.Effects.All, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
  MachineData.setReg, linear_op', linear_at'])

/-! ## `lock cmpxchg16b` -/

/-- What every 16-byte block clobbers besides its own registers. -/
def cx16Clobbers : Clobbers := { gprs := [.rax, .rdx], flags := true }

/-- The register file after a failed `cmpxchg16b` that read `v`. -/
abbrev failRegs (regs : Reg64s) (v : BitVec 128) : Reg64s :=
  (regs.set64 .rax (v.take 64)).set64 .rdx (v.extractLsb' 64 64)

theorem set_low64 (regs : Reg64s) (r : Reg64) (v : BitVec 64) :
    regs.set (.low r .W64) v = regs.set64 r v := rfl

theorem take_eq_lo (v : BitVec 128) : v.take 64 = lo v := rfl

/-- **`lock cmpxchg16b (a)`** on the object `v` at the aligned address `A`. -/
theorem cx16_spec (a : Addr) [WellFormedLayout [cx16Ins a]] (A : BitVec 64) (v : BitVec 128)
    (F : Mem 64 → Prop) :
    FragmentSpec [cx16Ins a]
      (fun s => a.val s = A ∧ isAligned 16 A ∧ (s.dmem =⋆ Cell16 A v ⋆ F))
      (fun s s' =>
        (if pair (s.regs.get64 .rdx) (s.regs.get64 .rax) = v then
          (s'.dmem =⋆ Cell16 A (pair (s.regs.get64 .rcx) (s.regs.get64 .rbx)) ⋆ F) ∧
            s'.regs = s.regs ∧ s'.status.zf = true
        else (s'.dmem =⋆ Cell16 A v ⋆ F) ∧ s'.regs = failRegs s.regs v ∧
            s'.status.zf = false) ∧
        (s'.status = { s.status with zf := s'.status.zf }) ∧ s'.zmms = s.zmms ∧
        s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase) := by
  rintro s ⟨hA, hal, hm⟩
  simp only [Addr.val] at hA
  change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine step_at (k := 0) (d := .instr (.regular .W64 .W64 (.cmpxchg16b a.op) true)) rfl ?_
  interp16
  simp only [BitVec.add_zero, hA, loadAvx_cell hm hal]
  by_cases hc : pair (s.regs.get64 .rdx) (s.regs.get64 .rax) = v
  · have h1 : (v == s.regs.get64 .rdx ++ s.regs.get64 .rax) = true := by
      rw [← hc]; exact beq_self_eq_true _
    simp only [h1, ite_true, storeAvx_cell hm hal]
    refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
    simp only [hc, ite_true]
    exact ⟨cell16_store hm _, by first | trivial | rfl, by first | trivial | rfl⟩
  · have h1 : (v == s.regs.get64 .rdx ++ s.regs.get64 .rax) = false :=
      beq_eq_false_iff_ne.mpr (Ne.symm hc)
    simp only [h1, Bool.false_eq_true, ite_false, storeAvx_cell hm hal]
    refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
    simp only [hc, ite_false]
    exact ⟨cell16_store hm _, by first | trivial | rfl, by first | trivial | rfl⟩

/-! ## Load -/

def load16Clobbers : Clobbers := { gprs := [.rax, .rbx, .rcx, .rdx], flags := true }

theorem load16_spec (a : Addr) (hb : a.base ≠ .rbx) (hc : a.base ≠ .rcx)
    [WellFormedLayout (load16Prog a)] (A : BitVec 64) (v : BitVec 128) (F : Mem 64 → Prop) :
    FragmentSpec (load16Prog a)
      (fun s => a.val s = A ∧ isAligned 16 A ∧ (s.dmem =⋆ Cell16 A v ⋆ F))
      (fun s s' => ((s'.dmem =⋆ Cell16 A v ⋆ F) ∧
          pair (s'.regs.get64 .rdx) (s'.regs.get64 .rax) = v) ∧
        load16Clobbers.Agree s s') := by
  rintro s ⟨hA, hal, hm⟩
  simp only [Addr.val] at hA
  change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine step_at (k := 0)
    (d := .instr (.regular .W64 .W64 (.mov (.reg (reg .W64 .rbx)) (.regOrMem (.reg (reg .W64 .rax))))
      false)) rfl ?_
  interp16
  refine step_at (k := 1)
    (d := .instr (.regular .W64 .W64 (.mov (.reg (reg .W64 .rcx)) (.regOrMem (.reg (reg .W64 .rdx))))
      false)) rfl ?_
  interp16
  refine step_at (k := 2) (d := .instr (.regular .W64 .W64 (.cmpxchg16b a.op) true)) rfl ?_
  interp16
  simp only [set_low64, Block.get_low64, get64_set64_ne _ _ hb, get64_set64_ne _ _ hc,
    BitVec.add_zero, hA, loadAvx_cell hm hal]
  have hr : ∀ r, r ∉ load16Clobbers.gprs → r ≠ .rax ∧ r ≠ .rbx ∧ r ≠ .rcx ∧ r ≠ .rdx :=
    fun r h => by simpa [load16Clobbers] using h
  simp only [get64_set64_ne _ _ (show Reg64.rdx ≠ .rcx by decide),
    get64_set64_ne _ _ (show Reg64.rdx ≠ .rbx by decide),
    get64_set64_ne _ _ (show Reg64.rax ≠ .rcx by decide), get64_set64_self,
    get64_set64_ne _ _ (show Reg64.rax ≠ .rbx by decide),
    get64_set64_ne _ _ (show Reg64.rbx ≠ .rcx by decide)]
  by_cases hc : pair (s.regs.get64 .rdx) (s.regs.get64 .rax) = v
  · have h1 : (v == s.regs.get64 .rdx ++ s.regs.get64 .rax) = true := by
      rw [← hc]; exact beq_self_eq_true _
    simp only [h1, ite_true, storeAvx_cell hm hal]
    refine .done _ ⟨rfl, ⟨?_, ?_⟩, ⟨fun r h => ?_, fun _ _ => rfl, fun h => Bool.noConfusion h, fun _ => rfl, rfl, rfl⟩⟩
    · have := cell16_store hm v
      rw [← show s.regs.get64 .rdx ++ s.regs.get64 .rax = v from hc] at this ⊢
      exact this
    · simpa [get64_set64_ne] using hc
    · obtain ⟨h1, h2, h3, h4⟩ := hr r h
      simp only [get64_set64_ne _ _ h2, get64_set64_ne _ _ h3]
  · have h1 : (v == s.regs.get64 .rdx ++ s.regs.get64 .rax) = false :=
      beq_eq_false_iff_ne.mpr (Ne.symm hc)
    simp only [h1, Bool.false_eq_true, ite_false, storeAvx_cell hm hal]
    refine .done _ ⟨rfl, ⟨cell16_store hm _, ?_⟩,
      ⟨fun r h => ?_, fun _ _ => rfl, fun h => Bool.noConfusion h, fun _ => rfl, rfl, rfl⟩⟩
    · simp only [get64_set64_self, get64_set64_ne _ _ (show Reg64.rax ≠ .rdx by decide)]
      exact pair_hi_lo v
    · obtain ⟨h1, h2, h3, h4⟩ := hr r h
      simp only [get64_set64_ne _ _ h1, get64_set64_ne _ _ h2, get64_set64_ne _ _ h3,
        get64_set64_ne _ _ h4]

/-! ## Store and exchange -/

/-- **16-byte store and exchange** of `%rcx:%rbx` into the object `v`: afterwards the object
holds `%rcx:%rbx` and `%rdx:%rax` the old value `v`. -/
theorem store16_spec (a : Addr) (retry : Kraken.Label) (hax : a.base ≠ .rax)
    (hdx : a.base ≠ .rdx) [WellFormedLayout (store16Prog a retry)] (A : BitVec 64)
    (v : BitVec 128) (F : Mem 64 → Prop) :
    FragmentSpec (store16Prog a retry)
      (fun s => a.val s = A ∧ isAligned 16 A ∧ (s.dmem =⋆ Cell16 A v ⋆ F))
      (fun s s' => ((s'.dmem =⋆ Cell16 A (pair (s.regs.get64 .rcx) (s.regs.get64 .rbx)) ⋆ F) ∧
          pair (s'.regs.get64 .rdx) (s'.regs.get64 .rax) = v) ∧
        cx16Clobbers.Agree s s') := by
  rintro s ⟨hA, hal, hm⟩
  simp only [Addr.val] at hA
  change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  have hretry : @Kraken.Labels.label! (store16Prog a retry).toExecutable.labels retry =
      (store16Prog a retry).toExecutable.addrOf 0 :=
    Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf
      (by simp [store16Prog, List.findIdx?_cons, Kraken.Directive.isLabel]))
  have hr : ∀ r, r ∉ cx16Clobbers.gprs → r ≠ .rax ∧ r ≠ .rdx :=
    fun r h => by simpa [cx16Clobbers] using h
  refine step_at (k := 0) (d := .label retry) rfl ?_
  simp only [Directive.interp, Kraken.Effects.All]
  refine step_at (k := 1) (d := .instr (.regular .W64 .W64 (.cmpxchg16b a.op) true)) rfl ?_
  interp16
  simp only [BitVec.add_zero, hA, loadAvx_cell hm hal]
  by_cases hc : pair (s.regs.get64 .rdx) (s.regs.get64 .rax) = v
  · have h1 : (v == s.regs.get64 .rdx ++ s.regs.get64 .rax) = true := by
      rw [← hc]; exact beq_self_eq_true _
    simp only [h1, ite_true, storeAvx_cell hm hal]
    refine step_at (k := 2) (d := .instr (.regular .W64 .W64 (.jcc .nz retry) false)) rfl ?_
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
      CondCode.interp]
    refine .done _ ⟨rfl, ⟨cell16_store hm _, hc⟩, fun r _ => rfl, fun _ _ => rfl,
      fun h => Bool.noConfusion h, fun _ => rfl, rfl, rfl⟩
  · have h1 : (v == s.regs.get64 .rdx ++ s.regs.get64 .rax) = false :=
      beq_eq_false_iff_ne.mpr (Ne.symm hc)
    simp only [h1, Bool.false_eq_true, ite_false, storeAvx_cell hm hal]
    have hm' := cell16_store hm v
    refine step_at (k := 2) (d := .instr (.regular .W64 .W64 (.jcc .nz retry) false)) rfl ?_
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
      CondCode.interp, Bool.not_false, ite_true, hretry]
    refine step_at (k := 0) (d := .label retry) rfl ?_
    simp only [Directive.interp, Kraken.Effects.All]
    refine step_at (k := 1) (d := .instr (.regular .W64 .W64 (.cmpxchg16b a.op) true)) rfl ?_
    interp16
    simp only [BitVec.add_zero, get64_set64_ne _ _ hax, get64_set64_ne _ _ hdx, hA,
      loadAvx_cell hm' hal, get64_set64_self,
      get64_set64_ne _ _ (show Reg64.rax ≠ .rdx by decide),
      get64_set64_ne _ _ (show Reg64.rcx ≠ .rdx by decide),
      get64_set64_ne _ _ (show Reg64.rcx ≠ .rax by decide),
      get64_set64_ne _ _ (show Reg64.rbx ≠ .rdx by decide),
      get64_set64_ne _ _ (show Reg64.rbx ≠ .rax by decide), take_eq_lo]
    have h2 : (v == pair (hi v) (lo v)) = true := by rw [pair_hi_lo]; exact beq_self_eq_true _
    simp only [h2, ite_true, storeAvx_cell hm' hal]
    refine step_at (k := 2) (d := .instr (.regular .W64 .W64 (.jcc .nz retry) false)) rfl ?_
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
      CondCode.interp]
    refine .done _ ⟨rfl, ⟨cell16_store hm' _, ?_⟩, fun r h => ?_, fun _ _ => rfl,
      fun h => Bool.noConfusion h, fun _ => rfl, rfl, rfl⟩
    · simp only [get64_set64_self, get64_set64_ne _ _ (show Reg64.rax ≠ .rdx by decide)]
      exact pair_hi_lo v
    · obtain ⟨h1, h2⟩ := hr r h
      simp only [get64_set64_ne _ _ h1, get64_set64_ne _ _ h2]

/-! ## Compare-exchange -/

theorem hi_append_lo (v : BitVec 128) : hi v ++ lo v = v := pair_hi_lo v

/-- The expected slot at `E`: two quadwords, the low half of `x` first. -/
def Slot16 (E : BitVec 64) (x : BitVec 128) : Mem 64 → Prop :=
  Cell .W64 E (lo x) ⋆ Cell .W64 (E + BitVec.ofNat 64 8) (hi x)

def cas16Clobbers (res : Reg64) : Clobbers := { gprs := [.rax, .rdx, res], flags := true }

/-- The outcome of 16-byte compare-exchange, as `CasResult`. -/
def CasResult16 (A E : BitVec 64) (cur exp des : BitVec 128) (F : Mem 64 → Prop) (ok : Bool)
    (m : Mem 64) : Prop :=
  if exp = cur then ok = true ∧ (m =⋆ Cell16 A des ⋆ Slot16 E exp ⋆ F)
  else ok = false ∧ (m =⋆ Cell16 A cur ⋆ Slot16 E cur ⋆ F)

/-- **16-byte compare-exchange** of the object `cur` at the aligned `A` with the expected value
`exp` at `E` and the desired value `%rcx:%rbx`. Afterwards `CasResult16` holds, `res`'s low byte
is the success flag, and `%rdx:%rax` holds the value observed in the object. -/
theorem cas16_spec (a e : Addr) (res : Reg64) (done : Kraken.Label)
    (hax : a.base ≠ .rax) (hdx : a.base ≠ .rdx) (heax : e.base ≠ .rax) (hedx : e.base ≠ .rdx)
    (her : e.base ≠ res) (hrax : res ≠ .rax) (hrdx : res ≠ .rdx)
    [WellFormedLayout (cas16Prog a e res done)]
    (A E : BitVec 64) (cur exp : BitVec 128) (F : Mem 64 → Prop) :
    FragmentSpec (cas16Prog a e res done)
      (fun s => a.val s = A ∧ isAligned 16 A ∧ e.val s = E ∧
        (s.dmem =⋆ Cell16 A cur ⋆ Slot16 E exp ⋆ F))
      (fun s s' => (∃ ok : Bool,
          CasResult16 A E cur exp (pair (s.regs.get64 .rcx) (s.regs.get64 .rbx)) F ok s'.dmem ∧
          s'.regs.get64 res = mergeLow .W8 (s.regs.get64 res) (BitVec.ofNat 8 ok.toNat) ∧
          pair (s'.regs.get64 .rdx) (s'.regs.get64 .rax) = cur) ∧
        (cas16Clobbers res).Agree s s') := by
  rintro s ⟨hA, hal, hE, hm⟩
  simp only [Addr.val] at hA hE
  change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  unfold Slot16 at hm
  have hm0 : s.dmem =⋆ Cell .W64 E (lo exp) ⋆
      (Cell16 A cur ⋆ Cell .W64 (E + BitVec.ofNat 64 8) (hi exp) ⋆ F) := by
    refine cast (congrFun ?_ _) hm; ac_rfl
  have hm8 : s.dmem =⋆ Cell .W64 (E + BitVec.ofNat 64 8) (hi exp) ⋆
      (Cell16 A cur ⋆ Cell .W64 E (lo exp) ⋆ F) := by
    refine cast (congrFun ?_ _) hm; ac_rfl
  have hmA : s.dmem =⋆ Cell16 A cur ⋆ (Cell .W64 E (lo exp) ⋆
      Cell .W64 (E + BitVec.ofNat 64 8) (hi exp) ⋆ F) := by
    refine cast (congrFun ?_ _) hm; ac_rfl
  have hdone : @Kraken.Labels.label! (cas16Prog a e res done).toExecutable.labels done =
      (cas16Prog a e res done).toExecutable.addrOf 7 :=
    Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf
      (by simp [cas16Prog, ins, cx16Ins, List.findIdx?_cons, Kraken.Directive.isLabel]))
  have hr : ∀ r, r ∉ (cas16Clobbers res).gprs → r ≠ .rax ∧ r ≠ .rdx ∧ r ≠ res := fun r h => by
    simpa [cas16Clobbers] using h
  refine step_at (k := 0)
    (d := .instr (.regular .W64 .W64 (.mov (.reg (reg .W64 .rax)) (.regOrMem (.mem (e.at 0))))
      false)) rfl ?_
  interp16
  simp only [BitVec.add_zero, hE, load_cell hm0, set_low64]
  refine step_at (k := 1)
    (d := .instr (.regular .W64 .W64 (.mov (.reg (reg .W64 .rdx)) (.regOrMem (.mem (e.at 8))))
      false)) rfl ?_
  interp16
  simp only [get64_set64_ne _ _ heax, hE, load_cell hm8, set_low64]
  refine step_at (k := 2) (d := .instr (.regular .W64 .W64 (.cmpxchg16b a.op) true)) rfl ?_
  interp16
  simp only [BitVec.add_zero, get64_set64_ne _ _ hax, get64_set64_ne _ _ hdx, hA,
    loadAvx_cell hmA hal, get64_set64_self,
    get64_set64_ne _ _ (show Reg64.rax ≠ .rdx by decide),
    get64_set64_ne _ _ (show Reg64.rcx ≠ .rdx by decide),
    get64_set64_ne _ _ (show Reg64.rcx ≠ .rax by decide),
    get64_set64_ne _ _ (show Reg64.rbx ≠ .rdx by decide),
    get64_set64_ne _ _ (show Reg64.rbx ≠ .rax by decide), hi_append_lo]
  by_cases hc : exp = cur
  · subst hc
    simp only [beq_self_eq_true, ite_true, storeAvx_cell hmA hal]
    refine step_at (k := 3)
      (d := .instr (.regular .W64 .W8 (.setcc .z (.reg (reg .W8 res))) false)) rfl ?_
    interp
    simp only [CondCode.interp]
    refine step_at (k := 4) (d := .instr (.regular .W64 .W64 (.jcc .z done) false)) rfl ?_
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
      CondCode.interp, ite_true, hdone]
    refine step_at (k := 7) (d := .label done) rfl ?_
    simp only [Directive.interp, Kraken.Effects.All]
    refine .done _ ⟨rfl, ⟨⟨true, ?_, ?_, ?_⟩, fun r h => ?_, fun _ _ => rfl,
      fun h => Bool.noConfusion h, fun _ => rfl, rfl, rfl⟩⟩
    · simp only [CasResult16, ite_true, true_and, Slot16]
      have := cell16_store hmA (s.regs.get64 .rcx ++ s.regs.get64 .rbx)
      refine cast (congrFun ?_ _) this; ac_rfl
    · simp only [Regs.set_low, get64_set64_self,
        get64_set64_ne _ _ hrax, get64_set64_ne _ _ hrdx] <;> rfl
    · simp only [Regs.set_low, get64_set64_ne _ _ hrax.symm, get64_set64_ne _ _ hrdx.symm,
        get64_set64_self, get64_set64_ne _ _ (show Reg64.rax ≠ .rdx by decide)]
      exact pair_hi_lo _
    · obtain ⟨h1, h2, h3⟩ := hr r h
      simp only [Regs.set_low, get64_set64_ne _ _ h1, get64_set64_ne _ _ h2,
        get64_set64_ne _ _ h3]
  · have hne : (cur == exp) = false := beq_eq_false_iff_ne.mpr (Ne.symm hc)
    simp only [hne, Bool.false_eq_true, ite_false, storeAvx_cell hmA hal, take_eq_lo]
    refine step_at (k := 3)
      (d := .instr (.regular .W64 .W8 (.setcc .z (.reg (reg .W8 res))) false)) rfl ?_
    interp
    simp only [CondCode.interp]
    refine step_at (k := 4) (d := .instr (.regular .W64 .W64 (.jcc .z done) false)) rfl ?_
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
      CondCode.interp, Bool.false_eq_true, ite_false]
    have hm2 := cell16_store hmA cur
    have hm3 : Mem.storeInt s.dmem A 16 cur.toInt =⋆ Cell .W64 E (lo exp) ⋆
        (Cell16 A cur ⋆ Cell .W64 (E + BitVec.ofNat 64 8) (hi exp) ⋆ F) := by
      refine cast (congrFun ?_ _) hm2; ac_rfl
    refine step_at (k := 5)
      (d := .instr (.regular .W64 .W64 (.mov (.mem (e.at 0)) (.regOrMem (.reg (reg .W64 .rax))))
        false)) rfl ?_
    interp16
    simp only [Regs.set_low, BitVec.add_zero, get64_set64_ne _ _ heax, get64_set64_ne _ _ hedx,
      get64_set64_ne _ _ her, hE, Block.get_low64, get64_set64_ne _ _ hrax.symm,
      get64_set64_self, get64_set64_ne _ _ (show Reg64.rax ≠ .rdx by decide), store_cell hm3]
    have hm4 := cell_store hm3 (lo cur)
    have hm5 : Mem.storeInt (Mem.storeInt s.dmem A 16 cur.toInt) E Width.W64.bytes (lo cur).toInt
        =⋆ Cell .W64 (E + BitVec.ofNat 64 8) (hi exp) ⋆
          (Cell16 A cur ⋆ Cell .W64 E (lo cur) ⋆ F) := by
      refine cast (congrFun ?_ _) hm4; ac_rfl
    refine step_at (k := 6)
      (d := .instr (.regular .W64 .W64 (.mov (.mem (e.at 8)) (.regOrMem (.reg (reg .W64 .rdx))))
        false)) rfl ?_
    interp16
    simp only [get64_set64_ne _ _ heax, get64_set64_ne _ _ hedx,
      get64_set64_ne _ _ her, hE, Block.get_low64, get64_set64_ne _ _ hrdx.symm,
      get64_set64_self, store_cell hm5]
    refine step_at (k := 7) (d := .label done) rfl ?_
    simp only [Directive.interp, Kraken.Effects.All]
    refine .done _ ⟨rfl, ⟨⟨false, ?_, ?_, ?_⟩, fun r h => ?_, fun _ _ => rfl,
      fun h => Bool.noConfusion h, fun _ => rfl, rfl, rfl⟩⟩
    · simp only [CasResult16, hc, ite_false, true_and, Slot16]
      have := cell_store hm5 (hi cur)
      refine cast (congrFun ?_ _) this; ac_rfl
    · simp only [get64_set64_self,
        get64_set64_ne _ _ hrax, get64_set64_ne _ _ hrdx] <;> rfl
    · simp only [get64_set64_ne _ _ hrax.symm, get64_set64_ne _ _ hrdx.symm,
        get64_set64_self, get64_set64_ne _ _ (show Reg64.rax ≠ .rdx by decide)]
      exact pair_hi_lo _
    · obtain ⟨h1, h2, h3⟩ := hr r h
      simp only [get64_set64_ne _ _ h1, get64_set64_ne _ _ h2,
        get64_set64_ne _ _ h3]

/-! ## Read-modify-write -/

/-- The operation on the halves, `%rcx:%rbx` op= `%hi:%lo`: `add`/`adc`, `sub`/`sbb`, or the
bitwise operation on each half (nand: `and`, then `not` of each half). -/
def halfOps (op : RmwOp) (lo hi : Reg64) : _root_.Program :=
  let r (x : Reg64) : Operand .W64 := .regOrMem (.reg (reg .W64 x))
  let d (x : Reg64) : Dst .W64 := .reg (reg .W64 x)
  match op with
  | .add => [ins .W64 (.add (d .rbx) (r lo)), ins .W64 (.adc (d .rcx) (r hi))]
  | .sub => [ins .W64 (.sub (d .rbx) (r lo)), ins .W64 (.sbb (d .rcx) (r hi))]
  | .and => [ins .W64 (.and (d .rbx) (r lo)), ins .W64 (.and (d .rcx) (r hi))]
  | .or => [ins .W64 (.or (d .rbx) (r lo)), ins .W64 (.or (d .rcx) (r hi))]
  | .xor => [ins .W64 (.xor (d .rbx) (r lo)), ins .W64 (.xor (d .rcx) (r hi))]
  | .nand => [ins .W64 (.and (d .rbx) (r lo)), ins .W64 (.and (d .rcx) (r hi)),
      ins .W64 (.not (d .rbx)), ins .W64 (.not (d .rcx))]

/-- 16-byte `atomic_fetch_op` by a `cmpxchg16b` loop, the operand in `%hi:%lo`: the
`load16Prog` load, then `retry: mov %rax, %rbx; mov %rdx, %rcx; <halfOps>; lock cmpxchg16b (a);
jnz retry`. The old value ends up in `%rdx:%rax`. -/
def fetch16Prog (op : RmwOp) (a : Addr) (lo hi : Reg64) (retry : Kraken.Label) : _root_.Program :=
  load16Prog a ++ [.label retry, movRR .W64 .rbx .rax, movRR .W64 .rcx .rdx] ++ halfOps op lo hi ++
    [cx16Ins a, ins .W64 (.jcc .nz retry)]

theorem pair_toNat (x y : BitVec 64) : (pair x y).toNat = x.toNat * 2^64 + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

/-- 128-bit addition by halves, with the carry as `add` computes CF. -/
theorem pair_add (x1 y1 x2 y2 : BitVec 64) :
    pair x1 y1 + pair x2 y2 =
      pair (x2 + x1 + BitVec.ofNat 64
        ((((y2 + y1).toNat : Int) != (y2.toNat : Int) + y1.toNat)).toNat) (y2 + y1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 := x1.isLt; have h2 := x2.isLt; have h3 := y1.isLt; have h4 := y2.isLt
  rw [BitVec.toNat_add, pair_toNat, pair_toNat, pair_toNat]
  cases hc : (((y2 + y1).toNat : Int) != (y2.toNat : Int) + y1.toNat) <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Bool.toNat_true, Bool.toNat_false] <;>
    simp [BitVec.toNat_add] at hc <;> omega

/-- 128-bit subtraction by halves, with the borrow as `sub` computes CF. -/
theorem pair_sub (x1 y1 x2 y2 : BitVec 64) :
    pair x1 y1 - pair x2 y2 =
      pair (x1 - x2 - BitVec.ofNat 64
        ((((y1 - y2).toNat : Int) != (y1.toNat : Int) - y2.toNat)).toNat) (y1 - y2) := by
  apply BitVec.eq_of_toNat_eq
  have h1 := x1.isLt; have h2 := x2.isLt; have h3 := y1.isLt; have h4 := y2.isLt
  rw [BitVec.toNat_sub, pair_toNat, pair_toNat, pair_toNat]
  cases hc : (((y1 - y2).toNat : Int) != (y1.toNat : Int) - y2.toNat) <;>
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Bool.toNat_true, Bool.toNat_false] <;>
    simp [BitVec.toNat_sub] at hc <;> omega

theorem pair_and (x1 y1 x2 y2 : BitVec 64) : pair x1 y1 &&& pair x2 y2 = pair (x1 &&& x2) (y1 &&& y2) :=
  by rw [pair, pair, pair, BitVec.and_append]

theorem pair_or (x1 y1 x2 y2 : BitVec 64) : pair x1 y1 ||| pair x2 y2 = pair (x1 ||| x2) (y1 ||| y2) :=
  by rw [pair, pair, pair, BitVec.or_append]

theorem pair_xor (x1 y1 x2 y2 : BitVec 64) : pair x1 y1 ^^^ pair x2 y2 = pair (x1 ^^^ x2) (y1 ^^^ y2) :=
  by rw [pair, pair, pair, BitVec.xor_append]

theorem pair_not (x y : BitVec 64) : ~~~(pair x y) = pair (~~~x) (~~~y) := by
  rw [pair, pair, BitVec.not_append]

/-- The register conditions of the 16-byte loop: the operand registers and the base are none of
`%rax`, `%rbx`, `%rcx`, `%rdx`. -/
def Fetch16Regs (a : Addr) (lo hi : Reg64) : Prop :=
  ∀ r ∈ [a.base, lo, hi], r ≠ .rax ∧ r ≠ .rbx ∧ r ≠ .rcx ∧ r ≠ .rdx

instance (a : Addr) (lo hi : Reg64) : Decidable (Fetch16Regs a lo hi) := by
  unfold Fetch16Regs; infer_instance

/-- The end of the loop: with `%rdx:%rax` the object's value `v`, `lock cmpxchg16b` (at `k`)
stores `%rcx:%rbx` and `jnz` falls through. -/
theorem fetch16_tail (P : _root_.Program) [WellFormedLayout P] (a : Addr) (retry : Kraken.Label)
    (k : Nat) (hd1 : P[k]? = some (cx16Ins a)) (hd2 : P[k + 1]? = some (ins .W64 (.jcc .nz retry)))
    (hlen : P.length = k + 2)
    (A : BitVec 64) (v n : BitVec 128) (F : Mem 64 → Prop) (t : MachineData)
    (hA : t.regs.get64 a.base + BitVec.ofInt 64 a.disp = A) (hal : isAligned 16 A)
    (hm : t.dmem =⋆ Cell16 A v ⋆ F) (hv : pair (t.regs.get64 .rdx) (t.regs.get64 .rax) = v)
    (hn : pair (t.regs.get64 .rcx) (t.regs.get64 .rbx) = n) :
    Eventually (step1 P.toExecutable)
      (fun st => st.pc = P.toExecutable.addrOf P.length ∧
        (st.data.dmem =⋆ Cell16 A n ⋆ F) ∧ st.data.regs = t.regs ∧ st.data.zmms = t.zmms ∧
        st.data.df = t.df ∧ st.data.fsBase = t.fsBase ∧ st.data.gsBase = t.gsBase)
      ⟨t, P.toExecutable.addrOf k⟩ := by
  have h1 : (v == t.regs.get64 .rdx ++ t.regs.get64 .rax) = true := by
    rw [← hv]; exact beq_self_eq_true _
  refine step_at hd1 ?_
  simp only [cx16Ins, ins]
  interp16
  simp only [BitVec.add_zero, hA, loadAvx_cell hm hal, h1, ite_true, storeAvx_cell hm hal]
  refine step_at hd2 ?_
  simp only [ins, Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
    CondCode.interp]
  refine .done _ ⟨by rw [hlen], ?_, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hn]; exact cell16_store hm _

/-- From the `retry` label with `%rdx:%rax` the object's value `v`, the loop body runs once. -/
theorem fetch16_loop (op : RmwOp) (a : Addr) (lo hi : Reg64) (retry : Kraken.Label)
    (hr : Fetch16Regs a lo hi) [WellFormedLayout (fetch16Prog op a lo hi retry)]
    (A : BitVec 64) (v : BitVec 128) (F : Mem 64 → Prop) (s : MachineData)
    (hA : s.regs.get64 a.base + BitVec.ofInt 64 a.disp = A) (hal : isAligned 16 A)
    (hm : s.dmem =⋆ Cell16 A v ⋆ F) (hv : pair (s.regs.get64 .rdx) (s.regs.get64 .rax) = v) :
    Eventually (step1 (fetch16Prog op a lo hi retry).toExecutable)
      (fun st => st.pc = (fetch16Prog op a lo hi retry).toExecutable.addrOf
          (fetch16Prog op a lo hi retry).length ∧
        (st.data.dmem =⋆ Cell16 A (op.apply v (pair (s.regs.get64 hi) (s.regs.get64 lo))) ⋆ F) ∧
        pair (st.data.regs.get64 .rdx) (st.data.regs.get64 .rax) = v ∧
        load16Clobbers.Agree s st.data)
      ⟨s, (fetch16Prog op a lo hi retry).toExecutable.addrOf 3⟩ := by
  obtain ⟨⟨hb1, hb2, hb3, hb4⟩, ⟨hl1, hl2, hl3, hl4⟩, ⟨hh1, hh2, hh3, hh4⟩⟩ :=
    (⟨hr a.base (by simp), hr lo (by simp), hr hi (by simp)⟩ : _ ∧ _ ∧ _)
  have hk : ∀ r, r ∉ load16Clobbers.gprs → r ≠ .rax ∧ r ≠ .rbx ∧ r ≠ .rcx ∧ r ≠ .rdx :=
    fun r h => by simpa [load16Clobbers] using h
  refine step_at (k := 3) (d := .label retry) rfl ?_
  simp only [Directive.interp, Kraken.Effects.All]
  refine step_at (k := 4)
    (d := .instr (.regular .W64 .W64 (.mov (.reg (reg .W64 .rbx)) (.regOrMem (.reg (reg .W64 .rax))))
      false)) rfl ?_
  interp16
  refine step_at (k := 5)
    (d := .instr (.regular .W64 .W64 (.mov (.reg (reg .W64 .rcx)) (.regOrMem (.reg (reg .W64 .rdx))))
      false)) rfl ?_
  interp16
  simp only [set_low64, Block.get_low64]
  cases op
  case add =>
    refine step_at (k := 6) (d := .instr (.regular .W64 .W64
      (.add (.reg (reg .W64 .rbx)) (.regOrMem (.reg (reg .W64 lo)))) false)) rfl ?_
    interp16
    try intro _
    refine step_at (k := 7) (d := .instr (.regular .W64 .W64
      (.adc (.reg (reg .W64 .rcx)) (.regOrMem (.reg (reg .W64 hi)))) false)) rfl ?_
    interp16
    try intro _
    simp only [set_low64, Block.get_low64]
    refine eventually_trans _ _ _ _
      (fetch16_tail _ a retry 8 rfl rfl rfl A v (RmwOp.add.apply v (pair (s.regs.get64 hi)
        (s.regs.get64 lo))) F _ ?hA hal hm ?hv ?hn) ?post
    case post =>
      intro st h
      refine .done _ ?_
      obtain ⟨hpc, hmem, hregs, hz, hdf, hfs, hgs⟩ := h
      refine ⟨hpc, hmem, ?_, fun r h => ?_, fun _ _ => by rw [hz], fun h => Bool.noConfusion h,
        fun _ => hdf, hfs, hgs⟩
      · rw [hregs]; simpa [Regs.get64_set64] using hv
      · obtain ⟨h1, h2, h3, h4⟩ := hk r h
        rw [hregs]; simp [Regs.get64_set64, h2, h3]
    case hA => simpa [Regs.get64_set64, hb1, hb2, hb3, hb4] using hA
    case hv => simpa [Regs.get64_set64] using hv
    case hn =>
      simp only [Regs.get64_set64, hl2, hl3, hh2, hh3, reduceCtorEq, ite_true, ite_false,
        StatusFlags.from_result, BitVec.unsigned, RmwOp.apply, ← hv, pair_add]
  case sub =>
    refine step_at (k := 6) (d := .instr (.regular .W64 .W64
      (.sub (.reg (reg .W64 .rbx)) (.regOrMem (.reg (reg .W64 lo)))) false)) rfl ?_
    interp16
    try intro _
    refine step_at (k := 7) (d := .instr (.regular .W64 .W64
      (.sbb (.reg (reg .W64 .rcx)) (.regOrMem (.reg (reg .W64 hi)))) false)) rfl ?_
    interp16
    try intro _
    simp only [set_low64, Block.get_low64]
    refine eventually_trans _ _ _ _
      (fetch16_tail _ a retry 8 rfl rfl rfl A v (RmwOp.sub.apply v (pair (s.regs.get64 hi)
        (s.regs.get64 lo))) F _ ?hA hal hm ?hv ?hn) ?post
    case post =>
      intro st h
      refine .done _ ?_
      obtain ⟨hpc, hmem, hregs, hz, hdf, hfs, hgs⟩ := h
      refine ⟨hpc, hmem, ?_, fun r h => ?_, fun _ _ => by rw [hz], fun h => Bool.noConfusion h,
        fun _ => hdf, hfs, hgs⟩
      · rw [hregs]; simpa [Regs.get64_set64] using hv
      · obtain ⟨h1, h2, h3, h4⟩ := hk r h
        rw [hregs]; simp [Regs.get64_set64, h2, h3]
    case hA => simpa [Regs.get64_set64, hb1, hb2, hb3, hb4] using hA
    case hv => simpa [Regs.get64_set64] using hv
    case hn =>
      simp only [Regs.get64_set64, hl2, hl3, hh2, hh3, reduceCtorEq, ite_true, ite_false,
        StatusFlags.from_result, BitVec.unsigned, RmwOp.apply, ← hv, pair_sub]
  case and =>
    refine step_at (k := 6) (d := .instr (.regular .W64 .W64
      (.and (.reg (reg .W64 .rbx)) (.regOrMem (.reg (reg .W64 lo)))) false)) rfl ?_
    interp16
    try intro _
    refine step_at (k := 7) (d := .instr (.regular .W64 .W64
      (.and (.reg (reg .W64 .rcx)) (.regOrMem (.reg (reg .W64 hi)))) false)) rfl ?_
    interp16
    try intro _
    simp only [set_low64, Block.get_low64]
    refine eventually_trans _ _ _ _
      (fetch16_tail _ a retry 8 rfl rfl rfl A v (RmwOp.and.apply v (pair (s.regs.get64 hi)
        (s.regs.get64 lo))) F _ ?hA hal hm ?hv ?hn) ?post
    case post =>
      intro st h
      refine .done _ ?_
      obtain ⟨hpc, hmem, hregs, hz, hdf, hfs, hgs⟩ := h
      refine ⟨hpc, hmem, ?_, fun r h => ?_, fun _ _ => by rw [hz], fun h => Bool.noConfusion h,
        fun _ => hdf, hfs, hgs⟩
      · rw [hregs]; simpa [Regs.get64_set64] using hv
      · obtain ⟨h1, h2, h3, h4⟩ := hk r h
        rw [hregs]; simp [Regs.get64_set64, h2, h3]
    case hA => simpa [Regs.get64_set64, hb1, hb2, hb3, hb4] using hA
    case hv => simpa [Regs.get64_set64] using hv
    case hn =>
      simp only [Regs.get64_set64, hl2, hl3, hh2, hh3, reduceCtorEq, ite_true, ite_false,
        RmwOp.apply, ← hv, pair_and]
  case or =>
    refine step_at (k := 6) (d := .instr (.regular .W64 .W64
      (.or (.reg (reg .W64 .rbx)) (.regOrMem (.reg (reg .W64 lo)))) false)) rfl ?_
    interp16
    try intro _
    refine step_at (k := 7) (d := .instr (.regular .W64 .W64
      (.or (.reg (reg .W64 .rcx)) (.regOrMem (.reg (reg .W64 hi)))) false)) rfl ?_
    interp16
    try intro _
    simp only [set_low64, Block.get_low64]
    refine eventually_trans _ _ _ _
      (fetch16_tail _ a retry 8 rfl rfl rfl A v (RmwOp.or.apply v (pair (s.regs.get64 hi)
        (s.regs.get64 lo))) F _ ?hA hal hm ?hv ?hn) ?post
    case post =>
      intro st h
      refine .done _ ?_
      obtain ⟨hpc, hmem, hregs, hz, hdf, hfs, hgs⟩ := h
      refine ⟨hpc, hmem, ?_, fun r h => ?_, fun _ _ => by rw [hz], fun h => Bool.noConfusion h,
        fun _ => hdf, hfs, hgs⟩
      · rw [hregs]; simpa [Regs.get64_set64] using hv
      · obtain ⟨h1, h2, h3, h4⟩ := hk r h
        rw [hregs]; simp [Regs.get64_set64, h2, h3]
    case hA => simpa [Regs.get64_set64, hb1, hb2, hb3, hb4] using hA
    case hv => simpa [Regs.get64_set64] using hv
    case hn =>
      simp only [Regs.get64_set64, hl2, hl3, hh2, hh3, reduceCtorEq, ite_true, ite_false,
        RmwOp.apply, ← hv, pair_or]
  case xor =>
    refine step_at (k := 6) (d := .instr (.regular .W64 .W64
      (.xor (.reg (reg .W64 .rbx)) (.regOrMem (.reg (reg .W64 lo)))) false)) rfl ?_
    interp16
    try intro _
    refine step_at (k := 7) (d := .instr (.regular .W64 .W64
      (.xor (.reg (reg .W64 .rcx)) (.regOrMem (.reg (reg .W64 hi)))) false)) rfl ?_
    interp16
    try intro _
    simp only [set_low64, Block.get_low64]
    refine eventually_trans _ _ _ _
      (fetch16_tail _ a retry 8 rfl rfl rfl A v (RmwOp.xor.apply v (pair (s.regs.get64 hi)
        (s.regs.get64 lo))) F _ ?hA hal hm ?hv ?hn) ?post
    case post =>
      intro st h
      refine .done _ ?_
      obtain ⟨hpc, hmem, hregs, hz, hdf, hfs, hgs⟩ := h
      refine ⟨hpc, hmem, ?_, fun r h => ?_, fun _ _ => by rw [hz], fun h => Bool.noConfusion h,
        fun _ => hdf, hfs, hgs⟩
      · rw [hregs]; simpa [Regs.get64_set64] using hv
      · obtain ⟨h1, h2, h3, h4⟩ := hk r h
        rw [hregs]; simp [Regs.get64_set64, h2, h3]
    case hA => simpa [Regs.get64_set64, hb1, hb2, hb3, hb4] using hA
    case hv => simpa [Regs.get64_set64] using hv
    case hn =>
      simp only [Regs.get64_set64, hl2, hl3, hh2, hh3, reduceCtorEq, ite_true, ite_false,
        RmwOp.apply, ← hv, pair_xor]
  case nand =>
    refine step_at (k := 6) (d := .instr (.regular .W64 .W64
      (.and (.reg (reg .W64 .rbx)) (.regOrMem (.reg (reg .W64 lo)))) false)) rfl ?_
    interp16
    try intro _
    refine step_at (k := 7) (d := .instr (.regular .W64 .W64
      (.and (.reg (reg .W64 .rcx)) (.regOrMem (.reg (reg .W64 hi)))) false)) rfl ?_
    interp16
    try intro _
    refine step_at (k := 8) (d := .instr (.regular .W64 .W64
      (.not (.reg (reg .W64 .rbx))) false)) rfl ?_
    interp16
    refine step_at (k := 9) (d := .instr (.regular .W64 .W64
      (.not (.reg (reg .W64 .rcx))) false)) rfl ?_
    interp16
    simp only [set_low64, Block.get_low64]
    refine eventually_trans _ _ _ _
      (fetch16_tail _ a retry 10 rfl rfl rfl A v (RmwOp.nand.apply v (pair (s.regs.get64 hi)
        (s.regs.get64 lo))) F _ ?hA hal hm ?hv ?hn) ?post
    case post =>
      intro st h
      refine .done _ ?_
      obtain ⟨hpc, hmem, hregs, hz, hdf, hfs, hgs⟩ := h
      refine ⟨hpc, hmem, ?_, fun r h => ?_, fun _ _ => by rw [hz], fun h => Bool.noConfusion h,
        fun _ => hdf, hfs, hgs⟩
      · rw [hregs]; simpa [Regs.get64_set64] using hv
      · obtain ⟨h1, h2, h3, h4⟩ := hk r h
        rw [hregs]; simp [Regs.get64_set64, h2, h3]
    case hA => simpa [Regs.get64_set64, hb1, hb2, hb3, hb4] using hA
    case hv => simpa [Regs.get64_set64] using hv
    case hn =>
      simp only [Regs.get64_set64, hl2, hl3, hh2, hh3, reduceCtorEq, ite_true, ite_false,
        RmwOp.apply, ← hv, pair_and, pair_not]

/-- **16-byte `atomic_fetch_op`** by a `lock cmpxchg16b` loop: afterwards the object holds
`op.apply v x`, with `x = %hi:%lo`, and `%rdx:%rax` the old value `v`. In a sequential
execution the loop body runs once. -/
theorem fetch16_spec (op : RmwOp) (a : Addr) (lo hi : Reg64) (retry : Kraken.Label)
    (hr : Fetch16Regs a lo hi) [WellFormedLayout (fetch16Prog op a lo hi retry)]
    (A : BitVec 64) (v : BitVec 128) (F : Mem 64 → Prop) :
    FragmentSpec (fetch16Prog op a lo hi retry)
      (fun s => a.val s = A ∧ isAligned 16 A ∧ (s.dmem =⋆ Cell16 A v ⋆ F))
      (fun s s' =>
        ((s'.dmem =⋆ Cell16 A (op.apply v (pair (s.regs.get64 hi) (s.regs.get64 lo))) ⋆ F) ∧
          pair (s'.regs.get64 .rdx) (s'.regs.get64 .rax) = v) ∧
        load16Clobbers.Agree s s') := by
  rintro s ⟨hA, hal, hm⟩
  obtain ⟨⟨hb1, hb2, hb3, hb4⟩, ⟨hl1, hl2, hl3, hl4⟩, ⟨hh1, hh2, hh3, hh4⟩⟩ :=
    (⟨hr a.base (by simp), hr lo (by simp), hr hi (by simp)⟩ : _ ∧ _ ∧ _)
  have hk : ∀ r, r ∉ load16Clobbers.gprs → r ≠ .rax ∧ r ≠ .rbx ∧ r ≠ .rcx ∧ r ≠ .rdx :=
    fun r h => by simpa [load16Clobbers] using h
  simp only [Addr.val] at hA
  change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine step_at (k := 0)
    (d := .instr (.regular .W64 .W64 (.mov (.reg (reg .W64 .rbx)) (.regOrMem (.reg (reg .W64 .rax))))
      false)) rfl ?_
  interp16
  refine step_at (k := 1)
    (d := .instr (.regular .W64 .W64 (.mov (.reg (reg .W64 .rcx)) (.regOrMem (.reg (reg .W64 .rdx))))
      false)) rfl ?_
  interp16
  refine step_at (k := 2) (d := .instr (.regular .W64 .W64 (.cmpxchg16b a.op) true)) rfl ?_
  interp16
  simp only [set_low64, Block.get_low64, get64_set64_ne _ _ hb2, get64_set64_ne _ _ hb3,
    BitVec.add_zero, hA, loadAvx_cell hm hal]
  simp only [get64_set64_ne _ _ (show Reg64.rdx ≠ .rcx by decide),
    get64_set64_ne _ _ (show Reg64.rdx ≠ .rbx by decide),
    get64_set64_ne _ _ (show Reg64.rax ≠ .rcx by decide), get64_set64_self,
    get64_set64_ne _ _ (show Reg64.rax ≠ .rbx by decide),
    get64_set64_ne _ _ (show Reg64.rbx ≠ .rcx by decide)]
  by_cases hc : pair (s.regs.get64 .rdx) (s.regs.get64 .rax) = v
  · have h1 : (v == s.regs.get64 .rdx ++ s.regs.get64 .rax) = true := by
      rw [← hc]; exact beq_self_eq_true _
    simp only [h1, ite_true, storeAvx_cell hm hal]
    refine eventually_trans _ _ _ _ (fetch16_loop op a lo hi retry hr A v F _ ?hA hal ?hm ?hv) ?post
    case hA => simpa [Regs.get64_set64, hb2, hb3] using hA
    case hm =>
      have := cell16_store hm v
      rw [← show s.regs.get64 .rdx ++ s.regs.get64 .rax = v from hc] at this ⊢
      simpa [Regs.get64_set64] using this
    case hv => simpa [Regs.get64_set64] using hc
    case post =>
      rintro st ⟨hpc, hmem, hv', hg, hz, hf, hd, hfs, hgs⟩
      refine .done _ ⟨hpc, ⟨?_, hv'⟩, fun r h => ?_, fun w h => (hz w h).trans rfl,
        fun h => Bool.noConfusion h, fun h => (hd h).trans rfl, hfs, hgs⟩
      · simpa [Regs.get64_set64, hl2, hl3, hh2, hh3] using hmem
      · obtain ⟨h1, h2, h3, h4⟩ := hk r h
        rw [hg r h]; simp [Regs.get64_set64, h2, h3]
  · have h1 : (v == s.regs.get64 .rdx ++ s.regs.get64 .rax) = false :=
      beq_eq_false_iff_ne.mpr (Ne.symm hc)
    simp only [h1, Bool.false_eq_true, ite_false, storeAvx_cell hm hal]
    refine eventually_trans _ _ _ _ (fetch16_loop op a lo hi retry hr A v F _ ?hA hal ?hm ?hv) ?post
    case hA => simpa [Regs.get64_set64, hb1, hb2, hb3, hb4] using hA
    case hm => exact cell16_store hm _
    case hv =>
      simp only [get64_set64_self, get64_set64_ne _ _ (show Reg64.rax ≠ .rdx by decide)]
      exact pair_hi_lo v
    case post =>
      rintro st ⟨hpc, hmem, hv', hg, hz, hf, hd, hfs, hgs⟩
      refine .done _ ⟨hpc, ⟨?_, hv'⟩, fun r h => ?_, fun w h => (hz w h).trans rfl,
        fun h => Bool.noConfusion h, fun h => (hd h).trans rfl, hfs, hgs⟩
      · simpa [Regs.get64_set64, hl1, hl2, hl3, hl4, hh1, hh2, hh3, hh4] using hmem
      · obtain ⟨h1, h2, h3, h4⟩ := hk r h
        rw [hg r h]; simp [Regs.get64_set64, h1, h2, h3, h4]

/-! ## `Verified` fragments and checked constructors -/

/-- The ghost values of a 16-byte block: the object's value `v` and the rest of memory `F`. -/
structure Cell16G where
  v : BitVec 128
  F : Mem 64 → Prop

/-- The object at `a` is 16-byte aligned and holds `g.v`, separately from `g.F`. -/
def Cell16G.Holds (g : Cell16G) (a : Addr) (s : MachineData) : Prop :=
  isAligned 16 (a.val s) ∧ (s.dmem =⋆ Cell16 (a.val s) g.v ⋆ g.F)

/-- 16-byte `atomic_load` (every order): `%rdx:%rax` gets the value. -/
def load16V (a : Addr) (h : a.base ≠ .rbx ∧ a.base ≠ .rcx) : Verified Cell16G where
  prog := load16Prog a
  clobbers := load16Clobbers
  pre _ g s := g.Holds a s
  post _ g s s' := (s'.dmem =⋆ Cell16 (a.val s) g.v ⋆ g.F) ∧
    pair (s'.regs.get64 .rdx) (s'.regs.get64 .rax) = g.v
  closed := closed_nil rfl
  spec _ g s hs := load16_spec a h.1 h.2 (a.val s) g.v g.F s ⟨rfl, hs⟩

/-- 16-byte `atomic_store` and `atomic_exchange` (every order) of `%rcx:%rbx`: `%rdx:%rax`
gets the old value. -/
def store16V (a : Addr) (retry : Kraken.Label) (h : a.base ≠ .rax ∧ a.base ≠ .rdx) :
    Verified Cell16G where
  prog := store16Prog a retry
  clobbers := cx16Clobbers
  pre _ g s := g.Holds a s
  post _ g s s' := (s'.dmem =⋆ Cell16 (a.val s) (pair (s.regs.get64 .rcx) (s.regs.get64 .rbx)) ⋆ g.F) ∧
    pair (s'.regs.get64 .rdx) (s'.regs.get64 .rax) = g.v
  closed := by
    show _root_.Program.usedLabels _ ⊆ _
    intro x hx
    have hu : (store16Prog a retry).usedLabels = [retry] := rfl
    have hl : Kraken.Program.labels (store16Prog a retry) = [retry] := rfl
    rw [hu] at hx; rw [hl]; exact hx
  spec _ g s hs := store16_spec a retry h.1 h.2 (a.val s) g.v g.F s ⟨rfl, hs⟩

/-- 16-byte `atomic_fetch_op` (every order) of `%hi:%lo`: `%rdx:%rax` gets the old value. -/
def fetch16V (op : RmwOp) (a : Addr) (lo hi : Reg64) (retry : Kraken.Label)
    (h : Fetch16Regs a lo hi) : Verified Cell16G where
  prog := fetch16Prog op a lo hi retry
  clobbers := load16Clobbers
  pre _ g s := g.Holds a s
  post _ g s s' :=
    (s'.dmem =⋆ Cell16 (a.val s) (op.apply g.v (pair (s.regs.get64 hi) (s.regs.get64 lo))) ⋆ g.F) ∧
    pair (s'.regs.get64 .rdx) (s'.regs.get64 .rax) = g.v
  closed := by
    show _root_.Program.usedLabels _ ⊆ _
    intro x hx
    have hu : (fetch16Prog op a lo hi retry).usedLabels = [retry] := by cases op <;> rfl
    have hl : Kraken.Program.labels (fetch16Prog op a lo hi retry) = [retry] := by
      cases op <;> rfl
    rw [hu] at hx; rw [hl]; exact hx
  spec _ g s hs := fetch16_spec op a lo hi retry h (a.val s) g.v g.F s ⟨rfl, hs⟩

/-- The register conditions of 16-byte compare-exchange. -/
def Cas16Regs (a e : Addr) (res : Reg64) : Prop :=
  a.base ≠ .rax ∧ a.base ≠ .rdx ∧ e.base ≠ .rax ∧ e.base ≠ .rdx ∧ e.base ≠ res ∧ res ≠ .rax ∧
    res ≠ .rdx

instance (a e : Addr) (res : Reg64) : Decidable (Cas16Regs a e res) := by
  unfold Cas16Regs; infer_instance

/-- The ghost values of 16-byte compare-exchange: the object's value, the expected value and
the rest of memory. -/
structure Cas16G where
  cur : BitVec 128
  exp : BitVec 128
  F : Mem 64 → Prop

/-- 16-byte `atomic_compare_exchange_{strong,weak}`: the object at `a`, the expected value at
`e`, the desired value in `%rcx:%rbx`; `res`'s low byte gets the success flag and `%rdx:%rax`
the observed value. -/
def cas16V (a e : Addr) (res : Reg64) (done : Kraken.Label) (h : Cas16Regs a e res) :
    Verified Cas16G where
  prog := cas16Prog a e res done
  clobbers := cas16Clobbers res
  pre _ g s := isAligned 16 (a.val s) ∧
    (s.dmem =⋆ Cell16 (a.val s) g.cur ⋆ Slot16 (e.val s) g.exp ⋆ g.F)
  post _ g s s' := ∃ ok : Bool,
    CasResult16 (a.val s) (e.val s) g.cur g.exp (pair (s.regs.get64 .rcx) (s.regs.get64 .rbx))
      g.F ok s'.dmem ∧
    s'.regs.get64 res = mergeLow .W8 (s.regs.get64 res) (BitVec.ofNat 8 ok.toNat) ∧
    pair (s'.regs.get64 .rdx) (s'.regs.get64 .rax) = g.cur
  closed := by
    show _root_.Program.usedLabels _ ⊆ _
    intro x hx
    have hu : (cas16Prog a e res done).usedLabels = [done] := rfl
    have hl : Kraken.Program.labels (cas16Prog a e res done) = [done] := rfl
    rw [hu] at hx; rw [hl]; exact hx
  spec _ g s hs :=
    cas16_spec a e res done h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
      (a.val s) (e.val s) g.cur g.exp g.F s ⟨rfl, hs.1, rfl, hs.2⟩

/-- The opt-in for inline 16-byte atomics. Inline `lock cmpxchg16b` is correct only when every
access to the object, in every unit and library, uses a compatible atomic implementation
(hardware accesses atomic at 16 bytes with respect to it, not necessarily the same opcode).
The incompatible case is a software lock the inline code does not take: libatomic may implement
16-byte objects with a lock (GCC calls libatomic for every 16-byte access), and an inline access
racing with a lock-based one loses updates or tears. Without the opt-in the
16-byte blocks are rejected; use the libatomic call (`libCall`), the default. -/
def requireInline16 (what : String) (inline16 : Bool) : Except String Unit :=
  if inline16 then pure () else
    .error s!"{what} (16 bytes): inline lock cmpxchg16b is opt-in (inline16 := true), correct only when every access to the object uses a compatible atomic implementation (no software lock); the default is the libatomic call (libCall)"

/-- 16-byte load, inline (opt-in, `requireInline16`). The object must be in writable memory:
`lock cmpxchg16b` always writes. -/
def load16 (a : Addr) (inline16 : Bool := false) : Except String (Verified Cell16G) := do
  requireInline16 "atomic load" inline16
  checkAddr "atomic load (16 bytes)" a
  if h : a.base ≠ .rbx ∧ a.base ≠ .rcx then return load16V a h
  else .error "atomic load (16 bytes): the base register is %rbx or %rcx"

/-- 16-byte store and exchange (the same code), inline (opt-in, `requireInline16`). -/
def store16 (a : Addr) (retry : Kraken.Label) (inline16 : Bool := false) :
    Except String (Verified Cell16G) := do
  requireInline16 "atomic store" inline16
  checkAddr "atomic store (16 bytes)" a
  if h : a.base ≠ .rax ∧ a.base ≠ .rdx then return store16V a retry h
  else .error "atomic store (16 bytes): the base register is %rax or %rdx"

/-- 16-byte compare-exchange, inline (opt-in, `requireInline16`). -/
def compareExchange16 (a e : Addr) (res : Reg64) (done : Kraken.Label) (inline16 : Bool := false) :
    Except String (Verified Cas16G) := do
  requireInline16 "atomic compare_exchange" inline16
  checkAddr "atomic compare_exchange (16 bytes)" a
  if e.dispOk 8 then pure () else .error "atomic compare_exchange (16 bytes): the expected slot's displacement does not fit"
  if h : Cas16Regs a e res then return cas16V a e res done h
  else .error "atomic compare_exchange (16 bytes): %rax and %rdx must differ from the base registers and the result register, and the expected slot's base from the result register"

/-- 16-byte `atomic_fetch_op`, inline (opt-in, `requireInline16`), the operand in `%hi:%lo`. -/
def fetchOp16 (op : RmwOp) (a : Addr) (lo hi : Reg64) (retry : Kraken.Label)
    (inline16 : Bool := false) : Except String (Verified Cell16G) := do
  requireInline16 s!"atomic fetch_{op.name}" inline16
  checkAddr s!"atomic fetch_{op.name} (16 bytes)" a
  if h : Fetch16Regs a lo hi then return fetch16V op a lo hi retry h
  else .error s!"atomic fetch_{op.name} (16 bytes): the base and operand registers must not be %rax, %rbx, %rcx or %rdx"

end X86Asm.Atomic
