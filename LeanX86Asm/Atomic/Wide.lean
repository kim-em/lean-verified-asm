/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Atomic.Spec

/-!
# Atomics: 16 bytes with `cmpxchg16b`

The C11 atomic operations on a 16-byte object at `A = a.val`, 16-byte aligned, for targets with
the `cx16` feature (`Feature.cx16`; `Program.check` rejects `cmpxchg16b` without it). Every
block is built on `lock cmpxchg16b (a)` (SDM Vol. 2A, `CMPXCHG8B/CMPXCHG16B`), which compares
`%rdx:%rax` with the object, stores `%rcx:%rbx` on a match and otherwise loads the object into
`%rdx:%rax`; it faults (`#GP`) on an address that is not 16-byte aligned, and writes the object
either way.

| operation                       | code                                                          |
|---------------------------------|---------------------------------------------------------------|
| load (every order)              | `mov %rax, %rbx; mov %rdx, %rcx; lock cmpxchg16b (a)`         |
| store, exchange (every order)   | `retry: lock cmpxchg16b (a); jnz retry` (desired `%rcx:%rbx`) |
| compare_exchange (strong, weak) | `cas16Prog`                                                   |

Values are `BitVec 128` with the high half in `%rdx` (`%rcx`) and the low half in `%rax`
(`%rbx`): `pair hi lo = hi ++ lo`. The load writes the object (with its own value), so it needs
writable memory: a 16-byte atomic load of read-only memory must call libatomic
(`LeanX86Asm.Atomic.Lib`). The semantics is sequential, as for the narrower blocks: in it the
store loop runs at most twice (the first `cmpxchg16b` fails only by loading the current value,
which the second one then matches), and its contract is total correctness on that basis; under
concurrency it can retry any number of times. -/

@[expose] public section

open Kraken (WellFormedLayout)
open Kraken.X64

namespace LeanX86Asm.Atomic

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
    intro x hx
    have hu : (store16Prog a retry).usedLabels = [retry] := rfl
    have hl : Kraken.Program.labels (store16Prog a retry) = [retry] := rfl
    rw [hu] at hx; rw [hl]; exact hx
  spec _ g s hs := store16_spec a retry h.1 h.2 (a.val s) g.v g.F s ⟨rfl, hs⟩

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
    intro x hx
    have hu : (cas16Prog a e res done).usedLabels = [done] := rfl
    have hl : Kraken.Program.labels (cas16Prog a e res done) = [done] := rfl
    rw [hu] at hx; rw [hl]; exact hx
  spec _ g s hs :=
    cas16_spec a e res done h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
      (a.val s) (e.val s) g.cur g.exp g.F s ⟨rfl, hs.1, rfl, hs.2⟩

def load16 (a : Addr) : Except String (Verified Cell16G) := do
  checkAddr "atomic load (16 bytes)" a
  if h : a.base ≠ .rbx ∧ a.base ≠ .rcx then return load16V a h
  else .error "atomic load (16 bytes): the base register is %rbx or %rcx"

/-- 16-byte store and exchange (the same code). -/
def store16 (a : Addr) (retry : Kraken.Label) : Except String (Verified Cell16G) := do
  checkAddr "atomic store (16 bytes)" a
  if h : a.base ≠ .rax ∧ a.base ≠ .rdx then return store16V a retry h
  else .error "atomic store (16 bytes): the base register is %rax or %rdx"

def compareExchange16 (a e : Addr) (res : Reg64) (done : Kraken.Label) :
    Except String (Verified Cas16G) := do
  checkAddr "atomic compare_exchange (16 bytes)" a
  if e.dispOk 8 then pure () else .error "atomic compare_exchange (16 bytes): the expected slot's displacement does not fit"
  if h : Cas16Regs a e res then return cas16V a e res done h
  else .error "atomic compare_exchange (16 bytes): %rax and %rdx must differ from the base registers and the result register, and the expected slot's base from the result register"

end LeanX86Asm.Atomic
