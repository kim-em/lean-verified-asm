/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Atomic.Code
public import X86Asm.Block.Spec
public import X86Asm.Step

/-!
# Atomics: the sequential contracts

**The semantics is sequential.** Kraken runs one thread; a `lock` prefix has no effect on its
semantics (a locked instruction means what the unlocked one does), `xchg`'s implicit lock is
not modelled either, and `mfence` is a no-op. So these contracts say what each block computes
when nothing else runs; that the C11 memory orders hold across threads (x86-TSO) is tested
(`tests/atomics`), not proved. See `docs/ASM-x86_64.md`, "Atomics".

For every width (1, 2, 4, 8 bytes), every register assignment the checked constructors accept
and every layout. The object is a `Cell w A v`: the `w` little-endian bytes of `v` at `A`,
separate from the rest of memory `F`.

* `load_spec`: `dst`'s low `w` bits get `v` (a `w`-bit register write, `mergeLow`); memory is
  unchanged.
* `store_spec` (`storeMov_spec`, `xchg_spec`): the object gets `src`'s low `w` bits; the
  `xchg` form (seq_cst) also leaves the old value in `src`.
* `xchg_spec` is also `atomic_exchange`.
* `rmw_spec`: `lock add/sub/and/or/xor %src, (a)`: the object gets `op v src`.
* `fetchAdd_spec`, `fetchSub_spec`: the object gets `v + src` (`v - src`), `src` the old value.
* `loop_spec`: the `cmpxchg` loop: the object gets `op v src`, `%rax` the old value. **Total
  correctness**: sequentially nothing changes the object between the load and the `cmpxchg`, so
  the first comparison succeeds and the loop body runs once; the proof steps that iteration (no
  loop invariant is needed).
* `cas_spec`: compare-exchange: `CasResult` (success: the object gets the desired value;
  failure: the expected slot gets the observed one), the success flag in the result register's
  low byte, the observed value in `%rax`.
* `fence_spec`: nothing changes.

Each also states its clobbers (`Clobbers.Agree`). The `…V` definitions package them as
`Verified` fragments, and `load`, `store`, `exchange`, `rmw`, `fetchOp`, `compareExchange` and
`fence` are the checked constructors.

The proofs step each instruction by hand (`step_at`, then the instruction's interpretation),
reading and writing the cell with `load_cell` and `store_cell`: `kstep` does not compute with
symbolic registers or widths.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Std.ExtHashMap

@[expose] public section

open VerifiedAsm
namespace X86Asm.Atomic

open Block (Addr get64_set64_self get64_set64_ne linear_at agree_gprs)
open Regs (set_low)

/-! ## Cells -/

/-- The `w`-byte object at `A` holds `v` (little-endian). -/
def Cell (w : Width) (A : BitVec 64) (v : BitVec w.bits) : Mem 64 → Prop :=
  Eq ((Int.toBytes w.bytes v.toInt).At A)

theorem Width.bits_eq (w : Width) : w.bits = 8 * w.bytes := by cases w <;> rfl

theorem cell_len (w : Width) (v : BitVec w.bits) :
    (Int.toBytes w.bytes v.toInt).length = w.bytes := Int.toBytes_length _ _

theorem cell_val (w : Width) (v : BitVec w.bits) :
    BitVec.ofInt w.bits (Int.ofBytes (Int.toBytes w.bytes v.toInt)) = v :=
  BitVec.ofInt_ofBytes_toBytes w.bits w.bytes (Width.bits_eq w) v

/-- The low `w` bits of a 64-bit register value. -/
abbrev low (w : Width) (x : BitVec 64) : BitVec w.bits := x.setWidth w.bits

theorem get_low (regs : Reg64s) (r : Reg64) (w : Width) :
    regs.get (.low r w) = low w (regs.get64 r) := Regs.get_low regs r w

/-- The operand `(a)` denotes `a.val s`. -/
theorem linear_op {L : Kraken.Labels} {R : SymbolResolver} (s : MachineData) (a : Addr)
    (p : Std.Rco Int64) :
    @MachineData.linear ⟨.W64⟩ s a.op.seg (@AddrExpr.interp L R ⟨.W64⟩ a.op s.regs p) = a.val s := by
  rw [linear_at s a 0 p]; simp

/-- The operand `(a)` with registers `regs`. -/
theorem linear_op' {L : Kraken.Labels} {R : SymbolResolver} (s : MachineData) (a : Addr)
    (regs : Reg64s) (p : Std.Rco Int64) :
    @MachineData.linear ⟨.W64⟩ s a.op.seg (@AddrExpr.interp L R ⟨.W64⟩ a.op regs p) =
      regs.get64 a.base + BitVec.ofInt 64 a.disp := by
  have := linear_op (L := L) (R := R) { s with regs := regs } a p
  exact this

/-- A load from a cell reads its value. -/
theorem load_cell {s : MachineData} {m : Mem 64} {A : BitVec 64} {w : Width} {v : BitVec w.bits}
    {F : Mem 64 → Prop} (hm : m =⋆ Cell w A v ⋆ F) (hs : s.dmem = m)
    (ret : w.type → MachineData → Effects) (post : MachineState → Prop) :
    (s.load A w ret).All post = (ret v s).All post := by
  subst hs
  rw [load_sep s A w ret _ F hm (cell_len w v), Kraken.Effects.All_require_read_access, cell_val]

/-- A store to a cell. -/
theorem store_cell {s : MachineData} {m : Mem 64} {A : BitVec 64} {w : Width} {v : BitVec w.bits}
    {F : Mem 64 → Prop} (hm : m =⋆ Cell w A v ⋆ F) (hs : s.dmem = m) (x : w.type)
    (ret : MachineData → Effects) (post : MachineState → Prop) :
    (s.store A x ret).All post =
      (ret { s with dmem := Mem.storeInt m A w.bytes x.toInt }).All post := by
  subst hs
  rw [store_sep s A w x ret _ F hm (cell_len w v), Kraken.Effects.All_require_write_access]

/-- After a store of `x`, the cell holds `x`. -/
theorem cell_store {m : Mem 64} {A : BitVec 64} {w : Width} {v : BitVec w.bits}
    {F : Mem 64 → Prop} (hm : m =⋆ Cell w A v ⋆ F) (x : BitVec w.bits) :
    Mem.storeInt m A w.bytes x.toInt =⋆ Cell w A x ⋆ F :=
  Mem.storeInt_sep _ _ _ _ _ ⟨hm, cell_len w v⟩ x.toInt

theorem not_mem_one {r x : Reg64} (h : r ∉ [x]) : r ≠ x := by simpa using h

/-- Interpret the instruction at hand, with the operand addresses resolved. -/
macro "interp" : tactic => `(tactic| simp only [Directive.interp, Instr.interp,
  Kraken.Effects.All, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
  MachineData.setReg, linear_op'])

/-! ## Load -/

theorem load_spec (w : Width) (a : Addr) (dst : Reg64) [WellFormedLayout (loadProg w a dst)]
    (A : BitVec 64) (v : BitVec w.bits) (F : Mem 64 → Prop) :
    FragmentSpec (loadProg w a dst)
      (fun s => a.val s = A ∧ (s.dmem =⋆ Cell w A v ⋆ F))
      (fun s s' => (s'.regs.get64 dst = mergeLow w (s.regs.get64 dst) v ∧ s'.dmem = s.dmem) ∧
        ({ gprs := [dst] } : Clobbers).Agree s s') := by
  rintro s ⟨hA, hm⟩
  simp only [Addr.val] at hA
  change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine step_at (k := 0)
    (d := .instr (.regular .W64 w (.mov (.reg (reg w dst)) (.regOrMem (.mem a.op))) false)) rfl ?_
  interp
  simp only [hA, load_cell hm]
  refine .done _ ⟨rfl, ⟨?_, rfl⟩, ?_⟩
  · rw [set_low, get64_set64_self]
  · exact agree_gprs (fun r hr => Block.get64_set_ne _ _ (not_mem_one hr)) rfl rfl rfl rfl rfl

/-! ## Store and exchange -/

theorem storeMov_spec (w : Width) (a : Addr) (src : Reg64) [WellFormedLayout [storeIns w a src]]
    (A : BitVec 64) (v : BitVec w.bits) (F : Mem 64 → Prop) :
    FragmentSpec [storeIns w a src]
      (fun s => a.val s = A ∧ (s.dmem =⋆ Cell w A v ⋆ F))
      (fun s s' => (s'.dmem =⋆ Cell w A (low w (s.regs.get64 src)) ⋆ F) ∧
        ({} : Clobbers).Agree s s') := by
  rintro s ⟨hA, hm⟩
  simp only [Addr.val] at hA
  change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine step_at (k := 0)
    (d := .instr (.regular .W64 w (.mov (.mem a.op) (.regOrMem (.reg (reg w src)))) false)) rfl ?_
  interp
  simp only [hA, store_cell hm]
  refine .done _ ⟨rfl, ?_, agree_gprs (fun _ _ => rfl) rfl rfl rfl rfl rfl⟩
  rw [← get_low]; exact cell_store hm _

theorem xchg_spec (w : Width) (a : Addr) (src : Reg64) [WellFormedLayout [xchgIns w a src]]
    (A : BitVec 64) (v : BitVec w.bits) (F : Mem 64 → Prop) :
    FragmentSpec [xchgIns w a src]
      (fun s => a.val s = A ∧ (s.dmem =⋆ Cell w A v ⋆ F))
      (fun s s' => ((s'.dmem =⋆ Cell w A (low w (s.regs.get64 src)) ⋆ F) ∧
          s'.regs.get64 src = mergeLow w (s.regs.get64 src) v) ∧
        ({ gprs := [src] } : Clobbers).Agree s s') := by
  rintro s ⟨hA, hm⟩
  simp only [Addr.val] at hA
  change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine step_at (k := 0) (d := .instr (.regular .W64 w (.xchg (.mem a.op) (reg w src)) false))
    rfl ?_
  interp
  simp only [hA, load_cell hm]
  simp only [store_cell hm, Kraken.Effects.All]
  refine .done _ ⟨rfl, ⟨?_, ?_⟩, ?_⟩
  · rw [← get_low]; exact cell_store hm _
  · rw [set_low, get64_set64_self]
  · exact agree_gprs (fun r hr => Block.get64_set_ne _ _ (not_mem_one hr)) rfl rfl rfl rfl rfl

/-! ## Read-modify-write -/

/-- What a locked read-modify-write without result clobbers: the flags. -/
def flagsClobbers : Clobbers := { flags := true }

theorem rmw_spec (w : Width) (op : RmwOp) (hop : hasLockedForm op = true) (a : Addr) (src : Reg64)
    [WellFormedLayout (rmwProg w op a src)] (A : BitVec 64) (v : BitVec w.bits)
    (F : Mem 64 → Prop) :
    FragmentSpec (rmwProg w op a src)
      (fun s => a.val s = A ∧ (s.dmem =⋆ Cell w A v ⋆ F))
      (fun s s' => (s'.dmem =⋆ Cell w A (op.apply v (low w (s.regs.get64 src))) ⋆ F) ∧
        flagsClobbers.Agree s s') := by
  rintro s ⟨hA, hm⟩
  simp only [Addr.val] at hA
  change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine step_at (k := 0)
    (d := .instr (.regular .W64 w (aluOp w op (.mem a.op) (.regOrMem (.reg (reg w src)))) true))
    rfl ?_
  cases op
  case nand => cases hop
  all_goals
    simp only [aluOp]
    interp
    simp only [hA, load_cell hm]
    try intro _
    simp only [store_cell hm]
    refine .done _ ⟨rfl, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl, fun h => Bool.noConfusion h,
      fun _ => rfl, rfl, rfl⟩⟩
    simp only [RmwOp.apply, ← get_low]
  · rw [BitVec.add_comm]; exact cell_store hm _
  all_goals exact cell_store hm _

/-- What `xadd` clobbers: the source register and the flags. -/
def xaddClobbers (src : Reg64) : Clobbers := { gprs := [src], flags := true }

theorem fetchAdd_spec (w : Width) (a : Addr) (src : Reg64) [WellFormedLayout (fetchAddProg w a src)]
    (A : BitVec 64) (v : BitVec w.bits) (F : Mem 64 → Prop) :
    FragmentSpec (fetchAddProg w a src)
      (fun s => a.val s = A ∧ (s.dmem =⋆ Cell w A v ⋆ F))
      (fun s s' => ((s'.dmem =⋆ Cell w A (v + low w (s.regs.get64 src)) ⋆ F) ∧
          s'.regs.get64 src = mergeLow w (s.regs.get64 src) v) ∧
        (xaddClobbers src).Agree s s') := by
  rintro s ⟨hA, hm⟩
  simp only [Addr.val] at hA
  change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine step_at (k := 0) (d := .instr (.regular .W64 w (.xadd (.mem a.op) (reg w src)) true))
    rfl ?_
  interp
  simp only [hA, load_cell hm]
  simp only [store_cell hm, Kraken.Effects.All]
  refine .done _ ⟨rfl, ⟨?_, ?_⟩, fun r hr => ?_, fun _ _ => rfl, fun h => Bool.noConfusion h,
    fun _ => rfl, rfl, rfl⟩
  · rw [BitVec.add_comm, ← get_low]; exact cell_store hm _
  · rw [set_low, get64_set64_self]
  · exact Block.get64_set_ne _ _ (by simpa [xaddClobbers] using hr)

theorem fetchSub_spec (w : Width) (a : Addr) (src : Reg64) (hsrc : src ≠ a.base)
    [WellFormedLayout (fetchSubProg w a src)]
    (A : BitVec 64) (v : BitVec w.bits) (F : Mem 64 → Prop) :
    FragmentSpec (fetchSubProg w a src)
      (fun s => a.val s = A ∧ (s.dmem =⋆ Cell w A v ⋆ F))
      (fun s s' => ((s'.dmem =⋆ Cell w A (v - low w (s.regs.get64 src)) ⋆ F) ∧
          s'.regs.get64 src = mergeLow w (s.regs.get64 src) v) ∧
        (xaddClobbers src).Agree s s') := by
  rintro s ⟨hA, hm⟩
  simp only [Addr.val] at hA
  change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine step_at (k := 0) (d := .instr (.regular .W64 w (.neg (.reg (reg w src))) false))
    rfl ?_
  interp
  refine step_at (k := 1) (d := .instr (.regular .W64 w (.xadd (.mem a.op) (reg w src)) true))
    rfl ?_
  interp
  simp only [Block.get64_set_ne _ _ hsrc.symm, hA, load_cell hm]
  simp only [store_cell hm, Kraken.Effects.All, Block.get_set_self]
  refine .done _ ⟨rfl, ⟨?_, ?_⟩, fun r hr => ?_, fun _ _ => rfl, fun h => Bool.noConfusion h,
    fun _ => rfl, rfl, rfl⟩
  · rw [BitVec.sub_eq_add_neg, BitVec.add_comm, ← get_low]; exact cell_store hm _
  · rw [set_low, get64_set64_self, set_low, get64_set64_self, Regs.mergeLow_mergeLow]
  · have hr' : r ≠ src := by simpa [xaddClobbers] using hr
    rw [set_low, get64_set64_ne _ _ hr', set_low, get64_set64_ne _ _ hr']


/-! ## The `cmpxchg` loop -/

theorem get_set_ne' (regs : Reg64s) {r x : Reg64} {w w' : Width} (v : BitVec w.bits) (h : r ≠ x) :
    (regs.set (.low x w) v).get (.low r w') = regs.get (.low r w') := by
  rw [get_low, get_low, Block.get64_set_ne _ _ h]

theorem beq_sub_zero {n : Nat} (x y : BitVec n) : (x - y == 0#n) = (x == y) := by
  by_cases h : x = y
  · simp [h]
  · have : x - y ≠ 0#n := fun h' => h (by rw [← BitVec.sub_add_cancel x y, h', BitVec.zero_add])
    rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr h]

theorem beq_sub_zero' {n : Nat} (x y : BitVec n) : (x - y == BitVec.zero n) = (x == y) :=
  beq_sub_zero x y

/-- What the `cmpxchg` loop clobbers: `%rax`, the scratch register, the flags. -/
def loopClobbers (tmp : Reg64) : Clobbers := { gprs := [acc, tmp], flags := true }

/-- **The `cmpxchg` loop** for `fetch_op` (and, or, xor, nand; add and sub too, though
`fetchAddProg`/`fetchSubProg` are shorter). Sequentially, memory does not change between the
load and the `cmpxchg`, so the first comparison succeeds and the loop runs once: this is total
correctness, by stepping that one iteration. `%rax`'s low `w` bits get the old value, the object
`op old src`. -/
theorem loop_spec (w : Width) (op : RmwOp) (a : Addr) (src tmp : Reg64) (retry : Kraken.Label)
    (hsa : src ≠ acc) (hst : src ≠ tmp) (hta : tmp ≠ acc) (hba : a.base ≠ acc)
    (hbt : a.base ≠ tmp) [WellFormedLayout (loopProg w op a src tmp retry)]
    (A : BitVec 64) (v : BitVec w.bits) (F : Mem 64 → Prop) :
    FragmentSpec (loopProg w op a src tmp retry)
      (fun s => a.val s = A ∧ (s.dmem =⋆ Cell w A v ⋆ F))
      (fun s s' => ((s'.dmem =⋆ Cell w A (op.apply v (low w (s.regs.get64 src))) ⋆ F) ∧
          s'.regs.get64 acc = mergeLow w (s.regs.get64 acc) v) ∧
        (loopClobbers tmp).Agree s s') := by
  rintro s ⟨hA, hm⟩
  simp only [Addr.val] at hA
  change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine step_at (k := 0)
    (d := .instr (.regular .W64 w (.mov (.reg (reg w acc)) (.regOrMem (.mem a.op))) false)) rfl ?_
  interp
  simp only [hA, load_cell hm]
  refine step_at (k := 1) (d := .label retry) rfl ?_
  simp only [Directive.interp, Kraken.Effects.All]
  refine step_at (k := 2)
    (d := .instr (.regular .W64 w (.mov (.reg (reg w tmp)) (.regOrMem (.reg (reg w acc)))) false))
    rfl ?_
  interp
  have hr : ∀ r, r ∉ (loopClobbers tmp).gprs → r ≠ acc ∧ r ≠ tmp := fun r h => by
    simpa [loopClobbers] using h
  cases op
  case add | sub | and | or | xor =>
    refine step_at (k := 3)
      (d := .instr (.regular .W64 w (aluOp w _ (.reg (reg w tmp)) (.regOrMem (.reg (reg w src))))
        false)) rfl ?_
    simp only [aluOp]
    interp
    simp only [Block.get_set_self, get_set_ne' _ _ hst, get_set_ne' _ _ hsa]
    try intro _
    refine step_at (k := 4) (d := .instr (.regular .W64 w (.cmpxchg (.mem a.op) (reg w tmp)) true))
      rfl ?_
    interp
    simp only [Block.get64_set_ne _ _ hba, Block.get64_set_ne _ _ hbt, hA, load_cell hm,
      get_set_ne' _ _ hta.symm, Block.get_set_self, beq_self_eq_true, ite_true]
    simp only [store_cell hm]
    refine step_at (k := 5) (d := .instr (.regular .W64 .W64 (.jcc .nz retry) false)) rfl ?_
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
      CondCode.interp, StatusFlags.from_result, BitVec.sub_self]
    refine .done _ ⟨rfl, ⟨?_, ?_⟩, fun r h => ?_, fun _ _ => rfl, fun h => Bool.noConfusion h,
      fun _ => rfl, rfl, rfl⟩
    · simp only [RmwOp.apply, get_low]
      first | exact cell_store hm _ | (rw [BitVec.add_comm]; exact cell_store hm _)
    · simp only [set_low, get64_set64_ne _ _ hta.symm, get64_set64_self]
    · obtain ⟨h1, h2⟩ := hr r h
      simp only [set_low, get64_set64_ne _ _ h1, get64_set64_ne _ _ h2]
  case nand =>
    refine step_at (k := 3)
      (d := .instr (.regular .W64 w (.and (.reg (reg w tmp)) (.regOrMem (.reg (reg w src))))
        false)) rfl ?_
    interp
    simp only [Block.get_set_self, get_set_ne' _ _ hst, get_set_ne' _ _ hsa]
    intro _
    refine step_at (k := 4) (d := .instr (.regular .W64 w (.not (.reg (reg w tmp))) false)) rfl ?_
    interp
    simp only [Block.get_set_self]
    refine step_at (k := 5) (d := .instr (.regular .W64 w (.cmpxchg (.mem a.op) (reg w tmp)) true))
      rfl ?_
    interp
    simp only [Block.get64_set_ne _ _ hba, Block.get64_set_ne _ _ hbt, hA, load_cell hm,
      get_set_ne' _ _ hta.symm, Block.get_set_self, beq_self_eq_true, ite_true]
    simp only [store_cell hm]
    refine step_at (k := 6) (d := .instr (.regular .W64 .W64 (.jcc .nz retry) false)) rfl ?_
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
      CondCode.interp, StatusFlags.from_result, BitVec.sub_self]
    refine .done _ ⟨rfl, ⟨?_, ?_⟩, fun r h => ?_, fun _ _ => rfl, fun h => Bool.noConfusion h,
      fun _ => rfl, rfl, rfl⟩
    · simp only [RmwOp.apply, get_low]
      exact cell_store hm _
    · simp only [set_low, get64_set64_ne _ _ hta.symm, get64_set64_self]
    · obtain ⟨h1, h2⟩ := hr r h
      simp only [set_low, get64_set64_ne _ _ h1, get64_set64_ne _ _ h2]


/-! ## Compare-exchange -/

/-- What compare-exchange clobbers: `%rax`, the result register, the flags. -/
def casClobbers (res : Reg64) : Clobbers := { gprs := [acc, res], flags := true }

/-- The outcome of compare-exchange on the object `cur` with the expected value `exp` and the
desired value `des`: on success (`exp = cur`) the object gets `des` and the expected slot is
unchanged; on failure the object is unchanged and the expected slot gets `cur`. `ok` is the
success flag the result register's low byte gets (1 or 0). -/
def CasResult (w : Width) (A E : BitVec 64) (cur exp des : BitVec w.bits) (F : Mem 64 → Prop)
    (ok : Bool) (m : Mem 64) : Prop :=
  if exp = cur then ok = true ∧ (m =⋆ Cell w A des ⋆ Cell w E exp ⋆ F)
  else ok = false ∧ (m =⋆ Cell w A cur ⋆ Cell w E cur ⋆ F)

/-- **Compare-exchange** (strong and weak: the same code). The object `cur` at `A = a.val`, the
expected value `exp` at `E = e.val` and the rest `F` are separate; `des`'s low `w` bits are the
desired value. Afterwards `CasResult` holds, `res`'s low byte is the success flag (bits 63:8
kept, a byte write), and `%rax`'s low `w` bits hold the value observed in the object. -/
theorem cas_spec (w : Width) (a e : Addr) (des res : Reg64) (done : Kraken.Label)
    (hda : des ≠ acc) (hra : res ≠ acc) (hba : a.base ≠ acc) (hea : e.base ≠ acc)
    (her : e.base ≠ res) [WellFormedLayout (casProg w a e des res done)]
    (A E : BitVec 64) (cur exp : BitVec w.bits) (F : Mem 64 → Prop) :
    FragmentSpec (casProg w a e des res done)
      (fun s => a.val s = A ∧ e.val s = E ∧ (s.dmem =⋆ Cell w A cur ⋆ Cell w E exp ⋆ F))
      (fun s s' => (∃ ok : Bool, CasResult w A E cur exp (low w (s.regs.get64 des)) F ok s'.dmem ∧
          s'.regs.get64 res = mergeLow .W8 (s.regs.get64 res) (BitVec.ofNat 8 ok.toNat) ∧
          s'.regs.get64 acc = mergeLow w (s.regs.get64 acc) cur) ∧
        (casClobbers res).Agree s s') := by
  rintro s ⟨hA, hE, hm⟩
  simp only [Addr.val] at hA hE
  change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  have hmE : s.dmem =⋆ Cell w E exp ⋆ (Cell w A cur ⋆ F) := by
    refine cast (congrFun ?_ _) hm; ac_rfl
  have hmA : s.dmem =⋆ Cell w A cur ⋆ (Cell w E exp ⋆ F) := by
    refine cast (congrFun ?_ _) hm; ac_rfl
  have hdone : @Kraken.Labels.label! (casProg w a e des res done).toExecutable.labels done =
      (casProg w a e des res done).toExecutable.addrOf 5 :=
    Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf
      (by simp [casProg, ins, loadIns, cmpxchgIns, storeIns, List.findIdx?_cons,
        Kraken.Directive.isLabel]))
  refine step_at (k := 0)
    (d := .instr (.regular .W64 w (.mov (.reg (reg w acc)) (.regOrMem (.mem e.op))) false)) rfl ?_
  interp
  simp only [hE, load_cell hmE]
  refine step_at (k := 1) (d := .instr (.regular .W64 w (.cmpxchg (.mem a.op) (reg w des)) true))
    rfl ?_
  interp
  simp only [Block.get64_set_ne _ _ hba, hA, load_cell hmA, Block.get_set_self,
    get_set_ne' _ _ hda]
  have hr : ∀ r, r ∉ (casClobbers res).gprs → r ≠ acc ∧ r ≠ res := fun r h => by
    simpa [casClobbers] using h
  by_cases hc : exp = cur
  · subst hc
    simp only [beq_self_eq_true, ite_true, store_cell hmA]
    refine step_at (k := 2)
      (d := .instr (.regular .W64 .W8 (.setcc .z (.reg (reg .W8 res))) false)) rfl ?_
    interp
    simp only [CondCode.interp, StatusFlags.from_result, BitVec.sub_self]
    refine step_at (k := 3) (d := .instr (.regular .W64 .W64 (.jcc .z done) false)) rfl ?_
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
      CondCode.interp]
    simp only [BitVec.zero, hdone]
    refine step_at (k := 5) (d := .label done) rfl ?_
    simp only [Directive.interp, Kraken.Effects.All]
    refine .done _ ⟨rfl, ⟨⟨true, ?_, ?_, ?_⟩, fun r h => ?_, fun _ _ => rfl,
      fun h => Bool.noConfusion h, fun _ => rfl, rfl, rfl⟩⟩
    · simp only [CasResult, ite_true, true_and]
      have := cell_store hmA (s.regs.get (reg w des))
      rw [← get_low]
      refine cast (congrFun ?_ _) this; ac_rfl
    · simp only [set_low, get64_set64_self, get64_set64_ne _ _ hra] <;> rfl
    · simp only [set_low, get64_set64_self, get64_set64_ne _ _ hra.symm]
    · obtain ⟨h1, h2⟩ := hr r h
      simp only [set_low, get64_set64_ne _ _ h1, get64_set64_ne _ _ h2]
  · have hne : (exp == cur) = false := beq_eq_false_iff_ne.mpr hc
    simp only [hne, Bool.false_eq_true, ite_false, store_cell hmA, Kraken.Effects.All]
    refine step_at (k := 2)
      (d := .instr (.regular .W64 .W8 (.setcc .z (.reg (reg .W8 res))) false)) rfl ?_
    interp
    simp only [CondCode.interp, StatusFlags.from_result, beq_sub_zero', hne]
    refine step_at (k := 3) (d := .instr (.regular .W64 .W64 (.jcc .z done) false)) rfl ?_
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
      CondCode.interp]
    simp only [BitVec.zero, Bool.false_eq_true, ite_false]
    have hm2 := cell_store hmA cur
    have hm3 : Mem.storeInt s.dmem A w.bytes cur.toInt =⋆ Cell w E exp ⋆ (Cell w A cur ⋆ F) := by
      refine cast (congrFun ?_ _) hm2; ac_rfl
    refine step_at (k := 4)
      (d := .instr (.regular .W64 w (.mov (.mem e.op) (.regOrMem (.reg (reg w acc)))) false)) rfl ?_
    interp
    simp only [Block.get64_set_ne _ _ hea, Block.get64_set_ne _ _ her, hE,
      get_set_ne' _ _ hra.symm, Block.get_set_self, store_cell hm3]
    refine step_at (k := 5) (d := .label done) rfl ?_
    simp only [Directive.interp, Kraken.Effects.All]
    refine .done _ ⟨rfl, ⟨⟨false, ?_, ?_, ?_⟩, fun r h => ?_, fun _ _ => rfl,
      fun h => Bool.noConfusion h, fun _ => rfl, rfl, rfl⟩⟩
    · simp only [CasResult, hc, ite_false, true_and]
      have := cell_store hm3 cur
      refine cast (congrFun ?_ _) this; ac_rfl
    · simp only [set_low, get64_set64_self, get64_set64_ne _ _ hra] <;> rfl
    · simp only [set_low, get64_set64_self, get64_set64_ne _ _ hra.symm, Regs.mergeLow_mergeLow]
    · obtain ⟨h1, h2⟩ := hr r h
      simp only [set_low, get64_set64_ne _ _ h1, get64_set64_ne _ _ h2]


/-! ## Fences and the dispatching store -/

theorem fence_spec (ord : Order) [l : WellFormedLayout (fenceProg ord)] :
    FragmentSpec (fenceProg ord) (fun _ => True) (fun s s' => s' = s ∧ ({} : Clobbers).Agree s s') := by
  by_cases h : ord = .seqCst
  · have hp : fenceProg ord = [ins .W64 .mfence] := by simp [fenceProg, h]
    revert l; rw [hp]; intro l s _
    change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
    rw [← Kraken.Executable.addrOf_zero]
    refine step_at (k := 0) (d := .instr (.regular .W64 .W64 .mfence false)) rfl ?_
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp]
    exact .done _ ⟨rfl, rfl, Clobbers.Agree.refl _ _⟩
  · have hp : fenceProg ord = [] := by simp [fenceProg, h]
    revert l; rw [hp]; intro l
    exact FragmentSpec.weaken (M := X86Asm.machine) (FragmentSpec.nil (M := X86Asm.machine) _) (fun _ h => h)
      fun s s' _ h => ⟨h, h ▸ Clobbers.Agree.refl _ _⟩

/-- What a store clobbers: nothing for a plain `mov`, the source register for `xchg` (it gets
the old value). -/
def storeClobbers (ord : Order) (src : Reg64) : Clobbers :=
  if plainStore ord then {} else { gprs := [src] }

theorem store_spec (w : Width) (ord : Order) (a : Addr) (src : Reg64)
    [l : WellFormedLayout (storeProg w ord a src)] (A : BitVec 64) (v : BitVec w.bits)
    (F : Mem 64 → Prop) :
    FragmentSpec (storeProg w ord a src)
      (fun s => a.val s = A ∧ (s.dmem =⋆ Cell w A v ⋆ F))
      (fun s s' => (s'.dmem =⋆ Cell w A (low w (s.regs.get64 src)) ⋆ F) ∧
        (storeClobbers ord src).Agree s s') := by
  unfold storeClobbers
  cases h : plainStore ord
  · have hp : storeProg w ord a src = [xchgIns w a src] := by simp [storeProg, h]
    revert l; rw [hp]; intro l
    exact FragmentSpec.weaken (M := X86Asm.machine) (xchg_spec w a src A v F) (fun _ h => h)
      fun _ _ _ ⟨⟨hm, _⟩, ha⟩ => ⟨hm, ha⟩
  · have hp : storeProg w ord a src = [storeIns w a src] := by simp [storeProg, h]
    revert l; rw [hp]; intro l
    exact storeMov_spec w a src A v F

/-! ## `Verified` fragments

The ghost values are the object's value and the rest of memory (`CellG`); the object is at the
address its operand denotes in the initial state. -/

/-- The ghost values of a block on one object: its value `v` and the rest of memory `F`. -/
structure CellG (w : Width) where
  v : BitVec w.bits
  F : Mem 64 → Prop

/-- The object at `a` holds `g.v`, separately from `g.F`. -/
def CellG.Holds {w : Width} (g : CellG w) (a : Addr) (s : MachineData) : Prop :=
  s.dmem =⋆ Cell w (a.val s) g.v ⋆ g.F

/-- The ghost values of compare-exchange: the object's value `cur`, the expected slot's value
`exp`, and the rest of memory `F`. -/
structure CasG (w : Width) where
  cur : BitVec w.bits
  exp : BitVec w.bits
  F : Mem 64 → Prop

theorem closed_nil {p : _root_.Program} (h : p.usedLabels = []) :
    p.usedLabels ⊆ Kraken.Program.labels p := by
  rw [h]; intro _ h; cases h

/-- `atomic_load` (every order). -/
def loadV (w : Width) (a : Addr) (dst : Reg64) : Verified (CellG w) where
  prog := loadProg w a dst
  clobbers := { gprs := [dst] }
  pre _ g s := g.Holds a s
  post _ g s s' := s'.regs.get64 dst = mergeLow w (s.regs.get64 dst) g.v ∧ s'.dmem = s.dmem
  closed := closed_nil rfl
  spec _ g s hs := load_spec w a dst (a.val s) g.v g.F s ⟨rfl, hs⟩

/-- `atomic_store` with order `ord`. -/
def storeV (w : Width) (ord : Order) (a : Addr) (src : Reg64) : Verified (CellG w) where
  prog := storeProg w ord a src
  clobbers := storeClobbers ord src
  pre _ g s := g.Holds a s
  post _ g s s' := s'.dmem =⋆ Cell w (a.val s) (low w (s.regs.get64 src)) ⋆ g.F
  closed := by unfold storeProg; split <;> exact closed_nil rfl
  spec _ g s hs := store_spec w ord a src (a.val s) g.v g.F s ⟨rfl, hs⟩

/-- `atomic_exchange`: `src` gets the old value. -/
def exchangeV (w : Width) (a : Addr) (src : Reg64) : Verified (CellG w) where
  prog := exchangeProg w a src
  clobbers := { gprs := [src] }
  pre _ g s := g.Holds a s
  post _ g s s' := (s'.dmem =⋆ Cell w (a.val s) (low w (s.regs.get64 src)) ⋆ g.F) ∧
    s'.regs.get64 src = mergeLow w (s.regs.get64 src) g.v
  closed := closed_nil rfl
  spec l g s hs := @xchg_spec w a src l (a.val s) g.v g.F s ⟨rfl, hs⟩

/-- A read-modify-write whose result is unused: `lock op %src, (a)`. -/
def rmwV (w : Width) (op : RmwOp) (hop : hasLockedForm op = true) (a : Addr) (src : Reg64) :
    Verified (CellG w) where
  prog := rmwProg w op a src
  clobbers := flagsClobbers
  pre _ g s := g.Holds a s
  post _ g s s' := s'.dmem =⋆ Cell w (a.val s) (op.apply g.v (low w (s.regs.get64 src))) ⋆ g.F
  closed := closed_nil (by cases op <;> rfl)
  spec _ g s hs := rmw_spec w op hop a src (a.val s) g.v g.F s ⟨rfl, hs⟩

/-- `atomic_fetch_add` by `lock xadd`: `src` gets the old value. -/
def fetchAddV (w : Width) (a : Addr) (src : Reg64) : Verified (CellG w) where
  prog := fetchAddProg w a src
  clobbers := xaddClobbers src
  pre _ g s := g.Holds a s
  post _ g s s' := (s'.dmem =⋆ Cell w (a.val s) (g.v + low w (s.regs.get64 src)) ⋆ g.F) ∧
    s'.regs.get64 src = mergeLow w (s.regs.get64 src) g.v
  closed := closed_nil rfl
  spec _ g s hs := fetchAdd_spec w a src (a.val s) g.v g.F s ⟨rfl, hs⟩

/-- `atomic_fetch_sub` by `neg` and `lock xadd`: `src` gets the old value. -/
def fetchSubV (w : Width) (a : Addr) (src : Reg64) (h : src ≠ a.base) : Verified (CellG w) where
  prog := fetchSubProg w a src
  clobbers := xaddClobbers src
  pre _ g s := g.Holds a s
  post _ g s s' := (s'.dmem =⋆ Cell w (a.val s) (g.v - low w (s.regs.get64 src)) ⋆ g.F) ∧
    s'.regs.get64 src = mergeLow w (s.regs.get64 src) g.v
  closed := closed_nil rfl
  spec _ g s hs := fetchSub_spec w a src h (a.val s) g.v g.F s ⟨rfl, hs⟩

/-- The register conditions of the `cmpxchg` loop. -/
def LoopRegs (a : Addr) (src tmp : Reg64) : Prop :=
  src ≠ acc ∧ src ≠ tmp ∧ tmp ≠ acc ∧ a.base ≠ acc ∧ a.base ≠ tmp

instance (a : Addr) (src tmp : Reg64) : Decidable (LoopRegs a src tmp) := by
  unfold LoopRegs; infer_instance

theorem usedLabels_loopProg (w : Width) (op : RmwOp) (a : Addr) (src tmp : Reg64)
    (retry : Kraken.Label) : (loopProg w op a src tmp retry).usedLabels = [retry] := by
  cases op <;> rfl

theorem labels_loopProg (w : Width) (op : RmwOp) (a : Addr) (src tmp : Reg64)
    (retry : Kraken.Label) : Kraken.Program.labels (loopProg w op a src tmp retry) = [retry] := by
  cases op <;> rfl

/-- `atomic_fetch_op` by the `cmpxchg` loop: `%rax` gets the old value. -/
def fetchOpV (w : Width) (op : RmwOp) (a : Addr) (src tmp : Reg64) (retry : Kraken.Label)
    (h : LoopRegs a src tmp) : Verified (CellG w) where
  prog := loopProg w op a src tmp retry
  clobbers := loopClobbers tmp
  pre _ g s := g.Holds a s
  post _ g s s' := (s'.dmem =⋆ Cell w (a.val s) (op.apply g.v (low w (s.regs.get64 src))) ⋆ g.F) ∧
    s'.regs.get64 acc = mergeLow w (s.regs.get64 acc) g.v
  closed := by
    show _root_.Program.usedLabels _ ⊆ _
    rw [usedLabels_loopProg, labels_loopProg]; exact List.Subset.refl _
  spec _ g s hs :=
    loop_spec w op a src tmp retry h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 (a.val s) g.v g.F s
      ⟨rfl, hs⟩

/-- The register conditions of compare-exchange. -/
def CasRegs (a e : Addr) (des res : Reg64) : Prop :=
  des ≠ acc ∧ res ≠ acc ∧ a.base ≠ acc ∧ e.base ≠ acc ∧ e.base ≠ res

instance (a e : Addr) (des res : Reg64) : Decidable (CasRegs a e des res) := by
  unfold CasRegs; infer_instance

/-- `atomic_compare_exchange_{strong,weak}`: the object at `a`, the expected slot at `e`, the
desired value in `des`; `res`'s low byte gets the success flag and `%rax` the observed value. -/
def casV (w : Width) (a e : Addr) (des res : Reg64) (done : Kraken.Label)
    (h : CasRegs a e des res) : Verified (CasG w) where
  prog := casProg w a e des res done
  clobbers := casClobbers res
  pre _ g s := s.dmem =⋆ Cell w (a.val s) g.cur ⋆ Cell w (e.val s) g.exp ⋆ g.F
  post _ g s s' := ∃ ok : Bool,
    CasResult w (a.val s) (e.val s) g.cur g.exp (low w (s.regs.get64 des)) g.F ok s'.dmem ∧
    s'.regs.get64 res = mergeLow .W8 (s.regs.get64 res) (BitVec.ofNat 8 ok.toNat) ∧
    s'.regs.get64 acc = mergeLow w (s.regs.get64 acc) g.cur
  closed := by
    show _root_.Program.usedLabels _ ⊆ _
    intro x hx
    have hu : (casProg w a e des res done).usedLabels = [done] := rfl
    have hl : Kraken.Program.labels (casProg w a e des res done) = [done] := rfl
    rw [hu] at hx; rw [hl]; exact hx
  spec _ g s hs :=
    cas_spec w a e des res done h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 (a.val s) (e.val s) g.cur
      g.exp g.F s ⟨rfl, rfl, hs⟩

/-- `atomic_thread_fence` (and `atomic_signal_fence` with `relaxed`, which is nothing). -/
def fenceV (ord : Order) : Verified Unit where
  prog := fenceProg ord
  clobbers := {}
  pre _ _ _ := True
  post _ _ s s' := s' = s
  closed := by unfold fenceProg; split <;> exact closed_nil rfl
  spec _ _ := fence_spec ord


/-! ## Checked constructors

They reject operands the code cannot use (a displacement outside the signed 32-bit field, a
register that aliases one the code writes before reading the other); the `…V` constructors take
the conditions as proofs. -/

/-- The operand's displacement fits the instruction. -/
def checkAddr (what : String) (a : Addr) : Except String Unit :=
  if a.dispOk 0 then .ok () else .error s!"{what}: displacement {a.disp} does not fit 32 bits"

def load (w : Width) (a : Addr) (dst : Reg64) : Except String (Verified (CellG w)) := do
  checkAddr "atomic load" a; return loadV w a dst

/-- A store; rejected for an order C11 does not allow for stores (`Order.storeOk`). -/
def store (w : Width) (ord : Order) (a : Addr) (src : Reg64) :
    Except String (Verified (CellG w)) := do
  unless ord.storeOk do .error s!"atomic store: memory order {ord.name} is not allowed for a store"
  checkAddr "atomic store" a; return storeV w ord a src

def exchange (w : Width) (a : Addr) (src : Reg64) : Except String (Verified (CellG w)) := do
  checkAddr "atomic exchange" a; return exchangeV w a src

/-- A read-modify-write whose result is unused: the locked instruction, or for nand (which has
none) the `cmpxchg` loop, with `tmp` as its scratch register. -/
def rmw (w : Width) (op : RmwOp) (a : Addr) (src tmp : Reg64) (retry : Kraken.Label) :
    Except String (Verified (CellG w)) := do
  checkAddr "atomic rmw" a
  if h : hasLockedForm op = true then return rmwV w op h a src
  else if h : LoopRegs a src tmp then
    return (fetchOpV w op a src tmp retry h).weaken (fun _ g s => g.Holds a s)
      (fun _ g s s' => s'.dmem =⋆ Cell w (a.val s) (op.apply g.v (low w (s.regs.get64 src))) ⋆ g.F)
      (loopClobbers tmp) (fun _ _ _ h => h) (fun _ _ _ _ _ h => h.1)
      ⟨fun _ h => h, fun _ h => h, fun h => h, fun h => h⟩
  else .error "atomic rmw: the loop needs src, tmp, %rax and the base register distinct (src may be the base)"

/-- `atomic_fetch_op`: `lock xadd` for add and sub (the old value in `src`), the `cmpxchg` loop
for the others (the old value in `%rax`, `tmp` the scratch register). -/
def fetchOp (w : Width) (op : RmwOp) (a : Addr) (src tmp : Reg64) (retry : Kraken.Label) :
    Except String (Verified (CellG w)) := do
  checkAddr "atomic fetch_op" a
  match op with
  | .add => return fetchAddV w a src
  | .sub =>
    if h : src ≠ a.base then return fetchSubV w a src h
    else .error "atomic fetch_sub: the source register is the base register"
  | op =>
    if h : LoopRegs a src tmp then return fetchOpV w op a src tmp retry h
    else .error "atomic fetch_op: the loop needs src, tmp, %rax and the base register distinct (src may be the base)"

def compareExchange (w : Width) (a e : Addr) (des res : Reg64) (done : Kraken.Label) :
    Except String (Verified (CasG w)) := do
  checkAddr "atomic compare_exchange" a
  checkAddr "atomic compare_exchange (expected)" e
  if h : CasRegs a e des res then return casV w a e des res done h
  else .error "atomic compare_exchange: %rax must differ from the desired, result and base registers, and the expected slot's base from the result register"

def fence (ord : Order) : Verified Unit := fenceV ord

end X86Asm.Atomic
