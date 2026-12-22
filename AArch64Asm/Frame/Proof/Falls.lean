/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.Step
public import AArch64Asm.Effect

/-!
# The frame code falls through

Milestone 20, step 20.14b: every instruction of the epilogue (without `ret`) continues only to
the next instruction, whatever the state (`fallsB`, `leave_falls`), and so does every step's code
but the probe loop's (`stepProg_falls`; milestone 21, step 21.3: the loop's `cbnz` branches back,
so a looping prologue does not fall through, and its states come from its executed-step chain,
`enter_states`). So a raw run of fall-through code, placed in a unit, is at the `k`-th address
after `k` transitions (`Reach.falls`), and visits each of its addresses once.
`ReturnsOnce.of_frame` uses it to exclude a return to the epilogue's first instruction, a
recursive call's continuation in `bl f` followed by an epilogue, after the epilogue's first
state.

* `Nexts P t`: every resolution of `t` that reaches a next state reaches one satisfying `P`
  (rejections are allowed). It is closed under the effect constructors and under the semantics'
  continuation-passing helpers (`Nexts.load`, `Nexts.store`, `Nexts.checkSPAlignment`).
* `fallsB d`: `d` is one of the instructions the frame code emits (`add`, `sub`, `and`, `movz`,
  `movk`, `ldp`, `stp`, `ldr`, `str` at an address), each of whose trees continues only through
  `next` (`Nexts.interp_of_fallsB`).
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

/-! ## Next states of an effect tree -/

/-- **Every next state of `t` satisfies `P`**: each resolution of `t` that does not reject ends
in a state satisfying `P`. -/
def Nexts (P : MachineState → Prop) (t : Effects) : Prop :=
  ∀ ls st, ResolvesTo t ls (.next st) → P st

namespace Nexts

variable {P : MachineState → Prop}

theorem done {st : MachineState} (h : P st) : Nexts P (.done st) := fun _ _ hr => by
  obtain ⟨-, he⟩ := hr.done_inv
  cases he
  exact h

theorem reject {t : Effects} (h : IsReject t) : Nexts P t := fun _ _ hr => by
  cases t <;> simp only [IsReject] at h <;> cases hr

theorem undefined {α : Type} [Kraken.NondetSupportingType α] {k : α → Effects}
    (h : ∀ v, Nexts P (k v)) : Nexts P (.undefined k) := fun ls st hr => by
  cases hr with
  | undefined v hr => exact h v ls st hr

theorem read {span} {k : Unit → Effects} (h : Nexts P (k ())) :
    Nexts P (.require_read_access span k) := fun ls st hr => by
  cases hr with
  | read hr => exact h ls st hr

theorem write {span} {k : Unit → Effects} (h : Nexts P (k ())) :
    Nexts P (.require_write_access span k) := fun ls st hr => by
  cases hr with
  | write hr => exact h ls st hr

theorem exec {span} {k : Unit → Effects} (h : Nexts P (k ())) :
    Nexts P (.require_exec_access span k) := fun ls st hr => by
  cases hr with
  | exec hr => exact h ls st hr

theorem access {acc : Std.Rco Kraken.AddressBound → (Unit → Effects) → Effects}
    (hacc : ∀ span k, Nexts P (k ()) → Nexts P (acc span k)) {addr : BitVec 64} {n : UInt64}
    {k : Unit → Effects} (h : Nexts P (k ())) : Nexts P (Kraken.require_access acc addr n k) := by
  unfold Kraken.require_access
  dsimp only
  split
  · exact hacc _ _ h
  · exact hacc _ _ (hacc _ _ h)

theorem readBytes {s : MachineData} {k : List UInt8 → Effects} (h : ∀ bs, Nexts P (k bs)) :
    ∀ (n : Nat) (addr : BitVec 64), Nexts P (s.readBytes addr n k) := by
  intro n
  induction n generalizing k with
  | zero => intro _; exact h []
  | succ n ih =>
    intro addr
    unfold MachineData.readBytes
    split
    · exact ih (fun bs => h _) _
    · exact undefined fun _ => ih (fun bs => h _) _

theorem deviceView {s : MachineData} {k : DataMem → Effects} (h : ∀ m, Nexts P (k m)) :
    Nexts P (s.deviceView k) := by
  unfold MachineData.deviceView
  split
  · exact h _
  · exact undefined fun _ => h _

theorem load {s : MachineData} {addr : BitVec 64} {w : MemWidth}
    {ret : w.type → MachineData → Effects} (h : ∀ v s', Nexts P (ret v s')) :
    Nexts P (s.load addr w ret) := by
  unfold MachineData.load
  refine access (fun _ _ h => read h) ?_
  split
  · exact h _ _
  · split
    · exact readBytes (fun _ => h _ _) _ _
    · exact deviceView fun _ => reject (by simp [IsReject])

theorem store {s : MachineData} {addr : BitVec 64} {w : MemWidth} {v : w.type}
    {ret : MachineData → Effects} (h : ∀ s', Nexts P (ret s')) :
    Nexts P (s.store addr v ret) := by
  unfold MachineData.store
  refine access (fun _ _ h => write h) ?_
  split
  · exact h _
  · split
    · exact h _
    · exact deviceView fun _ => reject (by simp [IsReject])

theorem checkSPAlignment {mem : AddrExpr} {s : MachineData} {ok : Unit → Effects}
    (h : Nexts P (ok ())) : Nexts P (mem.checkSPAlignment s ok) := by
  unfold AddrExpr.checkSPAlignment
  split
  · split
    · exact reject (by simp [IsReject])
    · exact h
  · exact h

theorem interpLoad [Kraken.Labels] [SymbolResolver] {w : MemWidth} {mem : AddrExpr}
    {s : MachineData} {q : Std.Rco Int64} {ret : w.type → MachineData → Effects}
    (h : ∀ v s', Nexts P (ret v s')) : Nexts P (mem.interpLoad s q ret) := by
  unfold AddrExpr.interpLoad
  refine checkSPAlignment ?_
  generalize mem.eval s q = e
  obtain ⟨addr, s'⟩ := e
  exact load h

theorem interpStore [Kraken.Labels] [SymbolResolver] {w : MemWidth} {mem : AddrExpr}
    {s : MachineData} {q : Std.Rco Int64} {v : w.type} {ret : MachineData → Effects}
    (h : ∀ s', Nexts P (ret s')) : Nexts P (mem.interpStore s q v ret) := by
  unfold AddrExpr.interpStore
  refine checkSPAlignment ?_
  generalize mem.eval s q = e
  obtain ⟨addr, s'⟩ := e
  exact store h

end Nexts

/-! ## The instructions that fall through -/

/-- The operations of the frame code, each of which continues only through `next`. -/
def fallsOp {w : RegWidth} : Operation w → Bool
  | .ADD_e .. | .SUB_e .. | .AND_i .. | .MOVZ .. | .MOVK .. => true
  | .LDP .. | .STP .. | .STR .. => true
  | .LDR _ (.addr _) => true
  | _ => false

/-- A directive that falls through: an instruction whose operation is `fallsOp`. -/
def fallsB : Directive → Bool
  | .instr i => fallsOp i.operation
  | _ => false

/-- **A directive that falls through continues only through `next`.** -/
theorem Nexts.interp_of_fallsB [Kraken.Labels] [SymbolResolver] {P : MachineState → Prop}
    {d : Directive} (hd : fallsB d = true) {s : MachineData} {q : Std.Rco Int64}
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    (h : ∀ s', Nexts P (next s')) : Nexts P (Directive.interp d s q next jmp) := by
  cases d with
  | instr i =>
    obtain ⟨w, op⟩ := i
    simp only [Directive.interp, Instr.interp]
    refine Nexts.exec ?_
    cases op <;> simp only [fallsB, fallsOp, Bool.false_eq_true] at hd <;>
      simp only [Operation.interp, MachineData.setRegOrSp, MachineData.setRegOrZr]
    case LDR =>
      rename_i src _
      cases src with
      | addr a => exact Nexts.interpLoad fun _ _ => h _
      | lit l => simp at hd
    case STR => exact Nexts.interpStore fun _ => h _
    case LDP => exact Nexts.checkSPAlignment (Nexts.load fun _ _ => Nexts.load fun _ _ => h _)
    case STP =>
      refine Nexts.checkSPAlignment ?_
      exact Nexts.store fun _ => Nexts.store fun _ => h _
    all_goals exact h _
  | _ => simp [fallsB] at hd

/-! ## The frame code is made of them -/

section
variable {a b : XReg} {n off : Nat} {i : Int} {hi : Bool} {idx : Option Index}
  {d src : RegOrSp .W64}

@[simp] theorem fallsB_stpSp : fallsB (stpSp a b i idx) = true := rfl
@[simp] theorem fallsB_ldpSp : fallsB (ldpSp a b i idx) = true := rfl
@[simp] theorem fallsB_strSp : fallsB (strSp a off) = true := rfl
@[simp] theorem fallsB_ldrSp : fallsB (ldrSp a off) = true := rfl
@[simp] theorem fallsB_subImm : fallsB (subImm d src n hi) = true := rfl
@[simp] theorem fallsB_addImm : fallsB (addImm d src n hi) = true := rfl
end

theorem movInto_falls (r : XReg) (n : Nat) : (movInto r n).all fallsB = true := by
  unfold movInto
  split
  · rfl
  · simp only [List.all_cons, List.all_map, Bool.and_eq_true]
    exact ⟨rfl, List.all_eq_true.mpr fun _ _ => rfl⟩

theorem subSp_falls (a : Adjust) : (subSp a).all fallsB = true := by
  cases a <;> simp only [subSp, List.all_cons, List.all_nil, List.all_append, movInto_falls,
    fallsB_subImm, Bool.true_and, Bool.and_true]
  · split <;> rfl
  · rfl

theorem addSp_falls (a : Adjust) : (addSp a).all fallsB = true := by
  cases a <;> simp only [addSp, List.all_cons, List.all_nil, List.all_append, movInto_falls,
    fallsB_addImm, Bool.true_and, Bool.and_true]
  · split <;> rfl
  · rfl

/-- A step's code falls through, but for the probe loop's (its `cbnz` branches back). -/
theorem stepProg_falls (lbl : Kraken.Label) {st : Step} (hl : st.isLoop = false) :
    (stepProg lbl st).all fallsB = true := by
  cases st with
  | probeLoop q => simp [Step.isLoop] at hl
  | probe => rfl
  | pushRecord n => rfl
  | popRecord n => rfl
  | down n => exact subSp_falls _
  | up n => exact addSp_falls _
  | setFp => rfl
  | fromFp => rfl
  | realign a k =>
    simp only [stepProg, realignProg, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true]
    refine Bool.and_eq_true_iff.mpr ⟨?_, rfl⟩
    cases a <;> simp only [List.all_cons, List.all_nil, List.all_append, movInto_falls,
      fallsB_subImm, Bool.true_and, Bool.and_true]
    · split <;> rfl
    · rfl

theorem storesProg_falls (depth : Nat) :
    ∀ (regs : List (XReg × Nat × List CfiDirective)), (storesProg depth regs).prog.all fallsB
  | [] => rfl
  | [y] => by simp [storesProg_one]
  | y :: z :: rest => by
    rw [storesProg_cons₂, List.all_cons, storesProg_falls depth rest]
    rfl

theorem reloadsProg_falls (depth : Nat) :
    ∀ (regs : List (XReg × Nat × List CfiDirective)), (reloadsProg depth regs).prog.all fallsB
  | [] => rfl
  | [y] => by simp [reloadsProg_one]
  | y :: z :: rest => by
    rw [reloadsProg_cons₂, List.all_append, reloadsProg_falls depth rest]
    rfl

theorem flatMap_stepProg_falls (lbl : Kraken.Label) {l : List Step}
    (hl : ∀ st ∈ l, st.isLoop = false) : (l.flatMap (stepProg lbl)).all fallsB = true := by
  simp only [List.all_flatMap, List.all_eq_true]
  exact fun st h => List.all_eq_true.mp (stepProg_falls lbl (hl st h))

theorem Geometry.leaveProg_falls (g : Geometry) (hl : ∀ st ∈ g.epilogue, st.isLoop = false) :
    g.leaveProg.all fallsB = true := by
  rcases List.eq_nil_or_concat g.epilogue with h | ⟨init, last, h⟩
  · rw [g.leaveProg_eq_nil h]; exact reloadsProg_falls _ _
  · rw [List.concat_eq_append] at h
    rw [h] at hl
    rw [g.leaveProg_eq_snoc h]
    have hi := flatMap_stepProg_falls defaultProbeLabel (l := init) fun st h => hl st (by simp [h])
    simp only [List.all_append, stepProg_falls _ (hl last (by simp)), hi, Geometry.reloadProg]
    rw [reloadsProg_falls]; rfl

/-- **The epilogue (without `ret`) falls through.** -/
theorem leave_falls (c : CheckedFrameConfig) : (leave c).prog.all fallsB = true :=
  (geometry c.cfg).leaveProg_falls (geometry_epilogue_noLoop c)

/-! ## Runs of fall-through code -/

/-- **A later address of a unit is another one**: past a directive of positive size, an address
of `W` is not that directive's. -/
theorem addrOf_ne_of_pos {W : Code} [l : WellFormedLayout W] {i n : Nat} {d : Directive}
    (hd : W[i]? = some d) (hpos : 0 < l.size i) (hn : 0 < n) :
    W.toExecutable.addrOf (i + n) ≠ W.toExecutable.addrOf i := fun h => by
  have hs : W.toExecutable.sizeBefore (i + n) = W.toExecutable.sizeBefore i :=
    Kraken.Program.sizeBefore_eq_of_addrOf_eq W h
  have hc : W.toExecutable.program[i]? = some {directive := d, size := l.size i} := by
    simp [Kraken.Layout.apply_getElem?, hd]
  have h1 := W.toExecutable.sizeBefore_succ hc
  have h2 := W.toExecutable.sizeBefore_mono (show i + 1 ≤ i + n by omega)
  simp only at h1
  omega

/-- An instruction has positive size. -/
theorem size_pos_of_instr {W : Code} [l : WellFormedLayout W] {i : Nat} {ins}
    (hd : W[i]? = some (.instr ins)) : 0 < l.size i := by
  simp only [Kraken.Layout.size, hd]
  exact l.instrSize_pos i

theorem size_pos_of_fallsB {W : Code} [l : WellFormedLayout W] {i : Nat} {d : Directive}
    (hd : W[i]? = some d) (hf : fallsB d = true) : 0 < l.size i := by
  cases d with
  | instr ins => exact size_pos_of_instr hd
  | _ => simp [fallsB] at hf

/-- **A raw run of fall-through code is at its `n`-th address after `n` transitions**: with code
`p` that falls through (`fallsB`) at index `i` of `W`, linked against any resolver, every raw
prefix from `p`'s first address, for a stop that holds at `p`'s end, has at most `|p|`
transitions, and its last state is at the address that many directives on. -/
theorem Reach.falls {W : Code} [WellFormedLayout W] (R : SymbolResolver) {p : Code}
    (hp : p.all fallsB = true) {i : Nat} (hW : ∀ k < p.length, W[i + k]? = p[k]?)
    {stop : MachineState → Prop}
    (hstop : ∀ st : MachineState, st.pc = W.toExecutable.addrOf (i + p.length) → stop st)
    {x : MachineState} (hx : x.pc = W.toExecutable.addrOf i) {tr u}
    (h : Reach machine (Executable.withResolver W.toExecutable R) stop x tr u) :
    tr.length ≤ p.length ∧ u.pc = W.toExecutable.addrOf (i + tr.length) := by
  induction h with
  | refl => exact ⟨Nat.zero_le _, hx⟩
  | @step tr st st' ls _ hns hres ih =>
    obtain ⟨hle, hpc⟩ := ih
    have hlt : tr.length < p.length := by
      rcases Nat.lt_or_eq_of_le hle with h | h
      · exact h
      · exact absurd (hstop st (h ▸ hpc)) hns
    obtain ⟨d, hd⟩ : ∃ d, p[tr.length]? = some d :=
      ⟨_, List.getElem?_eq_getElem hlt⟩
    have hf : fallsB d = true :=
      List.all_eq_true.mp hp d (List.mem_of_getElem? hd)
    have hWd : W[i + tr.length]? = some d := (hW _ hlt).trans hd
    have hst : st = ⟨st.data, W.toExecutable.addrOf (i + tr.length)⟩ := by
      rw [← hpc]
    rw [hst] at hres
    have he := effOf_at_withResolver R hWd (size_pos_of_fallsB hWd hf) st.data
    change ResolvesTo (effOf _ _) ls _ at hres
    rw [he] at hres
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    have := @Nexts.interp_of_fallsB W.toExecutable.labels R
      (fun st => st.pc = W.toExecutable.addrOf (i + tr.length + 1)) d hf st.data _
      (fun s' => .done ⟨s', W.toExecutable.addrOf (i + tr.length + 1)⟩) _
      (fun _ => Nexts.done rfl) ls st' hres
    simpa [Nat.add_assoc] using this

end AArch64Asm.Frame
