/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Step
public import X86Asm.Guarded

/-!
# Builtins: the contracts

For any registers and every operand width (16, 32, 64 bits), proved for every layout:

* `bswap_spec`: `bswapProg w r` puts `byteSwap w` of the low `w` bits of `r` into them;
  bits 63:16 are unchanged at 16 bits, cleared at 32 (a 32-bit write). Only the 16-bit form
  (`rolw $8`) changes flags (CF and OF).
* `clzLzcnt_spec`, `clzBsr_spec`: `dst` gets `BitVec.clz` of the low `w` bits of `src`, which
  is `w` when they are zero (`BitVec.clz_def`).
* `ctzTzcnt_spec`, `ctzBsf_spec`: `dst` gets `BitVec.ctz` (also `w` at zero, `BitVec.ctz_zero`).
* `step_ud2`, `ud2_stuck`, `eventually_of_ud2`, `trap_no_fallthrough`: the step at a `ud2` is
  the `#UD` fault (`.invalid_opcode`), so it has no successor state in Kraken's step relation, a
  run that reaches it ends there, and the `trap` fragment satisfies no fall-through contract
  with a satisfiable precondition.
* `Terminal G`: a fragment that does not fall through but ends at a `ud2` (`AtUd2`), with
  `Builtin.trapTerminal`, `Verified.seqTerminal` (a `Verified` fragment, then a terminal one) and
  `Terminal.run_in` (a terminal fragment anywhere inside a larger program, e.g. the failing arm
  of a bounds check, runs to the `#UD` fault there: `AtUd2.faults`).

In every case `dst` is written as a `w`-bit register (`mergeLow`), the registers and flags not in
the clobbers are unchanged (`Clobbers.Agree`), and memory is unchanged. The `Verified` fragments
(`bswapVerified`, `clzVerified`, `ctzVerified`, …) package these with their clobbers.

The baseline forms take a scratch register `tmp ≠ dst`; `src` may be `dst` or `tmp` (it is read
first). They do not depend on what `bsr`/`bsf` leave in `dst` when the source is zero (Kraken:
unchanged; the SDM: undefined) at 32 and 64 bits, since `cmovz` then overwrites all of it; at 16
bits `cmovz` writes only bits 15:0, and the proof uses Kraken's "unchanged" for bits 63:16.
-/

open Kraken (WellFormedLayout)

@[expose] public section

open VerifiedAsm
namespace X86Asm.Builtin

open Regs

/-! ## Arithmetic -/

/-- With `bsr`'s index `w - 1 - clz x` of a nonzero `x`, `xor`ing with `w - 1` gives `clz x`
(`w - 1` is all ones below `log₂ w`). -/
theorem xor_bsr (w : OpWidth) (x : BitVec w.toWidth.bits) (hx : x ≠ 0) :
    (BitVec.ofNat w.toWidth.bits (w.toWidth.bits - 1) - x.clz) ^^^
      (Int64.ofNat (w.toWidth.bits - 1)).toBitVec.setWidth w.toWidth.bits = x.clz := by
  have hk : x.clz.toNat < w.toWidth.bits := by
    have := BitVec.clz_lt_iff_ne_zero.mpr hx
    rw [BitVec.lt_def] at this; simpa using this
  obtain ⟨k, hk', hkx⟩ : ∃ k, k < w.toWidth.bits ∧ x.clz = BitVec.ofNat _ k :=
    ⟨x.clz.toNat, hk, by simp⟩
  rw [hkx]
  clear hkx hk hx
  cases w <;> revert k <;> decide

/-- At zero: `2w - 1` (from the scratch register) `xor` `w - 1` is `w`, which is `clz 0`. -/
theorem xor_bsr_zero (w : OpWidth) :
    (((Int64.ofNat (2 * w.toWidth.bits - 1)).toBitVec.setWidth 32).zeroExtend 64).setWidth
        w.toWidth.bits ^^^
      (Int64.ofNat (w.toWidth.bits - 1)).toBitVec.setWidth w.toWidth.bits =
      (0#w.toWidth.bits).clz := by
  rw [BitVec.clz_def]; cases w <;> decide

/-- At zero: `w` (from the scratch register) is `ctz 0`. -/
theorem bsf_zero (w : OpWidth) :
    (((Int64.ofNat w.toWidth.bits).toBitVec.setWidth 32).zeroExtend 64).setWidth w.toWidth.bits =
      (0#w.toWidth.bits).ctz := by
  rw [BitVec.ctz_zero]; cases w <;> decide

/-- Rotating 16 bits by 8 swaps the two bytes. -/
theorem rotateLeft_eight (x : BitVec 16) : x.rotateLeft 8 = byteSwap .w16 x := by
  ext i hi
  simp only [byteSwap, BitVec.getElem_rotateLeft]
  rw [BitVec.getElem_append]
  by_cases h : i < 8
  · simp [h]
    rw [BitVec.getLsbD_eq_getElem (show 8 + i < 16 by omega)]
  · simp [h]
    rw [BitVec.getLsbD_eq_getElem (show i - 8 < 16 by omega)]

theorem toWidth_ne_W8 (w : OpWidth) : w.toWidth ≠ .W8 := by cases w <;> decide

/-! ## Contracts -/

/-- `dst` holds `v` in its low `w` bits, its other bits as a `w`-bit write leaves them
(`mergeLow`), and memory is unchanged. -/
def Result (w : OpWidth) (dst : Reg64) (v : BitVec w.bits) (s s' : MachineData) : Prop :=
  s'.regs.get64 dst = mergeLow w.toWidth (s.regs.get64 dst) v ∧ s'.dmem = s.dmem

/-- A program without label references is label-closed. -/
theorem closed_of_nil {p : _root_.Program} (h : p.usedLabels = []) :
    p.usedLabels ⊆ Kraken.Program.labels p := by
  rw [h]; intro _ h; cases h

theorem not_mem_pair {r a b : Reg64} (h : r ∉ [a, b]) : r ≠ a ∧ r ≠ b := by
  simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using h

/-- What `bswap` clobbers: `r`, and the flags at 16 bits (`rolw`). -/
def bswapClobbers (w : OpWidth) (r : Reg64) : Clobbers :=
  { gprs := [r], flags := w == .w16 }

theorem bswap_spec (w : OpWidth) (r : Reg64) [WellFormedLayout (bswapProg w r)] :
    FragmentSpec (bswapProg w r) (fun _ => True)
      (fun s s' => Result w r (byteSwap w (lowBits w (s.regs.get64 r))) s s' ∧
        (bswapClobbers w r).Agree s s') := by
  intro s _
  change Eventually (step1 (bswapProg w r).toExecutable) _
    ⟨s, (bswapProg w r).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  have hr {r' : Reg64} (h : r' ∉ [r]) : r' ≠ r := by simpa using h
  cases w
  · refine Step.rol8 rfl fun st => .done _ ⟨rfl, ⟨?_, rfl⟩, fun r' h => ?_, fun _ _ => rfl,
      fun h => Bool.noConfusion h, fun _ => rfl, rfl, rfl⟩
    · rw [get64_set64_self, rotateLeft_eight]
    · exact get64_set64_ne _ _ (hr h)
  · refine Step.bswap32 rfl (.done _ ⟨rfl, ⟨get64_set64_self .., rfl⟩, fun r' h => ?_,
      fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩)
    exact get64_set64_ne _ _ (hr h)
  · refine Step.bswap64 rfl (.done _ ⟨rfl, ⟨?_, rfl⟩, fun r' h => ?_,
      fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩)
    · rw [get64_set64_self]; rfl
    · exact get64_set64_ne _ _ (hr h)

/-- What `lzcnt`/`tzcnt` clobber: `dst` and the flags. -/
def countClobbers (dst : Reg64) : Clobbers := { gprs := [dst], flags := true }

theorem clzLzcnt_spec (w : OpWidth) (dst src : Reg64) [WellFormedLayout (clzLzcntProg w dst src)] :
    FragmentSpec (clzLzcntProg w dst src) (fun _ => True)
      (fun s s' => Result w dst (lowBits w (s.regs.get64 src)).clz s s' ∧
        (countClobbers dst).Agree s s') := by
  intro s _
  change Eventually (step1 (clzLzcntProg w dst src).toExecutable) _
    ⟨s, (clzLzcntProg w dst src).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine Step.lzcnt rfl fun st => .done _ ⟨rfl, ⟨get64_set64_self .., rfl⟩, fun r h => ?_,
    fun _ _ => rfl, fun h => Bool.noConfusion h, fun _ => rfl, rfl, rfl⟩
  exact get64_set64_ne _ _ (by simpa [countClobbers] using h)

theorem ctzTzcnt_spec (w : OpWidth) (dst src : Reg64) [WellFormedLayout (ctzTzcntProg w dst src)] :
    FragmentSpec (ctzTzcntProg w dst src) (fun _ => True)
      (fun s s' => Result w dst (lowBits w (s.regs.get64 src)).ctz s s' ∧
        (countClobbers dst).Agree s s') := by
  intro s _
  change Eventually (step1 (ctzTzcntProg w dst src).toExecutable) _
    ⟨s, (ctzTzcntProg w dst src).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine Step.tzcnt rfl fun st => .done _ ⟨rfl, ⟨get64_set64_self .., rfl⟩, fun r h => ?_,
    fun _ _ => rfl, fun h => Bool.noConfusion h, fun _ => rfl, rfl, rfl⟩
  exact get64_set64_ne _ _ (by simpa [countClobbers] using h)

/-- What the baseline forms clobber: `dst`, `tmp` and the flags. -/
def scanClobbers (dst tmp : Reg64) : Clobbers := { gprs := [dst, tmp], flags := true }

theorem clzBsr_spec (w : OpWidth) (dst src tmp : Reg64) (h : tmp ≠ dst)
    [WellFormedLayout (clzBsrProg w dst src tmp)] :
    FragmentSpec (clzBsrProg w dst src tmp) (fun _ => True)
      (fun s s' => Result w dst (lowBits w (s.regs.get64 src)).clz s s' ∧
        (scanClobbers dst tmp).Agree s s') := by
  intro s _
  change Eventually (step1 (clzBsrProg w dst src tmp).toExecutable) _
    ⟨s, (clzBsrProg w dst src tmp).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine Step.bsr rfl fun st => ?_
  refine Step.movImm32 rfl ?_
  refine Step.cmov rfl ?_
  refine Step.xorImm rfl fun st' => ?_
  refine .done _ ⟨rfl, ⟨?_, rfl⟩, fun r hr => ?_, fun _ _ => rfl, fun h => Bool.noConfusion h,
    fun _ => rfl, rfl, rfl⟩
  · have hw8 := toWidth_ne_W8 w
    simp only [CondCode.interp, get64_set64_self, get64_set64_ne _ _ h.symm, OpWidth.bits,
      lowBits]
    by_cases hz : (s.regs.get64 src).setWidth w.toWidth.bits = 0
    · simp only [hz, ite_true, beq_self_eq_true, setWidth_mergeLow _ _ _ hw8, mergeLow_mergeLow]
      congr 1
      exact xor_bsr_zero w
    · simp only [hz, ite_false, beq_iff_eq, get64_set64_self, setWidth_mergeLow _ _ _ hw8,
        mergeLow_mergeLow]
      congr 1
      exact xor_bsr w _ hz
  · obtain ⟨h1, h2⟩ := not_mem_pair hr
    simp only [get64_set64_ne _ _ h1, get64_set64_ne _ _ h2]
    split <;> simp only [get64_set64_ne _ _ h1]

theorem ctzBsf_spec (w : OpWidth) (dst src tmp : Reg64) (h : tmp ≠ dst)
    [WellFormedLayout (ctzBsfProg w dst src tmp)] :
    FragmentSpec (ctzBsfProg w dst src tmp) (fun _ => True)
      (fun s s' => Result w dst (lowBits w (s.regs.get64 src)).ctz s s' ∧
        (scanClobbers dst tmp).Agree s s') := by
  intro s _
  change Eventually (step1 (ctzBsfProg w dst src tmp).toExecutable) _
    ⟨s, (ctzBsfProg w dst src tmp).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine Step.bsf rfl fun st => ?_
  refine Step.movImm32 rfl ?_
  refine Step.cmov rfl ?_
  refine .done _ ⟨rfl, ⟨?_, rfl⟩, fun r hr => ?_, fun _ _ => rfl, fun h => Bool.noConfusion h,
    fun _ => rfl, rfl, rfl⟩
  · have hw8 := toWidth_ne_W8 w
    simp only [CondCode.interp, get64_set64_self, get64_set64_ne _ _ h.symm, OpWidth.bits,
      lowBits]
    by_cases hz : (s.regs.get64 src).setWidth w.toWidth.bits = 0
    · simp only [hz, ite_true, beq_self_eq_true]
      congr 1
      exact bsf_zero w
    · simp only [hz, ite_false, beq_iff_eq, get64_set64_self, setWidth_mergeLow _ _ _ hw8,
        mergeLow_mergeLow]
  · obtain ⟨h1, h2⟩ := not_mem_pair hr
    simp only [get64_set64_ne _ _ h1, get64_set64_ne _ _ h2]
    split <;> simp only [get64_set64_ne _ _ h1]

/-! ## `trap` -/

/-- **`ud2` raises `#UD`.** The step at a `ud2` (any widths, with or without `lock`) is Kraken's
invalid-opcode fault, behind the execute-permission check of the instruction's bytes. -/
theorem step_ud2 {p : _root_.Program} [l : WellFormedLayout p] {k : Nat} {aw ow : Width}
    {lk : Bool} (hk : p[k]? = some (.instr (.regular aw ow .ud2 lk))) (s : MachineData)
    (ret : MachineState → Effects) :
    ∃ span, Executable.step p.toExecutable ⟨s, p.toExecutable.addrOf k⟩ ret =
      .require_exec_access span (fun _ => .invalid_opcode) := by
  have hz : 0 < l.size k := by
    simp only [Kraken.Layout.size, hk]
    exact l.instrSize_pos k
  unfold Executable.step
  dsimp only
  erw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
    (Kraken.Program.directivesAtAddress_addrOf p hk hz)]
  exact ⟨_, rfl⟩

/-- **`ud2` stops execution.** At a `ud2` (any widths, with or without `lock`), Kraken's step
relation relates the state to no set of successors: its effect is `.invalid_opcode`, for which
`Effects.All` is `False`. -/
theorem ud2_stuck {p : _root_.Program} [l : WellFormedLayout p] {k : Nat} {aw ow : Width}
    {lk : Bool} (hk : p[k]? = some (.instr (.regular aw ow .ud2 lk))) (s : MachineData)
    (mid : MachineState → Prop) :
    ¬ step1 p.toExecutable ⟨s, p.toExecutable.addrOf k⟩ mid := by
  intro hstep
  have hz : 0 < l.size k := by
    simp only [Kraken.Layout.size, hk]
    exact l.instrSize_pos k
  unfold step1 Executable.step at hstep
  dsimp only at hstep
  erw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
    (Kraken.Program.directivesAtAddress_addrOf p hk hz)] at hstep
  simp only [Directives.interp, Directive.interp, Instr.interp, Operation.interp,
    Kraken.Effects.All] at hstep

/-- A run that is at a `ud2` has already ended: any postcondition it eventually reaches holds
of the state at the `ud2`. -/
theorem eventually_of_ud2 {p : _root_.Program} [WellFormedLayout p] {k : Nat} {aw ow : Width}
    {lk : Bool} (hk : p[k]? = some (.instr (.regular aw ow .ud2 lk))) {s : MachineData}
    {post : MachineState → Prop}
    (h : Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩) :
    post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases h with
  | done _ hp => exact hp
  | step _ mid hstep _ => exact absurd hstep (ud2_stuck hk s mid)

/-- **`trap` does not fall through.** No fall-through contract of `trapProg` has a state
satisfying its precondition: the run stays at the `ud2`, whose address is not the end's. -/
theorem trap_no_fallthrough [l : WellFormedLayout trapProg] {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : FragmentSpec trapProg P Q) (s : MachineData) :
    ¬ P s := by
  intro hs
  have hrun := h s hs
  change Eventually (step1 trapProg.toExecutable) _ ⟨s, trapProg.toExecutable.startAddr⟩ at hrun
  rw [← Kraken.Executable.addrOf_zero] at hrun
  obtain ⟨hpc, -⟩ := eventually_of_ud2 (k := 0) rfl hrun
  have he := Kraken.Program.sizeBefore_eq_of_addrOf_eq trapProg hpc
  have h1 : (Kraken.Program.toExecutable trapProg).sizeBefore 1 =
      (Kraken.Program.toExecutable trapProg).sizeBefore 0 + l.size 0 :=
    Kraken.Executable.sizeBefore_succ (e := trapProg.toExecutable) (n := 0)
      (c := { directive := .instr (.regular .W64 .W64 .ud2 false), size := l.size 0 })
      (by simp [Kraken.Layout.apply_getElem?]; rfl)
  have hz : 0 < l.size 0 := l.instrSize_pos 0
  have hlen : trapProg.length = 1 := rfl
  rw [hlen] at he
  rw [← he] at h1
  omega

/-! ## As `Verified` fragments -/

/-- `bswap` of the low `w` bits of `r`. -/
def bswap (w : OpWidth) (r : Reg64) : Verified Unit where
  prog := bswapProg w r
  clobbers := bswapClobbers w r
  pre _ _ _ := True
  post _ _ s s' := Result w r (byteSwap w (lowBits w (s.regs.get64 r))) s s'
  closed := closed_of_nil (by cases w <;> rfl)
  spec l _ := @bswap_spec w r l

/-- `clz` by `lzcnt` (needs the `lzcnt` feature). -/
def clzLzcnt (w : OpWidth) (dst src : Reg64) : Verified Unit where
  prog := clzLzcntProg w dst src
  clobbers := countClobbers dst
  pre _ _ _ := True
  post _ _ s s' := Result w dst (lowBits w (s.regs.get64 src)).clz s s'
  closed := closed_of_nil rfl
  spec l _ := @clzLzcnt_spec w dst src l

/-- `ctz` by `tzcnt` (needs the `bmi1` feature). -/
def ctzTzcnt (w : OpWidth) (dst src : Reg64) : Verified Unit where
  prog := ctzTzcntProg w dst src
  clobbers := countClobbers dst
  pre _ _ _ := True
  post _ _ s s' := Result w dst (lowBits w (s.regs.get64 src)).ctz s s'
  closed := closed_of_nil rfl
  spec l _ := @ctzTzcnt_spec w dst src l

/-- `clz` by `bsr` and `cmovz`, with a scratch register `tmp ≠ dst`. -/
def clzBsr (w : OpWidth) (dst src tmp : Reg64) (h : tmp ≠ dst) : Verified Unit where
  prog := clzBsrProg w dst src tmp
  clobbers := scanClobbers dst tmp
  pre _ _ _ := True
  post _ _ s s' := Result w dst (lowBits w (s.regs.get64 src)).clz s s'
  closed := closed_of_nil rfl
  spec l _ := @clzBsr_spec w dst src tmp h l

/-- `ctz` by `bsf` and `cmovz`, with a scratch register `tmp ≠ dst`. -/
def ctzBsf (w : OpWidth) (dst src tmp : Reg64) (h : tmp ≠ dst) : Verified Unit where
  prog := ctzBsfProg w dst src tmp
  clobbers := scanClobbers dst tmp
  pre _ _ _ := True
  post _ _ s s' := Result w dst (lowBits w (s.regs.get64 src)).ctz s s'
  closed := closed_of_nil rfl
  spec l _ := @ctzBsf_spec w dst src tmp h l

/-- `clz` of the low `w` bits of `src` into `dst` (`w` at zero): `lzcnt` when the feature is
enabled, else `bsr` and `cmovz` with the scratch register `tmp`, which must differ from `dst`
and must not be `%rsp` (it is then clobbered; it is unused with `lzcnt`). -/
def clz (lzcnt : Bool) (w : OpWidth) (dst src tmp : Reg64) : Except String (Verified Unit) :=
  if lzcnt then .ok (clzLzcnt w dst src)
  else if tmp = .rsp then .error "clz: the scratch register is %rsp"
  else if h : tmp ≠ dst then .ok (clzBsr w dst src tmp h)
  else .error s!"clz: the scratch register {repr tmp} is the destination"

/-- `ctz` of the low `w` bits of `src` into `dst` (`w` at zero): `tzcnt` when `bmi1` is
enabled, else `bsf` and `cmovz` with the scratch register `tmp ≠ dst`, not `%rsp`. -/
def ctz (bmi1 : Bool) (w : OpWidth) (dst src tmp : Reg64) : Except String (Verified Unit) :=
  if bmi1 then .ok (ctzTzcnt w dst src)
  else if tmp = .rsp then .error "ctz: the scratch register is %rsp"
  else if h : tmp ≠ dst then .ok (ctzBsf w dst src tmp h)
  else .error s!"ctz: the scratch register {repr tmp} is the destination"

/-- `ud2`. It does not fall through (`trap_no_fallthrough`), so it has no `Verified`
fall-through contract; it changes nothing (the empty clobbers) before it stops. Its terminal
contract is `trapTerminal`. -/
def trap : Fragment := { prog := trapProg }

/-! ## Terminal fragments

A fragment that ends by trapping instead of falling through. Its contract: from the
precondition, the run reaches a `ud2` of the fragment (`AtUd2`), where the next step is Kraken's
`#UD` fault (`AtUd2.faults`) and nothing follows (`AtUd2.stuck`). -/

/-- The state is at a `ud2` instruction of `p`. -/
def AtUd2 (p : _root_.Program) [Kraken.Layout p] (st : MachineState) : Prop :=
  ∃ k, p[k]? = some (.instr (.regular .W64 .W64 .ud2 false)) ∧ st.pc = p.toExecutable.addrOf k

/-- **At a `ud2`, the step is the `#UD` fault.** -/
theorem AtUd2.faults {p : _root_.Program} [WellFormedLayout p] {st : MachineState}
    (h : AtUd2 p st) (ret : MachineState → Effects) :
    ∃ span, Executable.step p.toExecutable st ret =
      .require_exec_access span (fun _ => .invalid_opcode) := by
  obtain ⟨k, hk, hpc⟩ := h
  obtain ⟨d, pc⟩ := st
  dsimp only at hpc
  subst hpc
  exact step_ud2 hk d ret

/-- At a `ud2`, there is no next state. -/
theorem AtUd2.stuck {p : _root_.Program} [WellFormedLayout p] {st : MachineState}
    (h : AtUd2 p st) (mid : MachineState → Prop) : ¬ step1 p.toExecutable st mid := by
  obtain ⟨k, hk, hpc⟩ := h
  obtain ⟨d, pc⟩ := st
  dsimp only at hpc
  subst hpc
  exact ud2_stuck hk d mid

/-- A `ud2` of a part is a `ud2` of the whole program. -/
theorem AtUd2.sub {p W : _root_.Program} {_ : Kraken.Layout p} {_ : Kraken.Layout W} {i : Nat}
    (hsub : Sub p W i) {st : MachineState} (h : AtUd2 p st) : AtUd2 W st := by
  obtain ⟨k, hk, hpc⟩ := h
  have hlt : k < p.length := by
    rcases Nat.lt_or_ge k p.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hk; cases hk
  exact ⟨i + k, (hsub.get k hlt).trans hk, hpc.trans (hsub.addr k (Nat.le_of_lt hlt))⟩

theorem closed_append {p q : _root_.Program} (hp : p.usedLabels ⊆ Kraken.Program.labels p)
    (hq : q.usedLabels ⊆ Kraken.Program.labels q) :
    (p ++ q).usedLabels ⊆ Kraken.Program.labels (p ++ q) := by
  intro x hx
  change x ∈ (p ++ q).flatMap Directive.usedLabels at hx
  change x ∈ Kraken.Program.labels (p ++ q)
  simp only [List.flatMap_append, List.mem_append, Kraken.Program.labels,
    List.filterMap_append] at hx ⊢
  rcases hx with hx | hx
  · exact .inl (hp hx)
  · exact .inr (hq hx)

/-- A fragment with a terminal contract: from `pre`, the run reaches a `ud2` of the fragment, in
a state related to the initial one by `post`. -/
structure Terminal (G : Type) extends Fragment where
  pre : WellFormedLayout prog → G → MachineData → Prop
  post : WellFormedLayout prog → G → MachineData → MachineData → Prop
  closed : _root_.Program.usedLabels prog ⊆ Kraken.Program.labels prog
  spec : ∀ (l : WellFormedLayout prog) (g : G) (s : MachineData), pre l g s →
    Eventually (step1 (@Kraken.Program.toExecutable _ _ prog l.toLayout))
      (fun st => @AtUd2 prog l.toLayout st ∧ post l g s st.data ∧ clobbers.Agree s st.data)
      ⟨s, (@Kraken.Program.toExecutable _ _ prog l.toLayout).startAddr⟩

/-- **`trap` as a terminal fragment**: it is at its `ud2` at once, with nothing changed. -/
def trapTerminal (G : Type) : Terminal G where
  toFragment := trap
  pre _ _ _ := True
  post _ _ s s' := s' = s
  closed := closed_of_nil rfl
  spec l _ _ _ := .done _ ⟨⟨0, rfl, (@Kraken.Executable.addrOf_zero _ _
    (@Kraken.Program.toExecutable _ _ trapProg l.toLayout)).symm⟩, rfl, Clobbers.Agree.refl _ _⟩

/-- **A terminal fragment inside a larger program.** If `t` is the part of `W` at index `i` (at
the layout `W` induces on it), then from `t`'s precondition, `W` run from `t`'s start reaches a
`ud2` of `W`, where it faults (`AtUd2.faults`). This is the form for a trapping arm that is
reached by a jump (a bounds check's `ja`, say). -/
theorem Terminal.run_in {G : Type} (t : Terminal G) {W : _root_.Program} [WellFormedLayout W]
    {lt : WellFormedLayout t.prog} {i : Nat} (hsub : Sub t.prog W i) (g : G) (s : MachineData)
    (hs : t.pre lt g s) :
    Eventually (step1 W.toExecutable)
      (fun st => AtUd2 W st ∧ t.post lt g s st.data ∧ t.clobbers.Agree s st.data)
      ⟨s, W.toExecutable.addrOf i⟩ := by
  have h0 := hsub.addr 0 (Nat.zero_le _)
  rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at h0
  rw [← h0]
  have hr := t.spec lt g s hs
  rw [← step1_withResolver_resolver, toExecutable_resolver] at hr
  rw [← step1_withResolver_resolver, toExecutable_resolver]
  refine eventually_weaken _ _ _ _ ?_
    (Eventually.mono_of_zeroSizePrefix _ hsub.labels t.closed hsub.dirs hr)
  rintro st ⟨hat, hp, ha⟩
  exact ⟨hat.sub hsub, hp, ha⟩

/-- **A `Verified` fragment, then a terminal one.** -/
def _root_.X86Asm.Verified.seqTerminal {G : Type} (a : Verified G) (t : Terminal G)
    (h : ∀ (l : WellFormedLayout (a.prog ++ t.prog)) (g : G) (s s' : MachineData),
      a.pre (layoutLeft l) g s → a.post (layoutLeft l) g s s' → a.clobbers.Agree s s' →
        t.pre (layoutRight l) g s') : Terminal G where
  prog := a.prog ++ t.prog
  cfi := (a.toFragment ++ t.toFragment).cfi
  clobbers := a.clobbers ∪ t.clobbers
  pre l g s := a.pre (layoutLeft l) g s
  post l g s s'' := ∃ s', a.post (layoutLeft l) g s s' ∧ a.clobbers.Agree s s' ∧
    t.post (layoutRight l) g s' s''
  closed := closed_append a.closed t.closed
  spec l g s hs := by
    letI := l
    have hr := FragmentSpec.seq_exit (M := X86Asm.machine) (p₁ := a.prog) (p₂ := t.prog) a.closed t.closed
      (a.spec (layoutLeft l) g) hs (post := fun st => @AtUd2 t.prog (layoutRight l).toLayout st ∧
        ∃ s', a.post (layoutLeft l) g s s' ∧ a.clobbers.Agree s s' ∧
          t.post (layoutRight l) g s' st.data ∧ t.clobbers.Agree s' st.data)
      fun s' ⟨hp, ha⟩ => eventually_weaken _ _ _ _
        (fun st ⟨hat, htp, hta⟩ => ⟨hat, s', hp, ha, htp, hta⟩)
        (t.spec (layoutRight l) g s' (h l g s s' hs hp ha))
    refine eventually_weaken _ _ _ _ ?_ hr
    rintro st ⟨hat, s', hp, ha, htp, hta⟩
    exact ⟨hat.sub (Sub.right a.prog t.prog), ⟨s', hp, ha, htp⟩, ha.trans hta⟩

end X86Asm.Builtin
