/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

import Kraken.Tactics
public import Kraken.X64.OmniSemantics
import Kraken.X64.Parser
public import Kraken.X64.Sep

open Kraken (WellFormedLayout Labels label! label?_eq_some_addrOf)
open Kraken.X64.Parser
open Std.ExtHashMap

public section

/-!
# Relative jump-table dispatch

`leaq .LJT(%rip), %rcx; movslq (%rcx,%rax,4), %rax; addq %rcx, %rax; jmp %rax` with a table of
`.long .Lcase_k - .LJT` entries (the PIC form clang emits). For an in-bounds index in `%rax`, the
next instruction executed is the one at `.Lcase_i`. The table being in memory (`TableImage`) and
each offset fitting in 32 bits (which the assembler checks for `.long`) are explicit hypotheses.
This checkout parses `jmp %rax`, not `jmp *%rax`.
-/

namespace LeanX86Asm.Feasibility.JumpTable

/-- The dispatch sequence: the index is in `%rax`, `%rcx` is scratch. -/
def dispatch : Program := ⸨prog|
  leaq .LJT(%rip), %rcx
  movslq (%rcx,%rax,4), %rax
  addq %rcx, %rax
  jmp %rax
⸩

/-- The relative jump table: `.LJT:` then `.long c - .LJT` for each case label `c`. -/
def table (cases : List Label) : Program :=
  .label ".LJT" :: cases.map fun c => .word 4 (.sub (.label c) (.label ".LJT"))

/-- Dispatch, then arbitrary code (the case bodies), then the table. -/
def prog (body : Program) (cases : List Label) : Program := dispatch ++ body ++ table cases

/-- The memory image of the table entries for `cases` from address `a`, for a table at `jt`:
entry `k` holds `cases[k] - jt` in 4 bytes, as `.long` stores it. -/
def TableImage [Labels] (jt : Int64) : List Label → BitVec 64 → Mem 64 → Prop
  | [], _ => emp
  | c :: cs, a => Eq ((Int.toBytes 4 (label! c - jt).toInt).At a) ⋆ TableImage jt cs (a + 4)

/-- Entry `i` of the table image, framed off from the rest. -/
theorem TableImage.entry [Labels] {jt : Int64} :
    ∀ {cs : List Label} {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat}
      (hi : i < cs.length), (m =⋆ TableImage jt cs a ⋆ R) →
      ∃ R', m =⋆ Eq ((Int.toBytes 4 (label! cs[i] - jt).toInt).At (a + 4 * .ofNat 64 i)) ⋆ R'
  | c :: cs, a, R, m, 0, _, h => ⟨_, by rw [TableImage, sep_assoc] at h; simpa using h⟩
  | c :: cs, a, R, m, i + 1, hi, h => by
    rw [TableImage, sep_assoc, sep_comm_l] at h
    obtain ⟨R', h'⟩ := TableImage.entry (i := i) (by simpa using hi) h
    refine ⟨R', ?_⟩
    have ha : a + 4 + 4 * BitVec.ofNat 64 i = a + 4 * BitVec.ofNat 64 (i + 1) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [← ha]; simpa using h'

/-- Every general-purpose register other than the clobbered `%rax` and `%rcx` keeps its value.
(A definition, so that `kstep` leaves the binder alone.) -/
def Preserves (s s' : MachineData) : Prop :=
  ∀ r : Reg64, r ≠ .rax → r ≠ .rcx → s'.regs.get64 r = s.regs.get64 r

/-- A `.long` holding `d` reads back, sign-extended by `movslq`, as `d` when `d` fits in 32 bits. -/
theorem sext_long (d : Int64) (hlo : -2^31 ≤ d.toInt) (hhi : d.toInt < 2^31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 d.toInt))) = d.toBitVec := by
  have h32 : d.toInt = (BitVec.ofInt 32 d.toInt).toInt := by
    rw [BitVec.toInt_ofInt]; exact (Int.bmod_eq_of_le hlo hhi).symm
  rw [h32, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), ← h32]
  rfl

set_option maxRecDepth 8192 in
/-- For any case bodies `body` and case labels `cases`, an index `i < cases.length` in `%rax`
sends control to `cases[i]`; only `%rax`, `%rcx` and the flags change. -/
theorem dispatch_correct (body : Program) (cases : List Label)
    [WellFormedLayout (prog body cases)] (i : Nat) (hi : i < cases.length) (R : Mem 64 → Prop)
    (s : MachineData) :
    letI := (prog body cases).toExecutable.labels
    s.regs.rax.toNat = i →
    (s.dmem =⋆ TableImage (label! ".LJT") cases (label! ".LJT").toBitVec ⋆ R) →
    -2^31 ≤ (label! cases[i] - label! ".LJT").toInt →
    (label! cases[i] - label! ".LJT").toInt < 2^31 →
    Eventually (step1 (prog body cases).toExecutable)
      (fun st => st.pc = label! cases[i] ∧ st.data.dmem = s.dmem ∧ st.data.df = s.df ∧
        Preserves s st.data)
      ⟨s, (prog body cases).toExecutable.startAddr⟩ := by
  intro hrax hmem hlo hhi
  letI := (prog body cases).toExecutable.labels
  obtain ⟨R', hent⟩ := TableImage.entry hi hmem
  have h_addr (X Y : Int64) :
      (BitVec.ofInt 64 X.toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Y - X).toInt).setWidth 64 =
        Y.toBitVec := by
    grind
  have h_addr' (X Y : Int64) :
      BitVec.ofInt 64 X.toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Y - X).toInt = Y.toBitVec := by
    grind
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  case h_mem =>
    tactic =>
      dsimp only [AddressSize.address_size, Width.bits]
      refine cast (congrArg (fun a => (Eq (List.At
        (Int.toBytes 4 (label! cases[i] - label! ".LJT").toInt) a) ⋆ R') s.dmem) ?_) hent
      rw [h_addr, ← hrax]
      simp [BitVec.ofInt_mul, BitVec.mul_comm]
  case h_len => exact Int.toBytes_length 4 _
  kstep
  tactic =>
  refine .done _ ⟨?_, rfl, rfl, fun r h1 h2 => by cases r <;> first | contradiction | (simp only [Reg64s.get64]; done) | simp [Reg64s.get64]⟩
  simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, h_addr', Int64.toBitVec_sub,
    sext_long _ hlo hhi]
  rw [show (label! ".LJT").toBitVec + ((label! cases[i]).toBitVec - (label! ".LJT").toBitVec) =
      (label! cases[i]).toBitVec by bv_omega]
  rfl

/-! ## A concrete instance: clang's three-case switch -/

/-- The case bodies of clang `-O2` output for
`switch (x) { case 0: return 10; case 1: return 20; case 2: return 30; default: return 0; }`. -/
def clangCases : Program := ⸨prog|
.Lcase0:
  movl $10, %eax
  ret
.Lcase1:
  movl $20, %eax
  ret
.Lcase2:
  movl $30, %eax
  ret
.Ldefault:
  xorl %eax, %eax
  ret
⸩

def clangLabels : List Label := [".Lcase0", ".Lcase1", ".Lcase2"]

def clangSwitch : Program := prog clangCases clangLabels

/-- `clangSwitch` is the expected assembly text (without clang's bounds check and `.align 4`). -/
example : clangSwitch = ⸨prog|
  leaq .LJT(%rip), %rcx
  movslq (%rcx,%rax,4), %rax
  addq %rcx, %rax
  jmp %rax
.Lcase0:
  movl $10, %eax
  ret
.Lcase1:
  movl $20, %eax
  ret
.Lcase2:
  movl $30, %eax
  ret
.Ldefault:
  xorl %eax, %eax
  ret
.LJT:
  .long .Lcase0 - .LJT
  .long .Lcase1 - .LJT
  .long .Lcase2 - .LJT
⸩ := rfl

theorem clangSwitch_dispatch [l : WellFormedLayout clangSwitch] (i : Nat) (hi : i < 3)
    (R : Mem 64 → Prop) (s : MachineData) :
    letI := clangSwitch.toExecutable.labels
    s.regs.rax.toNat = i →
    (s.dmem =⋆ TableImage (label! ".LJT") clangLabels (label! ".LJT").toBitVec ⋆ R) →
    -2^31 ≤ (label! clangLabels[i] - label! ".LJT").toInt →
    (label! clangLabels[i] - label! ".LJT").toInt < 2^31 →
    Eventually (step1 clangSwitch.toExecutable)
      (fun st => st.pc = label! clangLabels[i] ∧ st.data.dmem = s.dmem ∧ st.data.df = s.df ∧
        Preserves s st.data)
      ⟨s, clangSwitch.toExecutable.startAddr⟩ :=
  @dispatch_correct clangCases clangLabels l i hi R s

end LeanX86Asm.Feasibility.JumpTable
