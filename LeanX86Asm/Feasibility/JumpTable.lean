/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

import Kraken.Tactics
public import Kraken.X64.OmniSemantics
import Kraken.X64.Parser
public import Kraken.X64.Sep

open Kraken (WellFormedLayout Labels label! label? label?_eq_some_addrOf)
open Kraken.X64.Parser
open Std.ExtHashMap

@[expose] public section

/-!
# Relative jump-table dispatch

`leaq .LJT(%rip), %rcx; movslq (%rcx,%rax,4), %rax; addq %rcx, %rax; jmp %rax` with a table of
`.long .Lcase_k - .LJT` entries (the PIC form clang emits). For an in-bounds index in `%rax`, the
next instruction executed is the one at `.Lcase_i`. The table being in memory (`TableImage`) and
each offset fitting in 32 bits (which the assembler checks for `.long`) are explicit hypotheses.
This checkout parses `jmp %rax`, not `jmp *%rax`.

"Jumps to the case" is formalised as: every case label is defined in `body`, and each definition
`.label c` (at index `k` of `body`) is followed in `body`, past only zero-size directives (other
labels, empty byte arrays, zero-byte words), by an instruction at index `k'`. The final `pc` is
then the address of that instruction (index `dispatch.length + k'` of the whole program), which is
also what `label? cases[i]` resolves to. So the target is an instruction: neither an unresolved
label, nor the table (which a case label at the end of `body` would share an address with), nor
other data. The side condition is decidable and discharged by `decide` for a concrete `body`.

Two encodability conditions are explicit hypotheses: each used `.long` offset fits in a signed
32-bit field, and so does the `rel32` displacement of `leaq .LJT(%rip), %rcx` (`.LJT` minus the
address of the next instruction). Kraken's semantics computes both in 64 bits; the assembler
(and the encoder) rejects programs that violate them. The proof does not use the second.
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

/-- Every general-purpose register other than the clobbered `%rax` and `%rcx` keeps its value,
and so do the vector registers and the `%fs`/`%gs` bases. (A definition, so that `kstep` leaves
the binder alone.) -/
def Preserves (s s' : MachineData) : Prop :=
  (∀ r : Reg64, r ≠ .rax → r ≠ .rcx → s'.regs.get64 r = s.regs.get64 r) ∧
  s'.zmms = s.zmms ∧ s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase

/-- A label defined in `body` resolves, in `prog body cases`, to the address of its first
definition in `body`. -/
theorem caseLabel_addr (body : Program) (cases : List Label) [Kraken.Layout (prog body cases)]
    {c : Label} (hc : c ∈ Kraken.Program.labels body) :
    ∃ k, k < body.length ∧ body[k]? = some (.label c) ∧
      @label? (prog body cases).toExecutable.labels c =
        some ((prog body cases).toExecutable.addrOf (dispatch.length + k)) := by
  have hex : (body.findIdx? (·.isLabel c)).isSome := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    simp only [Kraken.Program.labels, List.mem_filterMap] at hc
    obtain ⟨d, hd, hdc⟩ := hc
    refine ⟨d, hd, ?_⟩
    cases d <;> simp_all [Kraken.Directive.isLabel]
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hex
  obtain ⟨hlt, hlab, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
  refine ⟨k, hlt, ?_, label?_eq_some_addrOf ?_⟩
  · rw [List.getElem?_eq_getElem hlt, (Kraken.Directive.isLabel_iff).mp hlab]
  · rw [prog, List.findIdx?_append, List.findIdx?_append, hk,
      show dispatch.findIdx? (·.isLabel c) = none from rfl]
    simp [Nat.add_comm]

/-- Directives that occupy no bytes under every layout: labels, empty byte arrays and zero-byte
words. (Instructions have positive size.) -/
def zeroSize : Directive → Bool
  | .instr _ => false
  | .label _ => true
  | .byteArray arr => arr.size == 0
  | .word bytes _ => bytes == 0

/-- The first directive of `ds` that is not zero-size exists and is an instruction. -/
def startsWithInstr : Program → Bool
  | [] => false
  | .instr _ :: _ => true
  | d :: ds => zeroSize d && startsWithInstr ds

theorem startsWithInstr_spec : ∀ {ds : Program}, startsWithInstr ds = true →
    ∃ (n : Nat) (ins : Instr), ds[n]? = some (Kraken.Directive.instr ins) ∧
      ∀ j, j < n → ∃ d, ds[j]? = some d ∧ zeroSize d = true
  | .instr ins :: _, _ => ⟨0, ins, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | .label _ :: ds, h | .byteArray _ :: ds, h | .word _ _ :: ds, h => by
    simp only [startsWithInstr, Bool.and_eq_true] at h
    obtain ⟨n, ins, hn, hz⟩ := startsWithInstr_spec h.2
    refine ⟨n + 1, ins, hn, fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨_, rfl, h.1⟩
    | succ j => exact hz j (by omega)

/-- Zero-size directives do not advance the address. -/
theorem addrOf_eq_of_zeroSize (p : Program) [l : Kraken.Layout p] {a : Nat} :
    ∀ {b : Nat}, a ≤ b → (∀ j, a ≤ j → j < b → ∃ d, p[j]? = some d ∧ zeroSize d = true) →
      p.toExecutable.addrOf b = p.toExecutable.addrOf a
  | b, hab, hz => by
    induction b with
    | zero => rw [Nat.le_zero.mp hab]
    | succ b ih =>
      rcases Nat.lt_or_eq_of_le hab with hab | hab
      · obtain ⟨d, hd, hdz⟩ := hz b (by omega) (by omega)
        rw [Kraken.Executable.addrOf_succ _ (c := {directive := d, size := l.size b})
          (by simp [Kraken.Layout.apply, List.getElem?_mapIdx, hd]),
          ih (by omega) (fun j h1 h2 => hz j h1 (by omega))]
        have : l.size b = 0 := by
          unfold Kraken.Layout.size
          rw [hd]
          cases d <;> simp_all [zeroSize]
        simp [this]
      · rw [hab]

/-- A `.long` holding `d` reads back, sign-extended by `movslq`, as `d` when `d` fits in 32 bits. -/
theorem sext_long (d : Int64) (hlo : -2^31 ≤ d.toInt) (hhi : d.toInt < 2^31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 d.toInt))) = d.toBitVec := by
  have h32 : d.toInt = (BitVec.ofInt 32 d.toInt).toInt := by
    rw [BitVec.toInt_ofInt]; exact (Int.bmod_eq_of_le hlo hhi).symm
  rw [h32, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), ← h32]
  rfl

/-- Index `dispatch.length + j` of `prog body cases` is index `j` of `body`. -/
theorem prog_getElem? (body : Program) (cases : List Label) {j : Nat} (hj : j < body.length) :
    (prog body cases)[dispatch.length + j]? = body[j]? := by
  rw [prog, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]

/-- For any case bodies `body` defining every case label, an index `i < cases.length` in `%rax`
sends control to an instruction: the first one after the definition of `cases[i]` in `body`
(at index `k`), provided only zero-size directives come between (`hentry`; otherwise the case
would run into the next nonzero-size directive, e.g. the table itself when `cases[i]` ends
`body`). The instruction is at index `k'` of `body` (index `dispatch.length + k'` of the
program), at the address `label? cases[i]` resolves to. Only `%rax`, `%rcx` and the status
flags change. -/
theorem dispatch_correct (body : Program) (cases : List Label)
    [WellFormedLayout (prog body cases)] (i : Nat) (hi : i < cases.length)
    (hcases : ∀ c ∈ cases, c ∈ Kraken.Program.labels body)
    (hentry : ∀ k, k < body.length → ∀ c ∈ cases, body[k]? = some (.label c) →
      startsWithInstr (body.drop (k + 1)) = true)
    (R : Mem 64 → Prop) (s : MachineData) :
    letI := (prog body cases).toExecutable.labels
    s.regs.rax.toNat = i →
    -2^31 ≤ (label! ".LJT" - (prog body cases).toExecutable.addrOf 1).toInt →
    (label! ".LJT" - (prog body cases).toExecutable.addrOf 1).toInt < 2^31 →
    (s.dmem =⋆ TableImage (label! ".LJT") cases (label! ".LJT").toBitVec ⋆ R) →
    -2^31 ≤ (label! cases[i] - label! ".LJT").toInt →
    (label! cases[i] - label! ".LJT").toInt < 2^31 →
    ∃ k k' ins, k < k' ∧ k' < body.length ∧ body[k]? = some (.label cases[i]) ∧
      body[k']? = some (.instr ins) ∧
      (∀ j, k < j → j < k' → ∃ d, body[j]? = some d ∧ zeroSize d = true) ∧
      label? cases[i] = some ((prog body cases).toExecutable.addrOf (dispatch.length + k')) ∧
      Eventually (step1 (prog body cases).toExecutable)
        (fun st => st.pc = (prog body cases).toExecutable.addrOf (dispatch.length + k') ∧
          st.data.dmem = s.dmem ∧ st.data.df = s.df ∧ Preserves s st.data)
        ⟨s, (prog body cases).toExecutable.startAddr⟩ := by
  intro hrax _ _ hmem hlo hhi
  obtain ⟨k, hk, hbody, hlbl⟩ := caseLabel_addr body cases (hcases _ (List.getElem_mem hi))
  obtain ⟨n, ins, hn, hz⟩ := startsWithInstr_spec (hentry k hk _ (List.getElem_mem hi) hbody)
  rw [List.getElem?_drop] at hn
  have hk' : k + 1 + n < body.length := by
    rcases Nat.lt_or_ge (k + 1 + n) body.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hn; cases hn
  have hz' (j : Nat) (h1 : k < j) (h2 : j < k + 1 + n) :
      ∃ d, body[j]? = some d ∧ zeroSize d = true := by
    obtain ⟨d, hd, hdz⟩ := hz (j - (k + 1)) (by omega)
    rw [List.getElem?_drop, show k + 1 + (j - (k + 1)) = j by omega] at hd
    exact ⟨d, hd, hdz⟩
  have haddr := addrOf_eq_of_zeroSize (prog body cases)
    (a := dispatch.length + k) (b := dispatch.length + (k + 1 + n)) (by omega) fun j h1 h2 => by
      rcases Nat.lt_or_eq_of_le h1 with h1 | h1
      · obtain ⟨d, hd, hdz⟩ := hz' (j - dispatch.length) (by omega) (by omega)
        refine ⟨d, ?_, hdz⟩
        rw [show j = dispatch.length + (j - dispatch.length) by omega,
          prog_getElem? body cases (by omega), hd]
      · exact ⟨_, h1 ▸ (prog_getElem? body cases hk).trans hbody, rfl⟩
  refine ⟨k, k + 1 + n, ins, by omega, hk', hbody, hn, hz', haddr ▸ hlbl, ?_⟩
  rw [haddr]
  rw [← Labels.label!_of_label? hlbl]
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
  refine .done _ ⟨?_, rfl, rfl, fun r h1 h2 => by
    cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl, rfl, rfl, rfl⟩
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
    -2^31 ≤ (label! ".LJT" - clangSwitch.toExecutable.addrOf 1).toInt →
    (label! ".LJT" - clangSwitch.toExecutable.addrOf 1).toInt < 2^31 →
    (s.dmem =⋆ TableImage (label! ".LJT") clangLabels (label! ".LJT").toBitVec ⋆ R) →
    -2^31 ≤ (label! clangLabels[i] - label! ".LJT").toInt →
    (label! clangLabels[i] - label! ".LJT").toInt < 2^31 →
    ∃ k k' ins, k < k' ∧ k' < clangCases.length ∧ clangCases[k]? = some (.label clangLabels[i]) ∧
      clangCases[k']? = some (.instr ins) ∧
      (∀ j, k < j → j < k' → ∃ d, clangCases[j]? = some d ∧ zeroSize d = true) ∧
      label? clangLabels[i] = some (clangSwitch.toExecutable.addrOf (dispatch.length + k')) ∧
      Eventually (step1 clangSwitch.toExecutable)
        (fun st => st.pc = clangSwitch.toExecutable.addrOf (dispatch.length + k') ∧
          st.data.dmem = s.dmem ∧ st.data.df = s.df ∧ Preserves s st.data)
        ⟨s, clangSwitch.toExecutable.startAddr⟩ :=
  @dispatch_correct clangCases clangLabels l i hi (by decide) (by decide) R s

end LeanX86Asm.Feasibility.JumpTable
