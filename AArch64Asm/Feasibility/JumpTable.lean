/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

import Kraken.Tactics
public import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Parser
public import Kraken.AArch64.Sep

open Kraken (WellFormedLayout Labels label! label? label?_eq_some_addrOf)
open Kraken.AArch64
open Kraken.AArch64.Parser
open Std.ExtHashMap

@[expose] public section

/-!
# Relative jump-table dispatch

`adr x1, .LJT; ldrsw x0, [x1, x0, lsl #2]; add x0, x1, x0; br x0` with a table of
`.word .Lcase_k - .LJT` entries. For an in-bounds index in `x0`, the next instruction executed
is the one at `.Lcase_i`. The table being in memory (`TableImage`) and each offset fitting in 32
bits are explicit hypotheses. This is the AArch64
counterpart of `X86Asm.Feasibility.JumpTable`, with `x0` for `%rax` and `x1` for `%rcx`.

"Jumps to the case" is formalised as there: every case label is defined in `body`, and each
definition `.label c` (at index `k` of `body`) is followed in `body`, past only zero-size
directives, by an instruction at index `k'`. The final `pc` is then the address of that
instruction (index `dispatch.length + k'` of the whole program), which is also what
`label? cases[i]` resolves to.

Kraken executes an instruction at any address, but AArch64 hardware only at a multiple of 4. A
layout can put one there only if every instruction is (`InstrAligned`, which `WellFormedLayout`
does not imply: a data byte before a case label would misalign it), so that is a hypothesis too,
and the theorem concludes that the target address is 4-byte aligned.

Two encodability conditions are explicit hypotheses: each used `.word` offset fits in a signed
32-bit field, and `.LJT` is within the ±1 MiB range of `adr` (`R_AARCH64_ADR_PREL_LO21`, relative
to the `adr` itself). Both are stated on the unbounded offsets, the `Int` differences of the
addresses' `toNat`s, so a layout near `2^64` cannot wrap an out-of-range displacement into range.
Kraken's semantics computes both in 64 bits; the proof derives the wrapped facts it needs from the
unbounded ones (`toInt_sub_of_range`). The assembler rejects an
out-of-range `adr`, but not a `.word` label difference outside the signed range: GNU `as` 2.46
accepts `-2147483652` (with `--fatal-warnings`) and stores `0x7ffffffc`, which `ldrsw` reads as a
positive offset. So the signed range of the entries is a condition the layout checker or the
encoder must enforce. The proof does not use the `adr` range.
-/

namespace AArch64Asm.Feasibility.JumpTable

/-- The dispatch sequence: the index is in `x0`, `x1` is scratch. -/
def dispatch : Program := ⸨prog|
  adr x1, .LJT
  ldrsw x0, [x1, x0, lsl #2]
  add x0, x1, x0
  br x0
⸩

/-- The relative jump table: `.LJT:` then `.word c - .LJT` for each case label `c`. -/
def table (cases : List Label) : Program :=
  .label ".LJT" :: cases.map fun c => .word 4 (.sub (.label c) (.label ".LJT"))

/-- Dispatch, then arbitrary code (the case bodies), then the table. -/
def prog (body : Program) (cases : List Label) : Program := dispatch ++ body ++ table cases

/-- The memory image of the table entries for `cases` from address `a`, for a table at `jt`:
entry `k` holds `cases[k] - jt` in 4 bytes, as `.word` stores it. -/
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

/-- Every general-purpose register other than the clobbered `x0` and `x1` keeps its value, and so
do `sp` and the exclusive monitor. (A definition, so that `kstep` leaves the binder alone.) -/
def Preserves (s s' : MachineData) : Prop :=
  (∀ r : XReg, r ≠ .X0 → r ≠ .X1 → s'.regs.getXReg r = s.regs.getXReg r) ∧
  s'.regs.SP = s.regs.SP ∧ s'.excl = s.excl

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

/-- A `.word` holding `d` reads back, sign-extended by `ldrsw`, as `d` when `d` fits in 32 bits. -/
theorem sext_word (d : Int64) (hlo : -2^31 ≤ d.toInt) (hhi : d.toInt < 2^31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 d.toInt))) = d.toBitVec := by
  have h32 : d.toInt = (BitVec.ofInt 32 d.toInt).toInt := by
    rw [BitVec.toInt_ofInt]; exact (Int.bmod_eq_of_le hlo hhi).symm
  rw [h32, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), ← h32]
  rfl

/-- The address `ldrsw` computes from the table base `L` and the index `x` (`[x1, x0, lsl #2]`). -/
theorem idx_addr (L : Int64) (x : UInt64) :
    BitVec.ofInt 64 L.toInt + BitVec.ofInt 64 ((x.toNat : Int) <<< 2) =
      L.toBitVec + 4 * BitVec.ofNat 64 x.toNat := by
  have h1 : BitVec.ofInt 64 L.toInt = L.toBitVec := BitVec.ofInt_toInt
  rw [h1, Int.shiftLeft_eq]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul]
  omega

/-- The model's wrapped 64-bit difference of two addresses is their unbounded difference when
that fits in a signed 64-bit value. -/
theorem toInt_sub_of_range (a b : Int64)
    (hlo : -2^63 ≤ (a.toBitVec.toNat : Int) - b.toBitVec.toNat)
    (hhi : (a.toBitVec.toNat : Int) - b.toBitVec.toNat < 2^63) :
    (a - b).toInt = (a.toBitVec.toNat : Int) - b.toBitVec.toNat := by
  rw [show (a - b).toInt = (a - b).toBitVec.toInt from rfl, Int64.toBitVec_sub,
    BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]
  have := a.toBitVec.isLt
  have := b.toBitVec.isLt
  split <;> omega

/-- Every instruction of `p` is at a multiple of 4, as AArch64 requires to execute it. -/
def InstrAligned (p : Program) [Kraken.Layout p] : Prop :=
  ∀ j ins, p[j]? = some (Kraken.Directive.instr ins) → (p.toExecutable.addrOf j).toBitVec.toNat % 4 = 0

/-- Index `dispatch.length + j` of `prog body cases` is index `j` of `body`. -/
theorem prog_getElem? (body : Program) (cases : List Label) {j : Nat} (hj : j < body.length) :
    (prog body cases)[dispatch.length + j]? = body[j]? := by
  rw [prog, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]

theorem dispatch_correct [PACFunction] [SymbolResolver] (body : Program) (cases : List Label)
    [WellFormedLayout (prog body cases)] (i : Nat) (hi : i < cases.length)
    (hcases : ∀ c ∈ cases, c ∈ Kraken.Program.labels body)
    (hentry : ∀ k, k < body.length → ∀ c ∈ cases, body[k]? = some (.label c) →
      startsWithInstr (body.drop (k + 1)) = true)
    (halign : InstrAligned (prog body cases)) (R : Mem 64 → Prop) (s : MachineData) :
    letI := (prog body cases).toExecutable.labels
    s.regs.X0.toNat = i →
    -2^20 ≤ ((label! ".LJT").toBitVec.toNat : Int) - ((prog body cases).toExecutable.addrOf 0).toBitVec.toNat →
    ((label! ".LJT").toBitVec.toNat : Int) - ((prog body cases).toExecutable.addrOf 0).toBitVec.toNat < 2^20 →
    (s.dmem =⋆ TableImage (label! ".LJT") cases (label! ".LJT").toBitVec ⋆ R) →
    -2^31 ≤ ((label! cases[i]).toBitVec.toNat : Int) - (label! ".LJT").toBitVec.toNat →
    ((label! cases[i]).toBitVec.toNat : Int) - (label! ".LJT").toBitVec.toNat < 2^31 →
    ∃ k k' ins, k < k' ∧ k' < body.length ∧ body[k]? = some (.label cases[i]) ∧
      body[k']? = some (.instr ins) ∧
      (∀ j, k < j → j < k' → ∃ d, body[j]? = some d ∧ zeroSize d = true) ∧
      label? cases[i] = some ((prog body cases).toExecutable.addrOf (dispatch.length + k')) ∧
      ((prog body cases).toExecutable.addrOf (dispatch.length + k')).toBitVec.toNat % 4 = 0 ∧
      Eventually (step1 (prog body cases).toExecutable)
        (fun st => st.pc = (prog body cases).toExecutable.addrOf (dispatch.length + k') ∧
          st.data.dmem = s.dmem ∧ st.data.unknownMem = s.unknownMem ∧ st.data.status = s.status ∧
          Preserves s st.data)
        ⟨s, (prog body cases).toExecutable.startAddr⟩ := by
  intro hrax _ _ hmem hlo hhi
  -- The unbounded offset fits in 64 bits, so it is the model's wrapped one.
  have hd := toInt_sub_of_range _ _ (Int.le_trans (by omega) hlo) (Int.lt_trans hhi (by omega))
  rw [← hd] at hlo hhi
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
  have haligned := halign _ ins ((prog_getElem? body cases hk').trans hn)
  refine ⟨k, k + 1 + n, ins, by omega, hk', hbody, hn, hz', haddr ▸ hlbl, haligned, ?_⟩
  rw [haddr]
  rw [← Labels.label!_of_label? hlbl]
  letI := (prog body cases).toExecutable.labels
  obtain ⟨R', hent⟩ := TableImage.entry hi hmem
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self]
      rw [idx_addr, hrax]
      exact hent
  case h_len => exact Int.toBytes_length 4 _
  kstep
  tactic =>
  refine .done _ ⟨?_, rfl, rfl, rfl, fun r h1 h2 => by
    cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl, rfl, rfl⟩
  simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, sext_word _ hlo hhi,
    show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero, Int64.toBitVec_sub]
  rw [show BitVec.ofInt 64 (label! ".LJT").toInt = (label! ".LJT").toBitVec from BitVec.ofInt_toInt,
    show (label! ".LJT").toBitVec + ((label! cases[i]).toBitVec - (label! ".LJT").toBitVec) =
      (label! cases[i]).toBitVec by bv_omega]
  exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])

/-! ## A concrete instance: a three-case switch -/

/-- The case bodies of
`switch (x) { case 0: return 10; case 1: return 20; case 2: return 30; default: return 0; }`. -/
def switchCases : Program := ⸨prog|
.Lcase0:
  mov w0, #10
  ret
.Lcase1:
  mov w0, #20
  ret
.Lcase2:
  mov w0, #30
  ret
.Ldefault:
  mov w0, wzr
  ret
⸩

def switchLabels : List Label := [".Lcase0", ".Lcase1", ".Lcase2"]

def switch3 : Program := prog switchCases switchLabels

/-- `switch3` is the expected assembly text (without the bounds check and alignment). -/
example : switch3 = ⸨prog|
  adr x1, .LJT
  ldrsw x0, [x1, x0, lsl #2]
  add x0, x1, x0
  br x0
.Lcase0:
  mov w0, #10
  ret
.Lcase1:
  mov w0, #20
  ret
.Lcase2:
  mov w0, #30
  ret
.Ldefault:
  mov w0, wzr
  ret
⸩ ++ table switchLabels := rfl

theorem switch3_dispatch [PACFunction] [SymbolResolver] [l : WellFormedLayout switch3] (i : Nat)
    (hi : i < 3)
    (halign : InstrAligned switch3) (R : Mem 64 → Prop) (s : MachineData) :
    letI := switch3.toExecutable.labels
    s.regs.X0.toNat = i →
    -2^20 ≤ ((label! ".LJT").toBitVec.toNat : Int) - (switch3.toExecutable.addrOf 0).toBitVec.toNat →
    ((label! ".LJT").toBitVec.toNat : Int) - (switch3.toExecutable.addrOf 0).toBitVec.toNat < 2^20 →
    (s.dmem =⋆ TableImage (label! ".LJT") switchLabels (label! ".LJT").toBitVec ⋆ R) →
    -2^31 ≤ ((label! switchLabels[i]).toBitVec.toNat : Int) - (label! ".LJT").toBitVec.toNat →
    ((label! switchLabels[i]).toBitVec.toNat : Int) - (label! ".LJT").toBitVec.toNat < 2^31 →
    ∃ k k' ins, k < k' ∧ k' < switchCases.length ∧
      switchCases[k]? = some (.label switchLabels[i]) ∧
      switchCases[k']? = some (.instr ins) ∧
      (∀ j, k < j → j < k' → ∃ d, switchCases[j]? = some d ∧ zeroSize d = true) ∧
      label? switchLabels[i] = some (switch3.toExecutable.addrOf (dispatch.length + k')) ∧
      (switch3.toExecutable.addrOf (dispatch.length + k')).toBitVec.toNat % 4 = 0 ∧
      Eventually (step1 switch3.toExecutable)
        (fun st => st.pc = switch3.toExecutable.addrOf (dispatch.length + k') ∧
          st.data.dmem = s.dmem ∧ st.data.unknownMem = s.unknownMem ∧ st.data.status = s.status ∧
          Preserves s st.data)
        ⟨s, switch3.toExecutable.startAddr⟩ :=
  @dispatch_correct _ _ switchCases switchLabels l i hi (by decide) (by decide) halign R s

end AArch64Asm.Feasibility.JumpTable
