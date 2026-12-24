/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Linked
public import X86Asm.Frame.Code
public import X86Asm.Program.LandingPads
import X86Asm.Feasibility.JumpTable
import Kraken.Tactics
import Kraken.SeparationTactics

open Kraken (Layout WellFormedLayout Labels label! label?)
open Kraken.X64
open Std.ExtHashMap

@[expose] public section

open VerifiedAsm
namespace X86Asm.Jump

/-! ## Register-file lemmas for a symbolic register -/

theorem get64_set64_self (s : Reg64s) (r : Reg64) (v : BitVec 64) :
    (s.set64 r v).get64 r = v := by
  cases r <;> simp [Reg64s.set64, Reg64s.get64]

theorem get64_set64_ne (s : Reg64s) {r r' : Reg64} (v : BitVec 64) (h : r' ≠ r) :
    (s.set64 r v).get64 r' = s.get64 r' := by
  cases r <;> cases r' <;> first | exact absurd rfl h | rfl

/-- `s` with the 64-bit register `r` set to `v`. -/
def _root_.MachineData.withReg (s : MachineData) (r : Reg64) (v : BitVec 64) : MachineData :=
  { s with regs := s.regs.set64 r v }

theorem get_low64 (s : Reg64s) (r : Reg64) : s.get (.low r .W64) = s.get64 r := by
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop]

theorem _root_.X86Asm.Clobbers.Agree.withReg {c : Clobbers} {s s' : MachineData} {r : Reg64}
    (h : c.Agree s s') (hr : r ∈ c.gprs) {v : BitVec 64} : c.Agree s (s'.withReg r v) := by
  obtain ⟨g, v', f, d, fs, gs⟩ := h
  refine ⟨fun r' hr' => ?_, v', f, d, fs, gs⟩
  show (s'.regs.set64 r v).get64 r' = _
  rw [get64_set64_ne _ _ (fun h => hr' (by subst h; exact hr))]
  exact g r' hr'

/-! ## The code -/

/-- `jmp *.LJT(,%idx,8)`. -/
def absJmp (jt : Kraken.Label) (idx : Reg64) (nt : Bool) : _root_.Directive :=
  .instr (.regular .W64 .W64 (.jmp (.mem ⟨none, some ⟨idx, .W64⟩, .label jt, none⟩) nt) false)

/-- `leaq .LJT(%rip), %tmp`. -/
def ripLea (jt : Kraken.Label) (tmp : Reg64) : _root_.Directive :=
  .instr (.regular .W64 .W64 (.lea (.low tmp .W64)
    ⟨some .rip, none, .sub (.label jt) .after_current_instruction, none⟩) false)

/-- `movslq (%tmp,%idx,4), %idx`. -/
def loadEntry (idx tmp : Reg64) : _root_.Directive :=
  .instr (.regular .W64 .W64 (.movsx (w' := .W32) (.reg (.low idx .W64))
    (.mem ⟨some (.reg tmp), some ⟨idx, .W32⟩, .int64 0, none⟩)) false)

/-- `leaq (%tmp,%idx), %idx`. -/
def addBase (idx tmp : Reg64) : _root_.Directive :=
  .instr (.regular .W64 .W64 (.lea (.low idx .W64)
    ⟨some (.reg tmp), some ⟨idx, .W8⟩, .int64 0, none⟩) false)

/-- `jmp *%idx`. -/
def regJmp (idx : Reg64) (nt : Bool) : _root_.Directive :=
  .instr (.regular .W64 .W64 (.jmp (.reg (.low idx .W64)) nt) false)

def relCode (jt : Kraken.Label) (idx tmp : Reg64) (nt : Bool) : _root_.Program :=
  [ripLea jt tmp, loadEntry idx tmp, addBase idx tmp, regJmp idx nt]

/-- Relative entry `k` for case `c`: `.long c + 4k - .`, i.e. `c - .LJT` at `.LJT + 4k`. -/
def relEntry (c : Kraken.Label) (k : Nat) : _root_.Directive :=
  .word 4 (.sub (.add (.label c) (.int64 (.ofNat (4 * k)))) .before_current_instruction)

def relEntries : List Kraken.Label → Nat → _root_.Program
  | [], _ => []
  | c :: cs, k => relEntry c k :: relEntries cs (k + 1)

theorem relEntry_value (A : Kraken.Label → Int64) (c : Kraken.Label) (jt : Int64) (k : Nat) :
    wordValue A 4 (.sub (.add (.label c) (.int64 (.ofNat (4 * k)))) .before_current_instruction)
      (jt + .ofNat (4 * k)) = A c - jt := by
  simp only [wordValue, ConstExpr.interp!, label!_labelsOf]
  grind

/-- Entry `i` of the relative table image, framed off from the rest. -/
theorem relEntries_entry (A : Kraken.Label → Int64) (jt : Int64) :
    ∀ {cs : List Kraken.Label} {k : Nat} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat}
      (hi : i < cs.length), (m =⋆ DataImage A (relEntries cs k) (jt + .ofNat (4 * k)) ⋆ R) →
      ∃ R', m =⋆ Eq ((Int.toBytes 4 (A cs[i] - jt).toInt).At
        (jt + .ofNat (4 * (k + i))).toBitVec) ⋆ R'
  | c :: cs, k, R, m, 0, _, h => by
    refine ⟨DataImage A (relEntries cs (k + 1)) (jt + .ofNat (4 * k) + .ofNat 4) ⋆ R, ?_⟩
    rw [relEntries, relEntry, DataImage, sep_assoc, relEntry_value] at h
    simpa using h
  | c :: cs, k, R, m, i + 1, hi, h => by
    rw [relEntries, relEntry, DataImage, sep_assoc, sep_comm_l] at h
    have ha : jt + Int64.ofNat (4 * k) + Int64.ofNat 4 = jt + Int64.ofNat (4 * (k + 1)) := by
      rw [Int64.add_assoc, ← Int64.ofNat_add]; rfl
    rw [ha] at h
    obtain ⟨R', h'⟩ := relEntries_entry A jt (i := i) (by simpa using hi) h
    refine ⟨R', ?_⟩
    rw [show k + 1 + i = k + (i + 1) by omega] at h'
    simpa using h'

/-! ## One instruction at a time -/

/-- A base-plus-scaled-index address at the 64-bit address size. -/
theorem bi_addr (x y : BitVec 64) (w : Width) :
    BitVec.zeroExtend 64 (BitVec.ofInt Width.W64.bits
      ((@BitVec.toAddressSize ⟨.W64⟩ x).signed + (@BitVec.toAddressSize ⟨.W64⟩ y).signed *
        ((w.bytes : Nat) : Int) + Int64.toInt 0)) = x + y * BitVec.ofNat 64 w.bytes := by
  simp [BitVec.toAddressSize, BitVec.take, BitVec.signed, BitVec.ofInt_add, BitVec.ofInt_mul]


theorem rip_value (X Y : Int64) :
    (BitVec.ofInt 64 (X.toInt + 0 + (Y - X).toInt)).zeroExtend 64 = Y.toBitVec := by
  rw [Int.add_zero, BitVec.ofInt_add]
  grind

section Interp

variable {_L : Labels} {_R : SymbolResolver} {s : MachineData} {p : Std.Rco Int64}
  {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects} {post : MachineState → Prop}

theorem ripLea_all (jt : Kraken.Label) (tmp : Reg64) :
    ((ripLea jt tmp).interp s p next jmp).All post =
      (next (s.withReg tmp (label! jt).toBitVec)).All post := by
  simp only [ripLea, Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
    AddrExpr.interp, ConstExpr.interp!, MachineData.setReg, Reg64s.set, Width.bits]
  rw [rip_value]; rfl

theorem loadEntry_all (idx tmp : Reg64) (bs : List UInt8) (F : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq (bs.At (s.regs.get64 tmp + s.regs.get64 idx * 4)) ⋆ F)
    (hlen : bs.length = 4) :
    ((loadEntry idx tmp).interp s p next jmp).All post =
      (next (s.withReg idx ((BitVec.ofInt 32 (Int.ofBytes bs)).signExtend 64))).All post := by
  simp only [loadEntry, Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
    RegOrMem.interp, AddrExpr.interp, ConstExpr.interp!, MachineData.linear]
  rw [bi_addr, show BitVec.ofNat 64 Width.W32.bytes = 4 from rfl,
    load_sep _ _ .W32 _ bs F hm hlen, Kraken.Effects.All_require_read_access]
  rfl

theorem addBase_all (idx tmp : Reg64) :
    ((addBase idx tmp).interp s p next jmp).All post =
      (next (s.withReg idx (s.regs.get64 tmp + s.regs.get64 idx))).All post := by
  simp only [addBase, Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
    AddrExpr.interp, ConstExpr.interp!, MachineData.setReg, Reg64s.set]
  rw [bi_addr, show BitVec.ofNat 64 Width.W8.bytes = 1 from rfl]
  simp only [BitVec.ofNat_eq_ofNat, BitVec.mul_one]
  rfl

theorem abs_addr (y : BitVec 64) (X : Int64) (w : Width) :
    BitVec.zeroExtend 64 (BitVec.ofInt Width.W64.bits
      (0 + (@BitVec.toAddressSize ⟨.W64⟩ y).signed * ((w.bytes : Nat) : Int) + X.toInt)) =
      X.toBitVec + y * BitVec.ofNat 64 w.bytes := by
  simp [BitVec.toAddressSize, BitVec.take, BitVec.signed, BitVec.ofInt_add, BitVec.ofInt_mul,
    BitVec.add_comm]

theorem absJmp_all (jt : Kraken.Label) (idx : Reg64) (nt : Bool) (bs : List UInt8)
    (F : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq (bs.At ((label! jt).toBitVec + s.regs.get64 idx * 8)) ⋆ F)
    (hlen : bs.length = 8) :
    ((absJmp jt idx nt).interp s p next jmp).All post =
      (jmp (Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes bs))) s).All post := by
  simp only [absJmp, Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
    RelRegOrMem.interp, AddrExpr.interp, ConstExpr.interp!, MachineData.linear]
  rw [abs_addr, show BitVec.ofNat 64 Width.W64.bytes = 8 from rfl,
    load_sep _ _ .W64 _ bs F hm hlen, Kraken.Effects.All_require_read_access]

theorem regJmp_all (idx : Reg64) (nt : Bool) :
    ((regJmp idx nt).interp s p next jmp).All post =
      (jmp (Int64.ofBitVec (s.regs.get64 idx)) s).All post := by
  simp only [regJmp, Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
    RelRegOrMem.interp, get_low64]

end Interp

theorem getElem?_mid (pfx code rest : _root_.Program) (k : Nat) (hk : k < code.length) :
    (pfx ++ (code ++ rest))[pfx.length + k]? = code[k]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hk]

theorem toNat_eq_ofNat {x : BitVec 64} {i : Nat} (h : x.toNat = i) : x = BitVec.ofNat 64 i := by
  subst h; simp

/-- Absolute entries: `.quad c` for each case `c`. -/
def absEntries (cases : List Kraken.Label) : _root_.Program :=
  cases.map fun c => .word 8 (.label c)

/-- Entry `i` of the absolute table image, framed off from the rest. -/
theorem absEntries_entry (A : Kraken.Label → Int64) :
    ∀ {cs : List Kraken.Label} {a : Int64} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat}
      (hi : i < cs.length), (m =⋆ DataImage A (absEntries cs) a ⋆ R) →
      ∃ R', m =⋆ Eq ((Int.toBytes 8 (A cs[i]).toInt).At (a + .ofNat (8 * i)).toBitVec) ⋆ R'
  | c :: cs, a, R, m, 0, _, h => by
    refine ⟨DataImage A (absEntries cs) (a + .ofNat 8) ⋆ R, ?_⟩
    rw [absEntries, List.map_cons, DataImage, sep_assoc] at h
    have e : a + Int64.ofNat (8 * 0) = a := by simp
    rw [List.getElem_cons_zero, e]
    exact h
  | c :: cs, a, R, m, i + 1, hi, h => by
    rw [absEntries, List.map_cons, DataImage, sep_assoc, sep_comm_l] at h
    obtain ⟨R', h'⟩ := absEntries_entry A (i := i) (by simpa using hi) h
    refine ⟨R', ?_⟩
    have ha : a + Int64.ofNat 8 + Int64.ofNat (8 * i) = a + Int64.ofNat (8 * (i + 1)) := by
      rw [Int64.add_assoc, ← Int64.ofNat_add]; congr 2; omega
    rw [← ha]; simpa using h'

/-! ## The absolute dispatch, hand-stepped -/

/-- The absolute dispatch `jmp *.LJT(,%idx,8)` reaches the indexed case label, and changes
nothing else. -/
theorem abs_runs (Rs : SymbolResolver) (jt : Kraken.Label) (cases : List Kraken.Label)
    (idx : Reg64) (nt : Bool) (W : _root_.Program) [WellFormedLayout W] (i : Nat)
    (hget : W[i]? = some (absJmp jt idx nt)) (A : Kraken.Label → Int64)
    (hres : Resolves W (jt :: cases) A) (R : Mem 64 → Prop) :
    LRuns machine Rs W i
      (fun s => (s.regs.get64 idx).toNat < cases.length ∧
        s.dmem =⋆ DataImage A (absEntries cases) (A jt) ⋆ R)
      (fun s st => (st.pc = A (cases.getD (s.regs.get64 idx).toNat "") ∧
        st.data.dmem = s.dmem) ∧ ({} : Clobbers).Agree s st.data) := by
  intro s ⟨hi, hmem⟩
  have hjt : @label! W.toExecutable.labels jt = A jt :=
    Labels.label!_of_label? (hres jt List.mem_cons_self)
  have hx := toNat_eq_ofNat (rfl : (s.regs.get64 idx).toNat = _)
  obtain ⟨R', hent⟩ := absEntries_entry A hi hmem
  refine step_at_withResolver Rs (k := i) (d := absJmp jt idx nt) hget ?_
  rw [absJmp_all jt idx nt _ R' ?hm (Int.toBytes_length _ _)]
  case hm =>
    rw [hjt]
    refine cast (congrArg (fun a => (Eq (List.At _ a) ⋆ R') s.dmem) ?_) hent
    conv => rhs; rw [hx]
    simp only [Int64.toBitVec_add, Int64.ofNat_mul, Int64.reduceOfNat,
      Int64.toBitVec_mul, Int64.toBitVec_ofNat, BitVec.ofNat_eq_ofNat, Int64.toBitVec_ofNat']
    rw [BitVec.mul_comm]
  simp only [Kraken.Effects.All]
  refine .done _ ⟨⟨?_, rfl⟩, Clobbers.Agree.refl _ s⟩
  simp only [List.getD_eq_getElem?_getD, hi, getElem?_pos, Option.getD_some]
  rw [show (A cases[(s.regs.get64 idx).toNat]).toInt =
      (A cases[(s.regs.get64 idx).toNat]).toBitVec.toInt from rfl,
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]

/-! ## The relative dispatch, hand-stepped -/

/-- The relative dispatch reaches the indexed case label. -/
theorem rel_runs (Rs : SymbolResolver) (jt : Kraken.Label) (cases : List Kraken.Label)
    (idx tmp : Reg64) (nt : Bool) (hne : tmp ≠ idx) (W : _root_.Program) [WellFormedLayout W]
    (i : Nat) (hget : ∀ k < (relCode jt idx tmp nt).length,
      W[i + k]? = (relCode jt idx tmp nt)[k]?) (A : Kraken.Label → Int64)
    (hres : Resolves W (jt :: cases) A) (R : Mem 64 → Prop) :
    LRuns machine Rs W i
      (fun s => (s.regs.get64 idx).toNat < cases.length ∧
        (∀ c ∈ cases, -2^31 ≤ (A c - A jt).toInt ∧ (A c - A jt).toInt < 2^31) ∧
        s.dmem =⋆ DataImage A (relEntries cases 0) (A jt) ⋆ R)
      (fun s st => (st.pc = A (cases.getD (s.regs.get64 idx).toNat "") ∧
        st.data.dmem = s.dmem) ∧ ({ gprs := [idx, tmp] } : Clobbers).Agree s st.data) := by
  intro s ⟨hi, hfit, hmem⟩
  have hjt : @label! W.toExecutable.labels jt = A jt :=
    Labels.label!_of_label? (hres jt List.mem_cons_self)
  generalize hi' : (s.regs.get64 idx).toNat = j at hi ⊢
  have hx := toNat_eq_ofNat hi'
  obtain ⟨hlo, hhi⟩ := hfit _ (List.getElem_mem hi)
  obtain ⟨R', hent⟩ := relEntries_entry A (A jt) (k := 0) hi (by simpa using hmem)
  refine step_at_withResolver Rs (k := i) (d := ripLea jt tmp) (hget 0 (by simp [relCode])) ?_
  rw [ripLea_all]
  simp only [Kraken.Effects.All]
  refine step_at_withResolver Rs (k := i + 1) (d := loadEntry idx tmp)
    (hget 1 (by simp [relCode])) ?_
  rw [loadEntry_all idx tmp _ R' ?hm (Int.toBytes_length _ _)]
  case hm =>
    simp only [MachineData.withReg, get64_set64_self, get64_set64_ne _ _ (Ne.symm hne), hjt, hx]
    refine cast (congrArg (fun a => (Eq (List.At _ a) ⋆ R') s.dmem) ?_) hent
    simp only [Nat.zero_add, Int64.toBitVec_add, Int64.ofNat_mul, Int64.reduceOfNat,
      Int64.toBitVec_mul, Int64.toBitVec_ofNat, BitVec.ofNat_eq_ofNat, Int64.toBitVec_ofNat']
    rw [BitVec.mul_comm]
  simp only [Kraken.Effects.All]
  refine step_at_withResolver Rs (k := i + 2) (d := addBase idx tmp)
    (hget 2 (by simp [relCode])) ?_
  rw [addBase_all]
  simp only [Kraken.Effects.All]
  refine step_at_withResolver Rs (k := i + 3) (d := regJmp idx nt)
    (hget 3 (by simp [relCode])) ?_
  rw [regJmp_all]
  simp only [Kraken.Effects.All]
  refine .done _ ⟨⟨?_, rfl⟩, ?_⟩
  · simp only [MachineData.withReg, get64_set64_self, get64_set64_ne _ _ hne, hjt,
      Feasibility.JumpTable.sext_long _ hlo hhi, hi', List.getD_eq_getElem?_getD, hi,
      getElem?_pos, Option.getD_some, Int64.toBitVec_sub, Int64.ofBitVec_add,
      Int64.ofBitVec_toBitVec, Int64.ofBitVec_sub]
    exact Int64.add_sub_cancel_left _ _
  · exact (((Clobbers.Agree.refl _ s).withReg (by simp)).withReg (by simp)).withReg (by simp)

/-! ## The building block -/

/-- How the dispatch's indirect jump meets CET indirect branch tracking (`--cet`). -/
inductive Cet where
  /-- No CET: a plain `jmp`. -/
  | off
  /-- `notrack jmp`: the jump is exempt from tracking (the usual choice for switch tables). -/
  | notrack
  /-- A plain `jmp`; every case label must start with `endbr64` (`Jump.caseEntry`). -/
  | endbr
  deriving DecidableEq, Repr, Inhabited

/-- Whether the jump carries `notrack`. -/
def Cet.notrackFlag : Cet → Bool
  | .notrack => true
  | _ => false

/-- What a case label's code must start with: `endbr64` under `Cet.endbr`, nothing otherwise. -/
def caseEntry : Cet → List Item
  | .endbr => [Item.instr (.regular .W64 .W64 .endbr64 false)]
  | _ => []

/-- The table's form: absolute `.quad` entries and `jmp *.LJT(,%idx,8)` (position-dependent
code only), or `.long case - .LJT` entries added to the table's address. -/
inductive Form where
  | abs | rel
  deriving DecidableEq, Repr, Inhabited

/-- The form a code model allows: absolute only in position-dependent code (`nonPic`); PIE and
shared libraries need the relative form (no absolute references in code or read-only data). -/
def Form.ofCodeModel : CodeModel → Form
  | .nonPic => .abs
  | .pie | .pic => .rel

/-- The dispatch's registers: the index `idx` (its whole 64-bit value is the index, so a 32-bit
index must have been zero-extended, as every 32-bit operation does), and a scratch register
`tmp`, used by the relative form only. Neither is `%rsp` (`%rsp` cannot be an index register),
and they differ. -/
structure Regs where
  idx : Reg64
  tmp : Reg64
  idx_ne_rsp : idx ≠ .rsp := by decide
  tmp_ne_idx : tmp ≠ idx := by decide
  tmp_ne_rsp : tmp ≠ .rsp := by decide

/-- `Regs`, checked at run time. -/
def Regs.mk? (idx tmp : Reg64) : Option Regs :=
  if h : idx ≠ .rsp ∧ tmp ≠ idx ∧ tmp ≠ .rsp then some ⟨idx, tmp, h.1, h.2.1, h.2.2⟩ else none

/-- The table's entries. -/
def entries : Form → List Kraken.Label → _root_.Program
  | .abs, cases => absEntries cases
  | .rel, cases => relEntries cases 0

/-- The table, in `.rodata` at the label `jt`: 8-byte entries aligned to 8, or 4-byte ones
aligned to 4. -/
def tableBlock (form : Form) (jt : Kraken.Label) (cases : List Kraken.Label) : DataBlock where
  sec := .rodata
  log2Align := match form with | .abs => 3 | .rel => 2
  label := jt
  body := entries form cases

/-- The dispatch code. -/
def code (form : Form) (jt : Kraken.Label) (r : Regs) (cet : Cet) : _root_.Program :=
  match form with
  | .abs => [absJmp jt r.idx cet.notrackFlag]
  | .rel => relCode jt r.idx r.tmp cet.notrackFlag

/-- The registers the dispatch changes: none for the absolute form, `idx` and `tmp` for the
relative one. Flags are not changed. -/
def clobbers (form : Form) (r : Regs) : Clobbers :=
  match form with
  | .abs => {}
  | .rel => { gprs := [r.idx, r.tmp] }

/-- Each relative offset `case - .LJT` fits in the signed 32 bits of a `.long` (the assembler
and linker check it; Kraken computes in 64 bits). Nothing for the absolute form. -/
def EntriesFit (form : Form) (A : Kraken.Label → Int64) (jt : Kraken.Label)
    (cases : List Kraken.Label) : Prop :=
  form = .rel → ∀ c ∈ cases, -2^31 ≤ (A c - A jt).toInt ∧ (A c - A jt).toInt < 2^31

/-- The dispatch's precondition, with `R` the rest of memory: the index is in bounds, the
entries fit, and the table's bytes are at `jt` (`DataImage` of the entries). -/
def Pre (form : Form) (jt : Kraken.Label) (cases : List Kraken.Label) (r : Regs)
    (A : Kraken.Label → Int64) (R : Mem 64 → Prop) (s : MachineData) : Prop :=
  (s.regs.get64 r.idx).toNat < cases.length ∧ EntriesFit form A jt cases ∧
    s.dmem =⋆ DataImage A (entries form cases) (A jt) ⋆ R

/-- The dispatch's postcondition: control is at the indexed case label, and memory is unchanged
(registers: `Clobbers.Agree` with `clobbers form r`). -/
def Post (cases : List Kraken.Label) (r : Regs) (A : Kraken.Label → Int64) (s : MachineData)
    (st : MachineState) : Prop :=
  st.pc = A (cases.getD (s.regs.get64 r.idx).toNat "") ∧ st.data.dmem = s.dmem

/-- The dispatch's encoded references fit, with `addr k` the address of its directive `k` in the
unit: the absolute form's `jmp *.LJT(,%idx,8)` holds `.LJT`'s address in a sign-extended 32-bit
displacement (`AbsFits`); the relative form's `leaq .LJT(%rip), %tmp` holds `.LJT` relative to
the end of the `lea` (`RipFits`, the end being directive 1's address). -/
def CodeFits (form : Form) (jt : Kraken.Label) (A : Kraken.Label → Int64)
    (addr : Nat → Int64) : Prop :=
  match form with
  | .abs => AbsFits (A jt)
  | .rel => RipFits (A jt) (addr 1)

theorem code_runs (Rs : SymbolResolver) (form : Form) (jt : Kraken.Label)
    (cases : List Kraken.Label) (r : Regs) (cet : Cet) (W : _root_.Program) [WellFormedLayout W]
    (i : Nat) (hget : ∀ k < (code form jt r cet).length, W[i + k]? = (code form jt r cet)[k]?)
    (A : Kraken.Label → Int64) (hres : Resolves W (jt :: cases) A) (R : Mem 64 → Prop) :
    LRuns machine Rs W i (Pre form jt cases r A R)
      (fun s st => Post cases r A s st ∧ (clobbers form r).Agree s st.data) := by
  cases form
  · intro s ⟨hi, _, hm⟩
    exact abs_runs Rs jt cases r.idx cet.notrackFlag W i (hget 0 (by simp [code])) A hres R s
      ⟨hi, hm⟩
  · intro s ⟨hi, hfit, hm⟩
    exact rel_runs Rs jt cases r.idx r.tmp cet.notrackFlag r.tmp_ne_idx W i hget A hres R s
      ⟨hi, hfit rfl, hm⟩

/-- The labels a dispatch reaches by a tracked indirect jump: the cases under `Cet.endbr`. -/
def Cet.landingPads (cet : Cet) (cases : List Kraken.Label) : List Kraken.Label :=
  match cet with
  | .endbr => cases
  | _ => []

/-- **`Jump.table`**: an indexed jump through a table of labels (see `docs/ASM-x86_64.md`). The
ghost is the rest of memory. The precondition includes the encodability of the dispatch's
references at its actual addresses (`CodeFits`, unused by the proof). Under `Cet.endbr` the
cases are landing pads (`Program.checkLandingPads`). -/
def table (form : Form) (cet : Cet) (jt : Kraken.Label) (cases : List Kraken.Label) (r : Regs) :
    Linked (Mem 64 → Prop) where
  prog := code form jt r cet
  clobbers := clobbers form r
  data := [tableBlock form jt cases]
  externs := jt :: cases
  landingPads := cet.landingPads cases
  pre lv A R s := Pre form jt cases r A R s ∧ CodeFits form jt A (addrIn _ lv)
  post _ A _ s st := Post cases r A s st
  spec Rs _ W _ i _ hsub A R hres s hs :=
    code_runs Rs form jt cases r cet W i hsub.get A hres R s hs.1

/-- **`Jump.table` jumps to the indexed label**, in both the absolute and the relative form, for
every index and scratch register, every table length, every position in every link unit, and
linked against every resolver: from an in-bounds index `i` with the table's bytes at `jt` and
the references encodable at the dispatch's addresses (for the relative form, `.LJT` within
`± 2 GiB` of the end of the `lea`, directive `pfx.length + 1`), the run reaches a state whose
`pc` is the address of `cases[i]`; memory is unchanged, and so is every register and flag the form
does not clobber. That an instruction is executable there (and, for a `Cet.endbr` dispatch,
whose `jmp` is tracked, that it starts with `endbr64`) is not part of the theorem: `Resolves`
can hold for a case label on data or at the end of the unit, so target execution is a separate
premise (`Program.checkLandingPads` checks the `Cet.endbr` pads on the program; `Cet.notrack`
and `Cet.off` dispatches need none). -/
theorem table_jumps (Rs : SymbolResolver) (form : Form) (cet : Cet) (jt : Kraken.Label)
    (cases : List Kraken.Label) (r : Regs) (pfx rest : _root_.Program)
    [WellFormedLayout (pfx ++ ((table form cet jt cases r).prog ++ rest))]
    (A : Kraken.Label → Int64)
    (hres : Resolves (pfx ++ ((table form cet jt cases r).prog ++ rest)) (jt :: cases) A)
    (R : Mem 64 → Prop) (s : MachineData) (i : Nat) (hidx : (s.regs.get64 r.idx).toNat = i)
    (hi : i < cases.length) (hfit : EntriesFit form A jt cases)
    (hcode : CodeFits form jt A fun k =>
      (pfx ++ ((table form cet jt cases r).prog ++ rest)).toExecutable.addrOf (pfx.length + k))
    (hmem : s.dmem =⋆ DataImage A (entries form cases) (A jt) ⋆ R) :
    Eventually (step1 ((pfx ++ ((table form cet jt cases r).prog ++ rest)).toExecutable.withResolver
        Rs))
      (fun st => st.pc = A cases[i] ∧ st.data.dmem = s.dmem ∧
        (clobbers form r).Agree s st.data)
      ⟨s, (pfx ++ ((table form cet jt cases r).prog ++ rest)).toExecutable.addrOf pfx.length⟩ := by
  have hsub := Sub.middle pfx (table form cet jt cases r).prog rest
  have hcode' :
      CodeFits form jt A (addrIn _ (midLayout pfx (table form cet jt cases r).prog rest)) := by
    cases form
    · exact hcode
    · show RipFits _ (addrIn _ _ 1)
      rw [show addrIn _ _ 1 = _ from @Sub.addr _ _ _ (midLayout pfx _ rest).toLayout _ _ _ hsub 1
        (by simp [table, code, relCode])]
      exact hcode
  refine eventually_weaken _ _ _ _ ?_
    ((table form cet jt cases r).spec_mid Rs trivial pfx rest A R hres s ⟨⟨hidx ▸ hi, hfit, hmem⟩, hcode'⟩)
  rintro st ⟨⟨hpc, hm⟩, ha⟩
  refine ⟨?_, hm, ha⟩
  rw [hpc, hidx]
  simp [hi]

/-! ## The bounds-checked variant -/

/-- `cmpq $n, %idx`. -/
def cmpDir (idx : Reg64) (n : Nat) : _root_.Directive :=
  .instr (.regular .W64 .W64 (.cmp (.reg (.low idx .W64)) (.imm (.int64 (.ofNat n)))) false)

/-- `jae dflt` (`jnc`: taken when `idx ≥ n` unsigned). -/
def jaeDir (dflt : Kraken.Label) : _root_.Directive :=
  .instr (.regular .W64 .W64 (.jcc .nc dflt) false)

/-- The bounds check: `cmpq $n, %idx; jae dflt`. -/
def checkCode (idx : Reg64) (n : Nat) (dflt : Kraken.Label) : _root_.Program :=
  [cmpDir idx n, jaeDir dflt]

theorem cmp_cf (a : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) :
    ((a - BitVec.ofNat 64 n).unsigned != a.unsigned - (BitVec.ofNat 64 n).unsigned) =
      decide (a.toNat < n) := by
  simp only [BitVec.unsigned, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, BitVec.toNat_sub]
  have := a.isLt
  by_cases h : a.toNat < n
  · have e : (2 ^ 64 - n + a.toNat) % 2 ^ 64 = 2 ^ 64 - n + a.toNat := Nat.mod_eq_of_lt (by omega)
    rw [e]
    simp only [h, decide_true, bne_iff_ne, ne_eq]
    omega
  · have e : (2 ^ 64 - n + a.toNat) % 2 ^ 64 = a.toNat - n := by
      rw [show 2 ^ 64 - n + a.toNat = (a.toNat - n) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [e]
    simp only [h, decide_false, bne_eq_false_iff_eq]
    omega

section Interp

variable {_L : Labels} {_R : SymbolResolver} {s : MachineData} {p : Std.Rco Int64}
  {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects} {post : MachineState → Prop}

theorem cmpDir_all (idx : Reg64) (n : Nat) (hn : n < 2 ^ 64) :
    ∃ f : StatusFlags, f.cf = decide ((s.regs.get64 idx).toNat < n) ∧
      ((cmpDir idx n).interp s p next jmp).All post = (next { s with status := f }).All post := by
  refine ⟨?f, ?cf, ?eq⟩
  case eq =>
    simp only [cmpDir, Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
      RegOrMem.interp, Operand.interp, ConstExpr.interp!]
    rfl
  case cf =>
    simp only [StatusFlags.from_result, get_low64, Width.bits, Int64.toBitVec_ofNat',
      BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]
    exact cmp_cf _ n hn

theorem jaeDir_all (dflt : Kraken.Label) :
    ((jaeDir dflt).interp s p next jmp).All post =
      (if !s.status.cf then jmp (label! dflt) s else next s).All post := by
  simp only [jaeDir, Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
    CondCode.interp]
  rfl

end Interp

/-- The bounds-checked dispatch's postcondition: control is at the indexed case label when the
index is below the table's length, and at `dflt` otherwise; memory is unchanged. -/
def CheckedPost (cases : List Kraken.Label) (dflt : Kraken.Label) (r : Regs)
    (A : Kraken.Label → Int64) (s : MachineData) (st : MachineState) : Prop :=
  st.pc = (if (s.regs.get64 r.idx).toNat < cases.length
    then A (cases.getD (s.regs.get64 r.idx).toNat "") else A dflt) ∧ st.data.dmem = s.dmem

/-- The bounds-checked dispatch's clobbers: the dispatch's, and the flags. -/
def checkedClobbers (form : Form) (r : Regs) : Clobbers := { flags := true } ∪ clobbers form r

theorem checked_runs (Rs : SymbolResolver) (form : Form) (jt dflt : Kraken.Label)
    (cases : List Kraken.Label) (r : Regs) (cet : Cet) (hn : cases.length < 2 ^ 64)
    (W : _root_.Program) [WellFormedLayout W] (i : Nat)
    (hget : ∀ k < (checkCode r.idx cases.length dflt ++ code form jt r cet).length,
      W[i + k]? = (checkCode r.idx cases.length dflt ++ code form jt r cet)[k]?)
    (A : Kraken.Label → Int64) (hres : Resolves W (dflt :: jt :: cases) A) (R : Mem 64 → Prop) :
    LRuns machine Rs W i
      (fun s => EntriesFit form A jt cases ∧
        s.dmem =⋆ DataImage A (entries form cases) (A jt) ⋆ R)
      (fun s st => CheckedPost cases dflt r A s st ∧ (checkedClobbers form r).Agree s st.data) := by
  intro s ⟨hfit, hmem⟩
  have hdflt : @label! W.toExecutable.labels dflt = A dflt :=
    Labels.label!_of_label? (hres dflt List.mem_cons_self)
  refine step_at_withResolver Rs (k := i) (d := cmpDir r.idx cases.length)
    (hget 0 (by simp [checkCode])) ?_
  obtain ⟨f, hcf, he⟩ := cmpDir_all (s := s) (next := fun s' => Kraken.Effects.done
    ⟨s', W.toExecutable.addrOf (i + 1)⟩) (p := ⟨W.toExecutable.addrOf i,
      W.toExecutable.addrOf (i + 1)⟩)
    (jmp := fun a s' => Kraken.Effects.done ⟨s', a⟩)
    (post := Eventually (step1 (W.toExecutable.withResolver Rs)) _) (_L := W.toExecutable.labels)
    (_R := Rs) r.idx cases.length hn
  rw [he]
  simp only [Kraken.Effects.All]
  refine step_at_withResolver Rs (k := i + 1) (d := jaeDir dflt) (hget 1 (by simp [checkCode])) ?_
  rw [jaeDir_all]
  have hagree : ({ flags := true } : Clobbers).Agree s { s with status := f } :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun h => absurd h (by simp), fun _ => rfl, rfl, rfl⟩
  by_cases hi : (s.regs.get64 r.idx).toNat < cases.length
  · -- In bounds: on to the dispatch.
    have hcf' : f.cf = true := by rw [hcf]; simp [hi]
    simp only [hcf', Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    have hd := code_runs Rs form jt cases r cet W (i + 2) (fun k hk => by
        rw [Nat.add_assoc, hget (2 + k) (by simp only [List.length_append]; simp [checkCode]; omega),
          List.getElem?_append_right (by simp [checkCode])]
        simp [checkCode])
      A (fun x hx => hres x (List.mem_cons_of_mem _ hx)) R { s with status := f } ⟨hi, hfit, hmem⟩
    refine eventually_weaken _ _ _ _ ?_ hd
    rintro st ⟨⟨hpc, hm⟩, ha⟩
    refine ⟨⟨?_, hm⟩, hagree.trans ha⟩
    simpa [hi] using hpc
  · -- Out of bounds: to `dflt`.
    have hcf' : f.cf = false := by rw [hcf]; simp [hi]
    simp only [hcf', Bool.not_false, ↓reduceIte, Kraken.Effects.All]
    exact .done _ ⟨⟨by simp [hi, hdflt], rfl⟩, hagree.mono ⟨by simp, by simp,
      fun _ => by simp [checkedClobbers], by simp⟩⟩

/-- **`Jump.tableChecked`**: `Jump.table` behind a bounds check, `cmpq $n, %idx; jae dflt` with
`n` the table's length: any index is allowed, and an index `≥ n` (unsigned) goes to `dflt`. The
flags are clobbered as well. The length must be below `2 ^ 31` (a signed 32-bit immediate), the
`jae`'s 32-bit displacement to `dflt` (from its end, directive 2) must fit, and so must the
dispatch's (`CodeFits` at directives `2 + k`); these encodability conditions are not used by the
proof. -/
def tableChecked (form : Form) (cet : Cet) (jt dflt : Kraken.Label) (cases : List Kraken.Label)
    (r : Regs) : Linked (Mem 64 → Prop) where
  prog := checkCode r.idx cases.length dflt ++ code form jt r cet
  clobbers := checkedClobbers form r
  data := [tableBlock form jt cases]
  externs := dflt :: jt :: cases
  landingPads := cet.landingPads cases
  pre lv A R s := cases.length < 2 ^ 31 ∧ RipFits (A dflt) (addrIn _ lv 2) ∧
    CodeFits form jt A (fun k => addrIn _ lv (2 + k)) ∧ EntriesFit form A jt cases ∧
    s.dmem =⋆ DataImage A (entries form cases) (A jt) ⋆ R
  post _ A _ s st := CheckedPost cases dflt r A s st
  spec Rs _ W _ i _ hsub A R hres s hs :=
    checked_runs Rs form jt dflt cases r cet (by have := hs.1; omega) W i hsub.get A hres R s
      hs.2.2.2

/-- **`Jump.table` as a frame body part**: its code as a `Frame.FnPart.dispatch` whose declared
targets are the cases, which `Frame.function` checks are `.L` labels of the body (its indirect
`jmp` is allowed only in such a part). `table_jumps` is the dispatch's obligation that its jump
reaches only those targets (for an in-bounds index). The table itself (`dataSections`) is
emitted apart, as for `Jump.table`. -/
def tablePart (form : Form) (cet : Cet) (jt : Kraken.Label) (cases : List Kraken.Label)
    (r : Regs) : Frame.FnPart :=
  .dispatch (table form cet jt cases r).toFragment cases

/-- **`Jump.tableChecked` as a frame body part** (see `tablePart`; `checked_runs` is its
obligation). `dflt`, reached by a `jae`, is not a declared target of the dispatch but a named
branch's target, so it follows `Frame.function`'s rule for those: a `.L` label of the body,
unless the frame has nothing to tear down, where it may also leave the function as a tail call
(to an ABI-compatible entry, the caller's obligation). With no cases every index takes the
default edge, so the part is a code part `jmp dflt`, with no indirect jump (and no table to
emit). -/
def tableCheckedPart (form : Form) (cet : Cet) (jt dflt : Kraken.Label)
    (cases : List Kraken.Label) (r : Regs) : Frame.FnPart :=
  if cases.isEmpty then
    .code { prog := [.instr (.regular .W64 .W64
      (.jmp (.rel (.sub (.label dflt) .after_current_instruction)) false) false)] }
  else .dispatch (tableChecked form cet jt dflt cases r).toFragment cases

end X86Asm.Jump
