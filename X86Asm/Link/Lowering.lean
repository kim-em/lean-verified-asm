/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Link.Model

/-!
# Lowering: every code model computes the same address

For each reference kind (`RefKind`), the code `CodeModel` emits under `nonPic`, `pie` and `pic`
(`CodeModel.dataAddr`, `dataLoad`, `call`, `funcAddr`) computes the address the reference binds
to under the link model (`LinkCore.bind`), whichever access it uses: absolute, PC-relative,
or through the GOT. The same holds for the local-exec and initial-exec TLS sequences, which both
compute the symbol's address in the current thread (`LinkCore.tlsAddr`), in executables and in
shared libraries that opt into initial-exec (`iePic`).

**Statements.** Code is run at the start of a link unit `code ++ rest`: `rest` is the rest of
the unit, arbitrary, which defines the symbols the direct accesses reach (Kraken resolves
labels only within the program). `Runs R code rest P Q` says that from every state satisfying
`P`, the unit, linked against the resolver `R`, runs to the end of `code` in a state satisfying
`Q`; for code without labels, `rest = []` gives Kraken's `LinkedFragmentSpec`
(`Runs.linkedFragmentSpec`). The theorems assume:

* the image is mapped as laid out: the layout's labels are the unit's definitions
  (`hplace : ∀ l, label? l = M.defAddr l`), and the model is well formed (`LinkModel.Wf`);
* for GOT accesses, the loader filled the symbol's GOT slot with its binding
  (`LinkModel.GotReady`); for TLS, the thread's TLS state is well formed (`ThreadTls.Wf`),
  `fsBase` is its thread pointer, the TCB's first word points to itself, and the `gottpoff` slot
  holds the offset.

The theorems hold for every destination register (`regVal s r` is register `r`'s value). Kraken's
`kstep` does not compute with a symbolic register, so each sequence lemma does `cases r` and runs
the same script for each of the 16 registers.

An indirect name (`LinkCore.pre`: preemptible, or an undefined weak name that may be 0) is
reached through its GOT slot, also for calls (`call *sym@GOTPCREL(%rip)`), so the theorems cover
a binding to another module and a null binding alike. (A PLT call would not: `ld` resolves
`call w@PLT` to an absent hidden weak `w` to the image base; the code-model checker rejects
`@PLT` on undefined weak symbols, and the emitters use the PLT only for `__tls_get_addr`.)
`call_correct` also states the stack slot the return address is written to and that the rest
of memory is unchanged. A name bound to a definition in the unit although preemptible
(`LinkCore.inUnit`: a definition from another object of the executable, or a copy relocation
or a function's canonical PLT entry in a non-PIC executable) may also be reached directly, as
GCC's position-dependent code does: `dataAddr_copy_correct`, `dataLoad_copy_correct` and
`funcAddr_plt_correct` show that the direct sequences then compute the same binding as the GOT
access.

The general- and local-dynamic sequences, which call `__tls_get_addr`, are proved under a
callee contract in `X86Asm.Link.Tls`.
-/

@[expose] public section

-- The `EquivBEq`/`LawfulBEq (BitVec 64)` instances in the statements (under `⋆`) as elaborated
-- before this file was a `module` (issue #31), so that every statement is unchanged.
attribute [local instance high] Std.LawfulBEqOrd.equivBEq Std.LawfulBEqOrd.lawfulBEq

open VerifiedAsm
namespace X86Asm.Link

open Kraken (WellFormedLayout Labels label! label?)
open LinkModel
open VerifiedAsm.Link (ThreadTls LinkCore HasTls)

/-- `code`, at the start of the link unit `code ++ rest` linked against `R`, runs from every state
satisfying `P` to its end, in a state satisfying `Q` (see the module documentation). -/
def Runs (R : SymbolResolver) (code rest : Code) [WellFormedLayout (code ++ rest)]
    (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ s, P s → Eventually (step1 ((code ++ rest).toExecutable.withResolver R))
    (fun st => st.pc = (code ++ rest).toExecutable.addrOf code.length ∧ Q s st.data)
    ⟨s, (code ++ rest).toExecutable.startAddr⟩

/-! ## Arithmetic of the address computations -/

theorem rip_addr (X Y : Int64) :
    (BitVec.ofInt 64 X.toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Y - X).toInt).setWidth 64 =
      Y.toBitVec := by
  grind

theorem abs_addr (X : Int64) :
    (BitVec.ofInt 64 0 + BitVec.ofInt 64 0 + BitVec.ofInt 64 X.toInt).setWidth 64 = X.toBitVec := by
  simp

theorem fs_addr (b : BitVec 64) :
    b + (BitVec.ofInt 64 0 + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 0)).setWidth 64 = b := by
  simp

theorem load_bytes (x : UInt64) : BitVec.ofInt 64 (Int.ofBytes x.toBytes) = x.toBitVec := by
  simp [UInt64.toBytes, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem ptr_addr (x : UInt64) :
    (BitVec.ofInt 64 (BitVec.ofNat 64 (BitVec.ofInt 64 (Int.ofBytes x.toBytes)).toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 0)).setWidth 64 = x.toBitVec := by
  simp [UInt64.toBytes, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem offset_value (tp o : Int64) :
    UInt64.ofBitVec ((BitVec.ofInt 64 (BitVec.ofNat 64 tp.toUInt64.toBitVec.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 o.toInt).setWidth 64) = (tp + o).toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  simp

/-! ## The instruction sequences, written out

Kraken's `kstep` needs the instructions literally; each is the corresponding `Emit` sequence
(`rfl`). -/

namespace Seq

def absAddr (sym : Kraken.Label) (r : Reg64) : Code :=
  [.instr (.regular .W64 .W64 (.mov (.reg (.low r .W64)) (.imm (.label sym))) false)]

def ripAddr (sym : Kraken.Label) (r : Reg64) : Code :=
  [.instr (.regular .W64 .W64 (.lea (.low r .W64)
    { base := some .rip, idx := none, disp := .sub (.label sym) .after_current_instruction,
      seg := none }) false)]

def gotAddr (sym : Kraken.Label) (r : Reg64) : Code :=
  [.instr (.regular .W64 .W64 (.mov (.reg (.low r .W64)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := .sub (.sym .got sym) .after_current_instruction,
      seg := none }))) false)]

def absLoad (sym : Kraken.Label) (r : Reg64) : Code :=
  [.instr (.regular .W64 .W64 (.mov (.reg (.low r .W64)) (.regOrMem (.mem
    { base := none, idx := none, disp := .label sym, seg := none }))) false)]

def ripLoad (sym : Kraken.Label) (r : Reg64) : Code :=
  [.instr (.regular .W64 .W64 (.mov (.reg (.low r .W64)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := .sub (.label sym) .after_current_instruction,
      seg := none }))) false)]

def gotLoad (sym : Kraken.Label) (r : Reg64) : Code :=
  [.instr (.regular .W64 .W64 (.mov (.reg (.low r .W64)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := .sub (.sym .got sym) .after_current_instruction,
      seg := none }))) false),
   .instr (.regular .W64 .W64 (.mov (.reg (.low r .W64)) (.regOrMem (.mem
    { base := some (.reg r), idx := none, disp := .int64 0, seg := none }))) false)]

def directCall (sym : Kraken.Label) : Code :=
  [.instr (.regular .W64 .W64 (.call (.rel (.sub (.label sym) .after_current_instruction)) false)
    false)]

def gotCall (sym : Kraken.Label) : Code :=
  [.instr (.regular .W64 .W64 (.call (.mem
    { base := some .rip, idx := none, disp := .sub (.sym .got sym) .after_current_instruction,
      seg := none }) false) false)]

def localExec (sym : Kraken.Label) (r : Reg64) : Code :=
  [.instr (.regular .W64 .W64 (.mov (.reg (.low r .W64)) (.regOrMem (.mem
    { base := none, idx := none, disp := .int64 0, seg := some .fs }))) false),
   .instr (.regular .W64 .W64 (.lea (.low r .W64)
    { base := some (.reg r), idx := none, disp := .sym .tpoff sym, seg := none }) false)]

def initialExec (sym : Kraken.Label) (r : Reg64) : Code :=
  [.instr (.regular .W64 .W64 (.mov (.reg (.low r .W64)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := .sub (.sym .gottpoff sym) .after_current_instruction,
      seg := none }))) false),
   .instr (.regular .W64 .W64 (.add (.reg (.low r .W64)) (.regOrMem (.mem
    { base := none, idx := none, disp := .int64 0, seg := some .fs }))) false)]

example (sym : Kraken.Label) (r : Reg64) : Emit.addrSeq .abs sym r = absAddr sym r := rfl
example (sym : Kraken.Label) (r : Reg64) : Emit.addrSeq .pcrel sym r = ripAddr sym r := rfl
example (sym : Kraken.Label) (r : Reg64) : Emit.addrSeq .got sym r = gotAddr sym r := rfl
example (sym : Kraken.Label) (r : Reg64) : Emit.loadSeq .abs sym r = absLoad sym r := rfl
example (sym : Kraken.Label) (r : Reg64) : Emit.loadSeq .pcrel sym r = ripLoad sym r := rfl
example (sym : Kraken.Label) (r : Reg64) : Emit.loadSeq .got sym r = gotLoad sym r := rfl
example (sym : Kraken.Label) : Emit.callSeq .pcrel sym = directCall sym := rfl
example (sym : Kraken.Label) : Emit.callSeq .got sym = gotCall sym := rfl
example (sym : Kraken.Label) (r : Reg64) : Emit.tlsAddrSeq .localExec sym r = localExec sym r := rfl
example (sym : Kraken.Label) (r : Reg64) : Emit.tlsAddrSeq .initialExec sym r = initialExec sym r := rfl

end Seq

/-! ## Each sequence

Each theorem is for every destination register `r`: `cases r` and the same script for each. -/

/-- The value of the 64-bit register `r`. -/
def regVal (s : Reg64s) (r : Reg64) : UInt64 := UInt64.ofBitVec (s.get64 r)

@[simp] theorem regVal_rax (s : Reg64s) : regVal s .rax = s.rax := rfl

section Sequences

variable (R : SymbolResolver) (sym : Kraken.Label) (rest : Code)

theorem absAddr_runs (r : Reg64) [l : WellFormedLayout (Seq.absAddr sym r ++ rest)] (a : Int64)
    (hl : (Seq.absAddr sym r ++ rest).toExecutable.labels.label? sym = some a) :
    Runs R (Seq.absAddr sym r) rest (fun _ => True) (fun _ s' => regVal s'.regs r = a.toUInt64) := by
  have hl' := Labels.label!_of_label? hl
  cases r
  all_goals
    intro s _
    rw [← Kraken.Executable.addrOf_zero]
    sym =>
    kstep
    tactic =>
    refine .done _ ⟨rfl, ?_⟩
    simp only [hl', regVal, Reg64s.get64]
    rfl

theorem ripAddr_runs (r : Reg64) [l : WellFormedLayout (Seq.ripAddr sym r ++ rest)] (a : Int64)
    (hl : (Seq.ripAddr sym r ++ rest).toExecutable.labels.label? sym = some a) :
    Runs R (Seq.ripAddr sym r) rest (fun _ => True) (fun _ s' => regVal s'.regs r = a.toUInt64) := by
  have hl' := Labels.label!_of_label? hl
  cases r
  all_goals
    intro s _
    rw [← Kraken.Executable.addrOf_zero]
    sym =>
    kstep
    tactic =>
    refine .done _ ⟨rfl, ?_⟩
    simp only [hl', rip_addr, regVal, Reg64s.get64]
    rfl

theorem gotAddr_runs (r : Reg64) [l : WellFormedLayout (Seq.gotAddr sym r ++ rest)] (slot a : Int64)
    (hslot : R.symbol? .got sym = some slot) (Rest : DataMem → Prop) :
    Runs R (Seq.gotAddr sym r) rest (fun s => s.dmem =⋆ GotFilled slot a ⋆ Rest)
      (fun _ s' => regVal s'.regs r = a.toUInt64) := by
  cases r
  all_goals
    intro s h_mem
    simp only [GotFilled] at h_mem
    rw [← Kraken.Executable.addrOf_zero]
    sym =>
    kstep
    case h_mem =>
      tactic =>
        dsimp only
        rw [rip_addr]
        ecancel
    case h_len => exact UInt64.toBytes_length _
    kstep
    tactic =>
    refine .done _ ⟨rfl, ?_⟩
    simp only [load_bytes, regVal, Reg64s.get64]

theorem absLoad_runs (r : Reg64) [l : WellFormedLayout (Seq.absLoad sym r ++ rest)] (a : Int64)
    (hl : (Seq.absLoad sym r ++ rest).toExecutable.labels.label? sym = some a) (v : UInt64)
    (Rest : DataMem → Prop) :
    Runs R (Seq.absLoad sym r) rest (fun s => s.dmem =⋆ Eq (v.At a.toBitVec) ⋆ Rest)
      (fun _ s' => regVal s'.regs r = v) := by
  have hl' := Labels.label!_of_label? hl
  cases r
  all_goals
    intro s h_mem
    rw [← Kraken.Executable.addrOf_zero]
    sym =>
    kstep
    case h_mem =>
      tactic =>
        dsimp only
        rw [abs_addr, hl']
        ecancel
    case h_len => exact UInt64.toBytes_length _
    kstep
    tactic =>
    refine .done _ ⟨rfl, ?_⟩
    simp [regVal, Reg64s.get64, UInt64.toBytes, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem ripLoad_runs (r : Reg64) [l : WellFormedLayout (Seq.ripLoad sym r ++ rest)] (a : Int64)
    (hl : (Seq.ripLoad sym r ++ rest).toExecutable.labels.label? sym = some a) (v : UInt64)
    (Rest : DataMem → Prop) :
    Runs R (Seq.ripLoad sym r) rest (fun s => s.dmem =⋆ Eq (v.At a.toBitVec) ⋆ Rest)
      (fun _ s' => regVal s'.regs r = v) := by
  have hl' := Labels.label!_of_label? hl
  cases r
  all_goals
    intro s h_mem
    rw [← Kraken.Executable.addrOf_zero]
    sym =>
    kstep
    case h_mem =>
      tactic =>
        dsimp only
        rw [rip_addr, hl']
        ecancel
    case h_len => exact UInt64.toBytes_length _
    kstep
    tactic =>
    refine .done _ ⟨rfl, ?_⟩
    simp [regVal, Reg64s.get64, UInt64.toBytes, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

/-- The 8 little-endian bytes of the return address `ret` a call pushes. -/
def retBytes (ret : Int64) : List UInt8 := Int.toBytes 8 ret.toInt

theorem directCall_runs [l : WellFormedLayout (Seq.directCall sym ++ rest)] (a : Int64)
    (hl : (Seq.directCall sym ++ rest).toExecutable.labels.label? sym = some a) (s : MachineData)
    (stack : List UInt8) (h_len : stack.length = 8) (Rest : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (stack.At (s.regs.rsp.toBitVec - 8#64)) ⋆ Rest) :
    Eventually (step1 ((Seq.directCall sym ++ rest).toExecutable.withResolver R))
      (fun st => st.pc = a ∧ st.data.regs.rsp = s.regs.rsp - 8 ∧
        st.data.dmem =⋆ Eq ((retBytes ((Seq.directCall sym ++ rest).toExecutable.addrOf 1)).At
          (s.regs.rsp.toBitVec - 8#64)) ⋆ Rest)
      ⟨s, (Seq.directCall sym ++ rest).toExecutable.startAddr⟩ := by
  have hl' := Labels.label!_of_label? hl
  rw [← Kraken.Executable.addrOf_zero]
  sym => kstep; tactic =>
  refine .done _ ⟨?_, ?_, ?_⟩
  · simp [hl']
  · simp (config := { zetaDelta := true })
  · exact Mem.storeInt_sep _ 8 stack Rest s.dmem ⟨h_mem, h_len⟩ _

theorem gotCall_runs [l : WellFormedLayout (Seq.gotCall sym ++ rest)] (slot a : Int64)
    (hslot : R.symbol? .got sym = some slot) (s : MachineData)
    (stack : List UInt8) (h_len : stack.length = 8) (Rest : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (stack.At (s.regs.rsp.toBitVec - 8#64)) ⋆ GotFilled slot a ⋆ Rest) :
    Eventually (step1 ((Seq.gotCall sym ++ rest).toExecutable.withResolver R))
      (fun st => st.pc = a ∧ st.data.regs.rsp = s.regs.rsp - 8 ∧
        st.data.dmem =⋆ Eq ((retBytes ((Seq.gotCall sym ++ rest).toExecutable.addrOf 1)).At
          (s.regs.rsp.toBitVec - 8#64)) ⋆ GotFilled slot a ⋆ Rest)
      ⟨s, (Seq.gotCall sym ++ rest).toExecutable.startAddr⟩ := by
  unfold GotFilled at h_mem ⊢
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  case h_mem =>
    tactic =>
      dsimp only
      rw [rip_addr]
      ecancel
  case h_len => exact UInt64.toBytes_length _
  kstep
  case bs => exact stack
  case R => exact (Eq (a.toUInt64.At slot.toBitVec) ⋆ Rest)
  case h_mem =>
    tactic =>
      dsimp (config := { zetaDelta := true }) only
      rw [Std.ExtHashMap.sep_assoc] at h_mem
      exact h_mem
  case h_len => exact h_len
  kstep
  tactic =>
  refine .done _ ⟨?_, ?_, ?_⟩
  · simp [load_bytes]
  · simp (config := { zetaDelta := true })
  · rw [Std.ExtHashMap.sep_assoc]
    exact Mem.storeInt_sep _ 8 stack _ s.dmem
      ⟨by rw [Std.ExtHashMap.sep_assoc] at h_mem; exact h_mem, h_len⟩ _

theorem localExec_runs (r : Reg64) [l : WellFormedLayout (Seq.localExec sym r ++ rest)]
    (tp o : Int64) (ho : R.symbol? .tpoff sym = some o) (Rest : DataMem → Prop) :
    Runs R (Seq.localExec sym r) rest
      (fun s => s.fsBase = tp.toUInt64 ∧ s.dmem =⋆ TcbSelf tp ⋆ Rest)
      (fun _ s' => regVal s'.regs r = (tp + o).toUInt64) := by
  cases r
  all_goals
    intro s ⟨hfs, h_mem⟩
    simp only [TcbSelf] at h_mem
    rw [← Kraken.Executable.addrOf_zero]
    sym =>
    kstep
    case h_mem =>
      tactic =>
        dsimp only
        rw [fs_addr, hfs]
        ecancel
    case h_len => exact UInt64.toBytes_length _
    kstep
    tactic =>
    refine .done _ ⟨rfl, ?_⟩
    simp only [load_bytes, regVal, Reg64s.get64]
    exact offset_value tp o

theorem gotLoad_runs (r : Reg64) [l : WellFormedLayout (Seq.gotLoad sym r ++ rest)] (slot a : Int64)
    (hslot : R.symbol? .got sym = some slot) (v : UInt64) (Rest : DataMem → Prop) :
    Runs R (Seq.gotLoad sym r) rest
      (fun s => s.dmem =⋆ GotFilled slot a ⋆ Eq (v.At a.toBitVec) ⋆ Rest)
      (fun _ s' => regVal s'.regs r = v) := by
  cases r
  all_goals
    intro s h_mem
    simp only [GotFilled] at h_mem
    rw [← Kraken.Executable.addrOf_zero]
    sym =>
    kstep
    case h_mem =>
      tactic =>
        dsimp only
        rw [rip_addr]
        ecancel
    case h_len => exact UInt64.toBytes_length _
    kstep
    case h_mem =>
      tactic =>
        dsimp only
        rw [ptr_addr, show a.toUInt64.toBitVec = a.toBitVec from rfl]
        rw [Std.ExtHashMap.sep_comm (Eq (a.toUInt64.At slot.toBitVec))] at h_mem
        ecancel
    case h_len => exact UInt64.toBytes_length _
    kstep
    tactic =>
    refine .done _ ⟨rfl, ?_⟩
    simp [regVal, Reg64s.get64, UInt64.toBytes, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem initialExec_runs (r : Reg64) [l : WellFormedLayout (Seq.initialExec sym r ++ rest)]
    (tp o slot : Int64) (hslot : R.symbol? .gottpoff sym = some slot) (Rest : DataMem → Prop) :
    Runs R (Seq.initialExec sym r) rest
      (fun s => s.fsBase = tp.toUInt64 ∧ s.dmem =⋆ TcbSelf tp ⋆ GotTpoffFilled slot o ⋆ Rest)
      (fun _ s' => regVal s'.regs r = (tp + o).toUInt64) := by
  cases r
  all_goals
    intro s ⟨hfs, h_mem⟩
    simp only [TcbSelf, GotTpoffFilled] at h_mem
    rw [← Kraken.Executable.addrOf_zero]
    sym =>
    kstep
    case h_mem =>
      tactic =>
        dsimp only
        rw [rip_addr]
        rw [Std.ExtHashMap.sep_comm (Eq (tp.toUInt64.At tp.toBitVec))] at h_mem
        ecancel
    case h_len => exact UInt64.toBytes_length _
    kstep
    case h_mem =>
      tactic =>
        dsimp only
        rw [fs_addr, hfs]
        ecancel
    case h_len => exact UInt64.toBytes_length _
    kstep
    tactic =>
    refine .done _ ⟨rfl, ?_⟩
    simp only [regVal, Reg64s.get64]
    apply UInt64.toBitVec_inj.mp
    simp (config := { zetaDelta := true }) only [load_bytes]
    simp

/-- Without labels, `rest` may be empty: `Runs` is then `LinkedFragmentSpec`. -/
theorem gotLoad_spec (r : Reg64) [l : WellFormedLayout (Seq.gotLoad sym r)] (slot a : Int64)
    (hslot : R.symbol? .got sym = some slot) (v : UInt64) (Rest : DataMem → Prop) :
    LinkedFragmentSpec R (Seq.gotLoad sym r)
      (fun s => s.dmem =⋆ GotFilled slot a ⋆ Eq (v.At a.toBitVec) ⋆ Rest)
      (fun _ s' => regVal s'.regs r = v) :=
  gotLoad_runs R sym [] r (l := l) slot a hslot v Rest

end Sequences

/-! ## Lowering: the same address under every code model -/

/-- The loader assumption of an access through the GOT: `sym`'s slot (at `slot`) holds its
binding `a`. Direct accesses assume nothing of memory. -/
def LinkModel.GotReady (acc : Access) (slot a : Int64) (Rest : DataMem → Prop) : DataMem → Prop :=
  match acc with
  | .got => GotFilled slot a ⋆ Rest
  | .abs | .pcrel => Rest

/-- The loader assumption of a static TLS access: for initial-exec, the `gottpoff` slot (at
`slot`) holds the symbol's offset `o` from the thread pointer. -/
def LinkModel.TlsReady (m : TlsModel) (slot o : Int64) (Rest : DataMem → Prop) : DataMem → Prop :=
  match m with
  | .initialExec => GotTpoffFilled slot o ⋆ Rest
  | _ => Rest

variable {M : LinkModel} (hwf : M.Wf) {sym : Kraken.Label} {pre : Bool}
  (hpre : M.pre sym = pre) {rest : Code}

include hwf hpre in
/-- **Data address.** Under every code model, the code `CodeModel.dataAddr` emits leaves the
address `sym` binds to in `dst`: the unit's own definition when `sym` is direct (reached
absolutely or PC-relative), and the possibly interposed (or null) one through the GOT when it is
indirect. -/
theorem dataAddr_correct (cm : CodeModel) (dst : Reg64)
    [l : WellFormedLayout (CodeModel.dataAddr cm pre sym dst ++ rest)]
    (hplace : ∀ x,
      (CodeModel.dataAddr cm pre sym dst ++ rest).toExecutable.labels.label? x = M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a)
    (slot : Int64) (hslot : CodeModel.access cm pre .dataAddr = .got → M.got sym = some slot)
    (Rest : DataMem → Prop) :
    Runs M.resolver (CodeModel.dataAddr cm pre sym dst) rest
      (fun s => s.dmem =⋆ GotReady (CodeModel.access cm pre .dataAddr) slot a Rest)
      (fun _ s' => regVal s'.regs dst = a.toUInt64) := by
  have hdef : pre = false →
      (CodeModel.dataAddr cm pre sym dst ++ rest).toExecutable.labels.label? sym = some a := by
    intro h; rw [hplace, ← hwf.bind_local sym (hpre.trans h), hbind]
  cases pre <;> cases cm
  case false.nonPic => intro s _; exact absAddr_runs M.resolver sym rest dst (l := l) a (hdef rfl) s trivial
  case false.pie => intro s _; exact ripAddr_runs M.resolver sym rest dst (l := l) a (hdef rfl) s trivial
  case false.pic => intro s _; exact ripAddr_runs M.resolver sym rest dst (l := l) a (hdef rfl) s trivial
  all_goals exact gotAddr_runs M.resolver sym rest dst (l := l) slot a (hslot rfl) Rest

/-- The function-address sequences are the data-address ones. -/
theorem funcAddr_eq (cm : CodeModel) (pre : Bool) (sym : Kraken.Label) (dst : Reg64) :
    CodeModel.funcAddr cm pre sym dst = CodeModel.dataAddr cm pre sym dst := rfl

include hwf hpre in
/-- **Function address**, as for data. -/
theorem funcAddr_correct (cm : CodeModel) (dst : Reg64)
    [l : WellFormedLayout (CodeModel.funcAddr cm pre sym dst ++ rest)]
    (hplace : ∀ x,
      (CodeModel.funcAddr cm pre sym dst ++ rest).toExecutable.labels.label? x = M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a)
    (slot : Int64) (hslot : CodeModel.access cm pre .funcAddr = .got → M.got sym = some slot)
    (Rest : DataMem → Prop) :
    Runs M.resolver (CodeModel.funcAddr cm pre sym dst) rest
      (fun s => s.dmem =⋆ GotReady (CodeModel.access cm pre .funcAddr) slot a Rest)
      (fun _ s' => regVal s'.regs dst = a.toUInt64) :=
  dataAddr_correct hwf hpre cm dst (l := l) hplace a hbind slot hslot Rest

include hwf hpre in
/-- **Data load.** Under every code model, `CodeModel.dataLoad` loads the 64 bits at the
address `sym` binds to. -/
theorem dataLoad_correct (cm : CodeModel) (dst : Reg64)
    [l : WellFormedLayout (CodeModel.dataLoad cm pre sym dst ++ rest)]
    (hplace : ∀ x,
      (CodeModel.dataLoad cm pre sym dst ++ rest).toExecutable.labels.label? x = M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a)
    (slot : Int64) (hslot : CodeModel.access cm pre .dataLoad = .got → M.got sym = some slot)
    (v : UInt64) (Rest : DataMem → Prop) :
    Runs M.resolver (CodeModel.dataLoad cm pre sym dst) rest
      (fun s => s.dmem =⋆
        GotReady (CodeModel.access cm pre .dataLoad) slot a (Eq (v.At a.toBitVec) ⋆ Rest))
      (fun _ s' => regVal s'.regs dst = v) := by
  have hdef : pre = false →
      (CodeModel.dataLoad cm pre sym dst ++ rest).toExecutable.labels.label? sym = some a := by
    intro h; rw [hplace, ← hwf.bind_local sym (hpre.trans h), hbind]
  cases pre <;> cases cm
  case false.nonPic => exact absLoad_runs M.resolver sym rest dst (l := l) a (hdef rfl) v Rest
  case false.pie => exact ripLoad_runs M.resolver sym rest dst (l := l) a (hdef rfl) v Rest
  case false.pic => exact ripLoad_runs M.resolver sym rest dst (l := l) a (hdef rfl) v Rest
  all_goals
    intro s hs
    refine gotLoad_runs M.resolver sym rest dst (l := l) slot a (hslot rfl) v Rest s ?_
    rw [Std.ExtHashMap.sep_assoc]; exact hs

include hwf hpre in
/-- **Call.** Under every code model, `CodeModel.call` pushes the return address (the address
`ret` after the call) into the 8 bytes below `%rsp`, leaves the rest of memory as it was, and
transfers control to the definition `sym` binds to: directly for a direct `sym`, and through
its GOT slot (filled by the loader) to the possibly interposed, or null, definition for an
indirect one.

The return address is that of the six-byte `call *sym@GOTPCREL(%rip)` as assembled. When `sym`
binds locally, GNU `ld` relaxes it to a five-byte direct call padded to six bytes, as selected
by `-z call-nop=…`. Only `ld`'s x86-64 default, `prefix-addr` (`addr32 call`, which still ends
at `ret`), is covered. Not covered: `suffix-nop` and `suffix-BYTE` (`call; nop`: the pushed
address is one byte before `ret`), and `prefix-BYTE` in general, since `ld` writes whatever byte
is requested (`prefix-0xf0` gives `lock call`, which faults before pushing anything). -/
theorem call_correct (cm : CodeModel) [l : WellFormedLayout (CodeModel.call cm pre sym ++ rest)]
    (hplace : ∀ x, (CodeModel.call cm pre sym ++ rest).toExecutable.labels.label? x = M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a)
    (slot : Int64) (hslot : CodeModel.access cm pre .call = .got → M.got sym = some slot)
    (s : MachineData)
    (stack : List UInt8) (h_len : stack.length = 8) (Rest : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (stack.At (s.regs.rsp.toBitVec - 8#64)) ⋆
      GotReady (CodeModel.access cm pre .call) slot a Rest) :
    let ret :=
      (CodeModel.call cm pre sym ++ rest).toExecutable.addrOf (CodeModel.call cm pre sym).length
    Eventually (step1 ((CodeModel.call cm pre sym ++ rest).toExecutable.withResolver M.resolver))
      (fun st => st.pc = a ∧ st.data.regs.rsp = s.regs.rsp - 8 ∧
        st.data.dmem =⋆ Eq ((retBytes ret).At (s.regs.rsp.toBitVec - 8#64)) ⋆
          GotReady (CodeModel.access cm pre .call) slot a Rest)
      ⟨s, (CodeModel.call cm pre sym ++ rest).toExecutable.startAddr⟩ := by
  have hdef : pre = false →
      (CodeModel.call cm pre sym ++ rest).toExecutable.labels.label? sym = some a := by
    intro h; rw [hplace, ← hwf.bind_local sym (hpre.trans h), hbind]
  cases pre
  · exact directCall_runs M.resolver sym rest (l := l) a (hdef rfl) s stack h_len Rest h_mem
  · change s.dmem =⋆ Eq (stack.At (s.regs.rsp.toBitVec - 8#64)) ⋆ (GotFilled slot a ⋆ Rest)
      at h_mem
    have h := gotCall_runs M.resolver sym rest (l := l) slot a (hslot rfl) s stack h_len Rest
      (by rw [← Std.ExtHashMap.sep_assoc] at h_mem; exact h_mem)
    refine eventually_weaken _ _ _ _ (fun st ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩) h
    change st.data.dmem =⋆ _ ⋆ (GotFilled slot a ⋆ Rest)
    rw [← Std.ExtHashMap.sep_assoc]; exact h3

include hwf in
/-- **Copy relocations: data address.** For a preemptible name bound to a definition in the
unit, a non-PIC executable (`M.inUnit sym`: the executable's copy of a shared library's data
object, or a definition from another of its objects), the direct sequences leave the address it
binds to in `dst`, as the GOT access of `dataAddr_correct` does from this or any other module
that looks the name up (`Wf.lookup`): the absolute `movq $sym, %dst` (the `nonPic` direct
lowering) and the PC-relative
`leaq sym(%rip), %dst` (the `pie` and `pic` direct lowering, which GCC's non-PIC code uses too).
The loader assumption is `Wf.sel_inUnit`: every reference binds to that definition. -/
theorem dataAddr_copy_correct (cm : CodeModel) (dst : Reg64) (hunit : M.inUnit sym = true)
    [l : WellFormedLayout (CodeModel.dataAddr cm false sym dst ++ rest)]
    (hplace : ∀ x,
      (CodeModel.dataAddr cm false sym dst ++ rest).toExecutable.labels.label? x = M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a) :
    Runs M.resolver (CodeModel.dataAddr cm false sym dst) rest (fun _ => True)
      (fun _ s' => regVal s'.regs dst = a.toUInt64) := by
  have hdef : (CodeModel.dataAddr cm false sym dst ++ rest).toExecutable.labels.label? sym =
      some a := by
    rw [hplace, ← hwf.bind_inUnit sym hunit, hbind]
  cases cm
  · exact absAddr_runs M.resolver sym rest dst (l := l) a hdef
  · exact ripAddr_runs M.resolver sym rest dst (l := l) a hdef
  · exact ripAddr_runs M.resolver sym rest dst (l := l) a hdef

include hwf in
/-- **Copy relocations: data load.** Likewise, the direct loads `movq sym, %dst` and
`movq sym(%rip), %dst` of a copied name load the 64 bits at its binding, the copy. -/
theorem dataLoad_copy_correct (cm : CodeModel) (dst : Reg64) (hunit : M.inUnit sym = true)
    [l : WellFormedLayout (CodeModel.dataLoad cm false sym dst ++ rest)]
    (hplace : ∀ x,
      (CodeModel.dataLoad cm false sym dst ++ rest).toExecutable.labels.label? x = M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a) (v : UInt64) (Rest : DataMem → Prop) :
    Runs M.resolver (CodeModel.dataLoad cm false sym dst) rest
      (fun s => s.dmem =⋆ Eq (v.At a.toBitVec) ⋆ Rest) (fun _ s' => regVal s'.regs dst = v) := by
  have hdef : (CodeModel.dataLoad cm false sym dst ++ rest).toExecutable.labels.label? sym =
      some a := by
    rw [hplace, ← hwf.bind_inUnit sym hunit, hbind]
  cases cm
  · exact absLoad_runs M.resolver sym rest dst (l := l) a hdef v Rest
  · exact ripLoad_runs M.resolver sym rest dst (l := l) a hdef v Rest
  · exact ripLoad_runs M.resolver sym rest dst (l := l) a hdef v Rest

include hwf in
/-- **Canonical PLT entries: function address.** For a preemptible function bound to a
definition in the unit, a non-PIC executable (`M.inUnit sym`: the canonical PLT entry `ld` makes
the function's address in every module, psABI *Function Addresses*, or a definition from another
of its objects), the direct sequences leave the address it binds to in `dst`, as the GOT access
of `funcAddr_correct` does from this or any other module that looks the name up (`Wf.lookup`):
`movq $sym, %dst` and `leaq sym(%rip), %dst`. The sequences are the data-address ones
(`funcAddr_eq`), so this is `dataAddr_copy_correct`. -/
theorem funcAddr_plt_correct (cm : CodeModel) (dst : Reg64) (hunit : M.inUnit sym = true)
    [l : WellFormedLayout (CodeModel.funcAddr cm false sym dst ++ rest)]
    (hplace : ∀ x,
      (CodeModel.funcAddr cm false sym dst ++ rest).toExecutable.labels.label? x = M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a) :
    Runs M.resolver (CodeModel.funcAddr cm false sym dst) rest (fun _ => True)
      (fun _ s' => regVal s'.regs dst = a.toUInt64) :=
  dataAddr_copy_correct hwf cm dst hunit (l := l) hplace a hbind

/-- **Thread-local address, static models.** Whenever `CodeModel.tlsAddr` uses a static TLS
model (local-exec or initial-exec: always under `nonPic` and `pie`, and under `pic` with the
`iePic` opt-in), it leaves the address of the thread-local `sym` in the thread `th` in `dst`
(`LinkCore.tlsAddr`, through its module's TLS block), given the thread's TLS state is well
formed (`ThreadTls.Wf`), `fsBase` is its thread pointer,
the TCB points to itself, and for initial-exec the loader filled the `gottpoff` slot. The
sequence is the one for the model's classification of `sym` (`M.pre sym`, which
`LinkCore.Agrees` ties to the symbol table), so local-exec is only certified for a direct
`sym`. -/
theorem tlsAddr_static_correct (th : ThreadTls) (hth : th.Wf M.toLinkCore) (cm : CodeModel)
    (iePic : Bool) (dst : Reg64)
    (hm : CodeModel.tlsModel cm (M.pre sym) iePic = .localExec ∨
      CodeModel.tlsModel cm (M.pre sym) iePic = .initialExec)
    [l : WellFormedLayout (CodeModel.tlsAddr cm (M.pre sym) sym dst iePic ++ rest)]
    (o : Int64) (ho : M.tpoff sym = some o) (t : Int64) (ht : M.tlsAddr th sym = some t)
    (slot : Int64)
    (hslot : CodeModel.tlsModel cm (M.pre sym) iePic = .initialExec → M.gottpoff sym = some slot)
    (Rest : DataMem → Prop) :
    Runs M.resolver (CodeModel.tlsAddr cm (M.pre sym) sym dst iePic) rest
      (fun s => s.fsBase = th.tp.toUInt64 ∧
        s.dmem =⋆ TcbSelf th.tp ⋆ TlsReady (CodeModel.tlsModel cm (M.pre sym) iePic) slot o Rest)
      (fun _ s' => regVal s'.regs dst = t.toUInt64) := by
  have htp : t = th.tp + o := by
    have := hth.static sym o ho; rw [ht] at this; exact Option.some.inj this
  subst htp
  unfold CodeModel.tlsAddr at l ⊢
  revert l hslot hm
  generalize CodeModel.tlsModel cm (M.pre sym) iePic = m
  intro hm l hslot
  rcases hm with rfl | rfl
  · exact localExec_runs M.resolver sym rest dst (l := l) th.tp o ho Rest
  · intro s ⟨hfs, hs⟩
    refine initialExec_runs M.resolver sym rest dst (l := l) th.tp o slot (hslot rfl) Rest s
      ⟨hfs, ?_⟩
    rw [Std.ExtHashMap.sep_assoc]; exact hs

/-- In executables every TLS access is static. -/
theorem tlsModel_exec (cm : CodeModel) (hcm : cm ≠ .pic) (pre iePic : Bool) :
    CodeModel.tlsModel cm pre iePic = .localExec ∨
      CodeModel.tlsModel cm pre iePic = .initialExec := by
  cases cm <;> cases pre <;> simp_all [CodeModel.tlsModel]

end X86Asm.Link
