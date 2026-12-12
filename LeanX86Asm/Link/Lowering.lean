/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Link.Model

/-!
# Lowering: every code model computes the same address

For each reference kind (`RefKind`), the code `CodeModel` emits under `nonPic`, `pie` and `pic`
(`CodeModel.dataAddr`, `dataLoad`, `call`, `funcAddr`) computes the address the reference binds
to under the link model (`LinkModel.bind`), whichever access it uses: absolute, PC-relative,
GOT or PLT. The same holds for the local-exec and initial-exec TLS sequences, which both
compute the symbol's address in the current thread (`LinkModel.tlsAddr`).

**Statements.** Code is run at the start of a link unit `code ++ rest`: `rest` is the rest of
the unit, arbitrary, which defines the symbols the direct accesses reach (Kraken resolves
labels only within the program). `Runs R code rest P Q` says that from every state satisfying
`P`, the unit, linked against the resolver `R`, runs to the end of `code` in a state satisfying
`Q`; for code without labels, `rest = []` gives Kraken's `LinkedFragmentSpec`
(`Runs.linkedFragmentSpec`). The theorems assume:

* the image is mapped as laid out: the layout's labels are the unit's definitions
  (`hplace : ∀ l, label? l = M.defAddr l`), and the model is well formed (`LinkModel.Wf`);
* for GOT accesses, the loader filled the symbol's GOT slot with its binding
  (`LinkModel.GotReady`); for TLS, `fsBase` is the thread pointer, the TCB's first word points
  to itself, and the `gottpoff` slot holds the offset.

The theorems are about the result register `%rax` (Kraken's `kstep` does not compute with a
symbolic register; the constructors take any register).

**Deferred.** The general-dynamic sequence's padding (`.byte 0x66`, `.byte 0x66, 0x66, 0x48`)
is data to Kraken, which does not execute byte directives, so it is not proved here; neither is
local-dynamic, which needs a callee contract for `__tls_get_addr` (`TlsGetAddrSpec` states one)
and reasoning across the call. The link oracle (`tests/link-oracle.sh`) runs both.
-/

namespace LeanX86Asm.Link

open Kraken (WellFormedLayout Labels label! label?)
open LinkModel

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
for `%rax` (`rfl`). -/

namespace Seq

def absAddr (sym : Kraken.Label) : Code :=
  [.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.imm (.label sym))) false)]

def ripAddr (sym : Kraken.Label) : Code :=
  [.instr (.regular .W64 .W64 (.lea (.low .rax .W64)
    { base := some .rip, idx := none, disp := .sub (.label sym) .after_current_instruction,
      seg := none }) false)]

def gotAddr (sym : Kraken.Label) : Code :=
  [.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := .sub (.sym .got sym) .after_current_instruction,
      seg := none }))) false)]

def absLoad (sym : Kraken.Label) : Code :=
  [.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem
    { base := none, idx := none, disp := .label sym, seg := none }))) false)]

def ripLoad (sym : Kraken.Label) : Code :=
  [.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := .sub (.label sym) .after_current_instruction,
      seg := none }))) false)]

def gotLoad (sym : Kraken.Label) : Code :=
  [.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := .sub (.sym .got sym) .after_current_instruction,
      seg := none }))) false),
   .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem
    { base := some (.reg .rax), idx := none, disp := .int64 0, seg := none }))) false)]

def directCall (sym : Kraken.Label) : Code :=
  [.instr (.regular .W64 .W64 (.call (.rel (.sub (.label sym) .after_current_instruction)) false)
    false)]

def pltCall (sym : Kraken.Label) : Code :=
  [.instr (.regular .W64 .W64 (.call (.rel (.sub (.sym .plt sym) .after_current_instruction))
    false) false)]

def localExec (sym : Kraken.Label) : Code :=
  [.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem
    { base := none, idx := none, disp := .int64 0, seg := some .fs }))) false),
   .instr (.regular .W64 .W64 (.lea (.low .rax .W64)
    { base := some (.reg .rax), idx := none, disp := .sym .tpoff sym, seg := none }) false)]

def initialExec (sym : Kraken.Label) : Code :=
  [.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem
    { base := none, idx := none, disp := .int64 0, seg := some .fs }))) false),
   .instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := .sub (.sym .gottpoff sym) .after_current_instruction,
      seg := none }))) false)]

example (sym : Kraken.Label) : Emit.addrSeq .abs sym .rax = absAddr sym := rfl
example (sym : Kraken.Label) : Emit.addrSeq .pcrel sym .rax = ripAddr sym := rfl
example (sym : Kraken.Label) : Emit.addrSeq .got sym .rax = gotAddr sym := rfl
example (sym : Kraken.Label) : Emit.loadSeq .abs sym .rax = absLoad sym := rfl
example (sym : Kraken.Label) : Emit.loadSeq .pcrel sym .rax = ripLoad sym := rfl
example (sym : Kraken.Label) : Emit.loadSeq .got sym .rax = gotLoad sym := rfl
example (sym : Kraken.Label) : Emit.callSeq .pcrel sym = directCall sym := rfl
example (sym : Kraken.Label) : Emit.callSeq .plt sym = pltCall sym := rfl
example (sym : Kraken.Label) : Emit.tlsAddrSeq .localExec sym .rax = localExec sym := rfl
example (sym : Kraken.Label) : Emit.tlsAddrSeq .initialExec sym .rax = initialExec sym := rfl

end Seq

/-! ## Each sequence -/

section Sequences

variable (R : SymbolResolver) (sym : Kraken.Label) (rest : Code)

theorem absAddr_runs [l : WellFormedLayout (Seq.absAddr sym ++ rest)] (a : Int64)
    (hl : (Seq.absAddr sym ++ rest).toExecutable.labels.label? sym = some a) :
    Runs R (Seq.absAddr sym) rest (fun _ => True) (fun _ s' => s'.regs.rax = a.toUInt64) := by
  intro s _
  have hl' := Labels.label!_of_label? hl
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp only [hl']
  rfl

theorem ripAddr_runs [l : WellFormedLayout (Seq.ripAddr sym ++ rest)] (a : Int64)
    (hl : (Seq.ripAddr sym ++ rest).toExecutable.labels.label? sym = some a) :
    Runs R (Seq.ripAddr sym) rest (fun _ => True) (fun _ s' => s'.regs.rax = a.toUInt64) := by
  intro s _
  have hl' := Labels.label!_of_label? hl
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp only [hl', rip_addr]
  rfl

theorem gotAddr_runs [l : WellFormedLayout (Seq.gotAddr sym ++ rest)] (slot a : Int64)
    (hslot : R.symbol? .got sym = some slot) (Rest : DataMem → Prop) :
    Runs R (Seq.gotAddr sym) rest (fun s => s.dmem =⋆ GotFilled slot a ⋆ Rest)
      (fun _ s' => s'.regs.rax = a.toUInt64) := by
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
  simp only [load_bytes]

theorem absLoad_runs [l : WellFormedLayout (Seq.absLoad sym ++ rest)] (a : Int64)
    (hl : (Seq.absLoad sym ++ rest).toExecutable.labels.label? sym = some a) (v : UInt64)
    (Rest : DataMem → Prop) :
    Runs R (Seq.absLoad sym) rest (fun s => s.dmem =⋆ Eq (v.At a.toBitVec) ⋆ Rest)
      (fun _ s' => s'.regs.rax = v) := by
  intro s h_mem
  have hl' := Labels.label!_of_label? hl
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
  simp [UInt64.toBytes, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem ripLoad_runs [l : WellFormedLayout (Seq.ripLoad sym ++ rest)] (a : Int64)
    (hl : (Seq.ripLoad sym ++ rest).toExecutable.labels.label? sym = some a) (v : UInt64)
    (Rest : DataMem → Prop) :
    Runs R (Seq.ripLoad sym) rest (fun s => s.dmem =⋆ Eq (v.At a.toBitVec) ⋆ Rest)
      (fun _ s' => s'.regs.rax = v) := by
  intro s h_mem
  have hl' := Labels.label!_of_label? hl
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
  simp [UInt64.toBytes, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem directCall_runs [l : WellFormedLayout (Seq.directCall sym ++ rest)] (a : Int64)
    (hl : (Seq.directCall sym ++ rest).toExecutable.labels.label? sym = some a) (s : MachineData)
    (stack : List UInt8) (h_len : stack.length = 8) (Rest : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (stack.At (s.regs.rsp.toBitVec - 8#64)) ⋆ Rest) :
    Eventually (step1 ((Seq.directCall sym ++ rest).toExecutable.withResolver R))
      (fun st => st.pc = a ∧ st.data.regs.rsp = s.regs.rsp - 8)
      ⟨s, (Seq.directCall sym ++ rest).toExecutable.startAddr⟩ := by
  have hl' := Labels.label!_of_label? hl
  rw [← Kraken.Executable.addrOf_zero]
  sym => kstep; tactic =>
  refine .done _ ⟨?_, ?_⟩
  · simp [hl']
  · simp (config := { zetaDelta := true })

theorem pltCall_runs [l : WellFormedLayout (Seq.pltCall sym ++ rest)] (a : Int64)
    (hplt : R.symbol? .plt sym = some a) (s : MachineData)
    (stack : List UInt8) (h_len : stack.length = 8) (Rest : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (stack.At (s.regs.rsp.toBitVec - 8#64)) ⋆ Rest) :
    Eventually (step1 ((Seq.pltCall sym ++ rest).toExecutable.withResolver R))
      (fun st => st.pc = a ∧ st.data.regs.rsp = s.regs.rsp - 8)
      ⟨s, (Seq.pltCall sym ++ rest).toExecutable.startAddr⟩ := by
  rw [← Kraken.Executable.addrOf_zero]
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true })

theorem localExec_runs [l : WellFormedLayout (Seq.localExec sym ++ rest)] (tp o : Int64)
    (ho : R.symbol? .tpoff sym = some o) (Rest : DataMem → Prop) :
    Runs R (Seq.localExec sym) rest
      (fun s => s.fsBase = tp.toUInt64 ∧ s.dmem =⋆ TcbSelf tp ⋆ Rest)
      (fun _ s' => s'.regs.rax = (tp + o).toUInt64) := by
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
  simp only [load_bytes]
  exact offset_value tp o

theorem gotLoad_runs [l : WellFormedLayout (Seq.gotLoad sym ++ rest)] (slot a : Int64)
    (hslot : R.symbol? .got sym = some slot) (v : UInt64) (Rest : DataMem → Prop) :
    Runs R (Seq.gotLoad sym) rest
      (fun s => s.dmem =⋆ GotFilled slot a ⋆ Eq (v.At a.toBitVec) ⋆ Rest)
      (fun _ s' => s'.regs.rax = v) := by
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
  simp [UInt64.toBytes, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem initialExec_runs [l : WellFormedLayout (Seq.initialExec sym ++ rest)] (tp o slot : Int64)
    (hslot : R.symbol? .gottpoff sym = some slot) (Rest : DataMem → Prop) :
    Runs R (Seq.initialExec sym) rest
      (fun s => s.fsBase = tp.toUInt64 ∧ s.dmem =⋆ TcbSelf tp ⋆ GotTpoffFilled slot o ⋆ Rest)
      (fun _ s' => s'.regs.rax = (tp + o).toUInt64) := by
  intro s ⟨hfs, h_mem⟩
  simp only [TcbSelf, GotTpoffFilled] at h_mem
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
  case h_mem =>
    tactic =>
      dsimp only
      rw [rip_addr]
      rw [Std.ExtHashMap.sep_comm (Eq (tp.toUInt64.At tp.toBitVec))] at h_mem
      ecancel
  case h_len => exact UInt64.toBytes_length _
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_⟩
  apply UInt64.toBitVec_inj.mp
  simp (config := { zetaDelta := true }) only [load_bytes]
  simp [BitVec.add_comm]

/-- Without labels, `rest` may be empty: `Runs` is then `LinkedFragmentSpec`. -/
theorem gotLoad_spec [l : WellFormedLayout (Seq.gotLoad sym)] (slot a : Int64)
    (hslot : R.symbol? .got sym = some slot) (v : UInt64) (Rest : DataMem → Prop) :
    LinkedFragmentSpec R (Seq.gotLoad sym)
      (fun s => s.dmem =⋆ GotFilled slot a ⋆ Eq (v.At a.toBitVec) ⋆ Rest)
      (fun _ s' => s'.regs.rax = v) :=
  gotLoad_runs R sym [] (l := l) slot a hslot v Rest

end Sequences

/-- An assumed contract for `__tls_get_addr` (psABI TLS supplement), for the dynamic TLS models:
entered at `tga` with `%rdi` pointing to a `tls_index` (module `m`, offset `off`) and the return
address `ra` on top of the stack, it returns to `ra`, with the stack popped, and leaves the
address of `off` in module `m`'s TLS block for this thread in `%rax`. Not used by a proof yet
(see the module documentation). -/
def TlsGetAddrSpec (E : Executable) (M : LinkModel) (tga : Int64) : Prop :=
  ∀ (s : MachineData) (m off b ra : Int64) (Rest : DataMem → Prop), M.tlsBlock m = some b →
    (s.dmem =⋆ Eq (m.toUInt64.At s.regs.rdi.toBitVec) ⋆
      Eq (off.toUInt64.At (s.regs.rdi.toBitVec + 8#64)) ⋆ Eq (ra.toUInt64.At s.regs.rsp.toBitVec) ⋆
      Rest) →
    Eventually (step1 E)
      (fun st => st.pc = ra ∧ st.data.regs.rax = (b + off).toUInt64 ∧
        st.data.regs.rsp = s.regs.rsp + 8)
      ⟨s, tga⟩

/-! ## Lowering: the same address under every code model -/

/-- The loader assumption of an access through the GOT: `sym`'s slot (at `slot`) holds its
binding `a`. Direct accesses assume nothing of memory. -/
def LinkModel.GotReady (acc : Access) (slot a : Int64) (Rest : DataMem → Prop) : DataMem → Prop :=
  match acc with
  | .got | .plt => GotFilled slot a ⋆ Rest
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
address `sym` binds to in `%rax`: the unit's own definition when `sym` is not preemptible
(reached absolutely or PC-relative), and the possibly interposed one through the GOT when it
is. -/
theorem dataAddr_correct (cm : CodeModel) [l : WellFormedLayout (cm.dataAddr pre sym .rax ++ rest)]
    (hplace : ∀ x, (cm.dataAddr pre sym .rax ++ rest).toExecutable.labels.label? x = M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a)
    (slot : Int64) (hslot : cm.access pre .dataAddr = .got → M.got sym = some slot)
    (Rest : DataMem → Prop) :
    Runs M.resolver (cm.dataAddr pre sym .rax) rest
      (fun s => s.dmem =⋆ GotReady (cm.access pre .dataAddr) slot a Rest)
      (fun _ s' => s'.regs.rax = a.toUInt64) := by
  have hdef : pre = false →
      (cm.dataAddr pre sym .rax ++ rest).toExecutable.labels.label? sym = some a := by
    intro h; rw [hplace, ← hwf.bind_local sym (hpre.trans h), hbind]
  cases pre <;> cases cm
  case false.nonPic => intro s _; exact absAddr_runs M.resolver sym rest (l := l) a (hdef rfl) s trivial
  case false.pie => intro s _; exact ripAddr_runs M.resolver sym rest (l := l) a (hdef rfl) s trivial
  case false.pic => intro s _; exact ripAddr_runs M.resolver sym rest (l := l) a (hdef rfl) s trivial
  all_goals exact gotAddr_runs M.resolver sym rest (l := l) slot a (hslot rfl) Rest

/-- The function-address sequences are the data-address ones. -/
theorem funcAddr_eq (cm : CodeModel) (pre : Bool) (sym : Kraken.Label) (dst : Reg64) :
    cm.funcAddr pre sym dst = cm.dataAddr pre sym dst := rfl

include hwf hpre in
/-- **Function address**, as for data. -/
theorem funcAddr_correct (cm : CodeModel) [l : WellFormedLayout (cm.funcAddr pre sym .rax ++ rest)]
    (hplace : ∀ x, (cm.funcAddr pre sym .rax ++ rest).toExecutable.labels.label? x = M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a)
    (slot : Int64) (hslot : cm.access pre .funcAddr = .got → M.got sym = some slot)
    (Rest : DataMem → Prop) :
    Runs M.resolver (cm.funcAddr pre sym .rax) rest
      (fun s => s.dmem =⋆ GotReady (cm.access pre .funcAddr) slot a Rest)
      (fun _ s' => s'.regs.rax = a.toUInt64) :=
  dataAddr_correct hwf hpre cm (l := l) hplace a hbind slot hslot Rest

include hwf hpre in
/-- **Data load.** Under every code model, `CodeModel.dataLoad` loads the 64 bits at the
address `sym` binds to. -/
theorem dataLoad_correct (cm : CodeModel) [l : WellFormedLayout (cm.dataLoad pre sym .rax ++ rest)]
    (hplace : ∀ x, (cm.dataLoad pre sym .rax ++ rest).toExecutable.labels.label? x = M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a)
    (slot : Int64) (hslot : cm.access pre .dataLoad = .got → M.got sym = some slot)
    (v : UInt64) (Rest : DataMem → Prop) :
    Runs M.resolver (cm.dataLoad pre sym .rax) rest
      (fun s => s.dmem =⋆ GotReady (cm.access pre .dataLoad) slot a (Eq (v.At a.toBitVec) ⋆ Rest))
      (fun _ s' => s'.regs.rax = v) := by
  have hdef : pre = false →
      (cm.dataLoad pre sym .rax ++ rest).toExecutable.labels.label? sym = some a := by
    intro h; rw [hplace, ← hwf.bind_local sym (hpre.trans h), hbind]
  cases pre <;> cases cm
  case false.nonPic => exact absLoad_runs M.resolver sym rest (l := l) a (hdef rfl) v Rest
  case false.pie => exact ripLoad_runs M.resolver sym rest (l := l) a (hdef rfl) v Rest
  case false.pic => exact ripLoad_runs M.resolver sym rest (l := l) a (hdef rfl) v Rest
  all_goals
    intro s hs
    refine gotLoad_runs M.resolver sym rest (l := l) slot a (hslot rfl) v Rest s ?_
    rw [Std.ExtHashMap.sep_assoc]; exact hs

include hwf hpre in
/-- **Call.** Under every code model, `CodeModel.call` pushes the return address and transfers
control to the definition `sym` binds to: directly for a non-preemptible `sym`, and through the
PLT to the possibly interposed definition for a preemptible one. -/
theorem call_correct (cm : CodeModel) [l : WellFormedLayout (cm.call pre sym ++ rest)]
    (hplace : ∀ x, (cm.call pre sym ++ rest).toExecutable.labels.label? x = M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a) (s : MachineData)
    (stack : List UInt8) (h_len : stack.length = 8) (Rest : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (stack.At (s.regs.rsp.toBitVec - 8#64)) ⋆ Rest) :
    Eventually (step1 ((cm.call pre sym ++ rest).toExecutable.withResolver M.resolver))
      (fun st => st.pc = a ∧ st.data.regs.rsp = s.regs.rsp - 8)
      ⟨s, (cm.call pre sym ++ rest).toExecutable.startAddr⟩ := by
  have hdef : pre = false →
      (cm.call pre sym ++ rest).toExecutable.labels.label? sym = some a := by
    intro h; rw [hplace, ← hwf.bind_local sym (hpre.trans h), hbind]
  cases pre
  · exact directCall_runs M.resolver sym rest (l := l) a (hdef rfl) s stack h_len Rest h_mem
  · exact pltCall_runs M.resolver sym rest (l := l) a hbind s stack h_len Rest h_mem

include hwf in
/-- **Thread-local address, executables.** Under `nonPic` and `pie`, `CodeModel.tlsAddr` leaves
the address of the thread-local `sym` in this thread in `%rax` (`LinkModel.tlsAddr`, through its
module's TLS block), by local-exec for a non-preemptible symbol and initial-exec for a
preemptible one, given `fsBase` is the thread pointer and the TCB points to itself. -/
theorem tlsAddr_exec_correct (cm : CodeModel) (hcm : cm ≠ .pic) (pre : Bool)
    [l : WellFormedLayout (cm.tlsAddr pre sym .rax ++ rest)]
    (o : Int64) (ho : M.tpoff sym = some o) (t : Int64) (ht : M.tlsAddr sym = some t)
    (slot : Int64) (hslot : cm.tlsModel pre = .initialExec → M.gottpoff sym = some slot)
    (Rest : DataMem → Prop) :
    Runs M.resolver (cm.tlsAddr pre sym .rax) rest
      (fun s => s.fsBase = M.tp.toUInt64 ∧
        s.dmem =⋆ TcbSelf M.tp ⋆ TlsReady (cm.tlsModel pre) slot o Rest)
      (fun _ s' => s'.regs.rax = t.toUInt64) := by
  have htp : t = M.tp + o := by
    have := hwf.tls_static sym o ho; rw [ht] at this; exact Option.some.inj this
  subst htp
  cases cm
  case pic => exact absurd rfl hcm
  all_goals cases pre
  all_goals first
    | exact localExec_runs M.resolver sym rest (l := l) M.tp o ho Rest
    | intro s ⟨hfs, hs⟩
      refine initialExec_runs M.resolver sym rest (l := l) M.tp o slot (hslot rfl) Rest s ⟨hfs, ?_⟩
      rw [Std.ExtHashMap.sep_assoc]; exact hs

end LeanX86Asm.Link
