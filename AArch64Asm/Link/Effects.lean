/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Link.Tls
public import AArch64Asm.Link.LibAtomic
public import VerifiedAsm.Writes
public import AArch64Asm.Effect
public import AArch64Asm.Atomic.Retry
import all Kraken.Separation

/-!
# The TLS sequences' and libatomic calls' writes, over raw effects (milestone 20, step 20.22)

The calls' own instructions write nothing, pointwise: every raw path of a step of the TLS
sequences (`Emit.tlsAddrSeq`: `mrs`, the `add` forms, `adrp`, the GOT or descriptor `ldr`, the
descriptor's `blr`) and of a libatomic call's setup and `bl`, unlinked or linked, makes no write
requirement, and its next state keeps the monitor, the known bytes and the UNKNOWN ones
(`Quiet`, `Kept`). So does every prefix of local-exec and initial-exec, and of the descriptor
sequence up to the resolver's entry and from its return.

Across an opaque call the claims are the contracts' only:

* **The TLSDESC resolver** (`tlsDesc_frame`): the bytes outside the loader's memory `Lp` and the
  stack allowance are as at the sequence's start, and the UNKNOWN bytes outside `Lp` too, as
  `TlsDescRet` gives them; there is no raw write bound across the call.
* **The veneer** (`VeneerW`): a linked call through a linker stub takes the raw-prefix premise
  that the stub makes no write requirement before it reaches the callee, beside `Veneer`; a
  direct call has none (`VeneerW.refl`).
* **The callee**: the `*Ret` contracts, as stated. One projection is stated because callers use
  it (`LibBack.eq_frame`, `LibBack.eq_frame_cas`): when the caller frames by equality,
  `F = Eq m ⋆ F'`, the bytes of `m` are back at the block's end as they were before the setup.
  It says nothing about the callee's accesses before it returns.
-/

open Kraken (WellFormedLayout)
open Kraken.AArch64
open VerifiedAsm VerifiedAsm.Writes VerifiedAsm.Link

@[expose] public section

namespace AArch64Asm.Link

/-! ## Quiet trees -/

/-- **A quiet tree**: no write requirement and no `exclusive_pass` on any of its paths, and every
next state satisfies `P`. -/
inductive Quiet (P : MachineState → Prop) : Kraken.Effects MachineData → Prop
  | done {st : MachineState} : P st → Quiet P (.done st)
  | reject {t : Kraken.Effects MachineData} : IsReject t → Quiet P t
  | undefined {α : Type} [Kraken.NondetSupportingType α] {k : α → Kraken.Effects MachineData} :
      (∀ v, Quiet P (k v)) → Quiet P (.undefined k)
  | read {sp : Span} {k : Unit → Kraken.Effects MachineData} :
      Quiet P (k ()) → Quiet P (.require_read_access sp k)
  | exec {sp : Std.Rco Int64} {k : Unit → Kraken.Effects MachineData} :
      Quiet P (k ()) → Quiet P (.require_exec_access sp k)

/-- **A quiet tree's paths** require no write, and end in states satisfying `P`. -/
theorem Quiet.path {P : MachineState → Prop} {t : Kraken.Effects MachineData} {ns : List Node}
    {o : Outcome MachineData} (hq : Quiet P t) (hp : Writes.Path t ns o) :
    required ns = [] ∧ ∀ t', o = .next t' → P t' := by
  induction hp with
  | done st =>
    refine ⟨rfl, fun t' h => ?_⟩
    cases h
    cases hq with
    | done h => exact h
    | reject h => cases h
  | reject _ => exact ⟨rfl, fun _ h => by cases h⟩
  | undefined v _ ih =>
    cases hq with
    | undefined h => exact ih (h v)
    | reject h => cases h
  | pass b _ ih => cases hq with | reject h => cases h
  | read _ ih =>
    cases hq with
    | read h => exact ih h
    | reject h => cases h
  | write _ ih => cases hq with | reject h => cases h
  | exec _ ih =>
    cases hq with
    | exec h => exact ih h
    | reject h => cases h

/-- The next state keeps the monitor, the known bytes and the UNKNOWN ones of `s`. -/
abbrev Kept (s : MachineData) (st : MachineState) : Prop :=
  st.data.excl = s.excl ∧ st.data.dmem = s.dmem ∧ st.data.unknownMem = s.unknownMem

theorem quiet_readBytes {P : MachineState → Prop} (s : MachineData) :
    ∀ (n : Nat) (addr : BitVec 64) (k : List UInt8 → Kraken.Effects MachineData),
      (∀ bs, Quiet P (k bs)) → Quiet P (s.readBytes addr n k)
  | 0, _, _, h => by simp only [MachineData.readBytes]; exact h _
  | n + 1, addr, k, h => by
    simp only [MachineData.readBytes]
    split
    · exact quiet_readBytes s n _ _ fun _ => h _
    · exact .undefined fun _ => quiet_readBytes s n _ _ fun _ => h _

/-- **A load is quiet** when its continuation is, from the same state: it reads known, mapped
UNKNOWN or device memory, and the device's callback is a rejection. -/
theorem quiet_load {P : MachineState → Prop} (s : MachineData) (addr : BitVec 64) (w : MemWidth)
    (ret : w.type → MachineData → Kraken.Effects MachineData) (h : ∀ v, Quiet P (ret v s)) :
    Quiet P (s.load addr w ret) := by
  have body : Quiet P (match Mem.loadInt s.dmem addr w.bytes with
    | .some i => ret (.ofInt _ i) s
    | .none =>
      if s.mapped addr w.bytes then
        s.readBytes addr w.bytes fun bs => ret (.ofInt _ (Int.ofBytes bs)) s
      else s.deviceView fun view => .nonmem_load view addr w.bits
        (fun v dmem => ret v (s.afterDevice view dmem))) := by
    split
    · exact h _
    · split
      · exact quiet_readBytes s _ _ _ fun _ => h _
      · simp only [MachineData.deviceView]
        split
        · exact .reject trivial
        · exact .undefined fun _ => .reject trivial
  simp only [MachineData.load, Kraken.require_access]
  split
  · exact .read body
  · exact .read (.read body)

/-! ## Quiet directives -/

section

variable [PACFunction]

/-- One step of the directive `d` from `s`, with the continuations of a step (L3). -/
abbrev TT (L : Kraken.Labels) (R : SymbolResolver) (d : Directive) (s : MachineData)
    (q : Std.Rco Int64) (pc' : Int64) : Kraken.Effects MachineData :=
  @Directive.interp L _ R d s q (fun s' => .done ⟨s', pc'⟩) (fun a s' => .done ⟨s', a⟩)

/-- **A quiet instruction**: its step is quiet and keeps memory and the monitor, from every
state, under every layout and resolver. -/
def QuietInstr (d : Directive) : Prop :=
  ∃ i, d = .instr i ∧ ∀ L R s q pc', Quiet (Kept s) (TT L R d s q pc')

/-- The register-only instructions' step: the execute check, then the next state. -/
local macro "quiet_reg" : tactic =>
  `(tactic| (refine ⟨_, rfl, fun L R s q pc' => ?_⟩
             simp only [Emit.ins, Directive.interp, Instr.interp, Operation.interp]
             refine .exec ?_
             simp only [MachineData.setRegOrZr, MachineData.setRegOrSp]
             repeat' split
             all_goals exact .done ⟨rfl, rfl, rfl⟩))

theorem quiet_mrsTp (dst : XReg) : QuietInstr (Emit.mrsTp dst) := by
  unfold Emit.mrsTp; quiet_reg

theorem quiet_addImm (dst src : XReg) (t : ConstExpr) : QuietInstr (Emit.addImm dst src t) := by
  unfold Emit.addImm; quiet_reg

theorem quiet_addImmHi (dst src : XReg) (t : ConstExpr) :
    QuietInstr (Emit.addImmHi dst src t) := by
  unfold Emit.addImmHi; quiet_reg

theorem quiet_adrp (dst : XReg) (t : ConstExpr) : QuietInstr (Emit.adrp dst t) := by
  unfold Emit.adrp; quiet_reg

theorem quiet_addReg (dst n m : XReg) : QuietInstr (Emit.addReg dst n m) := by
  unfold Emit.addReg; quiet_reg

theorem quiet_blr (r : XReg) : QuietInstr (Emit.blr r) := by
  unfold Emit.blr; quiet_reg

/-- The GOT and descriptor `ldr`: a load, from any memory. -/
theorem quiet_ldr (dst base : XReg) (t : ConstExpr) : QuietInstr (Emit.ldr dst base t) := by
  refine ⟨_, rfl, fun L R s q pc' => ?_⟩
  simp only [Emit.ldr, Emit.ins, Directive.interp, Instr.interp, Operation.interp,
    AddrOrLit.interpLoad, AddrExpr.interpLoad, AddrExpr.checkSPAlignment]
  refine .exec (quiet_load _ _ _ _ fun v => ?_)
  simp only [AddrExpr.eval, MachineData.setRegOrZr]
  repeat' split
  all_goals exact .done ⟨rfl, rfl, rfl⟩

/-- **The TLS sequences' instructions are quiet**, under every model. -/
theorem quiet_tlsAddrSeq (m : TlsModel) (sym : Kraken.Label) (dst tmp : XReg) :
    ∀ d ∈ (Emit.tlsAddrSeq m sym dst tmp).prog, QuietInstr d := by
  intro d hd
  cases m <;>
    simp only [Emit.tlsAddrSeq, Emit.localExecSeq, Emit.initialExecSeq, Emit.descriptorSeq,
      List.mem_cons, List.not_mem_nil, or_false] at hd <;>
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact quiet_mrsTp _ | exact quiet_addImm _ _ _ | exact quiet_addImmHi _ _ _
    | exact quiet_adrp _ _ | exact quiet_addReg _ _ _ | exact quiet_blr _
    | exact quiet_ldr _ _ _

theorem quiet_movInto (r : XReg) (n : Nat) : ∀ d ∈ Frame.movInto r n, QuietInstr d := by
  intro d hd
  unfold Frame.movInto at hd
  split at hd
  · cases hd
  · simp only [List.mem_cons, List.mem_map] at hd
    rcases hd with rfl | ⟨_, -, rfl⟩ <;> quiet_reg

theorem quiet_setup (a : Block.Addr) (t : XReg) : ∀ d ∈ Block.setup a t, QuietInstr d := by
  intro d hd
  unfold Block.setup at hd
  split at hd
  · simp only [List.mem_singleton] at hd; subst hd; unfold Frame.addImm; quiet_reg
  · split at hd
    · simp only [List.mem_singleton] at hd; subst hd; unfold Frame.subImm; quiet_reg
    · simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact quiet_movInto _ _ d hd
      · quiet_reg

/-- **A libatomic call's setup is quiet.** -/
theorem quiet_setupProg (args : List (XReg × Atomic.Arg)) :
    ∀ d ∈ Atomic.setupProg args, QuietInstr d := by
  intro d hd
  simp only [Atomic.setupProg, List.mem_flatMap] at hd
  obtain ⟨⟨r, x⟩, -, hd⟩ := hd
  cases x with
  | imm v => exact quiet_movInto r v d hd
  | addr a => exact quiet_setup a r d hd

/-- **A libatomic call's `bl` is quiet**, unlinked (`LibCall.call`, to the symbol) and linked
(`Link.Seq.blRel`, by its displacement). -/
theorem quiet_call (c : Atomic.LibCall) : ∀ d ∈ c.call, QuietInstr d := by
  intro d hd
  simp only [Atomic.LibCall.call, Emit.callSeq, List.mem_singleton] at hd
  subst hd
  unfold Emit.bl; quiet_reg

theorem quiet_blRel (off : Int64) : ∀ d ∈ Link.Seq.blRel off, QuietInstr d := by
  intro d hd
  simp only [Link.Seq.blRel, List.mem_singleton] at hd
  subst hd
  quiet_reg

/-! ## Steps in a unit -/

end

variable {W : Code} [WellFormedLayout W] {R : SymbolResolver} {s : MachineData}
  {ns : List Node} {o : Outcome MachineData}

section

variable [PACFunction]

/-- **A quiet instruction's step**, at its directive of a unit under any resolver: no write
requirement on any raw path, and the next state keeps memory and the monitor. -/
theorem QuietInstr.step {k : Nat} {d : Directive} (hk : W[k]? = some d) (hq : QuietInstr d)
    (hp : Writes.Path (EffectMachine.eff (M := machine) R W.toExecutable
      ⟨s, W.toExecutable.addrOf k⟩) ns o) :
    required ns = [] ∧ ∀ t', o = .next t' → Kept s t' := by
  obtain ⟨i, rfl, hq⟩ := hq
  have he := effOf_at R hk (Atomic.size_pos_of_instr hk) s
  change Writes.Path (effOf _ _ _) ns o at hp
  rw [he] at hp
  exact (hq _ _ _ _ _).path hp

/-- **Every step of a TLS sequence** in a unit, under any resolver: no write requirement on any
raw path, and memory and the monitor kept. -/
theorem tlsAddrSeq_step {m : TlsModel} {sym : Kraken.Label} {dst tmp : XReg} {i j : Nat}
    (hk : Frame.CodeAt W i (Emit.tlsAddrSeq m sym dst tmp).prog)
    (hj : j < (Emit.tlsAddrSeq m sym dst tmp).prog.length)
    (hp : Writes.Path (EffectMachine.eff (M := machine) R W.toExecutable
      ⟨s, W.toExecutable.addrOf (i + j)⟩) ns o) :
    required ns = [] ∧ ∀ t', o = .next t' → Kept s t' :=
  QuietInstr.step (by rw [codeAt_get hk hj, List.getElem?_eq_getElem hj])
    (quiet_tlsAddrSeq m sym dst tmp _ (List.getElem_mem hj)) hp

/-- **Every step of a libatomic call**, unlinked (`LibCall.prog`: the setup and `bl sym`) in a
unit, under any resolver: no write requirement on any raw path, and memory and the monitor
kept. -/
theorem libCall_step {c : Atomic.LibCall} {i j : Nat} (hk : Frame.CodeAt W i c.prog)
    (hj : j < c.prog.length)
    (hp : Writes.Path (EffectMachine.eff (M := machine) R W.toExecutable
      ⟨s, W.toExecutable.addrOf (i + j)⟩) ns o) :
    required ns = [] ∧ ∀ t', o = .next t' → Kept s t' := by
  refine QuietInstr.step (by rw [codeAt_get hk hj, List.getElem?_eq_getElem hj]) ?_ hp
  have hm := List.getElem_mem hj
  simp only [Atomic.LibCall.prog, List.mem_append] at hm
  rcases hm with hm | hm
  · exact quiet_setupProg _ _ hm
  · exact quiet_call c _ hm

/-- **Every step of a linked libatomic call** (the setup and the linked `bl` of
`Link.libCall_through`'s unit), under any resolver: no write requirement on any raw path, and
memory and the monitor kept. -/
theorem libCallLinked_step {c : Atomic.LibCall} {off : Int64} {i j : Nat}
    (hk : Frame.CodeAt W i (Atomic.setupProg c.args ++ Link.Seq.blRel off))
    (hj : j < (Atomic.setupProg c.args ++ Link.Seq.blRel off).length)
    (hp : Writes.Path (EffectMachine.eff (M := machine) R W.toExecutable
      ⟨s, W.toExecutable.addrOf (i + j)⟩) ns o) :
    required ns = [] ∧ ∀ t', o = .next t' → Kept s t' := by
  refine QuietInstr.step (by rw [codeAt_get hk hj, List.getElem?_eq_getElem hj]) ?_ hp
  have hm := List.getElem_mem hj
  simp only [List.mem_append] at hm
  rcases hm with hm | hm
  · exact quiet_setupProg _ _ hm
  · exact quiet_blRel off _ hm

/-! ## Across the opaque calls -/

end

/-- **The TLSDESC resolver's frame**, at the descriptor sequence's end, from
`generalDynamic_runs`: when memory at the resolver's entry `st` is as at the sequence's start
`s`, and memory at the end `st'` as the resolver left it at its return `t'`, the known bytes
outside the loader's memory and the stack allowance are as at the start, and the UNKNOWN bytes
outside the loader's memory are too. -/
theorem tlsDesc_frame {M : LinkModel} {th th' : VerifiedAsm.Link.ThreadTls} {l : Kraken.Label}
    {fn arg ret : Int64}
    {n : Nat} {R' : DataMem → Prop} {Lp : BitVec 64 → Prop} {st t' st' : MachineState}
    (hret : M.TlsDescRet th th' l fn arg ret n R' Lp st t') (hin : memory st.data = memory s)
    (hout : memory st'.data = memory t'.data) :
    ∀ a, ¬ Lp a →
      (¬ LinkModel.InReserve n st.data.regs.SP.toBitVec a → st'.data.dmem[a]? = s.dmem[a]?) ∧
      st'.data.unknownMem[a]? = s.unknownMem[a]? := by
  obtain ⟨hi1, hi2⟩ := memory_eq_iff.mp hin
  obtain ⟨ho1, ho2⟩ := memory_eq_iff.mp hout
  intro a ha
  obtain ⟨hk, hu⟩ := hret.2.2.2.2.2.2.2 a ha
  exact ⟨fun hr => by rw [ho1, hk hr, hi1], by rw [ho2, hu, hi2]⟩

section

variable [PACFunction]

/-- **A write-free veneer**: `Veneer`, and on every logged prefix from the call target `T`
before the first arrival at `a`, the next step makes no write requirement. A linked call
through a linker stub takes it as a premise, as it takes `Veneer`: the stub is the linker's
code, which this model does not prove. -/
def VeneerW (R : SymbolResolver) (E : Kraken.AArch64.Executable) (T a : Int64)
    (P : DataMem → Prop) : Prop :=
  Veneer R E T a P ∧ ∀ s, P s.dmem → ∀ log st,
    ReachW machine R E (fun st => st.pc = a) ⟨s, T⟩ log st → st.pc ≠ a →
      ∀ ns o, Writes.Path (EffectMachine.eff (M := machine) R E st) ns o → required ns = []

/-- **A direct call has no veneer**, so none that writes. -/
theorem VeneerW.refl (R : SymbolResolver) (E : Kraken.AArch64.Executable) (a : Int64)
    (P : DataMem → Prop) : VeneerW R E a a P := by
  refine ⟨Veneer.refl R E a P, fun s _ log st h hne => ?_⟩
  have : st = ⟨s, a⟩ := by
    induction h with
    | refl => rfl
    | step _ hns _ ih => exact absurd (by rw [ih (by simp_all)]) hns
  exact absurd (by rw [this]) hne

/-! ## The callee: the equality-frame projection -/

end

/-- A memory separated into an equality part and a rest holds the part's bytes. -/
theorem getElem?_of_eq_sep {M x : Mem 64} {K : Mem 64 → Prop} (h : M =⋆ Eq x ⋆ K)
    {k : BitVec 64} (hk : k ∈ x) : M[k]? = x[k]? := by
  obtain ⟨y, z, hu, hi, rfl, -⟩ := h
  have hz : k ∉ z := fun hkz => by
    have : k ∈ x.inter z := by
      rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk, hkz⟩
    rw [hi] at this
    exact Std.ExtHashMap.not_mem_empty this
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union_of_not_mem_right hz]

/-- A memory of the contracts' shape (`frame_parts`), with the caller's frame `Eq m ⋆ F'`,
holds `m`'s bytes. -/
theorem getElem?_of_eqFrame {M : Mem 64} {Rs B S F' : Mem 64 → Prop} {pd m : Mem 64}
    (h : M =⋆ Rs ⋆ (B ⋆ (Eq pd ⋆ (S ⋆ (Eq m ⋆ F'))))) {k : BitVec 64} (hk : k ∈ m) :
    M[k]? = m[k]? := by
  rw [Std.ExtHashMap.sep_comm_l S (Eq m) F', Std.ExtHashMap.sep_comm_l (Eq pd) (Eq m),
    Std.ExtHashMap.sep_comm_l B (Eq m), Std.ExtHashMap.sep_comm_l Rs (Eq m)] at h
  exact getElem?_of_eq_sep h hk

/-- **The equality-frame projection** (`load_through`, `store_through`, `exchange_through`):
when the caller frames by equality, `F = Eq m ⋆ F'`, before the setup (`BuffersOk.reserved`) and
in the return contract, every byte of `m` is back at the block's end as before the setup. The
buffers `B` and `B'` may differ. -/
theorem LibBack.eq_frame {A : Nat} {Rs B B' S S' F' F'' : Mem 64 → Prop} {pd pd' m : Mem 64}
    {e : Int64} {s : MachineData} {t' : MachineState}
    (hs : s.dmem =⋆ Rs ⋆ (B ⋆ (Eq pd ⋆ (S ⋆ (Eq m ⋆ F')))))
    (h : LibBack A (B' ⋆ (Eq pd' ⋆ (S' ⋆ (Eq m ⋆ F'')))) e s t') {k : BitVec 64} (hk : k ∈ m) :
    t'.data.dmem[k]? = s.dmem[k]? := by
  rw [getElem?_of_eqFrame h.2.2.1 hk, getElem?_of_eqFrame hs hk]

/-- **The equality-frame projection for a compare-exchange** (`cas_through`),
likewise, on either outcome. -/
theorem LibBack.eq_frame_cas {A : Nat} {Rs B S S' F' F'' : Mem 64 → Prop} {pd pd' m : Mem 64}
    {O E D : BitVec 64} {cur exp des : List UInt8} {ok : Bool} {e : Int64} {s : MachineData}
    {t' : MachineState} (hs : s.dmem =⋆ Rs ⋆ (B ⋆ (Eq pd ⋆ (S ⋆ (Eq m ⋆ F')))))
    (h : LibBack A (CasBytes O E D cur exp des (Eq pd' ⋆ (S' ⋆ (Eq m ⋆ F''))) ok) e s t')
    {k : BitVec 64} (hk : k ∈ m) : t'.data.dmem[k]? = s.dmem[k]? := by
  have h' : t'.data.dmem =⋆ Kraken.Stack.Reserve A s.regs.SP.toBitVec ⋆
      ((fun _ => True) ⋆ (Eq pd' ⋆ (S' ⋆ (Eq m ⋆ F'')))) :=
    Std.ExtHashMap.sep_mono (fun _ hr => hr) (fun x hx => by
      unfold CasBytes at hx
      split at hx <;> exact Std.ExtHashMap.sep_mono (fun _ _ => trivial) (fun _ hf => hf) hx.2)
      h.2.2.1
  rw [getElem?_of_eqFrame h' hk, getElem?_of_eqFrame hs hk]

end AArch64Asm.Link
