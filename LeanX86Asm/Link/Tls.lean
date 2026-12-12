/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Link.Lowering
import LeanX86Asm.Tls
import LeanX86Asm.Step

/-!
# Thread-local access: the dynamic models, and `Tls.address`

The general- and local-dynamic sequences call `__tls_get_addr`, whose code is not ours (it is
in the dynamic linker). Their theorems are stated at the call boundary: they assume the callee
contract `TlsGetAddrContract` (the psABI's: given a `tls_index` pair, module `m` and offset
`off`, it returns `tlsBlock m + off`, as an ordinary System V function) in the unit the code runs
in, and prove everything else by stepping the instructions, the `call` included
(`tlsCall_step`), linked against the link model's resolver. The loader assumption is that the
GOT pair (`tlsld sym` or `tlsgd sym`) is filled (`TlsIndexFilled`).

* `localDynamic_runs`, `localDynamic_correct`: `leaq sym@tlsld(%rip), %rdi;
  call __tls_get_addr@PLT; leaq sym@dtpoff(%rax), %rax` leaves `LinkModel.tlsAddr sym` in
  `%rax`;
* `generalDynamic_runs`, `generalDynamic_correct`: the same for `leaq sym@tlsgd(%rip), %rdi;
  call __tls_get_addr@PLT` (`gdCore`). The emitted sequence also has the psABI's padding
  prefixes, which Kraken can only hold as data bytes and does not execute
  (`generalDynamic_padding`, `gdPrefix_not_executed`; `docs/KRAKEN.md`, milestone 10 gap 1):
  the theorem is about the instructions without them. Both prefixed instructions carry
  `REX.W`, which takes precedence over the `0x66` operand-size prefix (SDM Vol. 2A, 2.2.1.2),
  so they behave as the unprefixed ones; `tests/tls/bytes.sh` checks the bytes against `as`
  and `objdump`.

Both preconditions (`DynPre`) ask for a 16-byte aligned stack, DF clear, the return-address
slot and a reservation of `d` bytes for the callee owned below `%rsp`; both postconditions
(`DynPost`) keep `%rsp`, the callee-saved registers, DF, the segment bases and memory.

`address_static_correct`, `address_localDynamic` and `address_generalDynamic` relate
`Tls.address` to these and to `tlsAddr_static_correct` (local- and initial-exec).
-/

namespace LeanX86Asm.Link

open Kraken (WellFormedLayout Labels label! label?)
open Kraken.X64.Stack Kraken.X64.SysV
open LinkModel

/-- The loader filled the `tls_index` pair at `slot` (psABI TLS supplement): the module id `m`
and the offset `off`, two 8-byte words. -/
def TlsIndexFilled (slot m off : Int64) : DataMem → Prop :=
  Eq (m.toUInt64.At slot.toBitVec) ⋆ Eq (off.toUInt64.At (slot.toBitVec + 8#64))

/-- **The assumed contract of `__tls_get_addr`** (psABI TLS supplement; an ordinary System V
function): entered at `tga` by a call, with the System V entry conditions (`SysV.Call d`: the
return address `ra` on top of an aligned stack, DF clear, `d` bytes of stack reserved below it
for the callee, the rest of memory `R`) and `%rdi` pointing to a filled `tls_index` pair (module
`m`, offset `off`), it returns to `ra` with the System V exit conditions (`SysV.Ret d`: the
stack popped, callee-saved registers and DF as required, the index pair and `R` unchanged) and
`%rax` the address of `off` in module `m`'s TLS block for this thread (`tlsBlock m + off`); the
segment bases (the thread pointer) are unchanged. The run is in the whole executable `E` (the
unit, linked against the resolver). Memory the runtime allocates for dynamic TLS blocks is not
part of the modelled memory. -/
def TlsGetAddrContract (E : Executable) (M : LinkModel) (tga : Int64) (d : Nat) : Prop :=
  ∀ (t : MachineData) (slot m off b ra : Int64) (R : DataMem → Prop), M.tlsBlock m = some b →
    t.regs.rdi = slot.toUInt64 →
    Kraken.X64.SysV.Call d (TlsIndexFilled slot m off ⋆ R) ra t →
    Eventually (step1 E)
      (fun st => st.pc = ra ∧ Kraken.X64.SysV.Ret d (TlsIndexFilled slot m off ⋆ R) ra t st.data ∧
        st.data.regs.rax = (b + off).toUInt64 ∧ st.data.fsBase = t.fsBase ∧
        st.data.gsBase = t.gsBase)
      ⟨t, tga⟩


/-! ## Local-dynamic -/

theorem rsp_aligned_sub (x : BitVec 64) (h : x.toNat % 16 = 0) : (x - 8#64).toNat % 16 = 8 := by
  rw [BitVec.toNat_sub]
  have := x.isLt
  simp only [BitVec.toNat_ofNat] at *
  omega

/-- The state of the caller before a dynamic TLS sequence: the stack aligned for the call, DF
clear, the return-address slot and the `d` bytes below it free, the `tls_index` pair at `slot`,
and the rest of memory `R`. -/
def DynPre (d : Nat) (slot m off : Int64) (R : DataMem → Prop) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec.toNat % 16 = 0 ∧ s.df = false ∧
    (s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
      (Reserve d (s.regs.rsp.toBitVec - 8) ⋆ (TlsIndexFilled slot m off ⋆ R)))

/-- After a dynamic TLS sequence: `%rax` holds `t`, the stack pointer, the callee-saved
registers, DF and the thread pointer are as before, and so is memory (the return-address slot
and the reservation owned again). -/
def DynPost (d : Nat) (slot m off : Int64) (R : DataMem → Prop) (t : Int64) (s s' : MachineData) :
    Prop :=
  regVal s'.regs .rax = t.toUInt64 ∧ s'.regs.rsp = s.regs.rsp ∧ SavedRegs s s' ∧
    s'.df = false ∧ s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧
    (s'.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
      (Reserve d (s.regs.rsp.toBitVec - 8) ⋆ (TlsIndexFilled slot m off ⋆ R)))

/-- The `call __tls_get_addr@PLT` at index `k` of the unit `W`, from a state `s` in which `%rdi`
points to the index pair: under the callee's contract it returns to the next directive in a
state `s'` relating to `s` as `DynPost` (for the value `b + off`) says, apart from `%rax`'s
being `b + off`, everything but the caller-saved registers kept. -/
theorem tlsCall_step (W : Code) [WellFormedLayout W] (k : Nat) (hk : W[k]? = some Emit.tlsCall)
    {M : LinkModel} {tga : Int64} (htga : M.bind Emit.tlsGetAddr = some tga) {d : Nat}
    (hcallee : TlsGetAddrContract (W.toExecutable.withResolver M.resolver) M tga d)
    {slot m off b : Int64} (hb : M.tlsBlock m = some b) (R : DataMem → Prop) (s : MachineData)
    (hrdi : s.regs.rdi = slot.toUInt64) (hs : DynPre d slot m off R s)
    {post : MachineState → Prop}
    (hpost : ∀ s', s'.regs.rax = (b + off).toUInt64 → s'.regs.rsp = s.regs.rsp →
      SavedRegs s s' → s'.df = false → s'.fsBase = s.fsBase → s'.gsBase = s.gsBase →
      (s'.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
        (Reserve d (s.regs.rsp.toBitVec - 8) ⋆ (TlsIndexFilled slot m off ⋆ R))) →
      Eventually (step1 (W.toExecutable.withResolver M.resolver)) post
        ⟨s', W.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (W.toExecutable.withResolver M.resolver)) post
      ⟨s, W.toExecutable.addrOf k⟩ := by
  obtain ⟨hal, hdf, hm⟩ := hs
  obtain ⟨bs, hbs, hm1⟩ := Owned.elim hm
  refine step_at_withResolver M.resolver (k := k) hk ?_
  have hsym : @symbol! M.resolver .plt Emit.tlsGetAddr = tga :=
    SymbolResolver.symbol!_of_symbol? htga
  simp only [Emit.tlsCall, Emit.callq, Emit.ins, Directive.interp, Instr.interp,
    Kraken.Effects.All, Operation.interp, RelRegOrMem.interp, ConstExpr.interp!, hsym,
    Int64.add_sub_cancel_left]
  have e8 : s.regs.get64 Reg64.rsp - Width.W64.bytesv = s.regs.rsp.toBitVec - 8 := rfl
  rw [e8]
  rw [store_sep { s with regs := s.regs.set64 Reg64.rsp (s.regs.rsp.toBitVec - 8) } _ .W64 _ _
    bs _ hm1 hbs, Kraken.Effects.All_require_write_access]
  simp only [Kraken.Effects.All, Int64.ofBitVec_toBitVec]
  have hst := Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩
    (W.toExecutable.addrOf (k + 1)).toBitVec.toInt
  refine eventually_trans _ _ _ _ (hcallee _ slot m off b (W.toExecutable.addrOf (k + 1)) R hb
    ?_ ⟨?_, hdf, ?_⟩) ?_
  · exact hrdi
  · show (s.regs.rsp.toBitVec - 8).toNat % 16 = 8
    exact rsp_aligned_sub _ hal
  · exact hst
  · rintro ⟨s', pc⟩ ⟨hpc, ⟨hrsp, hdf', hsaved, hmem⟩, hrax, hfs, hgs⟩
    dsimp only at hpc hrsp hdf' hsaved hmem hrax hfs hgs
    subst hpc
    refine hpost s' hrax ?_ hsaved hdf' hfs hgs hmem
    apply UInt64.toBitVec_inj.mp
    rw [show s'.regs.rsp.toBitVec = _ from hrsp]
    show (s.regs.rsp.toBitVec - 8#64) + 8#64 = s.regs.rsp.toBitVec
    exact BitVec.sub_add_cancel _ _


theorem rip_value (X Y : Int64) :
    (BitVec.ofInt 64 (X.toInt + 0 + (Y - X).toInt)).zeroExtend 64 = Y.toBitVec := by
  have := rip_addr X Y
  simp only [BitVec.ofInt_add] at this ⊢
  simpa using this

theorem lea_rax_value (r : Reg64s) (b o : Int64) (hrax : r.rax = b.toUInt64) :
    regVal (r.set (Reg.low Reg64.rax Width.W64) (BitVec.zeroExtend Width.W64.bits
      (BitVec.ofInt Width.W64.bits
        ((@BitVec.toAddressSize ⟨.W64⟩ (r.get64 Reg64.rax)).signed + 0 + o.toInt)))) .rax =
      (b + o).toUInt64 := by
  have h1 : r.get64 .rax = b.toBitVec := by simp [Reg64s.get64, hrax]
  simp only [regVal, Reg64s.set, Regs.get64_set64_self, h1]
  apply UInt64.toBitVec_inj.mp
  simp [BitVec.toAddressSize, BitVec.signed, BitVec.take, BitVec.ofInt_add]

/-- `leaq sym@m(%rip), %rdi` at index `k`: `%rdi` gets the resolver's value of `sym@m`. -/
theorem tlsArg_step (W : Code) [WellFormedLayout W] (k : Nat) (R : SymbolResolver)
    (md : SymModifier) (sym : Kraken.Label) (hk : W[k]? = some (Emit.tlsArg md sym))
    (slot : Int64) (hslot : R.symbol? md sym = some slot) (s : MachineData)
    {post : MachineState → Prop}
    (h : Eventually (step1 (W.toExecutable.withResolver R)) post
      ⟨{ s with regs := s.regs.set64 .rdi slot.toBitVec }, W.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (W.toExecutable.withResolver R)) post ⟨s, W.toExecutable.addrOf k⟩ := by
  refine step_at_withResolver R (k := k) hk ?_
  have hsym : @symbol! R md sym = slot := SymbolResolver.symbol!_of_symbol? hslot
  simp only [Emit.tlsArg, Emit.leaq, Emit.ripRel, Emit.ins, Directive.interp, Instr.interp,
    Kraken.Effects.All, Operation.interp, AddrExpr.interp, ConstExpr.interp!, hsym,
    MachineData.setReg]
  rw [rip_value]
  exact h

/-- **Local-dynamic.** `leaq sym@tlsld(%rip), %rdi; call __tls_get_addr@PLT;
leaq sym@dtpoff(%rax), %rax` leaves `tlsBlock m + dtpoff sym` in `%rax`, where the loader filled
`sym`'s `tlsld` pair with its module `m` and offset zero, under the callee contract of
`__tls_get_addr` (`TlsGetAddrContract`) in the same unit. Everything a call may not change is
kept (`DynPost`). -/
theorem localDynamic_runs (sym : Kraken.Label) (dst : Reg64) (rest : Code)
    [l : WellFormedLayout (Emit.tlsAddrSeq .localDynamic sym dst ++ rest)]
    {M : LinkModel} {tga slot m b o : Int64} {d : Nat}
    (htga : M.bind Emit.tlsGetAddr = some tga) (hslot : M.tlsld sym = some slot)
    (hb : M.tlsBlock m = some b) (ho : M.dtpoff sym = some o)
    (hcallee : TlsGetAddrContract
      ((Emit.tlsAddrSeq .localDynamic sym dst ++ rest).toExecutable.withResolver M.resolver)
      M tga d)
    (R : DataMem → Prop) :
    Runs M.resolver (Emit.tlsAddrSeq .localDynamic sym dst) rest
      (DynPre d slot m 0 R) (DynPost d slot m 0 R (b + o)) := by
  intro s hs
  rw [← Kraken.Executable.addrOf_zero]
  refine tlsArg_step _ 0 M.resolver .tlsld sym rfl slot hslot s ?_
  obtain ⟨hal, hdf, hm⟩ := hs
  refine tlsCall_step _ 1 rfl htga hcallee (slot := slot) (off := 0) hb R
    { s with regs := s.regs.set64 .rdi slot.toBitVec } rfl ⟨hal, hdf, hm⟩ ?_
  intro s' hrax hrsp hsaved hdf' hfs hgs hmem
  refine step_at_withResolver M.resolver (k := 2)
    (d := Emit.leaq .rax (Emit.regAt .rax (.sym .dtpoff sym))) rfl ?_
  have hsym : @symbol! M.resolver .dtpoff sym = o := SymbolResolver.symbol!_of_symbol? ho
  simp only [Emit.leaq, Emit.regAt, Emit.ins, Directive.interp, Instr.interp,
    Kraken.Effects.All, Operation.interp, AddrExpr.interp, ConstExpr.interp!, hsym,
    MachineData.setReg]
  refine .done _ ⟨rfl, ?_, hrsp, hsaved, hdf', hfs, hgs, hmem⟩
  rw [Int64.add_zero] at hrax
  exact lea_rax_value _ b o hrax


/-! ## General-dynamic -/

/-- The general-dynamic sequence without its padding: `leaq sym@tlsgd(%rip), %rdi;
call __tls_get_addr@PLT`. -/
def gdCore (sym : Kraken.Label) : Code := [Emit.tlsArg .tlsgd sym, Emit.tlsCall]

/-- The emitted general-dynamic sequence is `gdCore` with the psABI's padding bytes (`0x66`
before the `leaq`, `0x66 0x66 0x48` before the `call`), which Kraken holds as data directives. -/
theorem generalDynamic_padding (sym : Kraken.Label) (dst : Reg64) :
    Emit.tlsAddrSeq .generalDynamic sym dst =
      [.byteArray Emit.gdPrefix, Emit.tlsArg .tlsgd sym, .byteArray Emit.gdInfix, Emit.tlsCall] ∧
    (Emit.tlsAddrSeq .generalDynamic sym dst).filter (fun d => !d matches .byteArray _) =
      gdCore sym := ⟨rfl, rfl⟩

/-- Kraken does not execute the padding: reaching the `0x66` byte is `unimplemented` (the CPU
decodes it as an operand-size prefix of the `leaq`, which `REX.W` overrides; SDM Vol. 2A,
2.2.1.2). This is why the padded sequence is proved as `gdCore`. -/
theorem gdPrefix_not_executed [Kraken.Labels] [SymbolResolver] (s : MachineData)
    (p : Std.Rco Int64) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    Directive.interp (.byteArray Emit.gdPrefix) s p next jmp =
      .unimplemented s!"Unimplemented: execution reached data block at {p.1}" := rfl

/-- **General-dynamic** (without the padding, see `generalDynamic_padding`):
`leaq sym@tlsgd(%rip), %rdi; call __tls_get_addr@PLT` leaves `tlsBlock m + off` in `%rax`,
where the loader filled `sym`'s `tlsgd` pair with its module `m` and offset `off`, under the
callee contract of `__tls_get_addr`. -/
theorem generalDynamic_runs (sym : Kraken.Label) (rest : Code)
    [l : WellFormedLayout (gdCore sym ++ rest)]
    {M : LinkModel} {tga slot m off b : Int64} {d : Nat}
    (htga : M.bind Emit.tlsGetAddr = some tga) (hslot : M.tlsgd sym = some slot)
    (hb : M.tlsBlock m = some b)
    (hcallee : TlsGetAddrContract ((gdCore sym ++ rest).toExecutable.withResolver M.resolver)
      M tga d)
    (R : DataMem → Prop) :
    Runs M.resolver (gdCore sym) rest (DynPre d slot m off R) (DynPost d slot m off R (b + off)) := by
  intro s hs
  rw [← Kraken.Executable.addrOf_zero]
  refine tlsArg_step _ 0 M.resolver .tlsgd sym rfl slot hslot s ?_
  obtain ⟨hal, hdf, hm⟩ := hs
  refine tlsCall_step _ 1 rfl htga hcallee (slot := slot) (off := off) hb R
    { s with regs := s.regs.set64 .rdi slot.toBitVec } rfl ⟨hal, hdf, hm⟩ ?_
  intro s' hrax hrsp hsaved hdf' hfs hgs hmem
  exact .done _ ⟨rfl, hrax, hrsp, hsaved, hdf', hfs, hgs, hmem⟩

/-! ## Against the link model's TLS address -/

theorem tlsAddr_of {M : LinkModel} {sym : Kraken.Label} {m b o : Int64}
    (hm : M.module sym = some m) (hb : M.tlsBlock m = some b) (ho : M.dtpoff sym = some o) :
    M.tlsAddr sym = some (b + o) := by
  simp [LinkModel.tlsAddr, hm, hb, ho]

/-- **Local-dynamic computes the symbol's address in this thread**, `LinkModel.tlsAddr`: the
`tlsld` pair holds `sym`'s module (the unit's own, `sym` being non-preemptible) and zero. -/
theorem localDynamic_correct (sym : Kraken.Label) (dst : Reg64) (rest : Code)
    [l : WellFormedLayout (Emit.tlsAddrSeq .localDynamic sym dst ++ rest)]
    {M : LinkModel} {tga slot m b o : Int64} {d : Nat}
    (htga : M.bind Emit.tlsGetAddr = some tga) (hslot : M.tlsld sym = some slot)
    (hm : M.module sym = some m) (hb : M.tlsBlock m = some b) (ho : M.dtpoff sym = some o)
    (hcallee : TlsGetAddrContract
      ((Emit.tlsAddrSeq .localDynamic sym dst ++ rest).toExecutable.withResolver M.resolver)
      M tga d)
    (R : DataMem → Prop) :
    M.tlsAddr sym = some (b + o) ∧
    Runs M.resolver (Emit.tlsAddrSeq .localDynamic sym dst) rest
      (DynPre d slot m 0 R) (DynPost d slot m 0 R (b + o)) :=
  ⟨tlsAddr_of hm hb ho, localDynamic_runs sym dst rest htga hslot hb ho hcallee R⟩

/-- **General-dynamic computes the symbol's address in this thread**: the `tlsgd` pair holds
`sym`'s module and its offset in the module's block. -/
theorem generalDynamic_correct (sym : Kraken.Label) (rest : Code)
    [l : WellFormedLayout (gdCore sym ++ rest)]
    {M : LinkModel} {tga slot m b o : Int64} {d : Nat}
    (htga : M.bind Emit.tlsGetAddr = some tga) (hslot : M.tlsgd sym = some slot)
    (hm : M.module sym = some m) (hb : M.tlsBlock m = some b) (ho : M.dtpoff sym = some o)
    (hcallee : TlsGetAddrContract ((gdCore sym ++ rest).toExecutable.withResolver M.resolver)
      M tga d)
    (R : DataMem → Prop) :
    M.tlsAddr sym = some (b + o) ∧
    Runs M.resolver (gdCore sym) rest (DynPre d slot m o R) (DynPost d slot m o R (b + o)) :=
  ⟨tlsAddr_of hm hb ho, generalDynamic_runs sym rest htga hslot hb hcallee R⟩

/-! ## `Tls.address` -/

/-- **`Tls.address`, static models**: whenever it picks local-exec or initial-exec (always in
an executable for a symbol that is not undefined weak, `Tls.model_exec`), its code leaves the
symbol's address in this thread in `dst` (`tlsAddr_static_correct`). -/
theorem address_static_correct {M : LinkModel} (hwf : M.Wf) (cm : CodeModel)
    (syms : List Symbol) (sym : Kraken.Label) (dst : Reg64) (iePic : Bool)
    (hn : nullableName syms sym = false)
    (hm : (Tls.address cm syms sym dst iePic).model = .localExec ∨
      (Tls.address cm syms sym dst iePic).model = .initialExec)
    {rest : Code} [l : WellFormedLayout ((Tls.address cm syms sym dst iePic).code ++ rest)]
    (o : Int64) (ho : M.tpoff sym = some o) (t : Int64) (ht : M.tlsAddr sym = some t)
    (slot : Int64)
    (hslot : (Tls.address cm syms sym dst iePic).model = .initialExec → M.gottpoff sym = some slot)
    (Rest : DataMem → Prop) :
    Runs M.resolver (Tls.address cm syms sym dst iePic).code rest
      (fun s => s.fsBase = M.tp.toUInt64 ∧
        s.dmem =⋆ TcbSelf M.tp ⋆ TlsReady (Tls.address cm syms sym dst iePic).model slot o Rest)
      (fun _ s' => regVal s'.regs (Tls.address cm syms sym dst iePic).result = t.toUInt64) := by
  have hmod : (Tls.address cm syms sym dst iePic).model =
      cm.tlsModel (cm.preemptibleName syms sym) iePic := by
    simp [Tls.address, Tls.model, hn]
  have hres : (Tls.address cm syms sym dst iePic).result = dst := by
    rcases hm with h | h <;> simp only [Tls.address] at h ⊢ <;> rw [h] <;> rfl
  revert l
  rw [Tls.address_code cm syms sym dst iePic hn]
  intro l
  rw [hres, hmod]
  rw [hmod] at hm hslot
  exact tlsAddr_static_correct hwf cm (cm.preemptibleName syms sym) iePic dst hm o ho t ht slot
    hslot Rest

/-- **`Tls.address`, local-dynamic**: when it picks local-dynamic, its code is the sequence of
`localDynamic_correct`. -/
theorem address_localDynamic (cm : CodeModel) (syms : List Symbol) (sym : Kraken.Label)
    (dst : Reg64) (iePic : Bool) (h : (Tls.address cm syms sym dst iePic).model = .localDynamic) :
    (Tls.address cm syms sym dst iePic).code = Emit.tlsAddrSeq .localDynamic sym dst ∧
    (Tls.address cm syms sym dst iePic).result = .rax := by
  simp only [Tls.address] at h ⊢; rw [h]; exact ⟨rfl, rfl⟩

/-- **`Tls.address`, general-dynamic**: when it picks general-dynamic, its code is `gdCore` with
the padding (`generalDynamic_padding`), the sequence of `generalDynamic_correct`. -/
theorem address_generalDynamic (cm : CodeModel) (syms : List Symbol) (sym : Kraken.Label)
    (dst : Reg64) (iePic : Bool)
    (h : (Tls.address cm syms sym dst iePic).model = .generalDynamic) :
    (Tls.address cm syms sym dst iePic).code =
      [.byteArray Emit.gdPrefix, Emit.tlsArg .tlsgd sym, .byteArray Emit.gdInfix, Emit.tlsCall] ∧
    (Tls.address cm syms sym dst iePic).result = .rax := by
  simp only [Tls.address] at h ⊢; rw [h]; exact ⟨rfl, rfl⟩

end LeanX86Asm.Link
