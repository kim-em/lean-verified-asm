/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Link.Lowering
public import X86Asm.Link.CallOut
public import X86Asm.Tls
public import X86Asm.Step
public import X86Asm.Linked

/-!
# Thread-local access: the dynamic models, the static linked fragments, and `Tls.address`

The general- and local-dynamic sequences call `__tls_get_addr`, whose code is not in the unit
(it is in the dynamic linker): Kraken cannot run it, since `step1` makes no progress at an
address outside the executable. Their theorems are therefore stated at the call boundary
(`X86Asm.Link.CallOut`), in two halves composed in one statement:

* **out** (`tls_out`): from `DynPre`, the code runs `leaq sym@tlsgd/tlsld(%rip), %rdi` and the
  `call`, and reaches `__tls_get_addr` in the entry state `TlsCallEntry`: `SysV.Call` with the
  return address pushed and `%rdi` pointing to the GOT's `tls_index` pair;
* **back** (`tls_back`): from the return address, in **every** state `t'` that the callee's ABI
  contract allows (`TlsGetAddrRet`: `SysV.Ret`, `%rax = b + off` for the block `b` of module `m` in the thread, the thread pointer
  kept), the rest of the sequence leaves the symbol's address in `%rax` (`DynPost`).

`localDynamic_runs` and `generalDynamic_runs` state `Eventually (… fun st => st.pc = tga ∧
TlsCallEntry … ∧ ∀ t', TlsGetAddrRet … st.data t' → …)`: the contract is the premise of the inner
implication, never a hypothesis of the theorem, so nothing about the callee is assumed;
`tlsGetAddrRet_exists` shows every reached entry state has return states satisfying it, and
`sampleModel_hyps` gives a link model satisfying the theorems' link-model hypotheses. The
loader assumption is that the GOT pair (`tlsld sym` or `tlsgd sym`) is filled
(`TlsIndexFilled`, part of `DynPre`). The frame `R` is preserved as a predicate, so it may
assert only facts `__tls_get_addr` preserves: not, for example, the exact contents of the DTV
or of dynamically allocated TLS blocks, which a first access may change (`TlsGetAddrRet`); the
stack below `%rsp` is owned again afterwards, not unchanged (`DynPost`).

These are results about the **resolved** directives: the link model `M` gives the symbol
values the semantics uses (`M.bind` for the jump to `__tls_get_addr`, the GOT pair's address,
`dtpoff`), and the theorems hold for any `M` meeting their hypotheses. They do not show that a
real link produces such an `M`: that the `R_X86_64_PLT32`, `TLSGD`/`TLSLD`, `DTPOFF32` or
`TPOFF32` fields fit and are filled consistently with it (`sampleModel_hyps` has `plt := none`,
so it does not resolve the call's `PLT32` field at all), or what the linker's TLS relaxations
turn the sequences into. Relocation fitting and relaxation are separate questions
(`tests/tls/bytes.sh` and `tests/tls/run.sh` check the linked result against gcc and `ld` as
black boxes).

The general-dynamic theorem is about `gdCore`, the sequence **without** the psABI's padding
prefixes: Kraken can only hold them as data bytes and does not execute them
(`generalDynamic_padding`, `gdPrefix_not_executed`; `docs/KRAKEN.md`, milestone 10 gap 1), so
the emitted code has no Kraken semantics to refine. That the padded bytes are the ABI's is
checked against gcc and `objdump` by `tests/tls/bytes.sh`, and that the CPU runs them as
`gdCore` rests on the SDM (Vol. 2A, 2.2.1.2: `REX.W` takes precedence over `0x66`).

`address_static_correct`, `address_localDynamic` and `address_generalDynamic` relate
`Tls.access` (what `Tls.address` returns when it accepts the symbol, `Tls.address_ok`) to these
and to `tlsAddr_static_correct` (local- and initial-exec).

**The static models as linked fragments** (milestone 20, step 20.11b). `localExec` and
`initialExec` are the static sequences as `Linked ThreadTls` values, the counterparts of
AArch64's (`AArch64Asm.Link.Tls`), beside the `Runs M.resolver` theorems, which stay: they hold
at every position of every link unit, linked against every resolver that agrees with the model on
the block's references (`AgreesOn`), and leave the symbol's address in the thread in `dst`
(`StaticPost`). `address_static_linked` ties them to `Tls.access` (`staticAccess`), and
`sample_static_hyps` shows their requirements and preconditions can hold.
-/

@[expose] public section

-- The `EquivBEq`/`LawfulBEq (BitVec 64)` instances in the statements (under `⋆`) as elaborated
-- before this file was a `module` (issue #31), so that every statement is unchanged.
attribute [local instance high] Std.LawfulBEqOrd.equivBEq Std.LawfulBEqOrd.lawfulBEq

open VerifiedAsm
namespace X86Asm.Link

open Kraken (WellFormedLayout Labels label! label?)
open Kraken.X64.Stack Kraken.X64.SysV
open LinkModel
open VerifiedAsm.Link (ThreadTls LinkCore HasTls)

/-- The loader filled the `tls_index` pair at `slot` (psABI TLS supplement): the module id `m`
and the offset `off`, two 8-byte words. -/
def TlsIndexFilled (slot m off : Int64) : DataMem → Prop :=
  Eq (m.toUInt64.At slot.toBitVec) ⋆ Eq (off.toUInt64.At (slot.toBitVec + 8#64))

/-- **What `__tls_get_addr` promises** (psABI TLS supplement; an ordinary System V function),
as a relation between its entry state `t` (just after the `call`: `SysV.Call d` with the
`tls_index` pair at `%rdi` holding module `m` and offset `off`) and the state `t'` it returns in:
`SysV.Ret d` (stack popped, callee-saved registers and DF as required, the pair and `R`
holding again), `%rax` the address of `off` in module `m`'s TLS block for this thread (`b + off`,
`b` the block of module `m` in the thread, `th.block m`), and the segment bases (the thread pointer) unchanged. It is not assumed to
hold: the theorems below are about every return state that satisfies it.

What the contract asks is that the predicate `R` (and the `tls_index` pair) holds again after
the call: predicate preservation, not that every byte of memory is unchanged. The requirement
is therefore on what `R` asserts, not on its footprint: it must state only facts a real
`__tls_get_addr` preserves. On a first access to a dynamically allocated block the runtime may
allocate the block, update the thread's DTV entries or replace its DTV pointer, so an `R` that
asserts the exact contents of such state (a snapshot of the DTV across a first access, say) is
one the real callee may falsify, and the theorem then says nothing about it. An `R` that covers
runtime memory only by ownership (`Owned`), with no claim about the contents, can still be
preserved. -/
def TlsGetAddrRet (d : Nat) (slot m off b : Int64) (R : DataMem → Prop) (ra : Int64)
    (t t' : MachineData) : Prop :=
  Kraken.X64.SysV.Ret d (TlsIndexFilled slot m off ⋆ R) ra t t' ∧
    t'.regs.rax = (b + off).toUInt64 ∧ t'.fsBase = t.fsBase ∧ t'.gsBase = t.gsBase

/-- The contract can be met from every entry state (it constrains the callee, not the caller). -/
theorem tlsGetAddrRet_exists {d : Nat} {slot m off : Int64} {R : DataMem → Prop} {ra : Int64}
    {t : MachineData} (ht : Kraken.X64.SysV.Call d (TlsIndexFilled slot m off ⋆ R) ra t)
    (b : Int64) : ∃ t', TlsGetAddrRet d slot m off b R ra t t' := by
  obtain ⟨t', hr, hrax, hfs, hgs⟩ := ret_exists ht (b + off).toBitVec
  exact ⟨t', hr, UInt64.toBitVec_inj.mp hrax, hfs, hgs⟩

/-- The state of the caller before a dynamic TLS sequence (`AtCall`): the stack aligned for the
call, DF clear, the return-address slot and the `d` bytes below it free, the `tls_index` pair at
`slot`, and the rest of memory `R`. -/
abbrev DynPre (d : Nat) (slot m off : Int64) (R : DataMem → Prop) (s : MachineData) : Prop :=
  AtCall d (TlsIndexFilled slot m off ⋆ R) s

/-- After a dynamic TLS sequence: `%rax` holds `t`, the stack pointer, the callee-saved
registers, DF and the thread pointer are as before; the `tls_index` pair and `R` still hold
(`R` asserting only facts the callee preserves, see `TlsGetAddrRet`); and the return-address slot
and the `d`-byte reservation below it are owned again (`Owned`, `Reserve`), not unchanged: the
callee may have written them. -/
def DynPost (d : Nat) (slot m off : Int64) (R : DataMem → Prop) (t : Int64) (s s' : MachineData) :
    Prop :=
  regVal s'.regs .rax = t.toUInt64 ∧ s'.regs.rsp = s.regs.rsp ∧ SavedRegs s s' ∧
    s'.df = false ∧ s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧
    (s'.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
      (Reserve d (s.regs.rsp.toBitVec - 8) ⋆ (TlsIndexFilled slot m off ⋆ R)))

/-- The entry state of `__tls_get_addr` the sequence reaches from `s`: `SysV.Call` with the
return address `ra` pushed, `%rdi = slot`, everything else `s`'s. -/
def TlsCallEntry (d : Nat) (slot m off : Int64) (R : DataMem → Prop) (ra : Int64)
    (s t : MachineData) : Prop :=
  Kraken.X64.SysV.Call d (TlsIndexFilled slot m off ⋆ R) ra t ∧
    t.regs = (s.regs.set64 .rdi slot.toBitVec).set64 .rsp (s.regs.rsp.toBitVec - 8) ∧
    t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase

theorem tlsCallEntry_rdi {d : Nat} {slot m off : Int64} {R : DataMem → Prop} {ra : Int64}
    {s t : MachineData} (h : TlsCallEntry d slot m off R ra s t) : t.regs.rdi = slot.toUInt64 := by
  rw [h.2.1]; rfl

/-- **Back** (any dynamic sequence): from the return address `ra = addrOf k`, in a return state
`t'` of `__tls_get_addr` (`TlsGetAddrRet`) for the entry state `t` the sequence called it in,
`post` holds once the rest of the sequence (`cont`) has run on `t'`; here, `cont` is given the
facts `DynPost` needs. -/
theorem tls_back {d : Nat} {slot m off b : Int64} {R : DataMem → Prop} {ra : Int64}
    {s t t' : MachineData} (he : TlsCallEntry d slot m off R ra s t)
    (hr : TlsGetAddrRet d slot m off b R ra t t') :
    t'.regs.rax = (b + off).toUInt64 ∧ t'.regs.rsp = s.regs.rsp ∧ SavedRegs s t' ∧
      t'.df = false ∧ t'.fsBase = s.fsBase ∧ t'.gsBase = s.gsBase ∧
      (t'.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
        (Reserve d (s.regs.rsp.toBitVec - 8) ⋆ (TlsIndexFilled slot m off ⋆ R))) := by
  obtain ⟨_, hregs, hfs, hgs⟩ := he
  obtain ⟨hret, hrax, hfs', hgs'⟩ := hr
  have hregs' : t.regs = { s with regs := s.regs.set64 .rdi slot.toBitVec }.regs.set64 .rsp
      ({ s with regs := s.regs.set64 .rdi slot.toBitVec }.regs.rsp.toBitVec - 8) := hregs
  obtain ⟨hrsp, hsaved, hdf, hmem⟩ := ret_back hregs' hret
  exact ⟨hrax, hrsp, hsaved, hdf, hfs'.trans hfs, hgs'.trans hgs, hmem⟩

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

/-- **Out** (both dynamic sequences): `leaq sym@md(%rip), %rdi; call __tls_get_addr@PLT` at
indices `k`, `k + 1` of `W` reaches `__tls_get_addr` (at `tga = bind __tls_get_addr`) in an entry
state `TlsCallEntry` for the return address `addrOf (k + 2)`. -/
theorem tls_out (W : Code) [WellFormedLayout W] (k : Nat) (md : SymModifier) (sym : Kraken.Label)
    (h0 : W[k]? = some (Emit.tlsArg md sym)) (h1 : W[k + 1]? = some Emit.tlsCall)
    {M : LinkModel} {tga slot m off : Int64} {d : Nat}
    (htga : M.bind Emit.tlsGetAddr = some tga)
    (hslot : M.resolver.symbol? md sym = some slot) (R : DataMem → Prop) (s : MachineData)
    (hs : DynPre d slot m off R s) {post : MachineState → Prop}
    (h : ∀ t, TlsCallEntry d slot m off R (W.toExecutable.addrOf (k + 2)) s t → post ⟨t, tga⟩) :
    Eventually (step1 (W.toExecutable.withResolver M.resolver)) post
      ⟨s, W.toExecutable.addrOf k⟩ := by
  refine tlsArg_step W k M.resolver md sym h0 slot hslot s ?_
  obtain ⟨hal, hdf, hm⟩ := hs
  exact pltCall_out W (k + 1) Emit.tlsGetAddr h1 htga _
    { s with regs := s.regs.set64 .rdi slot.toBitVec } ⟨hal, hdf, hm⟩
    fun t hc hregs _ _ hfs hgs => h t ⟨hc, by exact hregs, hfs, hgs⟩

/-! ## Local-dynamic -/

/-- **Local-dynamic, at the call boundary.** From `DynPre`, `leaq sym@tlsld(%rip), %rdi;
call __tls_get_addr@PLT; leaq sym@dtpoff(%rax), %rax` reaches `__tls_get_addr` in an entry state
`t` (`TlsCallEntry`, `%rdi` = the `tlsld` pair, the return address `addrOf 2` pushed) such that
from **every** return state `t'` satisfying its contract (`TlsGetAddrRet`, for the module `m`
and offset 0 the loader put in the pair), the rest of the sequence leaves `th.block m +
dtpoff sym` in `%rax` at the end of the sequence (`DynPost`). Both halves are `tls_out` and
`tls_back`; nothing is assumed about the callee. -/
theorem localDynamic_runs (sym : Kraken.Label) (dst : Reg64) (rest : Code)
    [l : WellFormedLayout (Emit.tlsAddrSeq .localDynamic sym dst ++ rest)]
    {M : LinkModel} {tga slot m b o : Int64} {d : Nat}
    (htga : M.bind Emit.tlsGetAddr = some tga) (hslot : M.tlsld sym = some slot)
    (ho : M.dtpoff sym = some o) (R : DataMem → Prop) (s : MachineData)
    (hs : DynPre d slot m 0 R s) :
    let E := (Emit.tlsAddrSeq .localDynamic sym dst ++ rest).toExecutable
    Eventually (step1 (E.withResolver M.resolver))
      (fun st => st.pc = tga ∧ TlsCallEntry d slot m 0 R (E.addrOf 2) s st.data ∧
        ∀ t', TlsGetAddrRet d slot m 0 b R (E.addrOf 2) st.data t' →
          Eventually (step1 (E.withResolver M.resolver))
            (fun st' => st'.pc = E.addrOf 3 ∧ DynPost d slot m 0 R (b + o) s st'.data)
            ⟨t', E.addrOf 2⟩)
      ⟨s, E.startAddr⟩ := by
  intro E
  rw [← Kraken.Executable.addrOf_zero]
  refine tls_out _ 0 .tlsld sym rfl rfl htga hslot R s hs fun t he => ⟨rfl, he, fun t' hr => ?_⟩
  obtain ⟨hrax, hrsp, hsaved, hdf', hfs, hgs, hmem⟩ := tls_back he hr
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
2.2.1.2). So the emitted sequence has no Kraken semantics past its first byte, and the theorem
below is about `gdCore`, not about the emitted code (`docs/KRAKEN.md`, milestone 10 gap 1). -/
theorem gdPrefix_not_executed [Kraken.Labels] [SymbolResolver] (s : MachineData)
    (p : Std.Rco Int64) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    Directive.interp (.byteArray Emit.gdPrefix) s p next jmp =
      .unimplemented s!"Unimplemented: execution reached data block at {p.1}" := rfl

/-- **General-dynamic (`gdCore`, without the padding), at the call boundary.** From `DynPre`,
`leaq sym@tlsgd(%rip), %rdi; call __tls_get_addr@PLT` reaches `__tls_get_addr` in an entry state
`TlsCallEntry` (return address `addrOf 2`, the end of the sequence) such that every return state
satisfying its contract, for the module `m` and offset `off` in the `tlsgd` pair, is at the end
with `th.block m + off` in `%rax` (`DynPost`). -/
theorem generalDynamic_runs (sym : Kraken.Label) (rest : Code)
    [l : WellFormedLayout (gdCore sym ++ rest)]
    {M : LinkModel} {tga slot m off b : Int64} {d : Nat}
    (htga : M.bind Emit.tlsGetAddr = some tga) (hslot : M.tlsgd sym = some slot)
    (R : DataMem → Prop) (s : MachineData) (hs : DynPre d slot m off R s) :
    let E := (gdCore sym ++ rest).toExecutable
    Eventually (step1 (E.withResolver M.resolver))
      (fun st => st.pc = tga ∧ TlsCallEntry d slot m off R (E.addrOf 2) s st.data ∧
        ∀ t', TlsGetAddrRet d slot m off b R (E.addrOf 2) st.data t' →
          DynPost d slot m off R (b + off) s t')
      ⟨s, E.startAddr⟩ := by
  intro E
  rw [← Kraken.Executable.addrOf_zero]
  refine tls_out _ 0 .tlsgd sym rfl rfl htga hslot R s hs fun t he => ⟨rfl, he, fun t' hr => ?_⟩
  obtain ⟨hrax, hrsp, hsaved, hdf', hfs, hgs, hmem⟩ := tls_back he hr
  exact ⟨hrax, hrsp, hsaved, hdf', hfs, hgs, hmem⟩

/-! ## Against the link model's TLS address -/

theorem tlsAddr_of {M : LinkModel} {th : ThreadTls} {sym : Kraken.Label} {m b o : Int64}
    (hm : M.module sym = some m) (hb : th.block m = some b) (ho : M.dtpoff sym = some o) :
    M.tlsAddr th sym = some (b + o) :=
  LinkCore.tlsAddr_of hm hb ho

/-- **Local-dynamic computes the symbol's address in the thread `th`**, `LinkCore.tlsAddr`, in
every return state of `__tls_get_addr` satisfying its contract for `th.block m`
(`localDynamic_runs`):
the `tlsld` pair holds `sym`'s module and zero. -/
theorem localDynamic_correct (sym : Kraken.Label) (dst : Reg64) (rest : Code)
    [l : WellFormedLayout (Emit.tlsAddrSeq .localDynamic sym dst ++ rest)]
    {M : LinkModel} {th : ThreadTls} {tga slot m b o : Int64} {d : Nat}
    (htga : M.bind Emit.tlsGetAddr = some tga) (hslot : M.tlsld sym = some slot)
    (hm : M.module sym = some m) (hb : th.block m = some b) (ho : M.dtpoff sym = some o)
    (R : DataMem → Prop) (s : MachineData) (hs : DynPre d slot m 0 R s) :
    M.tlsAddr th sym = some (b + o) ∧
    let E := (Emit.tlsAddrSeq .localDynamic sym dst ++ rest).toExecutable
    Eventually (step1 (E.withResolver M.resolver))
      (fun st => st.pc = tga ∧ TlsCallEntry d slot m 0 R (E.addrOf 2) s st.data ∧
        ∀ t', TlsGetAddrRet d slot m 0 b R (E.addrOf 2) st.data t' →
          Eventually (step1 (E.withResolver M.resolver))
            (fun st' => st'.pc = E.addrOf 3 ∧ DynPost d slot m 0 R (b + o) s st'.data)
            ⟨t', E.addrOf 2⟩)
      ⟨s, E.startAddr⟩ :=
  ⟨tlsAddr_of hm hb ho, localDynamic_runs sym dst rest htga hslot ho R s hs⟩

/-- **General-dynamic (`gdCore`) computes the symbol's address in the thread `th`**: the `tlsgd`
pair holds `sym`'s module and its offset in the module's block. -/
theorem generalDynamic_correct (sym : Kraken.Label) (rest : Code)
    [l : WellFormedLayout (gdCore sym ++ rest)]
    {M : LinkModel} {th : ThreadTls} {tga slot m b o : Int64} {d : Nat}
    (htga : M.bind Emit.tlsGetAddr = some tga) (hslot : M.tlsgd sym = some slot)
    (hm : M.module sym = some m) (hb : th.block m = some b) (ho : M.dtpoff sym = some o)
    (R : DataMem → Prop) (s : MachineData) (hs : DynPre d slot m o R s) :
    M.tlsAddr th sym = some (b + o) ∧
    let E := (gdCore sym ++ rest).toExecutable
    Eventually (step1 (E.withResolver M.resolver))
      (fun st => st.pc = tga ∧ TlsCallEntry d slot m o R (E.addrOf 2) s st.data ∧
        ∀ t', TlsGetAddrRet d slot m o b R (E.addrOf 2) st.data t' →
          DynPost d slot m o R (b + o) s t')
      ⟨s, E.startAddr⟩ :=
  ⟨tlsAddr_of hm hb ho, generalDynamic_runs sym rest htga hslot R s hs⟩

/-! ## The hypotheses can hold

A concrete link model and thread in which every hypothesis of `localDynamic_correct` and
`generalDynamic_correct` about the link model and the thread holds, and the reached entry state always has a
return state satisfying the contract (`tlsGetAddrRet_exists`). -/

/-- A link model with one TLS definition: module 1, offset 16, `tls_index` pairs at `0x2000`,
`__tls_get_addr` at `0x9000`. -/
def sampleModel : LinkModel where
  pre _ := true
  localDef _ := none
  sel _ := some { addr := 0x9000, module := some 1, dtpoff := some 16, tpoff := none }
  got _ := none
  plt _ := none
  gottpoff _ := none
  tlsgd _ := some 0x2000
  tlsld _ := some 0x2000

/-- A thread of `sampleModel`: thread pointer 0, every module's block at `0x7000`. -/
def sampleThread : ThreadTls where
  tp := 0
  block _ := some 0x7000

theorem sampleModel_hyps (sym : Kraken.Label) :
    sampleModel.bind Emit.tlsGetAddr = some 0x9000 ∧ sampleModel.tlsld sym = some 0x2000 ∧
    sampleModel.tlsgd sym = some 0x2000 ∧ sampleModel.module sym = some 1 ∧
    sampleThread.block 1 = some 0x7000 ∧ sampleModel.dtpoff sym = some 16 ∧
    sampleModel.tlsAddr sampleThread sym = some (0x7000 + 16) ∧ sampleThread.Wf sampleModel.toLinkCore := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ⟨fun l o h => ?_⟩⟩
  · simp [LinkCore.tlsAddr, LinkCore.module, LinkCore.dtpoff, sampleModel, sampleThread, HasTls.tls]
  · simp [LinkCore.tpoff, sampleModel, HasTls.tls] at h

/-! ## `Tls.address` -/

/-- **`Tls.address`, static models**: whenever it picks local-exec or initial-exec (always in
an executable for a symbol that is not undefined weak, `Tls.model_exec`), its code leaves the
symbol's address in the thread `th` in `dst` (`tlsAddr_static_correct`), for a link model that
agrees with the program on preemptibility (`LinkCore.Agrees`) and a thread whose TLS state is
well formed for it (`ThreadTls.Wf`). -/
theorem address_static_correct {M : LinkModel} (th : ThreadTls) (hth : th.Wf M.toLinkCore)
    (cm : CodeModel)
    (syms : List Symbol) (sym : Kraken.Label) (dst : Reg64) (iePic : Bool)
    (hag : M.Agrees cm syms) (hn : nullableName syms sym = false)
    (hm : (Tls.access cm syms sym dst iePic).model = .localExec ∨
      (Tls.access cm syms sym dst iePic).model = .initialExec)
    {rest : Code} [l : WellFormedLayout ((Tls.access cm syms sym dst iePic).code ++ rest)]
    (o : Int64) (ho : M.tpoff sym = some o) (t : Int64) (ht : M.tlsAddr th sym = some t)
    (slot : Int64)
    (hslot : (Tls.access cm syms sym dst iePic).model = .initialExec → M.gottpoff sym = some slot)
    (Rest : DataMem → Prop) :
    Runs M.resolver (Tls.access cm syms sym dst iePic).code rest
      (fun s => s.fsBase = th.tp.toUInt64 ∧
        s.dmem =⋆ TcbSelf th.tp ⋆ TlsReady (Tls.access cm syms sym dst iePic).model slot o Rest)
      (fun _ s' => regVal s'.regs (Tls.access cm syms sym dst iePic).result = t.toUInt64) := by
  have hmod : (Tls.access cm syms sym dst iePic).model =
      CodeModel.tlsModel cm (CodeModel.preemptibleName cm syms sym) iePic := by
    simp [Tls.access, Tls.model, hn]
  have hres : (Tls.access cm syms sym dst iePic).result = dst := by
    rcases hm with h | h <;> simp only [Tls.access] at h ⊢ <;> rw [h] <;> rfl
  revert l
  rw [Tls.access_code cm syms sym dst iePic hn]
  intro l
  rw [hres, hmod]
  rw [hmod] at hm hslot
  have hpre : CodeModel.preemptibleName cm syms sym = M.pre sym := by
    rw [hag sym]; simp [CodeModel.indirectName, hn]
  revert l hm hslot
  rw [hpre]
  intro hm hslot l
  exact tlsAddr_static_correct th hth cm iePic dst hm o ho t ht slot hslot Rest

/-- **`Tls.address`, local-dynamic**: when it picks local-dynamic, its code is the sequence of
`localDynamic_correct`. -/
theorem address_localDynamic (cm : CodeModel) (syms : List Symbol) (sym : Kraken.Label)
    (dst : Reg64) (iePic : Bool) (h : (Tls.access cm syms sym dst iePic).model = .localDynamic) :
    (Tls.access cm syms sym dst iePic).code = Emit.tlsAddrSeq .localDynamic sym dst ∧
    (Tls.access cm syms sym dst iePic).result = .rax := by
  simp only [Tls.access] at h ⊢; rw [h]; exact ⟨rfl, rfl⟩

/-- **`Tls.address`, general-dynamic**: when it picks general-dynamic, its code is `gdCore` with
the padding (`generalDynamic_padding`), the sequence of `generalDynamic_correct`. -/
theorem address_generalDynamic (cm : CodeModel) (syms : List Symbol) (sym : Kraken.Label)
    (dst : Reg64) (iePic : Bool)
    (h : (Tls.access cm syms sym dst iePic).model = .generalDynamic) :
    (Tls.access cm syms sym dst iePic).code =
      [.byteArray Emit.gdPrefix, Emit.tlsArg .tlsgd sym, .byteArray Emit.gdInfix, Emit.tlsCall] ∧
    (Tls.access cm syms sym dst iePic).result = .rax := by
  simp only [Tls.access] at h ⊢; rw [h]; exact ⟨rfl, rfl⟩

/-! ## The static models as linked fragments

The static sequences as `Linked ThreadTls` values (milestone 20, step 20.11b), the x86-64
counterparts of `AArch64Asm.Link.localExec` and `initialExec`, beside the `Runs M.resolver`
theorems, which stay: `localExec_runs`, `initialExec_runs` and `tlsAddr_static_correct`
(`X86Asm.Link.Lowering`), and `address_static_correct` above. The ghost state is the thread
(`ThreadTls`). The precondition is that it is well formed (`ThreadTls.Wf`), that `fsBase` is its
thread pointer and that the symbol has a static offset (`M.tpoff sym = some o`), with the TCB's
first word pointing to itself (`TcbSelf`) and, for initial-exec, the symbol's own `gottpoff` slot
(`M.gottpoff sym`) filled with that offset (`GotTpoffFilled`). As in every x86-64 linked block
(`X86Asm.Linked`), the precondition also states the encodability of the references at the fragment's
actual addresses, unused by the proofs: local-exec's `TPOFF32` displacement is a signed 32-bit value
(`Fits32`, `R_X86_64_TPOFF32`), and initial-exec's `%rip`-relative displacement to the slot fits
(`RipFits`, `R_X86_64_GOTTPOFF`). The postcondition (`StaticPost`) is the end of the block, the
symbol's address in that thread (`M.tlsAddr th sym`) in `dst`, and memory unchanged; the clobbers
are `Tls.clobbersOf`'s: `dst`, and the flags for initial-exec's `addq`. The requirement is agreement
with the model's resolver on the block's references (`AgreesOn R M.resolver (progRefs prog)`),
discharged at the model's own resolver when the model has the entry (`localExec_req`,
`initialExec_req`); there are no externs. `address_static_linked` identifies `Tls.access`'s code,
clobbers and result under the static models with these fragments (`staticAccess`). Unlike the `Runs`
theorems, which run at the start of a unit under `M.resolver` (`kstep` steps only literal indices),
these are proved at every position of every unit, under every agreeing resolver, by stepping each
instruction (`step_at_withResolver` at index `i + k`).
-/

/-- `regs.get` of a 64-bit register's low 64 bits is `get64`. -/
theorem get_low64_eq (regs : Reg64s) (r : Reg64) : regs.get (.low r .W64) = regs.get64 r := by
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop]

theorem set64_set64_same (regs : Reg64s) (r : Reg64) (v v' : BitVec 64) :
    (regs.set64 r v).set64 r v' = regs.set64 r v' := by
  cases r <;> rfl

section StaticSteps

variable {_L : Labels} {_R : SymbolResolver} {s : MachineData} {p : Std.Rco Int64}
  {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects} {post : MachineState → Prop}

/-- `movq %fs:0, %r`: `r` gets the thread pointer, from the TCB's first word. -/
theorem movFs_all (r : Reg64) (tp : Int64) (F : DataMem → Prop) (hfs : s.fsBase = tp.toUInt64)
    (hm : s.dmem =⋆ TcbSelf tp ⋆ F) :
    (Directive.interp (Emit.movq r (.regOrMem (.mem Emit.fsZero))) s p next jmp).All post =
      (next { s with regs := s.regs.set64 r tp.toBitVec }).All post := by
  simp only [Emit.movq, Emit.fsZero, Emit.ins, Directive.interp, Instr.interp, Operation.interp,
    Kraken.Effects.All, Operand.interp, RegOrMem.interp, AddrExpr.interp, MachineData.set,
    MachineData.setReg, ConstExpr.interp!, MachineData.linear]
  have ha : s.fsBase.toBitVec + BitVec.zeroExtend 64
      (BitVec.ofInt Width.W64.bits (0 + 0 + Int64.toInt 0)) = tp.toBitVec := by
    rw [hfs]; simp
  rw [ha, load_sep _ _ .W64 _ tp.toUInt64.toBytes F hm (UInt64.toBytes_length _),
    Kraken.Effects.All_require_read_access, load_bytes]
  rfl

/-- `leaq sym@tpoff(%r), %r`: `r` gets the resolver's offset added. -/
theorem leaTpoff_all (sym : Kraken.Label) (r : Reg64) (o : Int64)
    (ho : _R.symbol? .tpoff sym = some o) :
    (Directive.interp (Emit.leaq r (Emit.regAt r (.sym .tpoff sym))) s p next jmp).All post =
      (next { s with regs := s.regs.set64 r (s.regs.get64 r + o.toBitVec) }).All post := by
  have hsym : @symbol! _R .tpoff sym = o := SymbolResolver.symbol!_of_symbol? ho
  simp only [Emit.leaq, Emit.regAt, Emit.ins, Directive.interp, Instr.interp, Operation.interp,
    Kraken.Effects.All, AddrExpr.interp, ConstExpr.interp!, MachineData.setReg, hsym]
  have hv : BitVec.zeroExtend Width.W64.bits (BitVec.ofInt Width.W64.bits
      ((@BitVec.toAddressSize ⟨.W64⟩ (s.regs.get64 r)).signed + 0 + o.toInt)) =
      s.regs.get64 r + o.toBitVec := by
    simp [BitVec.toAddressSize, BitVec.signed, BitVec.take, BitVec.ofInt_add]
  rw [hv]
  rfl

/-- `movq sym@gottpoff(%rip), %r`: `r` gets the offset in the slot the resolver gives. -/
theorem movGotTpoff_all (sym : Kraken.Label) (r : Reg64) (slot o : Int64)
    (hs : _R.symbol? .gottpoff sym = some slot) (F : DataMem → Prop)
    (hm : s.dmem =⋆ GotTpoffFilled slot o ⋆ F) :
    (Directive.interp (Emit.movq r (.regOrMem (.mem (Emit.ripRel (.sym .gottpoff sym))))) s p next
        jmp).All post =
      (next { s with regs := s.regs.set64 r o.toBitVec }).All post := by
  have hsym : @symbol! _R .gottpoff sym = slot := SymbolResolver.symbol!_of_symbol? hs
  simp only [Emit.movq, Emit.ripRel, Emit.ins, Directive.interp, Instr.interp, Operation.interp,
    Kraken.Effects.All, Operand.interp, RegOrMem.interp, AddrExpr.interp, ConstExpr.interp!,
    MachineData.set, MachineData.setReg, hsym, MachineData.linear]
  erw [rip_value]
  rw [load_sep _ _ .W64 _ o.toUInt64.toBytes F hm (UInt64.toBytes_length _),
    Kraken.Effects.All_require_read_access, load_bytes]
  rfl

/-- `addq %fs:0, %r`: `r` gets the thread pointer added, and the flags some value. -/
theorem addFs_all (r : Reg64) (tp : Int64) (F : DataMem → Prop) (hfs : s.fsBase = tp.toUInt64)
    (hm : s.dmem =⋆ TcbSelf tp ⋆ F) : ∃ f : StatusFlags,
    (Directive.interp (Emit.addq r (.regOrMem (.mem Emit.fsZero))) s p next jmp).All post =
      (next { s with regs := s.regs.set64 r (tp.toBitVec + s.regs.get64 r), status := f }).All
        post := by
  simp only [Emit.addq, Emit.fsZero, Emit.ins, Directive.interp, Instr.interp, Operation.interp,
    Kraken.Effects.All, Operand.interp, RegOrMem.interp, AddrExpr.interp, ConstExpr.interp!,
    MachineData.set, MachineData.setReg, MachineData.linear]
  erw [fs_addr]
  rw [show s.fsBase.toBitVec = tp.toBitVec by rw [hfs]; rfl,
    load_sep _ _ .W64 _ tp.toUInt64.toBytes F hm (UInt64.toBytes_length _),
    Kraken.Effects.All_require_read_access, load_bytes, get_low64_eq]
  exact ⟨_, rfl⟩

end StaticSteps

/-- What a static block leaves, from `s`, at its end `fin`: `dst` holds the symbol's address in
the thread `th`, and memory is unchanged. -/
def StaticPost (M : LinkModel) (th : ThreadTls) (sym : Kraken.Label) (dst : Reg64) (fin : Int64)
    (s : MachineData) (st : MachineState) : Prop :=
  st.pc = fin ∧ (∃ t, M.tlsAddr th sym = some t ∧ regVal st.data.regs dst = t.toUInt64) ∧
    st.data.dmem = s.dmem

/-- A resolver that agrees with the model on a key gives the model's value. -/
theorem symbol?_of_agrees {R : SymbolResolver} {M : LinkModel}
    {ks : List (SymModifier × Kraken.Label)} (h : AgreesOn (M := machine) R M.resolver ks)
    {md : SymModifier} {l : Kraken.Label} (hk : (md, l) ∈ ks) :
    ∃ v, M.resolver.symbol? md l = some v ∧ R.symbol? md l = some v := by
  obtain ⟨hp, he⟩ := h _ hk
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hp
  exact ⟨v, hv, he.trans hv⟩

theorem refs_localExec (sym : Kraken.Label) (dst : Reg64) :
    progRefs (M := machine) (Emit.tlsAddrSeq .localExec sym dst) = [(.tpoff, sym)] := rfl

theorem refs_initialExec (sym : Kraken.Label) (dst : Reg64) :
    progRefs (M := machine) (Emit.tlsAddrSeq .initialExec sym dst) = [(.gottpoff, sym)] := rfl

/-- **Local-exec**, as a linked fragment: `movq %fs:0, %dst; leaq sym@tpoff(%dst), %dst`. -/
def localExec (M : LinkModel) (sym : Kraken.Label) (dst : Reg64) : Linked ThreadTls where
  prog := Emit.tlsAddrSeq .localExec sym dst
  clobbers := { gprs := [dst] }
  externs := []
  pre _ _ th s := th.Wf M.toLinkCore ∧ s.fsBase = th.tp.toUInt64 ∧
    ∃ o, M.tpoff sym = some o ∧ Fits32 o ∧ ∃ Rest, s.dmem =⋆ TcbSelf th.tp ⋆ Rest
  post lv _ th s st :=
    StaticPost M th sym dst (addrIn (Emit.tlsAddrSeq .localExec sym dst) lv 2) s st
  req R := AgreesOn (M := machine) R M.resolver
    (progRefs (M := machine) (Emit.tlsAddrSeq .localExec sym dst))
  spec R hreq W _ i lv hsub A th _ s hs := by
    obtain ⟨hwf, hfs, o, ho, -, Rest, hm⟩ := hs
    obtain ⟨v, hv, hRv⟩ := symbol?_of_agrees hreq (md := .tpoff) (l := sym)
      (by rw [refs_localExec]; simp)
    have hvo : v = o := by
      change M.tpoff sym = some v at hv
      rw [ho] at hv; exact (Option.some.inj hv).symm
    subst hvo
    have hend := hsub.addr 2 (by simp [Emit.tlsAddrSeq])
    refine step_at_withResolver R (k := i) (d := Emit.movq dst (.regOrMem (.mem Emit.fsZero)))
      ((hsub.get 0 (by simp [Emit.tlsAddrSeq])).trans rfl) ?_
    rw [movFs_all dst th.tp Rest hfs hm]
    simp only [Kraken.Effects.All]
    refine step_at_withResolver R (k := i + 1)
      (d := Emit.leaq dst (Emit.regAt dst (.sym .tpoff sym)))
      ((hsub.get 1 (by simp [Emit.tlsAddrSeq])).trans rfl) ?_
    rw [leaTpoff_all sym dst v hRv]
    simp only [Kraken.Effects.All]
    refine .done _ ⟨⟨hend.symm, ⟨th.tp + v, hwf.static sym v ho, ?_⟩, rfl⟩, ?_⟩
    · simp only [regVal, Regs.get64_set64_self, set64_set64_same]
      apply UInt64.toBitVec_inj.mp
      simp
    · refine ⟨fun r hr => ?_, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
      simp only [set64_set64_same]
      exact Regs.get64_set64_ne _ _ (by simpa using hr)

/-- **Initial-exec**, as a linked fragment: `movq sym@gottpoff(%rip), %dst; addq %fs:0, %dst`. -/
def initialExec (M : LinkModel) (sym : Kraken.Label) (dst : Reg64) : Linked ThreadTls where
  prog := Emit.tlsAddrSeq .initialExec sym dst
  clobbers := { gprs := [dst], flags := true }
  externs := []
  pre lv _ th s := th.Wf M.toLinkCore ∧ s.fsBase = th.tp.toUInt64 ∧
    ∃ o, M.tpoff sym = some o ∧ ∃ slot, M.gottpoff sym = some slot ∧
      RipFits slot (addrIn (Emit.tlsAddrSeq .initialExec sym dst) lv 1) ∧
      ∃ Rest, s.dmem =⋆ TcbSelf th.tp ⋆ GotTpoffFilled slot o ⋆ Rest
  post lv _ th s st :=
    StaticPost M th sym dst (addrIn (Emit.tlsAddrSeq .initialExec sym dst) lv 2) s st
  req R := AgreesOn (M := machine) R M.resolver
    (progRefs (M := machine) (Emit.tlsAddrSeq .initialExec sym dst))
  spec R hreq W _ i lv hsub A th _ s hs := by
    obtain ⟨hwf, hfs, o, ho, slot, hslot, -, Rest, hm⟩ := hs
    obtain ⟨v, hv, hRv⟩ := symbol?_of_agrees hreq (md := .gottpoff) (l := sym)
      (by rw [refs_initialExec]; simp)
    have hvs : v = slot := by
      change M.gottpoff sym = some v at hv
      rw [hslot] at hv; exact (Option.some.inj hv).symm
    subst hvs
    have hend := hsub.addr 2 (by simp [Emit.tlsAddrSeq])
    refine step_at_withResolver R (k := i)
      (d := Emit.movq dst (.regOrMem (.mem (Emit.ripRel (.sym .gottpoff sym)))))
      ((hsub.get 0 (by simp [Emit.tlsAddrSeq])).trans rfl) ?_
    have hm' : s.dmem =⋆ GotTpoffFilled v o ⋆ (TcbSelf th.tp ⋆ Rest) := by
      rw [← Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm (GotTpoffFilled v o)]; exact hm
    rw [movGotTpoff_all sym dst v o hRv _ hm']
    simp only [Kraken.Effects.All]
    obtain ⟨f, hf⟩ := addFs_all (s := { s with regs := s.regs.set64 dst o.toBitVec })
      (p := ⟨W.toExecutable.addrOf (i + 1), W.toExecutable.addrOf (i + 1 + 1)⟩)
      (next := fun s' => .done ⟨s', W.toExecutable.addrOf (i + 1 + 1)⟩)
      (jmp := fun a s' => .done ⟨s', a⟩)
      (post := Eventually (step1 (W.toExecutable.withResolver R)) _) (_L := W.toExecutable.labels)
      (_R := R) dst th.tp _ hfs (by rw [← Std.ExtHashMap.sep_assoc]; exact hm)
    refine step_at_withResolver R (k := i + 1) (d := Emit.addq dst (.regOrMem (.mem Emit.fsZero)))
      ((hsub.get 1 (by simp [Emit.tlsAddrSeq])).trans rfl) ?_
    rw [hf]
    simp only [Kraken.Effects.All]
    refine .done _ ⟨⟨hend.symm, ⟨th.tp + o, hwf.static sym o ho, ?_⟩, rfl⟩, ?_⟩
    · simp only [regVal, Regs.get64_set64_self, set64_set64_same]
      apply UInt64.toBitVec_inj.mp
      simp
    · refine ⟨fun r hr => ?_, fun _ _ => rfl, fun h => absurd h (by simp), fun _ => rfl, rfl, rfl⟩
      simp only [set64_set64_same]
      exact Regs.get64_set64_ne _ _ (by simpa using hr)

theorem localExec_fallsThrough (M : LinkModel) (sym : Kraken.Label) (dst : Reg64) :
    (localExec M sym dst).FallsThrough :=
  fun _ _ _ _ _ h => h.1

theorem initialExec_fallsThrough (M : LinkModel) (sym : Kraken.Label) (dst : Reg64) :
    (initialExec M sym dst).FallsThrough :=
  fun _ _ _ _ _ h => h.1

/-- **Discharging local-exec's requirement** at the model's own resolver: its one key,
`(@tpoff, sym)`, has a value in the model. -/
theorem localExec_req {M : LinkModel} {sym : Kraken.Label} (h : (M.tpoff sym).isSome)
    (dst : Reg64) : (localExec M sym dst).req M.resolver :=
  AgreesOn.of_eq rfl fun k hk => by
    change k ∈ progRefs (M := machine) (Emit.tlsAddrSeq .localExec sym dst) at hk
    rw [refs_localExec] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk
    exact h

/-- **Discharging initial-exec's requirement** at the model's own resolver: its one key,
`(@gottpoff, sym)`, has a value in the model. -/
theorem initialExec_req {M : LinkModel} {sym : Kraken.Label} (h : (M.gottpoff sym).isSome)
    (dst : Reg64) : (initialExec M sym dst).req M.resolver :=
  AgreesOn.of_eq rfl fun k hk => by
    change k ∈ progRefs (M := machine) (Emit.tlsAddrSeq .initialExec sym dst) at hk
    rw [refs_initialExec] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk
    exact h

/-- The linked fragment of `Tls.access` for a static model (local-exec, initial-exec): see
`address_static_linked`. Under the dynamic models the access is a call to `__tls_get_addr`
(`address_localDynamic`, `address_generalDynamic`), which is not a linked fragment, and this is
not its code. -/
def staticAccess (M : LinkModel) (cm : CodeModel) (syms : List Symbol) (sym : Kraken.Label)
    (dst : Reg64) (iePic : Bool := false) : Linked ThreadTls :=
  match Tls.model cm syms sym iePic with
  | .initialExec => initialExec M sym dst
  | _ => localExec M sym dst

/-- **`Tls.address`, static models, as a linked fragment**: when `Tls.access` picks local-exec or
initial-exec (always in an executable, for a name that is not undefined weak: `Tls.model_exec`),
its code and clobbers are those of the linked fragment `staticAccess`, whose requirement is
agreement with the model on the code's references, and whose postcondition leaves the symbol's
address in this thread in the access's result register, with memory unchanged, at the end of
the code. The `Runs M.resolver` form, at the start of a unit, is `address_static_correct`. -/
theorem address_static_linked (M : LinkModel) (cm : CodeModel) (syms : List Symbol)
    (sym : Kraken.Label) (dst : Reg64) (iePic : Bool)
    (hm : (Tls.access cm syms sym dst iePic).model = .localExec ∨
      (Tls.access cm syms sym dst iePic).model = .initialExec) :
    let a := Tls.access cm syms sym dst iePic
    let L := staticAccess M cm syms sym dst iePic
    L.prog = a.code ∧ L.clobbers = a.clobbers ∧ L.externs = [] ∧
      (∀ R, L.req R = AgreesOn (M := machine) R M.resolver (progRefs (M := machine) a.code)) ∧
      L.FallsThrough ∧
      ∀ lv A th s st, L.post lv A th s st →
        StaticPost M th sym a.result (addrIn L.prog lv L.prog.length) s st := by
  intro a L
  simp only [a, L, Tls.access, staticAccess] at hm ⊢
  rcases hm with h | h <;> rw [h] <;>
    exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ _ _ _ h => h.1, fun _ _ _ _ _ h => h⟩

/-! ### The hypotheses can hold

A well-formed link model with one definition, `t`, in static TLS, and a thread of it, in which
the static blocks' requirements hold at the model's resolver and their preconditions hold for
every layout and place: local-exec's for every state whose thread pointer is the thread's and
whose TCB points to itself, initial-exec's also with the slot filled and its displacement
encodable. -/

/-- The definition of `t` in `sampleStaticModel`: module 1, offset 16 in its block, `-16` from
the thread pointer (variant II). -/
def sampleStaticDef : Def :=
  { addr := 0x9000, module := some 1, dtpoff := some 16, tpoff := some (-16) }

/-- A link model with one name, `t`, defined in the unit (direct, so it selects that
definition) in static TLS, its `gottpoff` slot at `0x3000`. -/
def sampleStaticModel : LinkModel where
  pre _ := false
  localDef l := if l == "t" then some sampleStaticDef else none
  sel l := if l == "t" then some sampleStaticDef else none
  got _ := none
  plt _ := none
  gottpoff l := if l == "t" then some 0x3000 else none
  tlsgd _ := none
  tlsld _ := none

/-- A thread of `sampleStaticModel`: every module's block at `0x7000`, the thread pointer at
`0x7020`, just past the static block (variant II). -/
def sampleStaticThread : ThreadTls where
  tp := 0x7020
  block _ := some 0x7000

/-- `sampleStaticModel` is well formed (`LinkModel.Wf`), so the core's lemmas apply to it. -/
theorem sampleStaticModel_wf : sampleStaticModel.Wf where
  sel_local _ _ := rfl
  sel_inUnit _ h := nomatch h
  lookup _ h := nomatch h

theorem sample_static_hyps (dst : Reg64) (A : Kraken.Label → Int64) :
    sampleStaticModel.Wf ∧ sampleStaticThread.Wf sampleStaticModel.toLinkCore ∧
    (localExec sampleStaticModel "t" dst).req sampleStaticModel.resolver ∧
    (initialExec sampleStaticModel "t" dst).req sampleStaticModel.resolver ∧
    (∀ lv (s : MachineData), s.fsBase = sampleStaticThread.tp.toUInt64 →
      TcbSelf sampleStaticThread.tp s.dmem →
      (localExec sampleStaticModel "t" dst).pre lv A sampleStaticThread s) ∧
    (∀ lv (s : MachineData), s.fsBase = sampleStaticThread.tp.toUInt64 →
      RipFits 0x3000 (addrIn (Emit.tlsAddrSeq .initialExec "t" dst) lv 1) →
      (TcbSelf sampleStaticThread.tp ⋆ GotTpoffFilled 0x3000 (-16)) s.dmem →
      (initialExec sampleStaticModel "t" dst).pre lv A sampleStaticThread s) := by
  have hwf : sampleStaticThread.Wf sampleStaticModel.toLinkCore := ⟨fun l o h => by
    by_cases e : l = "t"
    · subst e
      simp [LinkCore.tpoff, sampleStaticModel, sampleStaticDef, HasTls.tls] at h
      subst h
      simp [LinkCore.tlsAddr, LinkCore.module, LinkCore.dtpoff, sampleStaticModel,
        sampleStaticDef, sampleStaticThread, HasTls.tls]
    · simp [LinkCore.tpoff, sampleStaticModel, e] at h⟩
  refine ⟨sampleStaticModel_wf, hwf, localExec_req rfl dst, initialExec_req rfl dst,
    fun lv s hs hm => ⟨hwf, hs, -16, rfl, by unfold Fits32; decide, Std.ExtHashMap.emp, ?_⟩,
    fun lv s hs hr hm => ⟨hwf, hs, -16, rfl, 0x3000, rfl, hr, Std.ExtHashMap.emp, ?_⟩⟩
  · rw [Std.ExtHashMap.sep_emp]; exact hm
  · rw [Std.ExtHashMap.sep_emp]; exact hm

end X86Asm.Link
