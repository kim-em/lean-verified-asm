/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Encode.Resolve
public import X86Asm.Program.CodeModel
public import VerifiedAsm.Link.Core
public import X86Asm.Link.Kraken

/-!
# The x86-64 link model

`LinkModel` is x86-64's link model: the core `VerifiedAsm.Link.LinkCore` (bindings, preemption,
interposition, `inUnit` and `localBound`, the GOT and PLT slots; see that module's
documentation) over x86-64's definitions (`Def`, which carry the thread-local data), with the
TLS slots. What is x86-64's:

* copies: for a shared library's data object that the executable refers to directly, `ld`
  emits an `R_X86_64_COPY` (psABI), and an `inUnit` name binds to the copy. GNU `ld` 2.41 still
  makes the `R_X86_64_COPY` for a `-Bsymbolic` library's object, whose own references then miss
  the copy (a store through the copy is not seen by the library's GOT load): `Wf.lookup`
  rules that out. (`ld` refuses a copy of a protected object; `-Bsymbolic` it cannot detect.);
* the GOT slots are filled with `bind l` before code runs (`GotFilled`), and a PLT call's
  `R_X86_64_PLT32` is resolved against `plt l`;
* thread-local storage, in the psABI's variant II: the thread pointer `tp` (Kraken's
  `fsBase`) points at the thread control block, whose first word points to itself
  (`TcbSelf`); a static TLS symbol's address is `tp + tpoff l` (`tpoff l` is negative, the
  static TLS blocks lie below the TCB); the GOT slot `gottpoff l` holds `tpoff l`
  (`GotTpoffFilled`); every TLS symbol has a module id `module l` and an offset `dtpoff l` in
  that module's block, whose address in this thread is `tlsBlock m`, and the `tls_index` pairs
  at `tlsgd l` (module and offset) and `tlsld l` (module and zero) are what
  `__tls_get_addr` takes. `Wf.tls_static` says the two views agree for static TLS. These are
  the selected definition's (`Def`), so they follow the binding under interposition.

The core's theorems are restated here for `LinkModel` (`Wf.bind_local`, `interpose_wf`, …), on
its `toLinkCore`.

`LinkModel.resolver` gives Kraken's `SymbolResolver`, so linked code is specified with
`LinkedFragmentSpec M.resolver` (see `X86Asm.Link.Lowering`), and `LinkModel.symValue` and
`LinkModel.modValue` give the encoder's `Fragment.resolve` the values a static linker would
patch in (see `X86Asm.Link.Range` for representability).

The loader assumptions — the image is mapped as laid out (Kraken's layout; for an `inUnit`
name, its definition's or copy's address is among the unit's labels), the GOT and TLS `GOT`
entries are filled before code runs, `fsBase` is the thread pointer and the TCB self-pointer is
in place — are separation-logic predicates and hypotheses of the theorems that need them, not
consequences of the model. That a name the executable refers to with a direct relocation is
`inUnit` (`ld`'s side: a static definition, or the copy it makes) is a hypothesis of the range
theorem (`Program.relocs_ok`); that every reference binds to that definition (the loader's
side, for modules using ordinary symbol lookup) is `Wf.sel_inUnit` with `Wf.lookup`.
-/

@[expose] public section

open VerifiedAsm VerifiedAsm.Link
namespace X86Asm.Link

/-- A definition a name can be bound to: its address and, for a thread-local symbol, its
module, its offset in the module's block, and (for static TLS) its offset from the thread
pointer. -/
structure Def where
  addr : Int64
  module : Option Int64 := none
  dtpoff : Option Int64 := none
  tpoff : Option Int64 := none

instance : HasAddr Def := ⟨Def.addr⟩

/-- What linking and loading decide about every name (see the module documentation): the core
model over x86-64's definitions, whose `sel` determines the TLS module and offsets too
(`module`, `dtpoff`, `tpoff`), and the TLS slots. -/
structure LinkModel extends LinkCore Def where
  /-- The thread pointer (`%fs` base). -/
  tp : Int64
  /-- The address of the GOT slot holding `tpoff`. -/
  gottpoff : Label → Option Int64
  /-- The address of the GOT pair (`tls_index`: module, offset) for `__tls_get_addr`. -/
  tlsgd : Label → Option Int64
  /-- The address of the GOT pair for the symbol's module, with offset zero. -/
  tlsld : Label → Option Int64
  /-- The address of each module's TLS block in this thread. -/
  tlsBlock : Int64 → Option Int64

namespace LinkModel

variable (M : LinkModel)

/-- The module id of a TLS symbol's selected definition. -/
def module (l : Label) : Option Int64 := (M.sel l).bind (·.module)

/-- The selected definition's offset in its module's TLS block. -/
def dtpoff (l : Label) : Option Int64 := (M.sel l).bind (·.dtpoff)

/-- The selected definition's offset from the thread pointer, for static TLS. -/
def tpoff (l : Label) : Option Int64 := (M.sel l).bind (·.tpoff)

/-- The address of a TLS symbol in this thread, through its module's block. -/
def tlsAddr (l : Label) : Option Int64 := do
  let m ← M.module l
  let b ← M.tlsBlock m
  let d ← M.dtpoff l
  return b + d

/-- Well-formedness: the core's (`LinkCore.Wf`: what the ELF rules guarantee of any link and
load, and the two assumptions about `inUnit` names), and the agreement of the two views of
static TLS. -/
structure Wf : Prop extends M.toLinkCore.Wf where
  /-- For static TLS, the thread pointer view and the module view give the same address. -/
  tls_static : ∀ l o, M.tpoff l = some o → M.tlsAddr l = some (M.tp + o)

/-- A direct name binds to the unit's own definition. -/
theorem Wf.bind_local {M : LinkModel} (h : M.Wf) (l : Label) (hl : M.pre l = false) :
    M.bind l = M.defAddr l :=
  h.toWf.bind_local l hl

/-- An `inUnit` name binds to the unit's definition (for a copy relocation, the copy),
preemptible or not. -/
theorem Wf.bind_inUnit {M : LinkModel} (h : M.Wf) (l : Label) (hl : M.inUnit l = true) :
    M.bind l = M.defAddr l :=
  h.toWf.bind_inUnit l hl

/-- A name that is not remote binds to the unit's own definition. -/
theorem Wf.bind_of_not_remote {M : LinkModel} (h : M.Wf) (l : Label) (hl : M.remote l = false) :
    M.bind l = M.defAddr l :=
  h.toWf.bind_of_not_remote l hl

/-- A direct thread-local name is the unit's own object: its module and block offset are the
local definition's. -/
theorem Wf.tlsAddr_local {M : LinkModel} (h : M.Wf) (l : Label) (hl : M.pre l = false) :
    M.tlsAddr l = do
      let d ← M.localDef l
      let m ← d.module
      let b ← M.tlsBlock m
      let o ← d.dtpoff
      return b + o := by
  simp only [tlsAddr, module, dtpoff, h.sel_local l hl]
  cases M.localDef l <;> simp

/-- The values of relocation modifiers: Kraken's `SymbolResolver`. A PLT call reaches the bound
definition; that is the contract only for a name that is present at run time (for an absent
hidden weak name `ld` resolves the call to the image base, so the code-model checker rejects
`@PLT` on undefined weak names, and calls to indirect names go through the GOT). -/
@[instance_reducible] def resolver : SymbolResolver where
  symbol?
    | .got, l => M.got l
    | .plt, l => M.bind l
    | .tpoff, l => M.tpoff l
    | .gottpoff, l => M.gottpoff l
    | .tlsgd, l => M.tlsgd l
    | .tlsld, l => M.tlsld l
    | .dtpoff, l => M.dtpoff l

/-- `S` for a relocation without modifier: the bound definition (for a non-preemptible name,
the unit's own one). -/
def symValue (l : Label) : Option Int := (M.bind l).map Int64.toInt

/-- `S` for a relocation with modifier `m`. -/
def modValue (m : SymModifier) (l : Label) : Option Int :=
  match m with
  | .plt => (M.plt l).map Int64.toInt
  | _ => (M.resolver.symbol? m l).map Int64.toInt

/-- Interposition: `l` now binds to the definition `d` (in another module that precedes the unit
in the lookup scope; `LinkCore.interpose`). Everything the binding determines follows it: the
address the GOT slot and PLT calls reach, and for TLS the module, the offsets and so
`tlsAddr`. -/
def interpose (l : Label) (d : Def) : LinkModel :=
  { M with toLinkCore := M.toLinkCore.interpose l d }

/-- Interposing a preemptible name that is not `inUnit` with a consistent definition (its static
TLS offset, if any, agrees with its module's block) keeps the model well formed
(`LinkCore.interpose_wf`). An `inUnit` name is not interposable: the executable's definition or
copy comes first in the lookup scope. -/
theorem interpose_wf {M : LinkModel} (h : M.Wf) {l : Label} (hl : M.pre l = true)
    (hc : M.inUnit l = false) (d : Def)
    (hd : ∀ o, d.tpoff = some o → ∃ m b off, d.module = some m ∧ M.tlsBlock m = some b ∧
      d.dtpoff = some off ∧ b + off = M.tp + o) :
    (M.interpose l d).Wf where
  toWf := LinkCore.interpose_wf h.toWf hl hc d
  tls_static l' o ho := by
    by_cases e : l' = l
    · subst e
      simp only [interpose, tpoff, LinkCore.interpose_sel, ite_true, Option.bind_some] at ho
      obtain ⟨m, b, off, hm, hb, hoff, hsum⟩ := hd o ho
      simp [tlsAddr, interpose, module, dtpoff, LinkCore.interpose_sel, hm, hb, hoff, hsum]
    · simp only [interpose, tpoff, LinkCore.interpose_sel, e, ite_false] at ho
      have := h.tls_static l' o ho
      simpa [tlsAddr, interpose, module, dtpoff, LinkCore.interpose_sel, e] using this

/-- The interposed definition wins: PLT calls and the GOT slot the loader fills for `l` reach
its address (`LinkCore.interpose_bind`), -/
theorem interpose_bind (l : Label) (d : Def) : (M.interpose l d).bind l = some d.addr :=
  M.toLinkCore.interpose_bind l d

/-- and a thread-local `l` is the interposed module's object in every thread. -/
theorem interpose_tlsAddr (l : Label) (d : Def) (m b off : Int64) (hm : d.module = some m)
    (hb : M.tlsBlock m = some b) (hoff : d.dtpoff = some off) :
    (M.interpose l d).tlsAddr l = some (b + off) := by
  simp [tlsAddr, interpose, module, dtpoff, LinkCore.interpose_sel, hm, hb, hoff]

/-- An interposition never changes a non-preemptible binding in a well-formed model: the only
well-formed models with a different binding for `l` are those with `l` preemptible
(`LinkCore.bind_eq_of_not_pre`). -/
theorem bind_eq_of_not_pre {M M' : LinkModel} (h : M.Wf) (h' : M'.Wf) {l : Label}
    (hpre : M.pre l = false) (hpre' : M'.pre l = false) (hdef : M.defAddr l = M'.defAddr l) :
    M.bind l = M'.bind l :=
  LinkCore.bind_eq_of_not_pre h.toWf h'.toWf hpre hpre' hdef

/-! ## Loader assumptions, as separation-logic predicates -/

/-- The loader filled a GOT slot with a binding. -/
def GotFilled (slot a : Int64) : DataMem → Prop :=
  Eq (a.toUInt64.At slot.toBitVec)

/-- The loader filled the `gottpoff` slot of `l` with its offset from the thread pointer. -/
def GotTpoffFilled (slot o : Int64) : DataMem → Prop :=
  Eq (o.toUInt64.At slot.toBitVec)

/-- The thread control block's first word points to itself (`%fs:0` is the thread pointer). -/
def TcbSelf (tp : Int64) : DataMem → Prop :=
  Eq (tp.toUInt64.At tp.toBitVec)

end LinkModel

end X86Asm.Link
