/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Encode.Resolve
import LeanX86Asm.Program.CodeModel
import LeanX86Asm.Link.Kraken

/-!
# The link model

A `LinkModel` is what the static linker and the dynamic loader decide about the symbols an
object refers to, once the image is linked and loaded:

* the *link unit* (the executable or shared library the object is linked into) defines some
  names at addresses (`defAddr`); in Kraken, the unit is the program whose layout gives those
  addresses as its labels;
* every reference to a name *binds* to one definition (`bind`). A non-preemptible name binds to
  the unit's own definition (`Wf.bind_local`); a preemptible one binds to whatever the dynamic
  linker resolves it to, which may be an interposed definition in another module
  (`LinkModel.interpose` keeps the model well formed);
* the GOT is a memory region: `got l` is the address of `l`'s slot, which the loader fills with
  `bind l` before code runs (`GotFilled`). A PLT call reaches `bind l` (the PLT stub's
  indirection through its own GOT slot is not modelled);
* thread-local storage, in the psABI's variant II: the thread pointer `tp` (Kraken's
  `fsBase`) points at the thread control block, whose first word points to itself
  (`TcbSelf`); a static TLS symbol's address is `tp + tpoff l` (`tpoff l` is negative, the
  static TLS blocks lie below the TCB); the GOT slot `gottpoff l` holds `tpoff l`
  (`GotTpoffFilled`); every TLS symbol has a module id `module l` and an offset `dtpoff l` in
  that module's block, whose address in this thread is `tlsBlock m`, and the `tls_index` pairs
  at `tlsgd l` (module and offset) and `tlsld l` (module and zero) are what
  `__tls_get_addr` takes. `Wf.tls_static` says the two views agree for static TLS.

`LinkModel.resolver` gives Kraken's `SymbolResolver`, so linked code is specified with
`LinkedFragmentSpec M.resolver` (see `LeanX86Asm.Link.Lowering`), and `LinkModel.symValue` and
`LinkModel.modValue` give the encoder's `Fragment.resolve` the values a static linker would
patch in (see `LeanX86Asm.Link.Range` for representability).

The loader assumptions — the image is mapped as laid out (Kraken's layout), the GOT and TLS
`GOT` entries are filled before code runs, `fsBase` is the thread pointer and the TCB
self-pointer is in place — are separation-logic predicates and hypotheses of the theorems
that need them, not consequences of the model.
-/

namespace LeanX86Asm.Link



/-- What linking and loading decide about every name (see the module documentation). -/
structure LinkModel where
  /-- Whether each name is preemptible (`CodeModel.preemptibleName` of the program's code model
  and symbol table, by `LinkModel.Agrees`). -/
  pre : Label → Bool
  /-- Where the link unit defines each name. -/
  defAddr : Label → Option Int64
  /-- The definition each reference to a name binds to at run time. -/
  bind : Label → Option Int64
  /-- The address of each name's GOT slot. -/
  got : Label → Option Int64
  /-- The thread pointer (`%fs` base). -/
  tp : Int64
  /-- A static TLS symbol's offset from the thread pointer. -/
  tpoff : Label → Option Int64
  /-- The address of the GOT slot holding `tpoff`. -/
  gottpoff : Label → Option Int64
  /-- The address of the GOT pair (`tls_index`: module, offset) for `__tls_get_addr`. -/
  tlsgd : Label → Option Int64
  /-- The address of the GOT pair for the symbol's module, with offset zero. -/
  tlsld : Label → Option Int64
  /-- The symbol's offset in its module's TLS block. -/
  dtpoff : Label → Option Int64
  /-- The module id of a TLS symbol. -/
  module : Label → Option Int64
  /-- The address of each module's TLS block in this thread. -/
  tlsBlock : Int64 → Option Int64

namespace LinkModel

variable (M : LinkModel)

/-- The address of a TLS symbol in this thread, through its module's block. -/
def tlsAddr (l : Label) : Option Int64 := do
  let m ← M.module l
  let b ← M.tlsBlock m
  let d ← M.dtpoff l
  return b + d

/-- Well-formedness: what the ELF rules guarantee of any link and load. -/
structure Wf : Prop where
  /-- A non-preemptible name binds to the link unit's own definition (and to nothing if the
  unit lacks one). -/
  bind_local : ∀ l, M.pre l = false → M.bind l = M.defAddr l
  /-- For static TLS, the thread pointer view and the module view give the same address. -/
  tls_static : ∀ l o, M.tpoff l = some o → M.tlsAddr l = some (M.tp + o)

/-- The model agrees with a program's code model and symbol table on preemptibility. -/
def Agrees (cm : CodeModel) (syms : List Symbol) : Prop :=
  ∀ l, M.pre l = cm.preemptibleName syms l

/-- The values of relocation modifiers: Kraken's `SymbolResolver`. A PLT call reaches the bound
definition. -/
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
  (M.resolver.symbol? m l).map Int64.toInt

/-- Interposition: `l` now binds to `a` (a definition in another module that precedes the unit
in the lookup scope). -/
def interpose (l : Label) (a : Int64) : LinkModel :=
  { M with bind := fun l' => if l' = l then some a else M.bind l' }

/-- Interposing a preemptible name keeps the model well formed. -/
theorem interpose_wf {M : LinkModel} (h : M.Wf) {l : Label} (hl : M.pre l = true) (a : Int64) :
    (M.interpose l a).Wf where
  bind_local l' hl' := by
    have hl'' : M.pre l' = false := hl'
    have : l' ≠ l := by rintro rfl; rw [hl] at hl''; cases hl''
    simp [interpose, this, h.bind_local l' hl'']
  tls_static := h.tls_static

/-- The interposed definition wins: every PLT call and every GOT slot the loader fills for `l`
now reach `a`. -/
theorem interpose_bind (l : Label) (a : Int64) : (M.interpose l a).bind l = some a := by
  simp [interpose]

/-- An interposition never changes a non-preemptible binding in a well-formed model: the only
well-formed models with a different binding for `l` are those with `l` preemptible. -/
theorem bind_eq_of_not_pre {M M' : LinkModel} (h : M.Wf) (h' : M'.Wf) {l : Label}
    (hpre : M.pre l = false) (hpre' : M'.pre l = false) (hdef : M.defAddr l = M'.defAddr l) :
    M.bind l = M'.bind l := by
  rw [h.bind_local l hpre, h'.bind_local l hpre', hdef]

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

end LeanX86Asm.Link
