/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Encode.Resolve
public import X86Asm.Program.CodeModel
public import X86Asm.Link.Kraken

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
  (`LinkModel.interpose` keeps the model well formed), unless its selected definition is in
  the unit;
* *definitions in the final executable*: `inUnit l` says that the definition `l` is bound to is
  local to the link unit, a non-PIC executable, although the object being checked sees `l` as
  preemptible (undefined, or common). That is the case when `ld` resolves `l` statically: to a
  definition in another object file or archive member linked into the executable, to the
  executable's own allocation of a common symbol, or, for a shared library's data object that
  the executable refers to directly (not through the GOT or PLT), to a *copy*: per the psABI,
  `ld` allocates a copy in the executable and emits an `R_X86_64_COPY`, which the loader
  applies by copying the library's initial contents. The executable precedes every library in
  the lookup scope, so every reference that goes through symbol lookup, the libraries' GOT
  entries included, binds to the copy. Either way the definition is the unit's own
  (`localDef`), and an `inUnit` name selects it (`Wf.sel_inUnit`, `Wf.bind_inUnit`) although it
  is preemptible, so it cannot be interposed (`interpose_wf` requires `inUnit l = false`).
  `remote l`, indirect and not `inUnit`, is what may bind outside the unit;
* `localBound l` records that some other module binds its *own* references to `l` to its own
  definition instead of looking `l` up: a shared library linked with `-Bsymbolic` (or
  `--dynamic-list`), or defining `l` protected. Such a library's references miss the
  executable's copy (GNU `ld` 2.41 still makes the `R_X86_64_COPY` for a `-Bsymbolic`
  library's object: a store through the copy is not seen by the library's GOT load). The model
  has one binding `sel l` for every reference in every module, so `Wf.lookup` assumes that no
  module binds a preemptible `inUnit` name locally. (`ld` refuses a copy of a protected object;
  `-Bsymbolic` it cannot detect.);
* the GOT is a memory region: `got l` is the address of `l`'s slot, which the loader fills with
  `bind l` before code runs (`GotFilled`). A PLT call reaches `bind l` (the PLT stub's
  indirection through its own GOT slot is not modelled), but its `R_X86_64_PLT32` is resolved
  against `plt l`, the PLT entry (or the local definition), which is what must be near the code;
* `pre l` says the name is *indirect*: the code model must reach it through the GOT or PLT
  because it is preemptible or because it is an undefined weak name that may resolve to 0
  (`CodeModel.indirectName`); `Agrees` ties `pre` to the symbol table;
* thread-local storage, in the psABI's variant II: the thread pointer `tp` (Kraken's
  `fsBase`) points at the thread control block, whose first word points to itself
  (`TcbSelf`); a static TLS symbol's address is `tp + tpoff l` (`tpoff l` is negative, the
  static TLS blocks lie below the TCB); the GOT slot `gottpoff l` holds `tpoff l`
  (`GotTpoffFilled`); every TLS symbol has a module id `module l` and an offset `dtpoff l` in
  that module's block, whose address in this thread is `tlsBlock m`, and the `tls_index` pairs
  at `tlsgd l` (module and offset) and `tlsld l` (module and zero) are what
  `__tls_get_addr` takes. `Wf.tls_static` says the two views agree for static TLS.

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

open VerifiedAsm
namespace X86Asm.Link



/-- A definition a name can be bound to: its address and, for a thread-local symbol, its
module, its offset in the module's block, and (for static TLS) its offset from the thread
pointer. -/
structure Def where
  addr : Int64
  module : Option Int64 := none
  dtpoff : Option Int64 := none
  tpoff : Option Int64 := none

/-- What linking and loading decide about every name (see the module documentation). -/
structure LinkModel where
  /-- Whether each name is indirect: preemptible or nullable (`CodeModel.indirectName` of the
  program's code model and symbol table, by `LinkModel.Agrees`). -/
  pre : Label → Bool
  /-- The link unit's own definition of each name, with its TLS data. -/
  localDef : Label → Option Def
  /-- The definition the dynamic linker selects for each name: every reference binds to it.
  The address, and for TLS the module and offsets, are all this definition's (`bind`,
  `module`, `dtpoff`, `tpoff`). -/
  sel : Label → Option Def
  /-- The address of each name's GOT slot. -/
  got : Label → Option Int64
  /-- The target of each name's `R_X86_64_PLT32` relocations: its PLT entry in the link unit,
  or the definition itself when the linker binds the call locally. A call through it reaches
  `bind` (`resolver`); only this address, not the callee's, need be near the code. -/
  plt : Label → Option Int64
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
  /-- Whether each name's selected definition is local to the link unit (a non-PIC executable)
  although the object sees it as preemptible: a definition from another object or archive
  member linked into it, its own allocation of a common symbol, or `ld`'s copy of a shared
  library's data object (`R_X86_64_COPY`). It is `localDef`, and every reference binds to it
  (`Wf.sel_inUnit`, under `Wf.lookup`). -/
  inUnit : Label → Bool := fun _ => false
  /-- Whether some other module binds its own references to each name locally, not through
  symbol lookup (`-Bsymbolic`, `--dynamic-list`, a protected definition). -/
  localBound : Label → Bool := fun _ => false

namespace LinkModel

variable (M : LinkModel)

/-- Where the link unit defines each name. -/
def defAddr (l : Label) : Option Int64 := (M.localDef l).map (·.addr)

/-- The definition each reference to a name binds to at run time. -/
def bind (l : Label) : Option Int64 := (M.sel l).map (·.addr)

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

/-- A name that may bind outside the link unit: indirect (`pre`), and not `inUnit`. -/
def remote (l : Label) : Bool := M.pre l && !M.inUnit l

/-- Well-formedness: what the ELF rules guarantee of any link and load, and, for `inUnit`
names, two assumptions about the loader and the other modules (`sel_inUnit`, `lookup`). -/
structure Wf : Prop where
  /-- A direct name selects the link unit's own definition (and nothing if the unit lacks
  one), with its TLS module and offsets. -/
  sel_local : ∀ l, M.pre l = false → M.sel l = M.localDef l
  /-- **Assumption** about the loader's lookup scopes (not an ELF guarantee): an `inUnit` name
  selects the unit's definition. `ld` resolved it statically, and the loader resolves every
  lookup of it, the shared libraries' GOT entries included, to that definition, which comes
  first in the usual lookup scope (for a copy: psABI, `R_X86_64_COPY`). `RTLD_DEEPBIND`, or any
  scope where the executable does not come first, breaks it (`docs/ASM-x86_64.md`, *Copy
  relocations*). -/
  sel_inUnit : ∀ l, M.inUnit l = true → M.sel l = M.localDef l
  /-- **Assumption** (not an ELF guarantee): no module binds a preemptible `inUnit` name
  locally, so that `sel` describes every module's references (see the module documentation;
  `-Bsymbolic` libraries break it). -/
  lookup : ∀ l, M.inUnit l = true → M.pre l = true → M.localBound l = false
  /-- For static TLS, the thread pointer view and the module view give the same address. -/
  tls_static : ∀ l o, M.tpoff l = some o → M.tlsAddr l = some (M.tp + o)

/-- A direct name binds to the unit's own definition. -/
theorem Wf.bind_local {M : LinkModel} (h : M.Wf) (l : Label) (hl : M.pre l = false) :
    M.bind l = M.defAddr l := by
  simp [bind, defAddr, h.sel_local l hl]

/-- An `inUnit` name binds to the unit's definition (for a copy relocation, the copy),
preemptible or not. -/
theorem Wf.bind_inUnit {M : LinkModel} (h : M.Wf) (l : Label) (hl : M.inUnit l = true) :
    M.bind l = M.defAddr l := by
  simp [bind, defAddr, h.sel_inUnit l hl]

/-- A name that is not remote binds to the unit's own definition. -/
theorem Wf.bind_of_not_remote {M : LinkModel} (h : M.Wf) (l : Label) (hl : M.remote l = false) :
    M.bind l = M.defAddr l := by
  cases hp : M.pre l
  · exact h.bind_local l hp
  · cases hc : M.inUnit l
    · simp [remote, hp, hc] at hl
    · exact h.bind_inUnit l hc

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

/-- The model agrees with a program's code model and symbol table on preemptibility. -/
def Agrees (cm : CodeModel) (syms : List Symbol) : Prop :=
  ∀ l, M.pre l = CodeModel.indirectName cm syms l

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

/-- The update of `f` at `l`. -/
def upd {α} (f : Label → α) (l : Label) (v : α) : Label → α := fun l' => if l' = l then v else f l'

/-- Interposition: `l` now binds to the definition `d` (in another module that precedes the unit
in the lookup scope). Everything the binding determines follows it: the address the GOT slot
and PLT calls reach, and for TLS the module, the offsets and so `tlsAddr`. -/
def interpose (l : Label) (d : Def) : LinkModel := { M with sel := upd M.sel l (some d) }

/-- Interposing a preemptible name that is not `inUnit` with a consistent definition (its static
TLS offset, if any, agrees with its module's block) keeps the model well formed. An `inUnit`
name is not interposable: the executable's definition or copy comes first in the lookup
scope. -/
theorem interpose_wf {M : LinkModel} (h : M.Wf) {l : Label} (hl : M.pre l = true)
    (hc : M.inUnit l = false) (d : Def)
    (hd : ∀ o, d.tpoff = some o → ∃ m b off, d.module = some m ∧ M.tlsBlock m = some b ∧
      d.dtpoff = some off ∧ b + off = M.tp + o) :
    (M.interpose l d).Wf where
  sel_local l' hl' := by
    have hl'' : M.pre l' = false := hl'
    have : l' ≠ l := by rintro rfl; rw [hl] at hl''; cases hl''
    simp [interpose, upd, this, h.sel_local l' hl'']
  sel_inUnit l' hl' := by
    have hl'' : M.inUnit l' = true := hl'
    have : l' ≠ l := by rintro rfl; rw [hc] at hl''; cases hl''
    simp [interpose, upd, this, h.sel_inUnit l' hl'']
  lookup := h.lookup
  tls_static l' o ho := by
    by_cases e : l' = l
    · subst e
      simp only [interpose, tpoff, upd, ite_true, Option.bind_some] at ho
      obtain ⟨m, b, off, hm, hb, hoff, hsum⟩ := hd o ho
      simp [tlsAddr, interpose, module, dtpoff, upd, hm, hb, hoff, hsum]
    · simp only [interpose, tpoff, upd, e, ite_false] at ho
      have := h.tls_static l' o ho
      simpa [tlsAddr, interpose, module, dtpoff, upd, e] using this

/-- The interposed definition wins: PLT calls and the GOT slot the loader fills for `l` reach
its address, -/
theorem interpose_bind (l : Label) (d : Def) : (M.interpose l d).bind l = some d.addr := by
  simp [interpose, bind, upd]

/-- and a thread-local `l` is the interposed module's object in every thread. -/
theorem interpose_tlsAddr (l : Label) (d : Def) (m b off : Int64) (hm : d.module = some m)
    (hb : M.tlsBlock m = some b) (hoff : d.dtpoff = some off) :
    (M.interpose l d).tlsAddr l = some (b + off) := by
  simp [tlsAddr, interpose, module, dtpoff, upd, hm, hb, hoff]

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

end X86Asm.Link
