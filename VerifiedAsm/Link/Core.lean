/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Program.CodeModel

/-!
# The core link model

A `LinkCore D` is the architecture-independent half of what the static linker and the dynamic
loader decide about the symbols an object refers to, once the image is linked and loaded
(PLAN.md, "Link model"). Each architecture extends it with its own slots (x86-64's TLS GOT
entries, for example: `X86Asm.Link.LinkModel`), its resolver for the proof framework and its
relocation arithmetic. `D` is the architecture's type of definitions, which the core sees only
through their addresses (`HasAddr`): on x86-64 a definition also carries its thread-local
module and offsets, so that they follow the binding.

* the *link unit* (the executable or shared library the object is linked into) defines some
  names (`localDef`, at `defAddr`); in the proof framework, the unit is the program whose
  layout gives those addresses as its labels;
* every reference to a name *binds* to one definition, the one the dynamic linker selects
  (`sel`, at `bind`). A non-preemptible name binds to the unit's own definition
  (`Wf.bind_local`); a preemptible one binds to whatever the dynamic linker resolves it to,
  which may be an interposed definition in another module (`LinkCore.interpose` keeps the
  model well formed), unless its selected definition is in the unit;
* *definitions in the final executable*: `inUnit l` says that the definition `l` is bound to is
  local to the link unit, a non-PIC executable, although the object being checked sees `l` as
  preemptible (undefined, or common). That is the case when `ld` resolves `l` statically: to a
  definition in another object file or archive member linked into the executable, to the
  executable's own allocation of a common symbol, to a canonical PLT entry, or, for a shared
  library's data object that the executable refers to directly (not through the GOT or PLT),
  to a *copy*: `ld` allocates a copy in the executable and emits a copy relocation, which the
  loader applies by copying the library's initial contents. The executable precedes every
  library in the lookup scope, so every reference that goes through symbol lookup, the
  libraries' GOT entries included, binds to the copy. Either way the definition is the unit's
  own (`localDef`), and an `inUnit` name selects it (`Wf.sel_inUnit`, `Wf.bind_inUnit`)
  although it is preemptible, so it cannot be interposed (`interpose_wf` requires
  `inUnit l = false`). `remote l`, indirect and not `inUnit`, is what may bind outside the
  unit;
* `localBound l` records that some other module binds its *own* references to `l` to its own
  definition instead of looking `l` up: a shared library linked with `-Bsymbolic` (or
  `--dynamic-list`), or defining `l` protected. Such a library's references miss the
  executable's copy. The model has one binding `sel l` for every reference in every module, so
  `Wf.lookup` assumes that no module binds a preemptible `inUnit` name locally;
* the GOT is a memory region: `got l` is the address of `l`'s slot, which the loader fills with
  `bind l` before code runs. A PLT call reaches `bind l` (the PLT stub's indirection through its
  own GOT slot is not modelled), but its relocation is resolved against `plt l`, the PLT entry
  (or the local definition), which is what must be near the code;
* `pre l` says the name is *indirect*: the code model must reach it through the GOT or PLT
  because it is preemptible or because it is an undefined weak name that may resolve to 0
  (`CodeModel.indirectName`); `Agrees` ties `pre` to the symbol table.

The loader assumptions (the image is mapped as laid out, the GOT is filled before code runs)
are hypotheses of each architecture's theorems, not consequences of the model.
-/

@[expose] public section

namespace VerifiedAsm.Link

/-- The address of a definition a name can be bound to: an architecture's definitions may carry
more (on x86-64, the thread-local module and offsets), which the core does not see. -/
class HasAddr (D : Type) where
  /-- The definition's address. -/
  addr : D → Int64

/-- What linking and loading decide about every name, for any architecture (see the module
documentation); `D` is the architecture's type of definitions. -/
structure LinkCore (D : Type) where
  /-- Whether each name is indirect: preemptible or nullable (`CodeModel.indirectName` of the
  program's code model and symbol table, by `LinkCore.Agrees`). -/
  pre : Kraken.Label → Bool
  /-- The link unit's own definition of each name. -/
  localDef : Kraken.Label → Option D
  /-- The definition the dynamic linker selects for each name: every reference binds to it
  (`bind`), and whatever else a definition carries is this one's. -/
  sel : Kraken.Label → Option D
  /-- The address of each name's GOT slot. -/
  got : Kraken.Label → Option Int64
  /-- The target of each name's PLT-relative call relocations: its PLT entry in the link unit,
  or the definition itself when the linker binds the call locally. A call through it reaches
  `bind`; only this address, not the callee's, need be near the code. -/
  plt : Kraken.Label → Option Int64
  /-- Whether each name's selected definition is local to the link unit (a non-PIC executable)
  although the object sees it as preemptible: a definition from another object or archive
  member linked into it, its own allocation of a common symbol, a canonical PLT entry, or `ld`'s
  copy of a shared library's data object (a copy relocation). It is `localDef`, and every
  reference binds to it (`Wf.sel_inUnit`, under `Wf.lookup`). -/
  inUnit : Kraken.Label → Bool := fun _ => false
  /-- Whether some other module binds its own references to each name locally, not through
  symbol lookup (`-Bsymbolic`, `--dynamic-list`, a protected definition). -/
  localBound : Kraken.Label → Bool := fun _ => false

namespace LinkCore

variable {D : Type} (M : LinkCore D)

/-- A name that may bind outside the link unit: indirect (`pre`), and not `inUnit`. -/
def remote (l : Kraken.Label) : Bool := M.pre l && !M.inUnit l

/-- The model agrees with a program's code model and symbol table on preemptibility. -/
def Agrees (cm : CodeModel) (syms : List Symbol) : Prop :=
  ∀ l, M.pre l = CodeModel.indirectName cm syms l

/-- Well-formedness: what the ELF rules guarantee of any link and load, and, for `inUnit`
names, two assumptions about the loader and the other modules (`sel_inUnit`, `lookup`). An
architecture's model may add conditions on what its definitions carry. -/
structure Wf : Prop where
  /-- A direct name selects the link unit's own definition (and nothing if the unit lacks
  one). -/
  sel_local : ∀ l, M.pre l = false → M.sel l = M.localDef l
  /-- **Assumption** about the loader's lookup scopes (not an ELF guarantee): an `inUnit` name
  selects the unit's definition. `ld` resolved it statically, and the loader resolves every
  lookup of it, the shared libraries' GOT entries included, to that definition, which comes
  first in the usual lookup scope (for a copy: the psABI's copy relocation). `RTLD_DEEPBIND`,
  or any scope where the executable does not come first, breaks it. -/
  sel_inUnit : ∀ l, M.inUnit l = true → M.sel l = M.localDef l
  /-- **Assumption** (not an ELF guarantee): no module binds a preemptible `inUnit` name
  locally, so that `sel` describes every module's references (see the module documentation;
  `-Bsymbolic` libraries break it). -/
  lookup : ∀ l, M.inUnit l = true → M.pre l = true → M.localBound l = false

/-- The update of `f` at `l`. -/
def upd {α} (f : Kraken.Label → α) (l : Kraken.Label) (v : α) : Kraken.Label → α :=
  fun l' => if l' = l then v else f l'

/-- Interposition: `l` now binds to the definition `d` (in another module that precedes the unit
in the lookup scope). Everything the binding determines follows it: the address the GOT slot
and PLT calls reach, and whatever else the definition carries. -/
def interpose (l : Kraken.Label) (d : D) : LinkCore D := { M with sel := upd M.sel l (some d) }

/-- Interposition selects `d` for `l`, and keeps every other name's selection. -/
theorem interpose_sel (l : Kraken.Label) (d : D) (l' : Kraken.Label) :
    (M.interpose l d).sel l' = if l' = l then some d else M.sel l' := rfl

/-- Interposing a preemptible name that is not `inUnit` keeps the model well formed. An
`inUnit` name is not interposable: the executable's definition or copy comes first in the
lookup scope. -/
theorem interpose_wf {M : LinkCore D} (h : M.Wf) {l : Kraken.Label} (hl : M.pre l = true)
    (hc : M.inUnit l = false) (d : D) : (M.interpose l d).Wf where
  sel_local l' hl' := by
    have hl'' : M.pre l' = false := hl'
    have : l' ≠ l := by rintro rfl; rw [hl] at hl''; cases hl''
    simp [interpose, upd, this, h.sel_local l' hl'']
  sel_inUnit l' hl' := by
    have hl'' : M.inUnit l' = true := hl'
    have : l' ≠ l := by rintro rfl; rw [hc] at hl''; cases hl''
    simp [interpose, upd, this, h.sel_inUnit l' hl'']
  lookup := h.lookup

/-! ## Addresses -/

variable [HasAddr D]

/-- Where the link unit defines each name. -/
def defAddr (l : Kraken.Label) : Option Int64 := (M.localDef l).map HasAddr.addr

/-- The definition each reference to a name binds to at run time. -/
def bind (l : Kraken.Label) : Option Int64 := (M.sel l).map HasAddr.addr

variable {M}

/-- A direct name binds to the unit's own definition. -/
theorem Wf.bind_local (h : M.Wf) (l : Kraken.Label) (hl : M.pre l = false) :
    M.bind l = M.defAddr l := by
  simp [bind, defAddr, h.sel_local l hl]

/-- An `inUnit` name binds to the unit's definition (for a copy relocation, the copy),
preemptible or not. -/
theorem Wf.bind_inUnit (h : M.Wf) (l : Kraken.Label) (hl : M.inUnit l = true) :
    M.bind l = M.defAddr l := by
  simp [bind, defAddr, h.sel_inUnit l hl]

/-- A name that is not remote binds to the unit's own definition. -/
theorem Wf.bind_of_not_remote (h : M.Wf) (l : Kraken.Label) (hl : M.remote l = false) :
    M.bind l = M.defAddr l := by
  cases hp : M.pre l
  · exact h.bind_local l hp
  · cases hc : M.inUnit l
    · simp [remote, hp, hc] at hl
    · exact h.bind_inUnit l hc

/-- The interposed definition wins: PLT calls and the GOT slot the loader fills for `l` reach
its address. -/
theorem interpose_bind (M : LinkCore D) (l : Kraken.Label) (d : D) :
    (M.interpose l d).bind l = some (HasAddr.addr d) := by
  simp [interpose, bind, upd]

/-- An interposition never changes a non-preemptible binding in a well-formed model: the only
well-formed models with a different binding for `l` are those with `l` preemptible. -/
theorem bind_eq_of_not_pre {M M' : LinkCore D} (h : M.Wf) (h' : M'.Wf) {l : Kraken.Label}
    (hpre : M.pre l = false) (hpre' : M'.pre l = false) (hdef : M.defAddr l = M'.defAddr l) :
    M.bind l = M'.bind l := by
  rw [h.bind_local l hpre, h'.bind_local l hpre', hdef]

end LinkCore

end VerifiedAsm.Link
