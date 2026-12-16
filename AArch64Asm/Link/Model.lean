/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Link.Core
public import Kraken.AArch64.Semantics

/-!
# The AArch64 link model

`LinkModel` is AArch64's link model: the core `VerifiedAsm.Link.LinkCore` (bindings, preemption,
interposition, `inUnit` and `localBound`, the GOT and PLT slots; see that module's
documentation) over AArch64's definitions (`Def`, an address; milestone 20 adds the
thread-local data and the `gottprel` and `tlsdesc` slots). What is AArch64's:

* the GOT: `got l` is the address of `l`'s slot, `G(GDAT(S))` in AAELF64's terms, which the
  `R_AARCH64_ADR_GOT_PAGE` and `R_AARCH64_LD64_GOT_LO12_NC` relocations of
  `adrp Xd, :got:l` and `ldr Xt, [Xn, :got_lo12:l]` reach; the loader fills it with `bind l`
  before code runs (`GotFilled`), or `ld` fills it statically (GNU `ld` does not relax a GOT
  load to a direct one, black box, 2.42, 2.45.1 and 2.46);
* copies and canonical PLT entries: for a shared library's data object that a non-PIC
  executable refers to directly, `ld` emits an `R_AARCH64_COPY`, and for a function whose
  address it takes directly, a canonical PLT entry; an `inUnit` name binds to that copy or
  entry (`LinkCore.Wf.bind_inUnit`). AArch64's forcing rules (which references make `ld` do so)
  are the code-model checker's (`AArch64Asm.Check.forcesCopy`, `forcesCanonicalPlt`);
* calls: a `bl`/`b` (`R_AARCH64_CALL26`, `JUMP26`) is resolved per call site, against the
  definition, `l`'s PLT entry (`LinkCore.plt`), or a veneer `ld` inserts near the call when
  neither is within ±128 MiB. Which one, and that it is in reach, is an assumption of the range
  theorem (`AArch64Asm.Link.Range`). For the emitter's zero-addend `bl` only, that the veneer or
  the PLT entry reaches `bind l` is the lowering theorems' assumption
  (`AArch64Asm.Link.Lowering`, `Veneer`); a `JUMP26` or a call with an addend has no lowering
  theorem (a `b f+8` reaches `f + 8`, not `bind f`).

`LinkModel.resolver` gives Kraken's AArch64 `SymbolResolver` (the `:got:` modifier from `got`;
the TLS modifiers resolve nothing until milestone 20), so linked code is run with
`Kraken.AArch64.Executable.withResolver`, and `LinkModel.symValue` and `gotValue` give the
encoder's `Fixup.valueWith` the values of `S` (see `AArch64Asm.Link.Range` for
representability). They are run-time values: for a relocation the static linker patches, the
value it writes; for one it turns into a dynamic relocation (an `ABS64` word to a preemptible
name in a PIE or shared object), the value the word holds after loading, not the bytes `ld`
writes in the file.

The loader assumptions (the image is mapped as laid out, the GOT is filled before code runs) are
separation-logic predicates and hypotheses of the theorems that need them, not consequences of
the model.
-/

@[expose] public section

open VerifiedAsm VerifiedAsm.Link
namespace AArch64Asm.Link

/-- A definition a name can be bound to: its address. (Milestone 20 adds the thread-local
module and offsets.) -/
structure Def where
  addr : Int64
  deriving DecidableEq, Repr, Inhabited

/-- What linking and loading decide about every name (see the module documentation): the core
model over AArch64's definitions. -/
abbrev LinkModel := LinkCore Def Def.addr

/-- A fact about the linked image that the link model, one address per name, does not carry, for
`LinkModel.Faithful` (`AArch64Asm.Link.Relocs`): the caller supplies it from the image. -/
structure ImageFacts where
  /-- The definition of `l` that wins the link is in a mergeable section (`SHF_MERGE`), whose
  entries `ld` may deduplicate and move independently. -/
  merged : Kraken.Label → Bool

namespace LinkModel

variable (M : LinkModel)

/-- The values of relocation modifiers: Kraken's AArch64 `SymbolResolver`. `:got:` and
`:got_lo12:` reach the GOT slot; the TLS modifiers (`gottprel`, `tlsdesc`, `tprel`) resolve
nothing until milestone 20 (the code-model checker refuses them). -/
@[instance_reducible] def resolver : Kraken.AArch64.SymbolResolver where
  symbol?
    | .got, l => M.got l
    | _, _ => none

theorem resolver_got (l : Kraken.Label) : M.resolver.symbol? .got l = M.got l := rfl

/-- `S` for a relocation against the symbol: the bound definition at run time (for a name that
is not remote, the unit's own one). For a word `ld` leaves to a dynamic relocation it is the
loaded value, not the bytes in the file. -/
def symValue (l : Kraken.Label) : Option Int := (M.bind l).map Int64.toInt

/-- `S` for an absolute relocation against the symbol (`R_AARCH64_ABS64`): the binding, or, for
a name nothing binds that `null` says may be absent (the program's undefined weak names,
`nullableName`), 0: AAELF64 (*Weak references*) gives an unresolved weak reference the value 0
for an absolute relocation, which `ld` writes statically or the loader at run time. That
resolved zero is distinct from a lookup the model lacks (`none`), for a name that is not
nullable. (A checked program refers to a nullable name only through its GOT slot or by such a
word: the checker refuses a branch to one, and every direct kind.) -/
def absValue (null : Kraken.Label → Bool) (l : Kraken.Label) : Option Int :=
  match M.bind l with
  | some x => some x.toInt
  | none => if null l then some 0 else none

/-- The address a reference to `l` computes at run time, as `absValue` gives it: the binding, or 0
for a nullable name nothing binds (the GOT slot the loader fills, AAELF64 *Weak references*), and
nothing for a name that is not nullable and has no binding. The lowering theorems
(`AArch64Asm.Link.Lowering`) take it for the address and the call. -/
def addrValue (null : Kraken.Label → Bool) (l : Kraken.Label) : Option Int64 :=
  match M.bind l with
  | some x => some x
  | none => if null l then some 0 else none

theorem absValue_eq_addrValue (null : Kraken.Label → Bool) (l : Kraken.Label) :
    M.absValue null l = (M.addrValue null l).map Int64.toInt := by
  unfold absValue addrValue
  cases M.bind l <;> simp only [Option.map_some] <;> split <;> rfl

/-- For a name that is not nullable, `addrValue` is the binding. -/
theorem addrValue_of_not_null {null : Kraken.Label → Bool} {l : Kraken.Label}
    (h : null l = false) : M.addrValue null l = M.bind l := by
  unfold addrValue
  cases M.bind l <;> simp [h]

/-- `S` for a relocation against the GOT slot (`R_AARCH64_ADR_GOT_PAGE`,
`R_AARCH64_LD64_GOT_LO12_NC`): the slot's address, `G(GDAT(S))`. -/
def gotValue (l : Kraken.Label) : Option Int := (M.got l).map Int64.toInt

/-! ## Loader assumptions, as separation-logic predicates -/

/-- The loader (or `ld`, statically) filled a GOT slot with a binding. -/
def GotFilled (slot a : Int64) : DataMem → Prop :=
  Eq (a.toUInt64.At slot.toBitVec)

end LinkModel

end AArch64Asm.Link
