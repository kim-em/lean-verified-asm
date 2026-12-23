/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Link.Core
public import VerifiedAsm.Link.Tls
public import Kraken.AArch64.Semantics
public import Kraken.AArch64.Stack
public import AArch64Asm.Clobbers
import all Kraken.Separation

/-!
# The AArch64 link model

`LinkModel` is AArch64's link model: the core `VerifiedAsm.Link.LinkCore` (bindings, preemption,
interposition, `inUnit` and `localBound`, the GOT and PLT slots; see that module's
documentation) over AArch64's definitions (`Def`: an address and the core's thread-local data,
`TlsDef`), with the thread-local slots `gottprel` and `tlsdesc`. What is AArch64's:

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
  theorem;
* thread-local storage, in SYSVABI64's variant I, over the core's TLS model
  (`VerifiedAsm.Link.Tls`): a thread's state is a `ThreadTls`, whose thread pointer `th.tp` is
  `tpidr_el0`, with the 16-byte TCB at it and the static TLS blocks after it. A definition in
  static TLS has the offset `tprel l` from the thread pointer (AAELF64's `TPREL(S)`, the core's
  static view `TlsDef.tpoff`), the selected definition's: `tprel l = some o` is **static-TLS
  eligibility**, which local-exec and initial-exec both need, initial-exec independently of
  its GOT slot, and `ThreadTls.Wf`'s equation `th.block (module l) + dtpoff l = th.tp + o` holds
  for exactly those definitions. A symbol's address in the thread is `LinkCore.tlsAddr M th l`.
  The GOT slot `gottprel l` (`G(GTPREL(S))`) holds the offset (`GotTprelFilled`), and the
  descriptor `tlsdesc l` (`G(GTLSDESC(S))`, two GOT words) the resolver function and its argument
  (`TlsDescFilled`). The descriptor call's entry premise is `TlsDescEntry`: control at the
  resolver, `x0` the descriptor, `x30` the return address (4-aligned), and the caller's state
  ready (`TlsDescReady`): the thread's TLS state is well formed and its blocks are current
  (`ThreadTls.Wf`, `ThreadTls.Current`), the symbol has a module and an offset in its block
  (`TlsDescBinding`), the resolver function is 4-aligned, `sp` is 16-byte aligned, and the
  caller's frame lies outside the loader's memory `Lp`, one opaque region (`Outside`). Its callee
  contract is `TlsDescRet`: the resolver
  returns to the return address with the symbol's offset from the thread pointer in `x0`, and
  may change only `x0`, `x1`, `x30`, the flags, the stack it is allowed below `sp` and the
  loader's memory (`LoaderMem`); it may allocate the module's block in the thread and drop
  unloaded modules' blocks (`ThreadTls.Extends` on the model's modules), so the symbol has an
  address on return even when it had none at the call. It promises the address, not the memory
  there: a continuation that dereferences it owns the variable's bytes by its own premise, as for
  static TLS. It may run anywhere, so it is a call-boundary premise, never an assumption
  (`tlsDescRet_of_entry`: every entry state has a return it allows; `tlsDescRet_exists`: one
  that allocates the block and changes the loader's memory).

`LinkModel.resolver` gives Kraken's AArch64 `SymbolResolver` (the `:got:` modifier from `got`,
and the TLS modifiers from `tprel`, `gottprel` and `tlsdesc`), so linked code is run with it as
Kraken's `SymbolResolver` instance (`@step1 _ M.resolver`), and `LinkModel.symValue` and
`gotValue` give the encoder's `Fixup.valueWith` the values of `S` (see `AArch64Asm.Link.Range` for
representability). They are run-time values: for a relocation the static linker patches, the
value it writes; for one it turns into a dynamic relocation (an `ABS64` word to a preemptible
name in a PIE or shared object), the value the word holds after loading, not the bytes `ld`
writes in the file.

The loader assumptions (the image is mapped as laid out, the GOT and the TLS slots and descriptors
are filled before code runs, the thread's TLS state is well formed and `tpidr_el0` is its
thread pointer) are separation-logic predicates and hypotheses of the theorems that need them,
not consequences of the model.
-/

@[expose] public section

open VerifiedAsm VerifiedAsm.Link
namespace AArch64Asm.Link

/-- A definition a name can be bound to: its address and, for a thread-local symbol, the core's
TLS data (`TlsDef`): its module, its offset in the module's block, and, in static TLS, its
offset from the thread pointer (`TPREL`). -/
structure Def extends TlsDef where
  addr : Int64
  deriving DecidableEq, Repr, Inhabited

instance : HasTls Def := ⟨Def.toTlsDef⟩

/-- What linking and loading decide about every name (see the module documentation): the core
model over AArch64's definitions, whose `sel` determines the TLS module and offsets too
(`LinkCore.module`, `dtpoff`, `tpoff`), and the TLS slots. -/
structure LinkModel extends LinkCore Def Def.addr where
  /-- The address of the GOT slot holding the symbol's offset from the thread pointer,
  `G(GTPREL(S))` (initial-exec). -/
  gottprel : Kraken.Label → Option Int64 := fun _ => none
  /-- The address of the symbol's TLS descriptor, two GOT words (the resolver function and its
  argument), `G(GTLSDESC(S))`. -/
  tlsdesc : Kraken.Label → Option Int64 := fun _ => none

/-- A fact about the linked image that the link model, one address per name, does not carry, for
`LinkModel.Faithful` (`AArch64Asm.Link.Relocs`): the caller supplies it from the image. -/
structure ImageFacts where
  /-- The definition of `l` that wins the link is in a mergeable section (`SHF_MERGE`), whose
  entries `ld` may deduplicate and move independently. -/
  merged : Kraken.Label → Bool

namespace LinkModel

variable (M : LinkModel)

/-- The selected definition's offset from the thread pointer, `TPREL(S)`, for a definition in
static TLS (the core's static view, `LinkCore.tpoff`): `M.tprel l = some o` is static-TLS
eligibility. -/
def tprel (l : Kraken.Label) : Option Int64 := M.tpoff l

/-- Static-TLS eligibility is the selected definition's: `l` has a static offset exactly when
the definition every reference binds to has one, so it follows the binding under
interposition. -/
theorem tprel_of_sel {l : Kraken.Label} {d : Def} (hs : M.sel l = some d) {o : Int64}
    (ho : d.tpoff = some o) : M.tprel l = some o := by
  simp [tprel, LinkCore.tpoff, hs, HasTls.tls, ho]

/-- A direct thread-local name's static offset is the unit's own definition's. -/
theorem tprel_local {M : LinkModel} (h : M.Wf) {l : Kraken.Label} (hl : M.pre l = false) :
    M.tprel l = (M.localDef l).bind (·.tpoff) := by
  simp only [tprel, LinkCore.tpoff, h.sel_local l hl]
  rfl

/-- **The static view of a thread's TLS**: for a statically eligible definition (`tprel l =
some o`), the symbol's address in a thread whose TLS state is well formed is the thread pointer
plus `o` (`ThreadTls.Wf`). -/
theorem tlsAddr_of_tprel {M : LinkModel} {th : ThreadTls} (hth : th.Wf M.toLinkCore)
    {l : Kraken.Label} {o : Int64} (ho : M.tprel l = some o) :
    M.tlsAddr th l = some (th.tp + o) :=
  hth.static l o ho

/-- The values of relocation modifiers: Kraken's AArch64 `SymbolResolver`. The GOT-entry
modifiers give the entry's address, `G(e(S))`: `:got:` and `:got_lo12:` reach the GOT slot,
`:gottprel:` and `:gottprel_lo12:` the slot holding the symbol's `TPREL`, `:tlsdesc:` and
`:tlsdesc_lo12:` its descriptor; `:tprel_hi12:` and `:tprel_lo12_nc:` take its `TPREL`
itself. -/
@[instance_reducible] def resolver : Kraken.AArch64.SymbolResolver where
  symbol?
    | .gotEntry .got, l => M.got l
    | .gotEntry .gottprel, l => M.gottprel l
    | .gotEntry .tlsdesc, l => M.tlsdesc l
    | .tprel, l => M.tprel l

theorem resolver_got (l : Kraken.Label) :
    @Kraken.AArch64.symbol? M.resolver (.gotEntry .got) l = M.got l := rfl

theorem resolver_gottprel (l : Kraken.Label) :
    @Kraken.AArch64.symbol? M.resolver (.gotEntry .gottprel) l = M.gottprel l := rfl

theorem resolver_tlsdesc (l : Kraken.Label) :
    @Kraken.AArch64.symbol? M.resolver (.gotEntry .tlsdesc) l = M.tlsdesc l := rfl

theorem resolver_tprel (l : Kraken.Label) :
    @Kraken.AArch64.symbol? M.resolver .tprel l = M.tprel l := rfl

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

/-- The loader (or `ld`, statically) filled `l`'s initial-exec slot, exactly the slot
`M.gottprel l`, with the offset `o` from the thread pointer. Nothing holds without a slot. -/
def GotTprelFilled (l : Kraken.Label) (o : Int64) : DataMem → Prop :=
  match M.gottprel l with
  | some slot => Eq (o.toUInt64.At slot.toBitVec)
  | none => fun _ => False

theorem gotTprelFilled_eq {l : Kraken.Label} {slot : Int64} (h : M.gottprel l = some slot)
    (o : Int64) : M.GotTprelFilled l o = Eq (o.toUInt64.At slot.toBitVec) := by
  simp [GotTprelFilled, h]

/-- The loader filled `l`'s descriptor, exactly the descriptor `M.tlsdesc l` of the referenced
symbol: the resolver function `fn` in its first word and its argument `arg` in its second.
Nothing holds without a descriptor. -/
def TlsDescFilled (l : Kraken.Label) (fn arg : Int64) : DataMem → Prop :=
  match M.tlsdesc l with
  | some d => Eq (fn.toUInt64.At d.toBitVec) ⋆ Eq (arg.toUInt64.At (d + 8).toBitVec)
  | none => fun _ => False

theorem tlsDescFilled_eq {l : Kraken.Label} {d : Int64} (h : M.tlsdesc l = some d)
    (fn arg : Int64) : M.TlsDescFilled l fn arg =
      (Eq (fn.toUInt64.At d.toBitVec) ⋆ Eq (arg.toUInt64.At (d + 8).toBitVec)) := by
  simp [TlsDescFilled, h]

/-- What the descriptor call's `blr` may change: `x0` (the result), `x1`, `x30` (the link
register), the flags, the exclusive monitor (unconstrained: a resolver, like every callee, may
clear it) and the UNKNOWN bytes. `TlsDescRet` bounds the UNKNOWN bytes it may change by the
loader's memory. -/
def tlsDescClobbers : Clobbers :=
  { xregs := [.X0, .X1, .X30], nzcv := true, excl := true, unknown := true }

/-- **The loader's memory**, within the addresses `Lp`: one opaque region, a set of bytes. On
glibc (the platform assumption in `docs/ASM-aarch64.md`) it holds every byte the resolver and its
callees may write, other than the stack below `sp` (`Kraken.Stack.Reserve`): the TCB, the DTVs
with their counters and entries, the bytes of the TLS blocks it allocates or frees, runtime-private
TLS variables such as libc's allocator state, the allocator's metadata and free memory, and the
loader's own data. The resolver's internals are not modelled: its extent and contents are
unconstrained, so it may grow, shrink or change in any way, but never outside `Lp`. -/
def LoaderMem (Lp : BitVec 64 → Prop) : DataMem → Prop := fun m => ∀ a ∈ m, Lp a

/-- `a` is one of the `n` bytes of stack just below `r`, the bytes of `Kraken.Stack.Reserve n r`. -/
def InReserve (n : Nat) (r a : BitVec 64) : Prop := (a - (r - .ofNat 64 n)).toNat < n

/-- `P` lies outside the addresses `Lp`, address by address: no memory satisfying `P` has an
address in `Lp`, whichever bytes the split gives it. -/
def Outside (Lp : BitVec 64 → Prop) (P : DataMem → Prop) : Prop := ∀ m, P m → ∀ a ∈ m, ¬ Lp a

/-- **The symbol's TLS binding, for the descriptor call**: the selected definition of `l` has a
module `m` and an offset in its block, and every definition of the model in `m` is of one
instance `g` (the module-generation metadata are coherent). Then a resolver can always return
`l`'s address, allocating `m`'s block for `g` if the thread has none (`tlsDescRet_of_entry`):
without a binding `M.tlsAddr th' l` is `none` in every thread `th'`, and no return would meet
`TlsDescRet`. -/
def TlsDescBinding (l : Kraken.Label) : Prop :=
  ∃ m off g, M.module l = some m ∧ M.dtpoff l = some off ∧
    ∀ l', M.module l' = some m → M.gen l' = some g

/-- **The caller's state for the descriptor call**, for the thread `th`, the symbol `l` of the
descriptor `M.tlsdesc l` holding `fn` and `arg`, `n` bytes of stack below `sp`, the caller's frame
`R'` and the loader's memory `Lp` (a parameter of the call): what the call's entry state
(`TlsDescEntry`) inherits from the state before the sequence, whose instructions up to the call
change only `x0`, `x1` and `x30`.

* `tpidr_el0` is the thread pointer, and the thread's TLS state is well formed (`ThreadTls.Wf`:
  every static-TLS definition's block is where its `TPREL` puts it) and current
  (`ThreadTls.Current`): generations alone do not pin a block's address, so a current block at
  the wrong base would let a resolver that returns the loader's `TPREL` (the static resolver)
  return an offset other than the one `TlsDescRet` computes from the block;
* the symbol has a TLS binding (`TlsDescBinding`), so a return `TlsDescRet` allows exists
  (`tlsDescRet_of_entry`), and the resolver function `fn` is 4-aligned, so the `blr` reaches an
  address A64 can fetch from (the loader fills the descriptor with a function's address);
* `sp` is 16-byte aligned, as AAPCS64 requires at a call, and the resolver, an AAPCS64 function
  that may use the stack below it, needs;
* memory is the descriptor, the stack, the frame and the loader's memory, and the descriptor,
  the stack and the frame lie outside `Lp`, address by address (`Outside`): no part of the
  caller's frame is memory the resolver may change;
* no byte is both known and UNKNOWN (`MemApart`), so the parts above, all known, hold no UNKNOWN
  byte. -/
def TlsDescReady (th : ThreadTls) (l : Kraken.Label) (fn arg : Int64) (n : Nat)
    (R' : DataMem → Prop) (Lp : BitVec 64 → Prop) (s : Kraken.AArch64.MachineData) : Prop :=
  s.tpidrEL0 = th.tp.toUInt64 ∧ th.Wf M.toLinkCore ∧ th.Current M.toLinkCore ∧
    M.TlsDescBinding l ∧ fn.toBitVec.toNat % 4 = 0 ∧ s.regs.SP.toBitVec.toNat % 16 = 0 ∧
    Outside Lp (M.TlsDescFilled l fn arg ⋆ Kraken.Stack.Reserve n s.regs.SP.toBitVec ⋆ R') ∧
    (s.dmem =⋆ M.TlsDescFilled l fn arg ⋆ Kraken.Stack.Reserve n s.regs.SP.toBitVec ⋆
      R' ⋆ LoaderMem Lp) ∧
    MemApart s

/-- **The descriptor call's entry premise**, at the call's entry state `t`, for the return address
`ret` and the rest as `TlsDescReady`'s: control is at the resolver function `fn`, `x0` holds the
descriptor's address (SYSVABI64: the resolver finds its argument through it), `x30` the return
address, 4-aligned, so that A64 can resume there, and the state is ready for the call
(`TlsDescReady`). -/
def TlsDescEntry (th : ThreadTls) (l : Kraken.Label) (fn arg ret : Int64) (n : Nat)
    (R' : DataMem → Prop) (Lp : BitVec 64 → Prop) (t : Kraken.AArch64.MachineState) : Prop :=
  t.pc = fn ∧ (∃ d, M.tlsdesc l = some d ∧ t.data.regs.X0 = d.toUInt64) ∧
    t.data.regs.X30 = ret.toUInt64 ∧ ret.toBitVec.toNat % 4 = 0 ∧
    M.TlsDescReady th l fn arg n R' Lp t.data

/-- **The descriptor resolver's contract**, from the call's entry state `t` (`pc` the resolver
function, `x0` the descriptor, `x1` its function, `x30` the return address), at which
`TlsDescEntry` holds, to its return state `t'`, for the thread `th` at the call and `th'` at the
return, the return address `ret`, and the rest as `TlsDescEntry`'s:

* execution resumes at `ret` (`t'.pc = ret`);
* `th'` extends `th` on the model's modules (`ThreadTls.Extends`, `LinkCore.Loaded`): every block
  of the model's modules is kept, for its instance; the resolver may allocate the accessed
  module's block, and the blocks of other modules, which a `dlclose` may have unloaded, may go;
  and `th'`'s blocks are current;
* the symbol has an address `a` in `th'`, and `x0` is its offset from the thread pointer,
  `a − th.tp`;
* every register but `x0`, `x1` and `x30`, `sp`, `tpidr_el0` and the pointer-authentication
  state are as at entry, and the flags and the exclusive monitor are unconstrained
  (`tlsDescClobbers`); so is any state the resolver, like every callee, may change that the
  machine state does not record;
* memory still has the descriptor, the `n` bytes below the entry `sp` (owned, their contents
  unconstrained) and the caller's frame `R'` as it was, and the loader's memory (`LoaderMem Lp`),
  which may have changed in any way within `Lp`;
* no byte is both known and UNKNOWN (`MemApart`), and outside `Lp` the UNKNOWN bytes and, outside
  the `n` bytes below the entry `sp` too (`InReserve`), the known bytes are as at entry. Separation
  frames `R'` only as far as `R'` says, and `R'` may own a byte without fixing its value; so the
  footprint is stated address by address: the resolver changes memory, known or UNKNOWN, only
  within `Lp` and its stack allowance.

**It promises the address, not the memory there.** A continuation that dereferences the
symbol's address needs its own premise owning the TLS variable's bytes, in its frame, exactly as
for static TLS: the contract says nothing about the contents of a block it allocates.

It constrains the callee, not the caller: a theorem takes `TlsDescEntry` at the call and this as
the premise of an inner implication, for every `th'` and `t'`. It is not vacuous:
every entry state has a return it allows (`tlsDescRet_of_entry`), and `tlsDescRet_exists` gives
one with the block allocated and the loader's memory changed. -/
def TlsDescRet (th th' : ThreadTls) (l : Kraken.Label) (fn arg ret : Int64) (n : Nat)
    (R' : DataMem → Prop) (Lp : BitVec 64 → Prop) (t t' : Kraken.AArch64.MachineState) : Prop :=
  t'.pc = ret ∧ th.Extends M.toLinkCore.Loaded th' ∧ th'.Current M.toLinkCore ∧
    (∃ a, M.tlsAddr th' l = some a ∧ t'.data.regs.X0 = (a - th.tp).toUInt64) ∧
    tlsDescClobbers.Agree t.data t'.data ∧
    (t'.data.dmem =⋆ M.TlsDescFilled l fn arg ⋆ Kraken.Stack.Reserve n t.data.regs.SP.toBitVec ⋆
      R' ⋆ LoaderMem Lp) ∧
    MemApart t'.data ∧
    ∀ a, ¬ Lp a → (¬ InReserve n t.data.regs.SP.toBitVec a → t'.data.dmem[a]? = t.data.dmem[a]?) ∧
      t'.data.unknownMem[a]? = t.data.unknownMem[a]?

private theorem inter_empty {p q : DataMem} (h : ∀ k, k ∈ p → k ∈ q → False) : p.inter q = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
  exact h k hk.1 hk.2

private theorem mem_union {p q : DataMem} {k : BitVec 64} : k ∈ p.union q ↔ k ∈ p ∨ k ∈ q := by
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]

private theorem not_mem_of_inter {p q : DataMem} (h : p.inter q = ∅) {k : BitVec 64}
    (hp : k ∈ p) (hq : k ∈ q) : False := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem] at h
  exact h k (by rw [Std.ExtHashMap.inter_eq]; exact Std.ExtHashMap.mem_inter_iff.2 ⟨hp, hq⟩)

/-- **The contract can be met**: from every entry state (`TlsDescEntry`) for a symbol with a
module `m` of instance `g` and an offset in its block, the resolver allocates `m`'s block at `b`
for `g` if the thread has none (`ThreadTls.withBlock`), changes the loader's memory (a byte `v`
at a loader address `y` not known at entry, which is then no longer UNKNOWN either), and
returns. -/
theorem tlsDescRet_exists {th : ThreadTls} {l : Kraken.Label} {m off : Int64} {g : Nat}
    (hm : M.module l = some m) (hoff : M.dtpoff l = some off)
    (hcoh : ∀ l', M.module l' = some m → M.gen l' = some g) (b : Int64)
    {fn arg ret : Int64} {n : Nat} {R' : DataMem → Prop} {Lp : BitVec 64 → Prop}
    {t : Kraken.AArch64.MachineState} (he : M.TlsDescEntry th l fn arg ret n R' Lp t)
    (y : BitVec 64) (hy : Lp y) (hyf : y ∉ t.data.dmem) (v : UInt8) :
    ∃ th' t', M.TlsDescRet th th' l fn arg ret n R' Lp t t' ∧ th' = th.withBlock m b g ∧
      t'.data.dmem[y]? = some v := by
  obtain ⟨-, -, -, -, _, -, hcur, -, -, -, _, ⟨a, c, hu, hd, ha, hc⟩, hap⟩ := he
  have hdm : ∀ k, k ∈ a ∨ k ∈ c → k ∈ t.data.dmem := fun k h => by rw [← hu]; exact mem_union.2 h
  obtain ⟨b', hb'⟩ : ∃ b', (th.withBlock m b g).block m = some b' := by
    simp only [ThreadTls.withBlock]; cases th.block m <;> simp
  have haddr := LinkCore.tlsAddr_of (M := M.toLinkCore) hm hb' hoff
  have hac : a.inter (c.insert y v) = ∅ := inter_empty fun k hka hkc => by
    rw [Std.ExtHashMap.mem_insert] at hkc
    rcases hkc with hky | hkc
    · simp only [beq_iff_eq] at hky; subst hky; exact hyf (hdm _ (.inl hka))
    · exact not_mem_of_inter hd hka hkc
  refine ⟨th.withBlock m b g,
    ⟨{ t.data with regs := { t.data.regs with X0 := (b' + off - th.tp).toUInt64 },
                   dmem := a.union (c.insert y v), unknownMem := t.data.unknownMem.erase y }, ret⟩,
    ⟨rfl, th.extends_withBlock _ m b g, hcur.withBlock hcoh, ⟨_, haddr, rfl⟩,
      ⟨fun r hr => ?_, fun _ => rfl, fun _ => rfl, fun h => by simp [tlsDescClobbers] at h,
        fun h => by simp [tlsDescClobbers] at h, rfl, rfl⟩,
      ⟨a, c.insert y v, rfl, hac, ha, ?_⟩, fun k hk hkd => ?_, fun k hk => ⟨fun _ => ?_, ?_⟩⟩, rfl,
      ?_⟩
  · cases r <;> simp_all [tlsDescClobbers, Kraken.AArch64.Reg64s.getXReg]
  · intro k hk
    rw [Std.ExtHashMap.mem_insert] at hk
    rcases hk with hky | hkc
    · simp only [beq_iff_eq] at hky; exact hky ▸ hy
    · exact hc k hkc
  · -- `k` is UNKNOWN at entry and not `y`, so it was not known, and is not now.
    simp only [Std.ExtHashMap.mem_erase, beq_eq_false_iff_ne] at hk
    obtain ⟨hky, hku⟩ := hk
    rcases mem_union.1 hkd with hka | hkc
    · exact hap k hku (hdm _ (.inl hka))
    · rw [Std.ExtHashMap.mem_insert] at hkc
      rcases hkc with hyk | hkc
      · simp only [beq_iff_eq] at hyk; exact hky hyk
      · exact hap k hku (hdm _ (.inr hkc))
  · -- `k` is not the loader address `y`, so its known byte is as at entry.
    show (a.union (c.insert y v))[k]? = t.data.dmem[k]?
    have hyk : (y == k) = false := by
      simp only [beq_eq_false_iff_ne]; exact fun h => hk (h ▸ hy)
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
      Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_insert]
    simp [hyk]
  · show (t.data.unknownMem.erase y)[k]? = t.data.unknownMem[k]?
    rw [Std.ExtHashMap.getElem?_erase]
    have : (y == k) = false := by
      simp only [beq_eq_false_iff_ne]; exact fun h => hk (h ▸ hy)
    simp [this]
  · show (a.union (c.insert y v))[y]? = some v
    rw [Std.ExtHashMap.union_eq,
      Std.ExtHashMap.getElem?_union_of_not_mem_left fun h => hyf (hdm _ (.inl h)),
      Std.ExtHashMap.getElem?_insert_self]

/-- **Every entry state has a return the contract allows**: from every entry state
(`TlsDescEntry`, so for a symbol with a TLS binding, `TlsDescBinding`), the resolver can return,
allocating the symbol's module's block for its instance if the thread has none and leaving memory
as it was. So the inner implication of a theorem that takes `TlsDescRet` for every return
(`generalDynamic_runs`) is never vacuous. -/
theorem tlsDescRet_of_entry {th : ThreadTls} {l : Kraken.Label} {fn arg ret : Int64} {n : Nat}
    {R' : DataMem → Prop} {Lp : BitVec 64 → Prop} {t : Kraken.AArch64.MachineState}
    (he : M.TlsDescEntry th l fn arg ret n R' Lp t) :
    ∃ th' t', M.TlsDescRet th th' l fn arg ret n R' Lp t t' := by
  obtain ⟨-, -, -, -, _, -, hcur, ⟨m, off, g, hm, hoff, hcoh⟩, -, -, _, hmem, hap⟩ := he
  obtain ⟨b', hb'⟩ : ∃ b', (th.withBlock m 0 g).block m = some b' := by
    simp only [ThreadTls.withBlock]; cases th.block m <;> simp
  have haddr := LinkCore.tlsAddr_of (M := M.toLinkCore) hm hb' hoff
  refine ⟨th.withBlock m 0 g,
    ⟨{ t.data with regs := { t.data.regs with X0 := (b' + off - th.tp).toUInt64 } }, ret⟩,
    rfl, th.extends_withBlock _ m 0 g, hcur.withBlock hcoh, ⟨_, haddr, rfl⟩,
    ⟨fun r hr => ?_, fun _ => rfl, fun _ => rfl, fun h => by simp [tlsDescClobbers] at h,
      fun h => by simp [tlsDescClobbers] at h, rfl, rfl⟩, hmem, hap, fun _ _ => ⟨fun _ => rfl, rfl⟩⟩
  cases r <;> simp_all [tlsDescClobbers, Kraken.AArch64.Reg64s.getXReg]

/-- **Every return the contract allows is aligned**: it resumes at the return address, which the
entry premise has 4-aligned (`TlsDescEntry`). So the returns `tlsDescRet_of_entry` and
`tlsDescRet_exists` give are too. -/
theorem TlsDescRet.pc_aligned {th th' : ThreadTls} {l : Kraken.Label} {fn arg ret : Int64}
    {n : Nat} {R' : DataMem → Prop} {Lp : BitVec 64 → Prop} {t t' : Kraken.AArch64.MachineState}
    (he : M.TlsDescEntry th l fn arg ret n R' Lp t)
    (h : M.TlsDescRet th th' l fn arg ret n R' Lp t t') :
    t'.pc.toBitVec.toNat % 4 = 0 := by
  rw [h.1]; exact he.2.2.2.1

/-- A thread that already has the symbol's address keeps it across the call: the result is that
address's offset from the thread pointer. With `TlsDescEntry`, that address is in the current
instance's block (`ThreadTls.Current`), not a stale one. -/
theorem TlsDescRet.x0_of {th th' : ThreadTls} {l : Kraken.Label} {fn arg ret : Int64} {n : Nat}
    {R' : DataMem → Prop} {Lp : BitVec 64 → Prop} {t t' : Kraken.AArch64.MachineState}
    (h : M.TlsDescRet th th' l fn arg ret n R' Lp t t') {a : Int64}
    (ha : M.tlsAddr th l = some a) : t'.data.regs.X0 = (a - th.tp).toUInt64 := by
  obtain ⟨_, hext, _, ⟨a', ha', hx⟩, _⟩ := h
  rw [hext.tlsAddr (fun _ h => h) ha] at ha'
  cases ha'
  exact hx

/-- The thread's TLS state stays well formed across the call. -/
theorem TlsDescRet.wf {th th' : ThreadTls} {l : Kraken.Label} {fn arg ret : Int64} {n : Nat}
    {R' : DataMem → Prop} {Lp : BitVec 64 → Prop} {t t' : Kraken.AArch64.MachineState}
    (h : M.TlsDescRet th th' l fn arg ret n R' Lp t t') (hw : th.Wf M.toLinkCore) :
    th'.Wf M.toLinkCore :=
  hw.extend h.2.1 fun _ h => h

end LinkModel

end AArch64Asm.Link
