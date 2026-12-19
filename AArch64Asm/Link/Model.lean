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
  (`TlsDescFilled`). The descriptor call's entry premise is `TlsDescEntry`: the thread's
  blocks are current (`ThreadTls.Current`), and the caller's frame lies outside the addresses
  the loader may change (`Outside`), which include the TCB's DTV pointer. Its callee contract is
  `TlsDescRet`: the resolver returns to the return address with the symbol's offset from the
  thread pointer in `x0`, and may change only `x0`, `x1`, `x30`, the flags, the stack it is
  allowed below `sp` and the loader's private memory (`LoaderMem`); it may allocate the module's
  block in the thread, initialised from the module's image (`tlsImage`, `NewBlock`), and drop
  unloaded modules' blocks (`ThreadTls.Extends` on the model's modules), so the symbol has an
  address, backed by memory, on return even when it had none at the call. It may run anywhere,
  so it is a call-boundary premise, never an assumption (`tlsDescRet_exists_alloc` and
  `tlsDescRet_exists_present` show it can be met).

`LinkModel.resolver` gives Kraken's AArch64 `SymbolResolver` (the `:got:` modifier from `got`,
and the TLS modifiers from `tprel`, `gottprel` and `tlsdesc`), so linked code is run with
`Kraken.AArch64.Executable.withResolver`, and `LinkModel.symValue` and `gotValue` give the
encoder's `Fixup.valueWith` the values of `S` (see `AArch64Asm.Link.Range` for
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
  /-- The initialisation image of each module's TLS block, by module id: its `PT_TLS` segment's
  `p_filesz` bytes (`.tdata`) followed by `p_memsz - p_filesz` zeros (`.tbss`). A new block is
  initialised from it. -/
  tlsImage : Int64 → List UInt8 := fun _ => []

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

/-- The values of relocation modifiers: Kraken's AArch64 `SymbolResolver`. `:got:` and
`:got_lo12:` reach the GOT slot, `:gottprel:` and `:gottprel_lo12:` the slot holding the
symbol's `TPREL`, `:tlsdesc:` and `:tlsdesc_lo12:` its descriptor, and `:tprel_hi12:` and
`:tprel_lo12_nc:` take its `TPREL` itself. -/
@[instance_reducible] def resolver : Kraken.AArch64.SymbolResolver where
  symbol?
    | .got, l => M.got l
    | .gottprel, l => M.gottprel l
    | .tlsdesc, l => M.tlsdesc l
    | .tprel, l => M.tprel l

theorem resolver_got (l : Kraken.Label) : M.resolver.symbol? .got l = M.got l := rfl

theorem resolver_gottprel (l : Kraken.Label) : M.resolver.symbol? .gottprel l = M.gottprel l :=
  rfl

theorem resolver_tlsdesc (l : Kraken.Label) : M.resolver.symbol? .tlsdesc l = M.tlsdesc l := rfl

theorem resolver_tprel (l : Kraken.Label) : M.resolver.symbol? .tprel l = M.tprel l := rfl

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
register) and the flags. -/
def tlsDescClobbers : Clobbers := { xregs := [.X0, .X1, .X30], nzcv := true }

/-- **The loader's private memory**, within the addresses `Lp`: the threads' DTVs and the TCBs'
pointers to them, the allocator's memory and the loader's own data. It is owned by the loader,
not by the code calling into it: its extent and contents are unconstrained, so it may grow, shrink
or change (a DTV replaced or updated), but never outside `Lp`. -/
def LoaderMem (Lp : BitVec 64 → Prop) : DataMem → Prop := fun m => ∀ a ∈ m, Lp a

/-- `P` lies outside the addresses `Lp`, address by address: no memory satisfying `P` has an
address in `Lp`, whichever bytes the split gives it. -/
def Outside (Lp : BitVec 64 → Prop) (P : DataMem → Prop) : Prop := ∀ m, P m → ∀ a ∈ m, ¬ Lp a

/-- The block of `l`'s module that the call allocated in the thread, initialised from the
module's image (`tlsImage`), if the thread had none at the call (`th`) and has one at the return
(`th'`); nothing otherwise. -/
def NewBlock (th th' : ThreadTls) (l : Kraken.Label) : DataMem → Prop :=
  match M.module l with
  | some m => match th.block m, th'.block m with
    | none, some b => Eq ((M.tlsImage m).At b.toBitVec)
    | _, _ => Std.ExtHashMap.emp
  | none => Std.ExtHashMap.emp

/-- **The descriptor call's entry premise**, at the call's entry state `t` (`pc` the resolver
function) for the thread `th`, the symbol `l` of the descriptor `M.tlsdesc l` holding `fn` and
`arg`, `n` bytes of stack below `sp`, the caller's frame `R'` and the loader's private addresses
`Lp`:

* `tpidr_el0` is the thread pointer, and the thread's blocks are current (`ThreadTls.Current`);
* the TCB's first word, the DTV pointer that glibc replaces when the DTV grows, is in `Lp`;
* memory is the descriptor, the stack, the frame and the loader's memory, and the descriptor, the
  stack and the frame lie outside `Lp` (`Outside`, address by address), so that no part of the
  caller's frame is memory the resolver may change. -/
def TlsDescEntry (th : ThreadTls) (l : Kraken.Label) (fn arg : Int64) (n : Nat)
    (R' : DataMem → Prop) (Lp : BitVec 64 → Prop) (t : Kraken.AArch64.MachineState) : Prop :=
  t.data.tpidrEL0 = th.tp.toUInt64 ∧ th.Current M.toLinkCore ∧
    (∀ i < 8, Lp (th.tp.toBitVec + .ofNat 64 i)) ∧
    Outside Lp (M.TlsDescFilled l fn arg ⋆ Kraken.Stack.Reserve n t.data.regs.SP.toBitVec ⋆ R') ∧
    (t.data.dmem =⋆ M.TlsDescFilled l fn arg ⋆ Kraken.Stack.Reserve n t.data.regs.SP.toBitVec ⋆
      R' ⋆ LoaderMem Lp)

/-- **The descriptor resolver's contract**, from the call's entry state `t` (`pc` the resolver
function, `x0` the descriptor, `x1` its function, `x30` the return address), at which
`TlsDescEntry` holds, to its return state `t'`, for the thread `th` at the call and `th'` at the
return, the return address `ret`, and the rest as `TlsDescEntry`'s:

* execution resumes at `ret` (`t'.pc = ret`);
* `th'` extends `th` on the model's modules (`ThreadTls.Extends`, `LinkCore.Loaded`): every block
  of the model's modules is kept, for its instance; the resolver may allocate the accessed
  module's block, as glibc's does on a dynamic-only module's first access, and the blocks of
  other modules, which a `dlclose` may have unloaded, may go; and `th'`'s blocks are current;
* the symbol has an address `a` in `th'`, and `x0` is its offset from the thread pointer,
  `a − th.tp`;
* every register but `x0`, `x1` and `x30`, `sp`, `tpidr_el0` and the pointer-authentication
  state are as at entry, and the flags are unconstrained (`tlsDescClobbers`); so is any state the
  resolver, like every callee, may change that the machine state does not record;
* memory still has the descriptor, the `n` bytes below the entry `sp` (owned, their contents
  unconstrained) and the caller's frame `R'` as it was; it has the block the call allocated, if
  any, initialised from the module's image (`NewBlock`), now the caller's: so a continuation that
  dereferences the symbol's address on a first access needs no other premise, and on a later
  access the block is in the caller's frame as before; and the loader's private memory
  (`LoaderMem Lp`) may have changed in any way within `Lp`.

It constrains the callee, not the caller: a theorem takes `TlsDescEntry` at the call and this as
the premise of an inner implication, for every `th'` and `t'`. It is not vacuous:
`tlsDescRet_exists_alloc` gives a return state on a first access, allocating and initialising
the block and changing the loader's memory, and `tlsDescRet_exists_present` one on a later
access. -/
def TlsDescRet (th th' : ThreadTls) (l : Kraken.Label) (fn arg ret : Int64) (n : Nat)
    (R' : DataMem → Prop) (Lp : BitVec 64 → Prop) (t t' : Kraken.AArch64.MachineState) : Prop :=
  t'.pc = ret ∧ th.Extends M.toLinkCore.Loaded th' ∧ th'.Current M.toLinkCore ∧
    (∃ a, M.tlsAddr th' l = some a ∧ t'.data.regs.X0 = (a - th.tp).toUInt64) ∧
    tlsDescClobbers.Agree t.data t'.data ∧
    (t'.data.dmem =⋆ M.TlsDescFilled l fn arg ⋆ Kraken.Stack.Reserve n t.data.regs.SP.toBitVec ⋆
      R' ⋆ M.NewBlock th th' l ⋆ LoaderMem Lp)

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

/-- **A first access can return**: from every entry state (`TlsDescEntry`) for a symbol with a
module `m` of instance `g` and an offset in its block, where the thread has no block for `m`, the
resolver allocates the block at `x` (fresh memory) and initialises it from the module's image,
updates the loader's memory (a byte `v` at the fresh loader address `y`, for the DTV), and
returns. The block's bytes are the image's (`hv`). -/
theorem tlsDescRet_exists_alloc {th : ThreadTls} {l : Kraken.Label} {m off : Int64} {g : Nat}
    (hm : M.module l = some m) (hoff : M.dtpoff l = some off)
    (hcoh : ∀ l', M.module l' = some m → M.gen l' = some g) (hnone : th.block m = none)
    {fn arg ret : Int64} {n : Nat} {R' : DataMem → Prop} {Lp : BitVec 64 → Prop}
    {t : Kraken.AArch64.MachineState} (he : M.TlsDescEntry th l fn arg n R' Lp t)
    (x : BitVec 64) (hx : ∀ k ∈ (M.tlsImage m).At x, k ∉ t.data.dmem)
    (y : BitVec 64) (hy : Lp y) (hyf : y ∉ t.data.dmem) (hyx : y ∉ (M.tlsImage m).At x)
    (v : UInt8) :
    ∃ th' t', M.TlsDescRet th th' l fn arg ret n R' Lp t t' ∧
      th'.block m = some (Int64.ofBitVec x) ∧ t'.data.dmem[y]? = some v ∧
      ∀ k, k ∈ (M.tlsImage m).At x → t'.data.dmem[k]? = ((M.tlsImage m).At x)[k]? := by
  obtain ⟨_, hcur, _, _, a, b, hu, hd, ha, hb⟩ := he
  have hdm : ∀ k, k ∈ a ∨ k ∈ b → k ∈ t.data.dmem := fun k h => by rw [← hu]; exact mem_union.2 h
  have hnb : M.NewBlock th (th.withBlock m (Int64.ofBitVec x) g) l = Eq ((M.tlsImage m).At x) := by
    simp only [NewBlock, hm, hnone, th.withBlock_block m (Int64.ofBitVec x) g hnone]
    rfl
  generalize (M.tlsImage m).At x = img at hx hyx hnb ⊢
  have hblk := th.withBlock_block m (Int64.ofBitVec x) g hnone
  have haddr := LinkCore.tlsAddr_of (M := M.toLinkCore) hm hblk hoff
  have hai : a.inter img = ∅ := inter_empty fun k hka hki => hx k hki (hdm k (.inl hka))
  have hab : (a.union img).inter (b.insert y v) = ∅ := inter_empty fun k hk hkb => by
    rw [Std.ExtHashMap.mem_insert] at hkb
    rcases mem_union.1 hk with hka | hki
    · rcases hkb with hky | hkb
      · simp only [beq_iff_eq] at hky; subst hky; exact hyf (hdm _ (.inl hka))
      · exact not_mem_of_inter hd hka hkb
    · rcases hkb with hky | hkb
      · simp only [beq_iff_eq] at hky; subst hky; exact hyx hki
      · exact hx k hki (hdm k (.inr hkb))
  refine ⟨th.withBlock m (Int64.ofBitVec x) g,
    ⟨{ t.data with regs := { t.data.regs with X0 := (Int64.ofBitVec x + off - th.tp).toUInt64 },
                   dmem := (a.union img).union (b.insert y v) }, ret⟩,
    ⟨rfl, th.extends_withBlock _ m _ g, hcur.withBlock hcoh, ⟨_, haddr, rfl⟩,
      ⟨fun r hr => ?_, fun _ => rfl, fun _ => rfl, rfl, rfl⟩,
      ⟨a.union img, b.insert y v, rfl, hab, ⟨a, img, rfl, hai, ha, hnb ▸ rfl⟩, ?_⟩⟩,
    hblk, ?_, ?_⟩
  · cases r <;> simp_all [tlsDescClobbers, Kraken.AArch64.Reg64s.getXReg]
  · intro k hk
    rw [Std.ExtHashMap.mem_insert] at hk
    rcases hk with hky | hkb
    · simp only [beq_iff_eq] at hky; exact hky ▸ hy
    · exact hb k hkb
  · show ((a.union img).union (b.insert y v))[y]? = some v
    have hy' : y ∉ a.union img := fun h => (mem_union.1 h).elim (fun h => hyf (hdm _ (.inl h))) hyx
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union_of_not_mem_left hy',
      Std.ExtHashMap.getElem?_insert_self]
  · intro k hk
    show ((a.union img).union (b.insert y v))[k]? = img[k]?
    have hkb : k ∉ b.insert y v := fun h => not_mem_of_inter hab (mem_union.2 (.inr hk)) h
    have hka : k ∉ a := fun h => not_mem_of_inter hai h hk
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union_of_not_mem_right hkb,
      Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union_of_not_mem_left hka]

/-- **A later access can return**: where the thread already has the symbol's address, the
resolver returns it, changing nothing else. -/
theorem tlsDescRet_exists_present {th : ThreadTls} {l : Kraken.Label} {a : Int64}
    (ha : M.tlsAddr th l = some a) {fn arg ret : Int64} {n : Nat} {R' : DataMem → Prop}
    {Lp : BitVec 64 → Prop} {t : Kraken.AArch64.MachineState}
    (he : M.TlsDescEntry th l fn arg n R' Lp t) :
    ∃ t', M.TlsDescRet th th l fn arg ret n R' Lp t t' := by
  obtain ⟨_, hcur, _, _, hmem⟩ := he
  have hnb : M.NewBlock th th l = Std.ExtHashMap.emp := by
    unfold NewBlock
    cases M.module l with
    | none => rfl
    | some m => cases hb : th.block m <;> simp only [hb]
  refine ⟨⟨{ t.data with regs := { t.data.regs with X0 := (a - th.tp).toUInt64 } }, ret⟩,
    rfl, ThreadTls.Extends.refl _ th, hcur, ⟨a, ha, rfl⟩,
    ⟨fun r hr => ?_, fun _ => rfl, fun _ => rfl, rfl, rfl⟩, ?_⟩
  · cases r <;> simp_all [tlsDescClobbers, Kraken.AArch64.Reg64s.getXReg]
  · show (M.TlsDescFilled l fn arg ⋆ Kraken.Stack.Reserve n t.data.regs.SP.toBitVec ⋆ R' ⋆
      M.NewBlock th th l ⋆ LoaderMem Lp) t.data.dmem
    rw [hnb, Std.ExtHashMap.sep_assoc _ Std.ExtHashMap.emp, Std.ExtHashMap.emp_sep]
    exact hmem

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
