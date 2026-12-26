/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Link.Core

/-!
# The core thread-local storage model

The architecture-independent half of what linking and loading decide about thread-local
storage (PLAN.md, "Link model": the TLS blocks are part of the shared structure), over the core
link model `LinkCore` (`VerifiedAsm.Link.Core`).

* **Definitions.** A definition of a thread-local symbol carries its TLS data (`TlsDef`): the
  module whose TLS block holds it (`module`, a module id), its offset in that block (`dtpoff`),
  and, for a definition in static TLS, its offset from the thread pointer (`tpoff`, the *static
  view*). An architecture's definitions expose it through `HasTls`; x86-64's and AArch64's
  `Def`s extend `TlsDef`. They are the selected definition's (`LinkCore.sel`), so they follow
  the binding under interposition: `LinkCore.module`, `dtpoff` and `tpoff` read them there.
* **The static view, by variant.** Both variants compute a static TLS address as the thread
  pointer plus the static offset; they differ in where the static blocks lie. In variant II
  (x86-64), the thread pointer is the thread control block's address, the blocks lie below it
  and the static offset (`R_X86_64_TPOFF`) is negative. In variant I (AArch64), the thread pointer
  is `tpidr_el0`, the 16-byte TCB is at it and the blocks follow, so the static offset
  (`TPREL`, AAELF64) is at least 16. `TlsDef.tpoff` is that offset in both; each architecture
  names it (`AArch64Asm.Link.LinkModel.tprel`).
* **The thread.** A thread's TLS state is not the link's: `ThreadTls` is one thread's thread
  pointer (`tp`) and the address of each module's block in that thread (`block`). The address
  of a thread-local symbol in that thread is `LinkCore.tlsAddr M th l`: its module's block plus
  its offset in it.
* **Well-formedness** (`ThreadTls.Wf`): the two views agree for every definition with a static
  offset: `th.block (M.module l) + M.dtpoff l = th.tp + M.tpoff l` whenever `M.tpoff l = some o`,
  for the selected definition. It is stated for exactly those definitions; a dynamic-only
  definition's block is the loader's choice, and only the module view describes it.
* **Lazy allocation and unloading** (`ThreadTls.Extends`): a dynamic-only module's block need not
  exist in a thread until the thread first reaches it, through the TLS descriptor resolver or
  `__tls_get_addr`, which allocates it. The same slow path may also bring a stale thread up to date
  after a `dlclose` and free the blocks of modules that are no longer loaded, and a later `dlopen`
  may reuse such a module's id for a different module (black box, glibc 2.42 under QEMU: the next
  TLS module `dlopen`ed after a `dlclose` gets the unloaded module's id, and the unloaded module's
  block was freed at the thread's first allocating access after that reuse, whether to the new
  module or to another newly loaded one; an allocating access between the `dlclose` and the reuse
  did not free it). So a thread's later state extends its earlier one only on the modules *live*
  across the step: the same thread pointer, and every live module's block at the same address
  (`withBlock` adds one). For a link model, the live modules include its own (`LinkCore.Loaded`, the
  modules of the definitions it selects): the unit's references bind to them, and the dynamic linker
  does not unload a module that a loaded module depends on, so they stay loaded, under the same ids.
  Extending on them keeps every address the thread had in the model (`Extends.tlsAddr`) and keeps
  `ThreadTls.Wf` (`Wf.extend`); other modules' blocks may go or change.
* **Instances** (`ThreadTls.Current`): a module id is not a module. A definition carries the
  generation of its module's instance (`TlsDef.gen`), and each of a thread's blocks the generation
  it was allocated for (`ThreadTls.inst`). A block for an id that a newer instance reuses is stale:
  glibc frees it rather than use it (black box, glibc 2.42: after the reuse, the new module's first
  access gets a fresh block holding its own initial image, and the old block is freed). The
  generations are the model's numbering. **Assumption:** that glibc tells a reused id's instances
  apart as this numbering does is not measured; what is measured is the effect above, and that the
  thread's DTV word 0 is a counter that an allocating access brings up to date, by one for each
  `dlopen` or `dlclose` of a TLS module since (for modules in dynamic TLS it does not change at the
  `dlopen` or `dlclose` itself). The thread's blocks are *current* for a model when each block of a
  module of the model's definitions is for that definition's instance; extending keeps a block's
  instance.

Like the other loader assumptions, `ThreadTls.Wf` and the thread pointer's value in the machine
state (`%fs` base, `tpidr_el0`) are hypotheses of the theorems that need them.
-/

@[expose] public section

namespace VerifiedAsm.Link

/-- What a definition of a thread-local symbol carries (see the module documentation): its
module id, its offset in its module's TLS block, and for static TLS its offset from the thread
pointer (the static view: x86-64's `TPOFF`, AArch64's `TPREL`). -/
structure TlsDef where
  /-- The module id of the TLS block holding the definition. -/
  module : Option Int64 := none
  /-- The definition's offset in its module's TLS block. -/
  dtpoff : Option Int64 := none
  /-- The definition's offset from the thread pointer, for a definition in static TLS. -/
  tpoff : Option Int64 := none
  /-- The generation of the module instance holding the definition: a module id freed by a
  `dlclose` and reused by a later `dlopen` names a new instance, of a later generation. It is the
  model's numbering (see the module documentation's "Instances" for what is measured and what is
  assumed). -/
  gen : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- An architecture's definitions carry TLS data (`TlsDef`). -/
class HasTls (D : Type) where
  tls : D → TlsDef

/-- One thread's TLS state: the thread pointer, and the address of each module's TLS block in
this thread. -/
structure ThreadTls where
  /-- The thread pointer (x86-64's `%fs` base, AArch64's `tpidr_el0`). -/
  tp : Int64
  /-- The address of each module's TLS block in this thread. -/
  block : Int64 → Option Int64
  /-- The generation of the module instance each block was allocated for: a block of an
  unloaded instance whose id a later instance reuses is *stale* (`Current`). -/
  inst : Int64 → Option Nat := fun _ => none

namespace LinkCore

variable {D : Type} {addr : D → Int64} [HasTls D] (M : LinkCore D addr)

/-- The module id of the selected definition. -/
def module (l : Kraken.Label) : Option Int64 := (M.sel l).bind (HasTls.tls · |>.module)

/-- The selected definition's offset in its module's TLS block. -/
def dtpoff (l : Kraken.Label) : Option Int64 := (M.sel l).bind (HasTls.tls · |>.dtpoff)

/-- The selected definition's offset from the thread pointer, for static TLS. -/
def tpoff (l : Kraken.Label) : Option Int64 := (M.sel l).bind (HasTls.tls · |>.tpoff)

/-- The address of a thread-local symbol in the thread `th`, through its module's block. -/
def tlsAddr (th : ThreadTls) (l : Kraken.Label) : Option Int64 := do
  let m ← M.module l
  let b ← th.block m
  let d ← M.dtpoff l
  return b + d

/-- The generation of the selected definition's module instance. -/
def gen (l : Kraken.Label) : Option Nat := (M.sel l).map (HasTls.tls · |>.gen)

/-- The model's modules: those of the definitions it selects. The unit's references bind to
them, so they stay loaded, under the same ids, while it runs. -/
def Loaded (m : Int64) : Prop := ∃ l, M.module l = some m

variable {M}

/-- The module view of a symbol's address. -/
theorem tlsAddr_of {th : ThreadTls} {l : Kraken.Label} {m b o : Int64}
    (hm : M.module l = some m) (hb : th.block m = some b) (ho : M.dtpoff l = some o) :
    M.tlsAddr th l = some (b + o) := by
  simp [tlsAddr, hm, hb, ho]

/-- A direct thread-local name is the unit's own object: its module and block offset are the
local definition's. -/
theorem Wf.tlsAddr_local (h : M.Wf) (th : ThreadTls) (l : Kraken.Label) (hl : M.pre l = false) :
    M.tlsAddr th l = do
      let d ← M.localDef l
      let m ← (HasTls.tls d).module
      let b ← th.block m
      let o ← (HasTls.tls d).dtpoff
      return b + o := by
  simp only [tlsAddr, module, dtpoff, h.sel_local l hl]
  cases M.localDef l <;> simp

/-- Interposition: `l`'s TLS data are the interposed definition's. -/
theorem interpose_tls (l : Kraken.Label) (d : D) (l' : Kraken.Label) :
    (M.interpose l d).module l' = (if l' = l then (HasTls.tls d).module else M.module l') ∧
    (M.interpose l d).dtpoff l' = (if l' = l then (HasTls.tls d).dtpoff else M.dtpoff l') ∧
    (M.interpose l d).tpoff l' = (if l' = l then (HasTls.tls d).tpoff else M.tpoff l') := by
  by_cases e : l' = l <;> simp [module, dtpoff, tpoff, interpose_sel, e]

/-- After interposition, a thread-local `l` is the interposed module's object in every
thread. -/
theorem interpose_tlsAddr (th : ThreadTls) (l : Kraken.Label) (d : D) (m b off : Int64)
    (hm : (HasTls.tls d).module = some m) (hb : th.block m = some b)
    (hoff : (HasTls.tls d).dtpoff = some off) :
    (M.interpose l d).tlsAddr th l = some (b + off) := by
  simp [tlsAddr, module, dtpoff, interpose_sel, hm, hb, hoff]

end LinkCore

namespace ThreadTls

variable {D : Type} {addr : D → Int64} [HasTls D]

/-- **Well-formedness of a thread's TLS state** for the model `M`: for every definition with a
static offset (`M.tpoff l = some o`, the selected definition's), the module view and the static
view give the same address. -/
structure Wf (th : ThreadTls) (M : LinkCore D addr) : Prop where
  /-- For static TLS, the module view and the thread-pointer view agree. -/
  static : ∀ l o, M.tpoff l = some o → M.tlsAddr th l = some (th.tp + o)

/-- The static equation, in the module view's terms: `block (module l) + dtpoff l = tp + o`. -/
theorem Wf.static_eq {th : ThreadTls} {M : LinkCore D addr} (h : th.Wf M) {l : Kraken.Label}
    {o : Int64} (ho : M.tpoff l = some o) :
    ∃ m b d, M.module l = some m ∧ th.block m = some b ∧ M.dtpoff l = some d ∧
      b + d = th.tp + o := by
  have := h.static l o ho
  simp only [LinkCore.tlsAddr] at this
  revert this
  cases M.module l with
  | none => simp
  | some m =>
    cases hb : th.block m with
    | none => simp [hb]
    | some b =>
      cases M.dtpoff l with
      | none => simp
      | some d => intro e; exact ⟨m, b, d, rfl, hb, rfl, by simpa [hb] using e⟩

/-- Interposing a definition whose static offset, if any, agrees with its module's block in
this thread keeps the thread's TLS state well formed. -/
theorem Wf.interpose {th : ThreadTls} {M : LinkCore D addr} (h : th.Wf M) (l : Kraken.Label)
    (d : D) (hd : ∀ o, (HasTls.tls d).tpoff = some o → ∃ m b off,
      (HasTls.tls d).module = some m ∧ th.block m = some b ∧ (HasTls.tls d).dtpoff = some off ∧
      b + off = th.tp + o) :
    th.Wf (M.interpose l d) where
  static l' o ho := by
    by_cases e : l' = l
    · subst e
      simp only [(LinkCore.interpose_tls l' d l').2.2, ite_true] at ho
      obtain ⟨m, b, off, hm, hb, hoff, hsum⟩ := hd o ho
      rw [LinkCore.interpose_tlsAddr th l' d m b off hm hb hoff, hsum]
    · simp only [(LinkCore.interpose_tls l d l').2.2, e, ite_false] at ho
      have := h.static l' o ho
      simpa [LinkCore.tlsAddr, LinkCore.module, LinkCore.dtpoff, LinkCore.interpose_sel, e]
        using this

/-- **The thread's blocks are current** for the model: every block the thread has for a module of
the model's definitions was allocated for that definition's instance (`th.inst m = M.gen l`), not
for an unloaded instance whose id the model's module reuses. glibc freed such a stale block at the
thread's first allocating access after the reuse, and the new instance's first access got a fresh
block (black box, glibc 2.42 under QEMU); `Current` says the abstract thread records no such block.
-/
def Current (th : ThreadTls) (M : LinkCore D addr) : Prop :=
  ∀ l m b, M.module l = some m → th.block m = some b → th.inst m = M.gen l

/-- `th'` extends `th` on the modules `live`: the same thread pointer, and the block of every
live module of `th` at the same address, for the same instance, in `th'`. A live module's block
may appear (lazy allocation) but does not move, change instance or disappear; the blocks of other
modules (unloaded ones, whose ids a later module may reuse) are unconstrained. -/
structure Extends (live : Int64 → Prop) (th th' : ThreadTls) : Prop where
  /-- The thread pointer is unchanged. -/
  tp : th'.tp = th.tp
  /-- Every live module's block is kept, for the same instance. -/
  block : ∀ m b, live m → th.block m = some b → th'.block m = some b ∧ th'.inst m = th.inst m

theorem Extends.refl (live : Int64 → Prop) (th : ThreadTls) : th.Extends live th :=
  ⟨rfl, fun _ _ _ h => ⟨h, rfl⟩⟩

theorem Extends.trans {live : Int64 → Prop} {th th' th'' : ThreadTls}
    (h₁ : th.Extends live th') (h₂ : th'.Extends live th'') : th.Extends live th'' :=
  ⟨h₂.tp.trans h₁.tp, fun m b hl h =>
    let ⟨hb', hi'⟩ := h₁.block m b hl h
    let ⟨hb'', hi''⟩ := h₂.block m b hl hb'
    ⟨hb'', hi''.trans hi'⟩⟩

theorem Extends.mono {live live' : Int64 → Prop} {th th' : ThreadTls} (h : th.Extends live th')
    (hl : ∀ m, live' m → live m) : th.Extends live' th' :=
  ⟨h.tp, fun m b hm hb => h.block m b (hl m hm) hb⟩

/-- Extending on the model's modules keeps every address the thread had in the model. -/
theorem Extends.tlsAddr {live : Int64 → Prop} {th th' : ThreadTls} {M : LinkCore D addr}
    (h : th.Extends live th') (hlive : ∀ m, M.Loaded m → live m) {l : Kraken.Label} {a : Int64}
    (ha : M.tlsAddr th l = some a) : M.tlsAddr th' l = some a := by
  revert ha
  simp only [LinkCore.tlsAddr]
  cases hm : M.module l with
  | none => simp
  | some m =>
    cases hb : th.block m with
    | none => simp [hb]
    | some b => simp [hb, (h.block m b (hlive m ⟨l, hm⟩) hb).1]

/-- Extending on the model's modules keeps the thread's TLS state well formed. -/
theorem Wf.extend {live : Int64 → Prop} {th th' : ThreadTls} {M : LinkCore D addr}
    (hw : th.Wf M) (h : th.Extends live th') (hlive : ∀ m, M.Loaded m → live m) : th'.Wf M where
  static l o ho := by rw [h.tp]; exact h.tlsAddr hlive (hw.static l o ho)

/-- `th` with module `m`'s block allocated at `b` for the instance of generation `g`, if it has
none. -/
def withBlock (th : ThreadTls) (m b : Int64) (g : Nat) : ThreadTls where
  tp := th.tp
  block m' := match th.block m' with
    | some x => some x
    | none => if m' = m then some b else none
  inst m' := match th.block m' with
    | some _ => th.inst m'
    | none => if m' = m then some g else th.inst m'

theorem extends_withBlock (live : Int64 → Prop) (th : ThreadTls) (m b : Int64) (g : Nat) :
    th.Extends live (th.withBlock m b g) :=
  ⟨rfl, fun _ _ _ h => by simp [withBlock, h]⟩

theorem withBlock_block (th : ThreadTls) (m b : Int64) (g : Nat) (h : th.block m = none) :
    (th.withBlock m b g).block m = some b := by
  simp [withBlock, h]

/-- Allocating module `m`'s block for its instance `g` keeps the thread's blocks current, when
every definition of the model in `m` is of that instance (`hcoh`). -/
theorem Current.withBlock {th : ThreadTls} {M : LinkCore D addr} (hc : th.Current M)
    {m b : Int64} {g : Nat} (hcoh : ∀ l', M.module l' = some m → M.gen l' = some g) :
    (th.withBlock m b g).Current M := by
  intro l' m' b' hm' hb'
  simp only [ThreadTls.withBlock] at hb' ⊢
  cases hthb : th.block m' with
  | some x => exact hc l' m' x hm' hthb
  | none =>
    simp only [hthb] at hb' ⊢
    by_cases e : m' = m
    · subst e; simp only [ite_true]; exact (hcoh l' hm').symm
    · simp [e] at hb'

end ThreadTls

end VerifiedAsm.Link
