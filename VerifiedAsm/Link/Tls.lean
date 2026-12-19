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

end ThreadTls

end VerifiedAsm.Link
