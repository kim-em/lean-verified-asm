/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Program.CodeModel
public import AArch64Asm.Clobbers
public import AArch64Asm.Link.Model

/-!
# Thread-local access on AArch64: `Tls.address`

`Tls.address cm syms sym dst tmp iePic` emits the code that leaves the address of the
thread-local symbol `sym`, in the current thread, in `dst`. The model (SYSVABI64, "Thread Local
Storage") comes from the code model and from what the symbol table says about `sym` (through
`CodeModel.preemptibleName` and `nullableName`), and is the one the checker allows
(`Check.tlsError?`):

| `sym`                          | `nonPic`, `pie` | `pic`      | `pic`, `iePic` |
|--------------------------------|-----------------|------------|----------------|
| not preemptible                | local-exec      | descriptor | initial-exec   |
| preemptible                    | initial-exec    | descriptor | initial-exec   |
| undefined weak (may be absent) | rejected        | rejected   | rejected       |

AArch64 has no local-dynamic sequence (`CodeModel.tlsModel`): under `pic` every name goes
through its TLS descriptor. An undefined weak thread-local symbol may resolve to nothing, and no
sequence gives a null address for it; GNU `ld` keeps an unrelaxed descriptor for one even in an
executable (`TlsIssue.nullable`). `Tls.address` rejects such symbols (`Tls.access`, the total
function the theorems are about, would use the descriptor).

The sequences (`Emit.tlsAddrSeq`; every one leaves the address in `dst`):

* local-exec: `mrs Xd, tpidr_el0; add Xd, Xd, :tprel_hi12:sym, lsl #12;
  add Xd, Xd, :tprel_lo12_nc:sym` (`Emit.localExecSeq`);
* initial-exec: `adrp Xd, :gottprel:sym; ldr Xd, [Xd, :gottprel_lo12:sym]; mrs Xtmp, tpidr_el0;
  add Xd, Xd, Xtmp` (`Emit.initialExecSeq`). `tmp` must not be `dst`;
* descriptor: `adrp x0, :tlsdesc:sym; ldr x1, [x0, :tlsdesc_lo12:sym];
  add x0, x0, :tlsdesc_lo12:sym; .tlsdesccall sym; blr x1; mrs x1, tpidr_el0; add Xd, x0, x1`
  (`Emit.descriptorSeq`).

Each is the checker's sequence of its model wherever it is placed
(`AArch64.tlsSeqAt_tlsAddrSeq`). The descriptor sequence is a call (`Access.isCall`): it writes
`x30`, so the enclosing function must have saved its return address, and the resolver needs a
16-byte aligned `sp` and stack space below it (docs/ASM-aarch64.md, "Platform assumption: the
resolver's stack"). The resolver may change `x0`, `x1` and `x30` and NZCV, and returns with every
other register as it was (SYSVABI64); the exclusive monitor is unconstrained on return, and it
may change UNKNOWN memory within the loader's memory `Lp` (`LinkModel.TlsDescRet`). So the
sequence's clobbers (`tlsDescClobbers` and `dst`) are `x0`, `x1`, `x30`, `dst`, NZCV, the exclusive
monitor and the UNKNOWN memory: a caller cannot rely on a reservation surviving a descriptor
access (the resolver may clear it or keep it), and may rely on UNKNOWN bytes only outside `Lp`,
as `TlsDescRet` bounds them.

`AArch64Asm.Link.Tls` proves that each sequence computes the address (milestone 20, step 20.11).
-/

@[expose] public section

open VerifiedAsm Kraken.AArch64
namespace AArch64Asm.Tls

/-- The TLS model for `sym` (see the module documentation). -/
def model (cm : CodeModel) (syms : List Symbol) (sym : Kraken.Label) (iePic : Bool := false) :
    TlsModel :=
  if nullableName syms sym then .generalDynamic
  else CodeModel.tlsModel cm (CodeModel.preemptibleName cm syms sym) iePic

/-- A thread-local access: the model, the code and its TLS-descriptor call markers (at their
directives, as in `Fragment.tlsdescCalls`), the register the address ends up in (`dst`), and
what the code may change. -/
structure Access where
  model : TlsModel
  code : Code
  tlsdescCalls : List (Nat × Kraken.Label)
  result : XReg
  clobbers : Clobbers

/-- What each model's code changes: `dst` (local-exec); `dst` and `tmp` (initial-exec, whose
final `add` does not set the flags); and for the descriptor call, what the resolver's call may
change (`Link.LinkModel.tlsDescClobbers`, the summary its contract `TlsDescRet` uses: `x0`, `x1`, `x30`
and the flags) and `dst`. The descriptor arm is that summary itself, not a copy of it, so
anything the summary gains the access declares too; the static arms name only the registers
their instructions write. -/
def clobbersOf (m : TlsModel) (dst tmp : XReg) : Clobbers :=
  match m with
  | .localExec => { xregs := [dst] }
  | .initialExec => { xregs := [dst, tmp] }
  | .generalDynamic | .localDynamic => Link.LinkModel.tlsDescClobbers ∪ { xregs := [dst] }

/-- The descriptor access's clobbers are the resolver's summary and `dst`. -/
theorem clobbersOf_descriptor (dst tmp : XReg) :
    clobbersOf .generalDynamic dst tmp = Link.LinkModel.tlsDescClobbers ∪ { xregs := [dst] } ∧
      clobbersOf .localDynamic dst tmp = Link.LinkModel.tlsDescClobbers ∪ { xregs := [dst] } :=
  ⟨rfl, rfl⟩

/-- The descriptor access declares everything the resolver's summary does. -/
theorem tlsDescClobbers_sub (dst tmp : XReg) :
    Link.LinkModel.tlsDescClobbers.Sub (clobbersOf .generalDynamic dst tmp) :=
  Clobbers.sub_union_left _ _

/-- The access is the descriptor call. -/
def Access.isCall (a : Access) : Bool :=
  a.model == .generalDynamic || a.model == .localDynamic

/-- The access `Tls.address` returns when it accepts `sym`. -/
def access (cm : CodeModel) (syms : List Symbol) (sym : Kraken.Label) (dst tmp : XReg)
    (iePic : Bool := false) : Access :=
  let m := model cm syms sym iePic
  { model := m
    code := Emit.tlsAddrSeq m sym dst tmp
    tlsdescCalls := Emit.tlsAddrCalls m sym
    result := dst
    clobbers := clobbersOf m dst tmp }

/-- **`Tls.address`**: the address of the thread-local `sym` in this thread, in `dst`. `tmp` is a
scratch register distinct from `dst`, which only initial-exec writes. `iePic` allows
initial-exec in a shared library (`Target.iePic`, which the checker must be given too). A
possibly absent (undefined weak) symbol is rejected. -/
def address (cm : CodeModel) (syms : List Symbol) (sym : Kraken.Label) (dst tmp : XReg)
    (iePic : Bool := false) : Except String Access :=
  if nullableName syms sym then
    .error s!"Tls.address: {sym} is an undefined weak thread-local symbol, which may be absent; no TLS sequence yields a null address for it"
  else if tmp = dst then
    .error s!"Tls.address: the scratch register must differ from the destination (both {Kraken.AArch64.Print.xreg .W64 dst})"
  else .ok (access cm syms sym dst tmp iePic)

theorem address_ok {cm : CodeModel} {syms : List Symbol} {sym : Kraken.Label} {dst tmp : XReg}
    {iePic : Bool} {a : Access} (h : address cm syms sym dst tmp iePic = .ok a) :
    nullableName syms sym = false ∧ tmp ≠ dst ∧ a = access cm syms sym dst tmp iePic := by
  unfold address at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      exact ⟨Bool.eq_false_iff.mpr ‹_›, ‹_›, rfl⟩

/-- The access as a fragment: its code, call markers and clobbers. -/
def Access.fragment (a : Access) : VerifiedAsm.Fragment aarch64 Clobbers :=
  { prog := a.code, tlsdescCalls := a.tlsdescCalls, clobbers := a.clobbers }

/-- The access's code as program items, with the descriptor's call marker before its `blr`. -/
def Access.items (a : Access) : List Item := a.fragment.items

/-- The access's items are `Emit.tlsAddrItems` of its model (`AArch64.items_tlsAddr`). -/
theorem access_items (cm : CodeModel) (syms : List Symbol) (sym : Kraken.Label) (dst tmp : XReg)
    (iePic : Bool) :
    (access cm syms sym dst tmp iePic).items =
      Emit.tlsAddrItems (model cm syms sym iePic) sym dst tmp :=
  AArch64.items_tlsAddr _ sym dst tmp _

/-- In an executable, the static models: local-exec for a name that is not preemptible,
initial-exec otherwise. -/
theorem model_exec (cm : CodeModel) (hcm : cm ≠ .pic) (syms : List Symbol) (sym : Kraken.Label)
    (iePic : Bool) (hn : nullableName syms sym = false) :
    model cm syms sym iePic =
      if CodeModel.preemptibleName cm syms sym then .initialExec else .localExec := by
  simp only [model, hn, Bool.false_eq_true, ite_false]
  cases cm <;> simp_all [CodeModel.tlsModel]

/-- Under `pic`, the descriptor, or initial-exec with the opt-in. -/
theorem model_pic (syms : List Symbol) (sym : Kraken.Label) (iePic : Bool)
    (hn : nullableName syms sym = false) :
    model .pic syms sym iePic = if iePic then .initialExec else .generalDynamic := by
  simp [model, hn, CodeModel.tlsModel]

/-- `Tls.access` emits `CodeModel.tlsAddr` for a symbol that is not undefined weak. -/
theorem access_code (cm : CodeModel) (syms : List Symbol) (sym : Kraken.Label) (dst tmp : XReg)
    (iePic : Bool) (hn : nullableName syms sym = false) :
    (access cm syms sym dst tmp iePic).code =
      CodeModel.tlsAddr cm (CodeModel.preemptibleName cm syms sym) sym dst tmp iePic := by
  simp [access, model, hn, CodeModel.tlsAddr]

/-- The access's items are the checker's TLS sequence of its model wherever they are placed
(`AArch64.tlsSeqAt_tlsAddrSeq`), for a `tmp` other than `dst`. -/
theorem access_tlsSeqAt (cm : CodeModel) (syms : List Symbol) (sym : Kraken.Label)
    (dst tmp : XReg) (iePic : Bool) (h : tmp ≠ dst) (pre rest : List Item) :
    AArch64.tlsSeqAt (pre ++ (access cm syms sym dst tmp iePic).items ++ rest).toArray
        pre.length =
      some { model := AArch64.tlsSeqModel (model cm syms sym iePic), sym, addend := 0,
             items := List.range' pre.length (access cm syms sym dst tmp iePic).items.length } := by
  rw [access_items]
  exact AArch64.tlsSeqAt_tlsAddrSeq _ sym dst tmp (fun _ => h) pre rest

end AArch64Asm.Tls
