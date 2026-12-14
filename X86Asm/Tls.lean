/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Program.CodeModel
public import X86Asm.Verified

/-!
# Thread-local access: `Tls.address`

`Tls.address cm syms sym dst iePic` emits the code that leaves the address of the thread-local
symbol `sym`, in the current thread, in a register. The model (psABI TLS supplement, "ELF
Handling For Thread-Local Storage") comes from the code model and from what the symbol table
says about `sym` (its binding, visibility and whether it is defined here, through
`CodeModel.preemptibleName` and `nullableName`):

| `sym`                              | `nonPic`, `pie` | `pic`                          | `pic`, `iePic` |
|------------------------------------|-----------------|--------------------------------|----------------|
| not preemptible                    | local-exec      | local-dynamic                  | initial-exec   |
| preemptible                        | initial-exec    | general-dynamic                | initial-exec   |
| undefined weak (may be absent)     | rejected        | rejected                       | rejected       |

An undefined weak thread-local symbol may resolve to nothing, and no sequence gives a null
address for it: GNU ld relaxes general-dynamic in an executable to `%fs:0 + 0`, the thread
pointer, which a null check would take for a valid address. `Tls.address` rejects such symbols
(`Tls.access`, the total function the theorems are about, would use general-dynamic).

The sequences (`Emit.tlsAddrSeq`; the dynamic ones leave the address in `%rax`):

* local-exec: `movq %fs:0, %dst; leaq sym@tpoff(%dst), %dst`;
* initial-exec: `movq sym@gottpoff(%rip), %dst; addq %fs:0, %dst` (changes the flags). The
  `@gottpoff` load must be the `movq`: the code-model checker requires it there, and it is the
  form the linker relaxes to `movq $tpoff, %dst`;
* general-dynamic: `data16 leaq sym@tlsgd(%rip), %rdi; data16 data16 rex.W call
  __tls_get_addr@PLT`, the psABI's 16-byte sequence, which the linker may relax to
  initial-exec or local-exec in an executable. The prefixes are emitted as `.byte 0x66` and
  `.byte 0x66, 0x66, 0x48`: Kraken has no prefix field;
* local-dynamic: `leaq sym@tlsld(%rip), %rdi; call __tls_get_addr@PLT; leaq sym@dtpoff(%rax),
  %rax`.

The dynamic models are calls (`Access.isCall`): they clobber the caller-saved registers, need a
16-byte aligned stack at the `call`, and need `__tls_get_addr` declared (`Access.symbols`).

The proofs are in `X86Asm.Link.Tls` (local-exec and initial-exec in
`X86Asm.Link.Lowering`).
-/

@[expose] public section

open VerifiedAsm
namespace X86Asm.Tls

/-- The TLS model for `sym` (see the module documentation). -/
def model (cm : CodeModel) (syms : List Symbol) (sym : Kraken.Label) (iePic : Bool := false) :
    TlsModel :=
  if nullableName syms sym then .generalDynamic
  else CodeModel.tlsModel cm (CodeModel.preemptibleName cm syms sym) iePic

/-- The symbol-table entry the dynamic models need: `__tls_get_addr`, an undefined global
function. -/
def tlsGetAddrSymbol : Symbol := { name := Emit.tlsGetAddr, binding := .global, type := .function }

/-- The caller-saved general-purpose registers of the System V ABI. -/
def callerSaved : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- All the vector registers. -/
def allVecs : List RegMm :=
  [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13, .mm14,
    .mm15, .mm16, .mm17, .mm18, .mm19, .mm20, .mm21, .mm22, .mm23, .mm24, .mm25, .mm26, .mm27,
    .mm28, .mm29, .mm30, .mm31]

/-- A thread-local access: the model, the code, the register the address ends up in, what the
code may change, and the symbols it needs declared. -/
structure Access where
  model : TlsModel
  code : Code
  result : Reg64
  clobbers : Clobbers
  symbols : List Symbol

/-- What each model's code changes: the destination (and the flags, for initial-exec's `add`);
for the dynamic models, everything a call may change. -/
def clobbersOf (m : TlsModel) (dst : Reg64) : Clobbers :=
  match m with
  | .localExec => { gprs := [dst] }
  | .initialExec => { gprs := [dst], flags := true }
  | .generalDynamic | .localDynamic => { gprs := callerSaved, vecs := allVecs, flags := true }

def Access.isCall (a : Access) : Bool :=
  a.model == .generalDynamic || a.model == .localDynamic

/-- The access `Tls.address` returns when it accepts `sym`. -/
def access (cm : CodeModel) (syms : List Symbol) (sym : Kraken.Label) (dst : Reg64)
    (iePic : Bool := false) : Access :=
  let m := model cm syms sym iePic
  { model := m
    code := Emit.tlsAddrSeq m sym dst
    result := Emit.tlsResult m dst
    clobbers := clobbersOf m dst
    symbols := match m with
      | .generalDynamic | .localDynamic => [tlsGetAddrSymbol]
      | _ => [] }

/-- **`Tls.address`**: the address of the thread-local `sym` in this thread, in `dst` for the
static models and in `%rax` for the dynamic ones (`Access.result`). `iePic` allows
initial-exec in a shared library. A possibly absent (undefined weak) symbol is rejected. -/
def address (cm : CodeModel) (syms : List Symbol) (sym : Kraken.Label) (dst : Reg64)
    (iePic : Bool := false) : Except String Access :=
  if nullableName syms sym then
    .error s!"Tls.address: {sym} is an undefined weak thread-local symbol, which may be absent; no TLS sequence yields a null address for it"
  else .ok (access cm syms sym dst iePic)

theorem address_ok {cm : CodeModel} {syms : List Symbol} {sym : Kraken.Label} {dst : Reg64}
    {iePic : Bool} {a : Access} (h : address cm syms sym dst iePic = .ok a) :
    nullableName syms sym = false ∧ a = access cm syms sym dst iePic := by
  unfold address at h
  split at h
  · cases h
  · cases h; exact ⟨Bool.eq_false_iff.mpr ‹_›, rfl⟩

/-- The access's code as program items. -/
def Access.items (a : Access) : List Item := Emit.items a.code

/-- In an executable, only a possibly absent weak symbol uses a dynamic model. -/
theorem model_exec (cm : CodeModel) (hcm : cm ≠ .pic) (syms : List Symbol) (sym : Kraken.Label)
    (iePic : Bool) (hn : nullableName syms sym = false) :
    model cm syms sym iePic = .localExec ∨ model cm syms sym iePic = .initialExec := by
  simp only [model, hn, Bool.false_eq_true, ite_false]
  cases CodeModel.preemptibleName cm syms sym <;> cases cm <;> simp_all [CodeModel.tlsModel]

/-- `Tls.access` emits `CodeModel.tlsAddr` for a symbol that is not undefined weak. -/
theorem access_code (cm : CodeModel) (syms : List Symbol) (sym : Kraken.Label) (dst : Reg64)
    (iePic : Bool) (hn : nullableName syms sym = false) :
    (access cm syms sym dst iePic).code =
      CodeModel.tlsAddr cm (CodeModel.preemptibleName cm syms sym) sym dst iePic := by
  simp [access, model, hn, CodeModel.tlsAddr]

end X86Asm.Tls
