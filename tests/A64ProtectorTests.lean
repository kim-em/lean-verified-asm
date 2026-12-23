/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import A64FrameTests
import AArch64Asm.Frame.Proof.ProtectorCheck

/-!
# The stack-protector check (milestone 21, step 21.11)

`#guard`s, run at build time, on `AArch64Asm.Protector.protectorIssues`. Its specification
(`ProtectorSpec`) is decided by the check (`protectorIssues_eq_nil_iff`) and met by every
protected function `Frame.function` emits (`protectorIssues_function`); these fixtures pin the
accepted forms and give each refusal's example with its reason.

* Accepted: each protected configuration of `A64FrameTests.protCfgs` (both shapes, a leaf, a
  frame pointer, an outgoing area, a canary beyond `ldr`/`str`'s scaled range, a probe loop),
  with each return form (`ret`, `autiasp; ret`, `retaa`), with bodies with early returns, calls
  and branches.
* Refused: a function without the protector (no check); a check whose slot the procedure did not
  store (the store's `str` removed); a return outside a procedure (`.cfi_startproc` removed); an
  instruction that is not the epilogue's between the check and the return; a body that names a
  skip label other than by its check (`adr x0, .Lssp_ok0.f`, which `Frame.function` accepts:
  the generated theorem's `PartOkFree` premise); a data word naming one.
-/

namespace A64ProtectorTests

open VerifiedAsm AArch64Asm Kraken.AArch64 AArch64Asm.Frame AArch64Asm.Protector
open A64FrameTests

/-- The issues' messages of `fnProgram cfg parts` (the function `f` and `.Lf_end:`), or the
emission's error. -/
def issues (cfg : FrameConfig) (parts : List Frame.FnPart) : Except String (List String) := do
  let p ← fnProgram cfg parts [chkGuard, chkFail]
  return (protectorIssues p).map (·.2)

/-- The issues of the items of `Frame.function cfg "f" parts` edited by `e`, in a code section. -/
def editedIssues (cfg : FrameConfig) (parts : List Frame.FnPart)
    (e : List AArch64Asm.Item → List AArch64Asm.Item) : Except String (List String) := do
  let items ← Frame.function cfg "f" parts
  let p : AArch64Asm.Program := { sections := [{ name := .text, items := e items }], symbols := [] }
  return (protectorIssues p).map (·.2)

/-- No issue. -/
def passes (r : Except String (List String)) : Bool := r matches .ok []

/-- Every issue of `r` starts with `pre`, and there is one. -/
def refusedWith (pre : String) (r : Except String (List String)) : Bool :=
  match r with
  | .ok es => !es.isEmpty && es.all (·.startsWith pre)
  | .error _ => false

def pacs : List (Option PacRet) := [none, some .adjacent, some .combined]

def bodies : List (List Frame.FnPart) :=
  [[], rowParts, [.earlyReturn, .earlyReturn, code [nop]], leafBody]

/-! ## Accepted -/

#guard protCfgs.all fun cfg => pacs.all fun pr => bodies.all fun b =>
  passes (issues { cfg with pacRet := pr } b)
#guard protCfgs.all fun cfg => cfg.leaf || pacs.all fun pr =>
  cms.all fun cm => passes (issues { cfg with pacRet := pr } (callerBody cm))

/-! ## Refused -/

def prot : FrameConfig := { stackProtector := true, slots := [{ size := 8 }] }

-- No protector: the return has no check before it.
#guard refusedWith "a return without the stack protector's canary check" (issues { } [])
#guard refusedWith "a return without the stack protector's canary check"
  (issues { slots := [{ size := 8 }], pacRet := some .combined } [.earlyReturn])

-- A check of a slot the procedure did not store: the store's `str` removed.
#guard refusedWith "a canary check of the slot sp + 8 that the procedure does not store"
  (editedIssues prot [.earlyReturn] (·.filter (itemKey · != "str x17, [sp, #8]")))

-- A return outside a procedure: `.cfi_startproc` removed.
#guard refusedWith "a return outside a procedure"
  (editedIssues prot [] (·.filter (itemKey · != "\t.cfi_startproc")))

-- An instruction that is not the epilogue's between the check and the return.
#guard refusedWith "a return without the stack protector's canary check"
  (editedIssues prot [] (·.flatMap fun it =>
    if itemKey it == ".Lssp_ok0.f:" then [it, .kraken nop] else [it]))

-- A body naming a skip label other than by its check: `Frame.function` accepts it.
def adrOk : List Frame.FnPart := [code [ins (.ADR (xr .X0) (lbl ".Lssp_ok0.f"))]]
#guard (Frame.function prot "f" adrOk).isOk
#guard refusedWith "a reference to .Lssp_ok0.f, a stack protector check's skip label"
  (issues prot adrOk)

/-- A data section whose word names a skip label. -/
def okWord : AArch64Asm.Section :=
  { name := .data, items := [.kraken (.word 8 (.label ".Lssp_ok0.f"))] }

-- A data word naming a skip label, in a data section.
#guard match Frame.function prot "f" [] with
  | .ok items =>
    let p : AArch64Asm.Program :=
      { sections := [{ name := .text, items := items }, okWord], symbols := [] }
    match protectorIssues p with
    | [(.item 1 0, e)] => e.startsWith "a reference to .Lssp_ok0.f, a stack protector check's"
    | _ => false
  | .error _ => false

end A64ProtectorTests
