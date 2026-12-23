/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import A64FrameTests
import AArch64Asm.Frame.Proof.ProtectorCheck

/-!
# The stack-protector check (milestone 21, step 21.11)

`#guard`s, run at build time, on `AArch64Asm.Protector.protectorIssues`. Its specification
(`ProtectorSpec`) is decided by the check (`protectorIssues_eq_nil_iff`) and met by the protected
functions `Frame.functionWith` emits, with or without the BTI entry pad, in a program whose
`__stack_chk_fail` is not nullable (`protectorIssues_function`); these fixtures pin the accepted
forms and give each refusal's example with its reason.

* Accepted: each protected configuration of `A64FrameTests.protCfgs` (both shapes, a leaf, a
  frame pointer, an outgoing area, a canary beyond `ldr`/`str`'s scaled range, a probe loop),
  with each return form (`ret`, `autiasp; ret`, `retaa`), with bodies with early returns, calls
  and branches; and each of these with the BTI entry pad (`bti c` without `pacRet`). Each protected
  dynamic configuration of `A64FrameTests.protDynCfgs` (the canary at `x29 − 8`), with the same
  bodies and one with every dynamic-area part (`protDynParts`).
* Refused: a function without the protector (no check); a check whose slot the prologue did not
  store (the store's `str` removed, or in a dynamic frame its `stur`); a store after an instruction
  that is not the prologue's; a return outside a procedure (`.cfi_startproc` removed); an
  instruction that is not the epilogue's between the check and the return (a `nop`, an `add` that
  does not adjust `sp`, an `add sp` by a register other than `x16`, an `ldr` not from `[sp, #imm]`,
  a 32-bit reload, a reload into `x0` or of the frame record without its post-index); an early exit
  without its `.cfi_restore_state`, or without its `.cfi_remember_state`; a `__stack_chk_fail` that
  is weak, defined in the object, or not declared, also when its only call is `bl __stack_chk_fail +
  0`; a probe other than `ldr xzr, [sp]`, or a pad other than `bti c`, before the store; raw code
  that names a skip label other than by its check (`adr x0, .Lssp_ok0.f`, which `Frame.function`
  refuses in a body: `FnPart.reservedMention`, also for `.Lprobe` labels); a TLS-descriptor call
  marker naming one (in raw code; in a body `Frame.function` refuses it, `FnPart.markProblem`); a
  data word naming one.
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
  let p : AArch64Asm.Program :=
    { sections := [{ name := .text, items := e items }], symbols := [chkGuard, chkFail] }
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

/-- The issues' messages of `Frame.functionWith cfg "f" parts { bti := true }` with the program
symbols of `fnProgram`: the function with the BTI entry pad (`bti c` without `pacRet`,
`paciasp` with it). -/
def btiIssues (cfg : FrameConfig) (parts : List Frame.FnPart) : Except String (List String) := do
  let items ← Frame.functionWith cfg "f" parts { bti := true }
  let p : AArch64Asm.Program :=
    { sections := [{ name := .text, items := items ++ [Item.label ".Lf_end"] }],
      symbols := [fSym, extFn, weakFn, chkGuard, chkFail] }
  return (protectorIssues p).map (·.2)

-- Protected BTI-padded frames, without `pacRet` (`bti c` first) and with it (`paciasp` first).
#guard protCfgs.all fun cfg => pacs.all fun pr => bodies.all fun b =>
  passes (btiIssues { cfg with pacRet := pr } b)
#guard protCfgs.all fun cfg => cfg.leaf || pacs.all fun pr =>
  cms.all fun cm => passes (btiIssues { cfg with pacRet := pr } (callerBody cm))

-- Protected dynamic frames: the store and the checks through `x29 − 8`.
#guard protDynCfgs.all fun cfg => pacs.all fun pr => bodies.all fun b =>
  passes (issues { cfg with pacRet := pr } b) && passes (btiIssues { cfg with pacRet := pr } b)
#guard protDynCfgs.all fun cfg => pacs.all fun pr =>
  match protDynParts { cfg with pacRet := pr } with
  | .ok ps => passes (issues { cfg with pacRet := pr } ps)
  | .error _ => false
#guard protDynCfgs.all fun cfg => cfg.leaf || cms.all fun cm =>
  passes (issues cfg (callerBody cm))

/-! ## Refused -/

def prot : FrameConfig := { stackProtector := true, slots := [{ size := 8 }] }

-- The BTI pad is there without `pacRet`, right after `.cfi_startproc`.
#guard match Frame.functionWith prot "f" [] { bti := true } with
  | .ok (_ :: _ :: .kraken (.instr i) :: _) => i == Bti.btiC
  | _ => false

-- No protector: the return has no check before it.
#guard refusedWith "a return without the stack protector's canary check" (issues { } [])
#guard refusedWith "a return without the stack protector's canary check"
  (issues { slots := [{ size := 8 }], pacRet := some .combined } [.earlyReturn])

-- A check of a slot the prologue did not store: the store's `str` removed.
#guard refusedWith "a canary check of the slot sp + 8 in a procedure whose prologue does not end \
    with the canary store"
  (editedIssues prot [.earlyReturn] (·.filter (itemKey · != "str x17, [sp, #8]")))

-- In a dynamic frame: the store's `stur` removed.
#guard refusedWith "a canary check of the slot x29 - 8 in a procedure whose prologue does not \
    end with the canary store"
  (editedIssues { dynamic := true, stackProtector := true } [.earlyReturn]
    (·.filter (itemKey · != "stur x17, [x29, #-8]")))

/-- `it` inserted before the first item whose key is `k`. -/
def insertBefore (k : String) (it : AArch64Asm.Item) : List AArch64Asm.Item → List AArch64Asm.Item
  | [] => []
  | x :: xs => if itemKey x == k then it :: x :: xs else x :: insertBefore k it xs

-- The store after an instruction that is not the prologue's: a `nop` before its `adrp`.
#guard refusedWith "a canary check of the slot sp + 8 in a procedure whose prologue does not end \
    with the canary store"
  (editedIssues prot [.earlyReturn]
    (insertBefore "adrp x16, :got:__stack_chk_guard" (.kraken nop)))
-- A note there is a prologue item.
#guard passes (editedIssues prot [.earlyReturn]
  (insertBefore "adrp x16, :got:__stack_chk_guard" (.comment "store")))

-- A return outside a procedure: `.cfi_startproc` removed.
#guard refusedWith "a return outside a procedure"
  (editedIssues prot [] (·.filter (itemKey · != "\t.cfi_startproc")))

/-- `d` inserted after the check's label `.Lssp_ok0.f:`. -/
def afterOk (d : Kraken.AArch64.Directive) (items : List AArch64Asm.Item) : List AArch64Asm.Item :=
  items.flatMap fun it => if itemKey it == ".Lssp_ok0.f:" then [it, .kraken d] else [it]

-- An instruction that is not the epilogue's between the check and the return: a `nop`, an `add`
-- that does not adjust `sp`, an `ldr` not from `[sp, #imm]`.
#guard refusedWith "a return without the stack protector's canary check"
  (editedIssues prot [] (afterOk nop))
#guard refusedWith "a return without the stack protector's canary check"
  (editedIssues prot [] (afterOk (ins (.ADD_e (xs .X0) (xs .X0) (imm12 1)))))
#guard refusedWith "a return without the stack protector's canary check"
  (editedIssues prot [] (afterOk (ins (.ADD_e spReg spReg
    (.ext { reg := ⟨.W64, xr .X0⟩, ext := { type := .UXTX, amount := .E0 } })))))
#guard refusedWith "a return without the stack protector's canary check"
  (editedIssues prot [] (afterOk (ins (w := .W32) (.LDR (.low (.reg .X0) .W32) (.addr (spAddr 8))))))
#guard refusedWith "a return without the stack protector's canary check"
  (editedIssues prot [] (afterOk (ins (.LDR (xr .X0) (.addr
    { base := xs .X1, off := .imm { imm := .int64 0, index := none } })))))
-- A reload that is not the epilogue's: `ldr x0, [sp, #8]` (the result register), and the frame
-- record's `ldp x29, x30` without its post-index.
#guard refusedWith "a return without the stack protector's canary check"
  (editedIssues prot [] (afterOk (ldrSp .X0 8)))
#guard refusedWith "a return without the stack protector's canary check"
  (editedIssues prot [] (afterOk (ldpSp .X29 .X30 16)))
-- The epilogue's own forms there pass: `add sp, sp, #16` (an epilogue moves `sp` up), and the
-- reloads `ldr x19, [sp, #8]` and `ldp x19, x20, [sp, #16]`.
#guard passes (editedIssues prot [] (afterOk (addImm spReg spReg 16)))
#guard passes (editedIssues prot [] (afterOk (ldrSp .X19 8)))
#guard passes (editedIssues prot [] (afterOk (ldpSp .X19 .X20 16)))

-- An early exit without its `.cfi_restore_state`, or without its `.cfi_remember_state`.
#guard refusedWith "an early exit (.cfi_remember_state after its canary check) whose return is \
    not followed by .cfi_restore_state"
  (editedIssues prot [.earlyReturn] (·.filter (itemKey · != "\t.cfi_restore_state")))
#guard refusedWith "a return after a canary check that is neither an early exit"
  (editedIssues prot [.earlyReturn] (·.filter (itemKey · != "\t.cfi_remember_state")))

/-- The issues, with their positions, of `fnProgram prot []` with the symbols `syms`. -/
def failSyms (syms : List Symbol) : List (Pos × String) :=
  match fnProgram prot [] syms with
  | .ok p => protectorIssues p
  | .error _ => []

-- A `__stack_chk_fail` that is weak, or defined in this object (the fifth symbol), or not
-- declared (reported at its first call).
#guard match failSyms [chkGuard, { chkFail with binding := .weak }] with
  | [(.symbol 4, e)] => e.startsWith "__stack_chk_fail, the stack protector's failure handler, \
      is not an imported global function"
  | _ => false
#guard match failSyms [chkGuard,
    { chkFail with definition := some (.atLabel (.untilLabel ".Lf_end")) }] with
  | [(.symbol 4, e)] => e.startsWith "__stack_chk_fail, the stack protector's failure handler, \
      is not an imported global function"
  | _ => false
#guard match failSyms [chkGuard] with
  | [(.item 0 _, e)] => e.startsWith "a call to __stack_chk_fail, the stack protector's failure \
      handler, which the symbol table does not declare"
  | _ => false

-- A failure call spelled `bl __stack_chk_fail + 0` also needs the import: with the check's
-- `bl __stack_chk_fail` so spelled and the handler undeclared, it is reported at that call.
def failCallPlus0 : Kraken.AArch64.Directive :=
  ins (.BL (.add (.label stackChkFail) (.int64 0)))

#guard match (do
    let items ← Frame.function prot "f" []
    let items := items.map fun it => if itemKey it == "bl __stack_chk_fail" then
      .kraken failCallPlus0 else it
    let p : AArch64Asm.Program :=
      { sections := [{ name := .text, items }], symbols := [chkGuard] }
    return protectorIssues p : Except String _) with
  | .ok ((.item 0 _, e) :: _) => e.startsWith "a call to __stack_chk_fail, the stack protector's \
      failure handler, which the symbol table does not declare"
  | _ => false

-- A BTI pad other than `bti c` before the store: `bti j`.
#guard refusedWith "a canary check of the slot"
  (editedIssues prot [] (insertBefore "adrp x16, :got:__stack_chk_guard"
    (.kraken (.instr Bti.btiJ))))

-- A probe other than `ldr xzr, [sp]` before the store: a 32-bit one, or one at `sp + 8`.
#guard refusedWith "a canary check of the slot sp + 8 in a procedure whose prologue does not end \
    with the canary store"
  (editedIssues prot [] (insertBefore "adrp x16, :got:__stack_chk_guard"
    (.kraken (ins (w := .W32) (.LDR (.low .XZR .W32) (.addr (spAddr 0)))))))
#guard refusedWith "a canary check of the slot sp + 8 in a procedure whose prologue does not end \
    with the canary store"
  (editedIssues prot [] (insertBefore "adrp x16, :got:__stack_chk_guard"
    (.kraken (ins (.LDR (.low .XZR .W64) (.addr (spAddr 8)))))))
#guard passes (editedIssues prot [] (insertBefore "adrp x16, :got:__stack_chk_guard"
  (.kraken probeInstr)))

-- A body naming a reserved label other than by the frame code: `Frame.function` refuses it
-- (`FnPart.reservedMention`), its address, in an expression, or the probe loop's.
#guard match Frame.function prot "f" [code [ins (.ADR (xr .X0) (lbl ".Lssp_ok0.f"))]] with
  | .error e => (e.splitOn "a mention of .Lssp_ok0.f, whose prefix is reserved").length == 2
  | .ok _ => false
#guard match Frame.function prot "f"
    [code [ins (.ADR (xr .X0) (.add (lbl ".Lssp_ok0.f") (.int64 4)))]] with
  | .error e => (e.splitOn "a mention of .Lssp_ok0.f, whose prefix is reserved").length == 2
  | .ok _ => false
#guard match Frame.function prot "f" [code [ins (.ADR (xr .X0) (lbl ".Lprobe.f"))]] with
  | .error e => (e.splitOn "a mention of .Lprobe.f, whose prefix is reserved").length == 2
  | .ok _ => false
-- The same item in raw code, after a generated function, is the check's to refuse.
#guard match Frame.function prot "f" [] with
  | .ok items =>
    let raw : List AArch64Asm.Item := [.kraken (ins (.ADR (xr .X0) (lbl ".Lssp_ok0.f")))]
    let p : AArch64Asm.Program :=
      { sections := [{ name := .text, items := items ++ raw }], symbols := [chkGuard, chkFail] }
    match protectorIssues p with
    | [(.item 0 k, e)] => k == items.length &&
        e.startsWith "a reference to .Lssp_ok0.f, a stack protector check's skip label"
    | _ => false
  | .error _ => false

-- A TLS-descriptor call marker naming a reserved label: `Frame.function` refuses it in a body
-- (`FnPart.markProblem`), for `.Lssp_ok` and `.Lprobe` alike, and in raw code after a generated
-- function the check reports it at the marker.
#guard match Frame.function prot "f"
    [.code { prog := [Emit.blr .X1], tlsdescCalls := [(0, ".Lssp_ok0.f")] }] with
  | .error e => (e.splitOn "a TLS-descriptor call marker of .Lssp_ok0.f, whose prefix is \
      reserved").length == 2
  | .ok _ => false
#guard match Frame.function prot "f"
    [.code { prog := [Emit.blr .X1], tlsdescCalls := [(0, ".Lprobe.f")] }] with
  | .error e => (e.splitOn "a TLS-descriptor call marker of .Lprobe.f, whose prefix is \
      reserved").length == 2
  | .ok _ => false
-- An ordinary marker on the part's `blr x1` is still accepted and passes the check.
#guard passes (issues prot [.code { prog := [Emit.blr .X1], tlsdescCalls := [(0, "tv")] }])
#guard match Frame.function prot "f" [] with
  | .ok items =>
    let raw : List AArch64Asm.Item := [.tlsdescCall ".Lssp_ok0.f", .kraken (Emit.blr .X1)]
    let p : AArch64Asm.Program :=
      { sections := [{ name := .text, items := items ++ raw }], symbols := [chkGuard, chkFail] }
    match protectorIssues p with
    | [(.item 0 k, e)] => k == items.length &&
        e.startsWith "a reference to .Lssp_ok0.f, a stack protector check's skip label"
    | _ => false
  | .error _ => false

/-- A data section whose word names a skip label. -/
def okWord : AArch64Asm.Section :=
  { name := .data, items := [.kraken (.word 8 (.label ".Lssp_ok0.f"))] }

-- A data word naming a skip label, in a data section.
#guard match Frame.function prot "f" [] with
  | .ok items =>
    let p : AArch64Asm.Program :=
      { sections := [{ name := .text, items := items }, okWord], symbols := [chkGuard, chkFail] }
    match protectorIssues p with
    | [(.item 1 0, e)] => e.startsWith "a reference to .Lssp_ok0.f, a stack protector check's"
    | _ => false
  | .error _ => false

end A64ProtectorTests
