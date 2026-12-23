/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Program.Pac
import AArch64Asm.Frame.Function
import AArch64Asm.Jump.Table
import AArch64Asm.Decode.Decode
import AArch64Asm.Frame.Proof.PacSection

/-!
# The PAC check's fixtures (milestone 21, step 21.10a)

`AArch64Asm.Pac.pacIssues`, whose passing programs have `PacSpec` (`pacIssues_sound`), on the
forms PLAN.md's *ELF hygiene* item accepts and on one example of each refusal rule, with its
reason:

* **accepted**: `Frame.function`'s output with `pacRet` set, in every frame shape (no record, one
  push, two steps, a realigned frame, a probed descent, an adjustment through `x16`), with early
  returns, the stack protector, a dynamic area (`mark`, `dynAlloc`, `release`, `alloca`) and a
  bounds-checked jump table's dispatch, each with `adjacent` (`autiasp; ret`) and `combined`
  (`retaa`) epilogues; and hand-written tail calls (`b`, `br x16`, a fallthrough into the next
  function) forwarding the authenticated value; `ret xN` through a register holding the
  authenticated value; key B (`pacibsp`, `autibsp`, `retab`);
* **refused**: an unsigned return, signing or authenticating away from the entry `sp`, `retaa`
  away from it, `ret xN` through a register not holding the authenticated value, mixed keys, a
  tail call of the signed value, an overwritten saved return address, a label, call,
  conditional branch or local branch between the authentication and the exit, a branch the trace cannot follow, data in code (the PACM hint
  `hint #39` among it, with its own reason), falling off the end, a label defined twice.

**Finding F2** (milestone 21's plan): the pinned Kraken has no `hint` instruction and no PACM (its
`Operation` has no constructor for it, its `aarch64_instr` syntax no `hint` form), and
`AArch64Asm.Decode.decode` decodes `hint #39`'s word `0xd50324ff` as nothing (the `#guard` below).
So a program can hold the hint only as data, which the check refuses in code.
-/

open VerifiedAsm AArch64Asm Kraken.AArch64 AArch64Asm.Frame VerifiedAsm.Frame

namespace A64PacCheckTests

/-! ## F2: `hint #39` decodes as nothing -/

#guard (AArch64Asm.Decode.decode 0xD50324FF).isNone
-- The hints the decoder does know, for contrast: `paciasp` and `autiasp`.
#guard (AArch64Asm.Decode.decode 0xD503233F).isSome && (AArch64Asm.Decode.decode 0xD50323BF).isSome

/-! ## Programs -/

def ins {w} (op : Operation w) : Item := .kraken (Emit.ins op)
def dir (d : Kraken.AArch64.Directive) : Item := .kraken d
def xz (r : XReg) : RegOrZr .W64 := .low (.reg r) .W64
def lb (l : String) : Item := Item.label l
def nop : Kraken.AArch64.Directive := Emit.ins (.NOP (w := .W64))
def code (ds : List Kraken.AArch64.Directive) : FnPart := .code { prog := ds }
def bl (l : String) : Kraken.AArch64.Directive := Emit.ins (.BL (.label l))

def fnSym (n : String) : Symbol :=
  { name := n, type := .function, definition := some (.atLabel (.untilLabel ".Lend")) }

/-- A program of one `.text` section, the global functions `fns` defined in it. -/
def prog (items : List Item) (fns : List String := ["f"]) : AArch64Asm.Program :=
  { sections := [{ name := .text, items }], symbols := fns.map fnSym }

/-- The check's reasons for `items`. -/
def why (items : List Item) (fns : List String := ["f"]) (t : Target := {}) : List String :=
  (Pac.pacIssues t (prog items fns)).map (·.2)

/-- `Frame.functionWith cfg "f" parts opts`, then `.Lend`; the check's reasons. -/
def fnWhy (cfg : FrameConfig) (parts : Except String (List FnPart)) (t : Target := {})
    (opts : FnOptions := {}) : Option (List String) :=
  match parts.bind (Frame.functionWith cfg "f" · opts) with
  | .ok items => some (why (items ++ [lb ".Lend"]) ["f"] t)
  | .error _ => none

def accepted (cfg : FrameConfig) (parts : Except String (List FnPart)) (t : Target := {})
    (opts : FnOptions := {}) : Bool :=
  [PacRet.adjacent, .combined].all fun pr =>
    fnWhy { cfg with pacRet := some pr } parts t opts == some []

def slot (n : Nat) (a : Nat := 3) : SlotSpec := { size := n, log2Align := a }

/-! ## Accepted: `Frame.function`'s output with `pacRet` -/

-- No record (a leaf), one push, a frame pointer, callee-saved registers, early returns.
#guard accepted { leaf := true } (pure [code [nop]])
#guard accepted { leaf := true } (pure [code [nop], .earlyReturn, code [nop]])
#guard accepted {} (pure [code [bl "g"]])
#guard accepted { framePointer := true, saved := [.x19, .x20, .x21] } (pure [code [bl "g"],
  .earlyReturn, code [bl "g"]])
-- Two steps (a frame past the push's reach), a probed descent (64 KiB or more: the probe loop),
-- an adjustment through `x16` (2^24 bytes or more: `movz`/`movk x16`).
#guard accepted { slots := [slot 1000] } (pure [code [bl "g"]])
#guard accepted { slots := [slot 100000] } (pure [code [bl "g"], .earlyReturn])
#guard accepted { slots := [slot (1 <<< 25)] } (pure [code [bl "g"]])
-- A realigned frame (an over-aligned slot), with and without saved registers.
#guard accepted { slots := [slot 64 6] } (pure [code [bl "g"]])
#guard accepted { slots := [slot 64 6], saved := [.x19] } (pure [code [bl "g"], .earlyReturn])
-- The stack protector: the canary check's `bl __stack_chk_fail` does not return.
#guard accepted { stackProtector := true } (pure [code [bl "g"], .earlyReturn])
#guard accepted { stackProtector := true, slots := [slot 100000] } (pure [code [bl "g"]])

/-- A dynamic frame with an 8-byte local and a 16-byte outgoing area. -/
def dyn : FrameConfig :=
  { dynamic := true, slots := [{ size := 8 }, { size := 16, purpose := .outgoingArgs }] }

/-- Mark, allocate `x0` bytes, call, release, allocate 5000 bytes, an early return. -/
def dynBody (cfg : FrameConfig) : Except String (List FnPart) := do
  return [← FnPart.markOf cfg 0, ← FnPart.dynAllocOf cfg (.reg .X0) .X1 ".La", code [bl "g"],
    ← FnPart.releaseOf cfg 0 ".Lr", ← FnPart.dynAllocOf cfg (.imm 5000) .X2 ".Lb", .earlyReturn,
    code [bl "g"]]

-- A dynamic area: its descent's probe loop leaves `sp` unknown, which `add sp, x29, #0` restores.
#guard [PacRet.adjacent, .combined].all fun pr =>
  let c := { dyn with pacRet := some pr }
  fnWhy c (dynBody c) == some []
#guard [PacRet.adjacent, .combined].all fun pr =>
  let c := { dyn with pacRet := some pr, alloca := true }
  fnWhy c (do return [← FnPart.allocaOf c (.reg .X0) .X1 ".La", code [bl "g"]]) == some []

-- A protected dynamic frame: the canary stored and checked at `x29 − 8`, below the record's
-- `x30` cell, with and without the BTI pad.
#guard [PacRet.adjacent, .combined].all fun pr =>
  let c := { dyn with pacRet := some pr, stackProtector := true }
  fnWhy c (dynBody c) == some [] && fnWhy c (dynBody c) {} { bti := true } == some []

-- The table's specifications are stated at any `PACFunction`; Kraken's `unimplemented` will do.
attribute [local instance] PACFunction.unimplemented

def regs : Jump.Regs := ⟨.X9, .X16, by decide⟩

/-- A bounds-checked jump table's dispatch to `.Lc0`, `.Lc1`, default `.Ld`, each case returning
through the epilogue. -/
def tableBody (bti : Jump.Bti := .off) : Except String (List FnPart) := do
  return [← Jump.tableCheckedPart bti ".LT" ".Ld" [".Lc0", ".Lc1"] regs,
    code ([.label ".Lc0"] ++ Jump.caseEntry bti ++ [bl "g"]), .earlyReturn,
    code ([.label ".Lc1"] ++ Jump.caseEntry bti), .earlyReturn, code [.label ".Ld"]]

def tableTarget : Target := { jumpTables := [Jump.checkedDecl ".LT" ".Ld" [".Lc0", ".Lc1"] regs] }

#guard accepted {} tableBody tableTarget
-- Undeclared, the dispatch's `br` is one the trace cannot resolve.
#guard fnWhy { pacRet := some .adjacent } tableBody == some [Pac.brMsg]

/-- The function with its table's words in `.rodata` (`Jump.tableBlock`), and `extra` data. -/
def tableProg (pr : PacRet) (extra : List Item := []) : Except String AArch64Asm.Program := do
  let items ← tableBody.bind (Frame.function { pacRet := some pr } "f")
  return { sections := [{ name := .text, items := items ++ [lb ".Lend"] },
             { name := .rodata, items := (Jump.tableBlock ".LT" [".Lc0", ".Lc1"]).items },
             { name := .data, items := extra }],
           symbols := [fnSym "f", { name := "g", type := .function }] }

-- With the table itself: `check` accepts the program and the PAC check passes, the table's words
-- at verified slots (`Pac.slotSet`).
#guard [PacRet.adjacent, .combined].all fun pr => match tableProg pr with
  | .ok p =>
    let t := { tableTarget with features := [.pauth] }
    ((AArch64Asm.check t p) matches .ok _) && Pac.pacIssues t p == []
  | .error _ => false
-- A case's address escaping through a word elsewhere makes the case a callable entry, which the
-- trace starts with a fresh return address: the case's early return then authenticates an
-- unsigned value.
#guard match tableProg .adjacent [Item.kraken (.word 8 (.label ".Lc0"))] with
  | .ok p => ((Pac.pacIssues tableTarget p).map (·.2)).contains
      "a tail call (a branch out of the function) without the authenticated return address in x30" ||
      ((Pac.pacIssues tableTarget p).map (·.2)).contains Pac.authMsg
  | .error _ => false

/-! ## BTI (step 21.9): `Frame.functionWith` with `bti` -/

-- With `pacRet`, `paciasp` is the entry pad and no `bti c` is added (`Frame.entryPad`): accepted
-- in every shape, both return forms, and with a `bti j`-padded checked dispatch.
#guard accepted { leaf := true } (pure [code [nop], .earlyReturn, code [nop]]) {} { bti := true }
#guard accepted { framePointer := true, saved := [.x19] } (pure [code [bl "g"], .earlyReturn])
  {} { bti := true }
#guard accepted { slots := [slot 100000] } (pure [code [bl "g"]]) {} { bti := true }
#guard accepted { stackProtector := true } (pure [code [bl "g"], .earlyReturn]) {} { bti := true }
#guard accepted {} (tableBody .on) tableTarget { bti := true }
#guard accepted {} (tableBody .on) tableTarget
-- Without `pacRet`, `bti c` pads the entry and the function does not sign: refused as without
-- `bti`, for the same reasons.
#guard fnWhy {} (pure [code [bl "g"]]) {} { bti := true } == fnWhy {} (pure [code [bl "g"]])
#guard fnWhy {} (pure [code [bl "g"]]) {} { bti := true } != some []

/-! ## Accepted: hand-written forms -/

def paci : Item := ins (.PACISP .A)
def auti : Item := ins (.AUTISP .A)
def ret : Item := ins (.RET (xz .X30))
def retaa : Item := ins (.RETA .A)
def push : Item := ins (.STP (xz .X29) (xz .X30)
  { base := .low .SP .W64, off := .imm { imm := .int64 (-16), index := some .Pre } })
def pop : Item := ins (.LDP (xz .X29) (xz .X30)
  { base := .low .SP .W64, off := .imm { imm := .int64 16, index := some .Post } })
def blI (l : String) : Item := ins (.BL (.label l))
def bI (l : String) : Item := ins (.B (.label l))

-- `autiasp; ret`, and `retaa`, around a call.
#guard why [lb "f", paci, push, blI "g", pop, auti, ret, lb ".Lend"] == []
#guard why [lb "f", paci, push, blI "g", pop, retaa, lb ".Lend"] == []
-- Tail calls forwarding the authenticated value: `b` to an external function, `br x16` to an
-- address formed just before (`adrp`/`add`, a GOT load, `adr`), a fallthrough into the next
-- function; straight-line code in between.
#guard why [lb "f", paci, push, blI "g", pop, auti, bI "ext", lb ".Lend"] == []
def x16s : RegOrSp .W64 := .low (.reg .X16) .W64
def adrpI (c : ConstExpr) : Item := ins (.ADRP (xz .X16) c)
#guard why [lb "f", paci, push, blI "g", pop, auti, adrpI (.label "ext"),
  ins (.ADD_e x16s x16s (.imm ⟨.lo12 (.label "ext"), .S0⟩)), ins (.BR (xz .X16)), lb ".Lend"] == []
def gotAddr : AddrExpr :=
  ⟨x16s, .imm ⟨.got_entry_lo12 GotEntry.got "ext", none⟩⟩
#guard why [lb "f", paci, push, blI "g", pop, auti, adrpI (.got_entry GotEntry.got "ext"),
  ins (.LDR (xz .X16) (.addr gotAddr)), ins (.BR (xz .X16)), lb ".Lend"] == []
#guard why [lb "f", paci, auti, ins (.ADR (xz .X16) (.label "h")), ins (.BR (xz .X16)), lb "h",
  paci, auti, ret, lb ".Lend"] ["f", "h"] == []
#guard why [lb "f", paci, push, blI "g", pop, auti, lb "h", paci, auti, ret, lb ".Lend"]
  ["f", "h"] == []
-- `ret xN` through a register holding the authenticated value (`mov x17, x30` after
-- `autiasp`), with `x30` then free; and back through `x30` (`mov x30, x17`).
def movI (d s : XReg) : Item := ins (.ORR_s (xz d) (.low .XZR .W64) ⟨xz s, 0, .LSL⟩)
#guard why [lb "f", paci, push, blI "g", pop, auti, movI .X17 .X30, movI .X30 .X0,
  ins (.RET (xz .X17)), lb ".Lend"] == []
#guard why [lb "f", paci, auti, ins (.ADD_e (.low (.reg .X17) .W64) (.low (.reg .X30) .W64)
  (.imm ⟨.int64 0, .S0⟩)), movI .X30 .X0, movI .X30 .X17, ret, lb ".Lend"] == []
-- Key B: `pacibsp` with `autibsp; ret` or `retab`, through the slot.
#guard why [lb "f", ins (.PACISP .B), push, blI "g", pop, ins (.AUTISP .B), ret, lb ".Lend"] == []
#guard why [lb "f", ins (.PACISP .B), push, blI "g", pop, ins (.RETA .B), lb ".Lend"] == []
-- An unsigned leaf function in no `--pac-ret` object is not this check's concern; in one, its
-- `ret` is refused (below).

-- A hand-written `bti c` before the signing is straight-line code that writes nothing.
#guard why [lb "f", ins (.BTI (some .C)), paci, auti, ret, lb ".Lend"] == []
#guard why [lb "f", ins (.BTI (some .C)), paci, ins (.RETA .A), lb ".Lend"] == []

/-! ## Refused, each with its reason -/

def noAuth : String := "ret through a register not holding the authenticated return address"
def signBad : String :=
  "paciasp/pacibsp where x30 is not the incoming return address or sp is not the entry sp"
def authBad : String :=
  "autiasp/autibsp where x30 is not the return address signed with that key or sp is not the \
  entry sp"
def retBad : String :=
  "retaa/retab where x30 is not the return address signed with that key or sp is not the \
  entry sp"
def tail : String :=
  "a tail call (a branch out of the function) without the authenticated return address in x30"
def win (w : String) : String :=
  w ++ " between the authentication and the function's exit (only straight-line code may \
    follow it)"
/-- The window's allowlist refusing an instruction. -/
def notMove : String :=
  win "an instruction other than a register move, the exit or a tail call's target setup"

-- An unsigned function.
#guard why [lb "f", ins (.NOP (w := .W64)), ret, lb ".Lend"] == [noAuth]
-- Signing away from the entry `sp`, and authenticating away from it.
def subSp : Item := .kraken (Frame.subImm Frame.spReg Frame.spReg 16)
def addSp : Item := .kraken (Frame.addImm Frame.spReg Frame.spReg 16)
#guard why [lb "f", subSp, paci, addSp, auti, ret, lb ".Lend"] ==
  [signBad]
#guard why [lb "f", paci, subSp, auti, addSp, ret, lb ".Lend"] ==
  [authBad, notMove]
-- `retaa` away from the entry `sp`.
#guard why [lb "f", paci, subSp, retaa, lb ".Lend"] == [retBad]
-- `ret xN` through a register not holding the authenticated value: never set, set from an
-- unauthenticated `x30`, or overwritten since.
#guard why [lb "f", paci, auti, ins (.RET (xz .X17)), lb ".Lend"] == [noAuth]
#guard why [lb "f", paci, movI .X17 .X30, auti, ins (.RET (xz .X17)), lb ".Lend"] == [noAuth]
#guard why [lb "f", paci, auti, movI .X17 .X30, movI .X17 .X0, ins (.RET (xz .X17)),
  lb ".Lend"] == [noAuth]
-- Mixed keys: signed with one key, authenticated (or returned) with the other.
#guard why [lb "f", paci, ins (.AUTISP .B), ret, lb ".Lend"] == [authBad]
#guard why [lb "f", ins (.PACISP .B), auti, ret, lb ".Lend"] == [authBad]
#guard why [lb "f", paci, push, blI "g", pop, ins (.RETA .B), lb ".Lend"] == [retBad]
#guard why [lb "f", ins (.PACISP .B), retaa, lb ".Lend"] == [retBad]
-- A `br` whose target the trace cannot resolve, even with the authenticated value in `x30`.
#guard why [lb "f", paci, auti, ins (.ADD_e x16s (.low (.reg .X0) .W64) (.imm ⟨.int64 0, .S0⟩)),
  ins (.BR (xz .X16)), lb ".Lend"] == [Pac.brMsg]
-- A `bl` to no plain label, and code addresses that are no label's: a code label plus an
-- addend, in an instruction or a data word, and an address relative to the instruction.
#guard why [lb "f", paci, push, ins (.BL (.add (.label "ext") (.int64 4))), pop, auti, ret,
  lb ".Lend"] == [Pac.blMsg]
#guard why [lb "f", paci, ins (.ADR (xz .X0) (.add (.label "f") (.int64 4))), auti, ret,
  lb ".Lend"] == [Pac.refMsg]
#guard why [lb "f", paci, ins (.ADR (xz .X0) .after_current_instruction), auti, ret,
  lb ".Lend"] == [Pac.refMsg]
def wordProg : AArch64Asm.Program :=
  ⟨[⟨.text, [lb "f", paci, auti, ret]⟩, ⟨.data, [dir (.word 8 (.add (.label "f") (.int64 4)))]⟩],
    [fnSym "f"], []⟩
#guard (Pac.pacIssues {} wordProg).map (·.2) == [Pac.refMsg]
-- Before the signing, only straight-line code: a function that only loops never signs.
#guard why [lb "f", lb ".Lx", bI ".Lx", lb ".Lend"] ==
  ["the label .Lx before the signing (a function signs before it branches, calls, loops or \
    reaches a label)",
   "a branch inside the function before the signing (a function signs before it branches, \
    calls, loops or reaches a label)"]
#guard why [lb "f", blI "g", paci, auti, ret, lb ".Lend"] ==
  ["a call before the signing (a function signs before it branches, calls, loops or reaches a \
    label)", Pac.signMsg]
-- The phase does not lapse when `x30` is overwritten: an unsigned function that clobbers `x30`
-- and loops, and a path that discards the authenticated value and leaves the window.
#guard why [lb "f", movI .X30 .X0, lb ".Lx", bI ".Lx", lb ".Lend"] ==
  ["the label .Lx before the signing (a function signs before it branches, calls, loops or \
    reaches a label)",
   "a branch inside the function before the signing (a function signs before it branches, \
    calls, loops or reaches a label)"]
#guard why [lb "f", paci, auti, movI .X30 .X0, lb ".Lx", bI ".Lx", lb ".Lend"] ==
  [win "the label .Lx", win "a branch inside the function"]
-- A literal `adr` displacement forms a code address that is no label's.
#guard why [lb "f", paci, ins (.ADR (xz .X0) (.int64 8)), auti, ret, lb ".Lend"] == [Pac.refMsg]
-- After the authentication, only the allowlist: arithmetic that is no move.
#guard why [lb "f", paci, auti, ins (.ADD_e (.low (.reg .X0) .W64) (.low (.reg .X0) .W64)
  (.imm ⟨.int64 1, .S0⟩)), ret, lb ".Lend"] ==
  [notMove]
-- A GOT load not followed by its `br`.
#guard why [lb "f", paci, push, blI "g", pop, auti, adrpI (.got_entry GotEntry.got "ext"),
  ins (.LDR (xz .X16) (.addr gotAddr)), ret, lb ".Lend"] ==
  [notMove,
   notMove]
-- After the authentication, only the allowlist: a store.
#guard why [lb "f", paci, auti, ins (.STR (xz .X0)
    { base := .low .SP .W64, off := .imm { imm := .int64 0, index := none } }), ret,
    lb ".Lend"] ==
  [notMove]
-- A tail call of the signed value.
#guard why [lb "f", paci, bI "ext", lb ".Lend"] == [tail]
-- The saved return address overwritten (`str x0, [sp, #8]` over the record's `x30`): the reload
-- is not the signed value.
#guard why [lb "f", paci, push, ins (.STR (xz .X0)
    { base := .low .SP .W64, off := .imm { imm := .int64 8, index := none } }), pop, auti, ret,
    lb ".Lend"] == [authBad]
-- `x30` written by anything but the trace's own moves: the value is no longer authenticated.
#guard why [lb "f", paci, auti, ins (.ORR_s (xz .X30) (.low .XZR .W64) ⟨xz .X0, 0, .LSL⟩), ret,
  lb ".Lend"] == [noAuth]
-- Between the authentication and the exit: a label, a call, a conditional branch, a local
-- branch; and a call while a copy holds the value, `x30` overwritten (the call loses the copy).
#guard why [lb "f", paci, auti, lb ".Lx", ret, lb ".Lend"] == [win "the label .Lx"]
#guard why [lb "f", paci, auti, blI "g", ret, lb ".Lend"] == [notMove, win "a call", noAuth]
#guard why [lb "f", paci, auti, movI .X19 .X30, movI .X30 .X0, blI "g", ins (.RET (xz .X19)),
  lb ".Lend"] == [notMove, win "a call", noAuth]
#guard why [lb "f", paci, auti, ins (.CBZ (xz .X0) (.label ".Lx")), ret, lb ".Lx", ret,
  lb ".Lend"] == [notMove,
   win "a conditional branch"]
#guard why [lb "f", paci, auti, bI ".Lx", lb ".Lx", ret, lb ".Lend"] ==
  [win "a branch inside the function"]
-- A branch the trace cannot follow: to another section's label that is no entry.
#guard (Pac.pacIssues {} { sections := [{ name := .text, items := [lb "f", paci, bI ".Lo"] },
    { name := .text, items := [lb ".Lo", auti, ret] }], symbols := [fnSym "f"] }).map (·.2) ==
  [Pac.destMsg]
-- A bare `adrp` leaves a page base, no label's address: refused unless the next instruction
-- completes it in the same register (`add :lo12:`, a load from `:lo12:` or `:got_lo12:`).
#guard why [lb "f", paci, adrpI (.label "ext"), auti, ret, lb ".Lend"] == [Pac.adrpMsg]
#guard why [lb "f", paci, adrpI (.label "ext"),
  ins (.ADD_e (.low (.reg .X17) .W64) x16s (.imm ⟨.lo12 (.label "ext"), .S0⟩)), auti, ret,
  lb ".Lend"] == [Pac.adrpMsg]
#guard why [lb "f", paci, adrpI (.label "ext"),
  ins (.LDR (xz .X16) (.addr ⟨x16s, .imm ⟨.lo12 (.label "ext"), none⟩⟩)), auti, ret,
  lb ".Lend"] == []
#guard why [lb "f", paci, adrpI (.label "ext"),
  ins (.LDR (xz .X16) (.addr ⟨x16s, .imm ⟨.lo12 (.label "other"), none⟩⟩)), auti, ret,
  lb ".Lend"] == [Pac.adrpMsg]
-- A recognized tail call needs a callable binding: not a data label, not an undefined weak name.
def dataTail : AArch64Asm.Program :=
  ⟨[⟨.text, [lb "f", paci, auti, ins (.ADR (xz .X16) (.label "d")), ins (.BR (xz .X16)),
      lb ".Lend"]⟩, ⟨.data, [lb "d", dir (.word 8 (.int64 0))]⟩], [fnSym "f"], []⟩
#guard (Pac.pacIssues {} dataTail).map (·.2) == [Pac.destMsg]
def weakSym : Symbol := { name := "w", binding := .weak }
def weakTail : AArch64Asm.Program :=
  ⟨[⟨.text, [lb "f", paci, push, blI "g", pop, auti, adrpI (.got_entry GotEntry.got "w"),
      ins (.LDR (xz .X16) (.addr ⟨x16s, .imm ⟨.got_entry_lo12 GotEntry.got "w", none⟩⟩)),
      ins (.BR (xz .X16)), lb ".Lend"]⟩], [fnSym "f", weakSym], []⟩
#guard (Pac.pacIssues {} weakTail).map (·.2) == [Pac.destMsg]
#guard why [lb "f", paci, auti, bI "w", lb ".Lend"] == []
def commSym : Symbol := { name := "c", type := .object, definition := some (.common 8 8) }
def commTail : AArch64Asm.Program :=
  ⟨[⟨.text, [lb "f", paci, auti, adrpI (.got_entry GotEntry.got "c"),
      ins (.LDR (xz .X16) (.addr ⟨x16s, .imm ⟨.got_entry_lo12 GotEntry.got "c", none⟩⟩)),
      ins (.BR (xz .X16)), lb ".Lend"]⟩], [fnSym "f", commSym], []⟩
#guard (Pac.pacIssues {} commTail).map (·.2) == [Pac.destMsg]
-- A writable executable section: the code that runs may not be the code checked.
def wxProg : AArch64Asm.Program :=
  ⟨[⟨.custom ".wx" { exec := true, write := true }, [lb "f", paci, auti, ret, lb ".Lend"]⟩],
    [fnSym "f"], []⟩
#guard (Pac.pacIssues {} wxProg).map (·.2) == [Pac.wxMsg]
-- Alignment padding runs as no-ops: none after the authentication.
#guard why [lb "f", paci, auti, .align 2 .explicit, ret, lb ".Lend"] == [win "alignment padding"]
#guard why [lb "f", .align 2 .explicit, paci, auti, ret, lb ".Lend"] == []
-- Data in code, and the PACM hint (`hint #39`) as a data word.
#guard why [lb "f", paci, dir (.word 4 (.int64 0x1234)), auti, ret, lb ".Lend"] ==
  ["data in an executable section: the trace cannot show it is never executed"]
#guard why [lb "f", dir (.word 4 (.int64 0xd50324ff)), paci, auti, ret, lb ".Lend"] ==
  [Pac.pacmMsg]
#guard why [lb "f", dir (.byteArray ⟨#[0, 0, 0, 0, 0xff, 0x24, 0x03, 0xd5]⟩), paci, auti, ret,
  lb ".Lend"] == [Pac.pacmMsg]
-- Falling off the end of the section's code.
#guard why [lb "f", paci, auti] == ["falls off the end of the section's code"]
-- A label defined twice.
#guard why [lb "f", paci, auti, ret, lb ".Lx", lb ".Lx"] == ["the label .Lx is defined twice"]

/-! ## The completeness theorem, instantiated

`Pac.Gen.pacIssues_functionWith` on a generated function with a probe loop, the stack protector
and an early return, followed by its size label `.Lend`: the program meets `Pac.Gen.PacProgram`,
so the check passes it by the theorem, not by running it. -/

def genCfg : FrameConfig :=
  { pacRet := some .adjacent, stackProtector := true, slots := [slot 100000] }
def genParts : List FnPart := [.earlyReturn]

def genItems : List Item := match functionWith genCfg "f" genParts {} with
  | .ok i => i
  | .error _ => []

theorem gen_ok : functionWith genCfg "f" genParts {} = .ok genItems := by
  have h : ((functionWith genCfg "f" genParts {}) matches .ok _) = true := by decide +kernel
  unfold genItems
  revert h
  cases functionWith genCfg "f" genParts {} <;> simp

def genProg : AArch64Asm.Program :=
  { sections := [{ name := .text, items := genItems ++ [lb ".Lend"] }], symbols := [fnSym "f"] }

theorem gen_entries : ∀ l ∈ Pac.entryLabels {} genProg (Pac.slotSet {} genProg),
    FnPart.isReservedName l = false := by decide +kernel

theorem gen_entry {l : Kraken.Label} (h : FnPart.isReservedName l = true ∨ l = ".Lend") :
    (Pac.Ctx.of {} genProg).entry l = false := by
  simp only [Pac.Ctx.of, Std.HashSet.contains_ofList]
  cases hc : (Pac.entryLabels {} genProg (Pac.slotSet {} genProg)).contains l
  · rfl
  · have hm := List.contains_iff_mem.mp hc
    rcases h with h | rfl
    · rw [gen_entries l hm] at h; cases h
    · revert hm; decide +kernel

theorem gen_uncallable (l : Kraken.Label) : (Pac.Ctx.of {} genProg).uncallable l = false := by
  simp only [Pac.Ctx.of, genProg, nullableName, List.find?, List.any_cons, List.any_nil]
  cases h : (fnSym "f").name == l <;> simp [fnSym, Symbol.nullable, Symbol.isCommon]

theorem genProg_pac : Pac.Gen.PacProgram {} genProg where
  code s hs _ := by
    simp only [genProg, List.mem_singleton] at hs
    subst hs
    refine ⟨[genItems, [lb ".Lend"]], by simp, ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro items (rfl | rfl)
    · refine .inl ⟨genCfg, "f", genParts, {}, rfl, gen_ok, ?_, fun _ => gen_entry (.inl ?_),
        fun n _ => ⟨gen_entry (.inl ?_), gen_uncallable _⟩⟩
      · have key : ∀ A q B, genParts = A ++ q :: B → q = .earlyReturn := by
          intro A q B h
          rcases A with _ | ⟨a, A⟩
          · simp only [genParts, List.nil_append, List.cons.injEq] at h; exact h.1.symm
          · simp [genParts] at h
        have nu : ∀ A q B f, genParts = A ++ q :: B → Pac.Gen.UserPart q f → False := by
          intro A q B f h hu
          rcases key A q B h with rfl
          rcases hu with h | ⟨ts, h⟩ <;> cases h
        refine ⟨fun A q B f h hu => (nu A q B f h hu).elim,
          fun A q B f h hu => (nu A q B f h hu).elim, fun A q B f h hu => (nu A q B f h hu).elim,
          fun A f ts B h => ?_, fun q hq l hl => ?_⟩
        · cases key A _ B h
        · simp only [genParts, List.mem_singleton] at hq; subst hq
          simp [FnPart.labels, FnPart.dynLabels] at hl
      · simp [FnPart.isReservedName, BtiGen.isProbeName_probeLabel]
      · simp [FnPart.isReservedName, BtiGen.isOkName_okLabel]
    · exact .inr ⟨_, rfl, gen_entry (.inr rfl)⟩
  noWx := by decide
  once := by decide +kernel
  refs si s hs hc := by
    match si, hs with
    | 0, hs => simp [genProg] at hs; subst hs; cases hc

example : Pac.pacIssues {} genProg = [] := Pac.Gen.pacIssues_functionWith genProg_pac
-- The check agrees, and the program has the probe loop and both canary checks.
#guard Pac.pacIssues {} genProg == [] &&
  [probeLabel "f", okLabel "f" 0, okLabel "f" 1].all (Pac.itemLabels genItems).contains

end A64PacCheckTests
