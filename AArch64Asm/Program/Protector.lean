/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Code
public import Kraken.AArch64.LabelSet
public import AArch64Asm.Program.AArch64

/-!
# The stack-protector check: `ProtectorSpec` and `protectorIssues`

Milestone 21, step 21.11. Under `--stack-protector` (step 21.12) `check` requires the prologue's
canary store and the canary check before every return. `ProtectorSpec` is what it requires, stated
about the program's items and symbol table; `protectorIssues` decides it
(`protectorIssues_eq_nil_iff`: it reports nothing exactly when `ProtectorSpec` holds, so
`protectorIssues_sound` and its converse). The forms are the ones `Frame.function` emits with
`FrameConfig.stackProtector` (`AArch64Asm.Frame.Code`, "The stack protector"), whose meaning is step
21.7's contracts (`function_correct_sp`, `function_correct_dyn_sp`); this check is the syntactic
side only, and `protectorIssues_function` (`AArch64Asm.Frame.Proof.ProtectorCheck`) says that the
generated functions pass it.

**`ProtectorSpec p`**:
1. *returns* (`rets`): in every code section entry, every return instruction item (`ret`,
   `retaa`, `retab`, through any register; `isRet`) is `Guarded` by the items around it:
   * before it, the canary check of some slot `sl` (`checkItems sl ok`, the exact code of
     `canaryCheckProg sl ok`: the canary at `sp + co` (`CanarySlot.sp co`), or in a dynamic frame at
     `x29 − 8` (`CanarySlot.fp`, through `ldur`), into `x17`, the guard through its GOT slot into
     `x16`, `cmp x17, x16`, both registers cleared, `b.eq ok; bl __stack_chk_fail; ok:`), for an
     early exit `.cfi_remember_state` (`exitOpen`), then only the epilogue (`epiItem`, the 64-bit
     forms `Frame`'s epilogue emits: `add sp, sp, #imm`, `add sp, sp, x16, uxtx`, `add sp, x29, #0`,
     the reloads of `x19`–`x28` (`ldr Xn, [sp, #imm]` and `ldp Xn, Xm, [sp, #imm]`, no writeback),
     the frame record's `ldp x29, x30, [sp], #imm` (post-index only), `movz`/`movk x16`,
     `autiasp`/`autibsp`, and notes, `noteItem`: CFI other than `.cfi_startproc`, `.cfi_endproc`,
     `.cfi_remember_state` and `.cfi_restore_state`, comments, `.loc` and TLS-descriptor call
     markers). So no label, store or branch is between the check and the return; `ok` has the
     reserved prefix `.Lssp_ok` (`isOkName`);
   * after it, notes and then `.cfi_restore_state` for an early exit, `.cfi_endproc` for the
     last (`exitClose`). So an early exit restores, after its return, the unwind row it saved
     before its epilogue. That this row is the body's, and that it is still in effect at a later
     check's failure call (CFI after the exit may change it), is not checked here. In
     `Frame.function`'s output the body's code parts carry no CFI (`markProblem_cfi`) and each
     early exit's own CFI is inside its bracket;
   * the return is in a procedure (after a `.cfi_startproc`, with no `.cfi_startproc` or
     `.cfi_endproc` since) that begins with prologue items (`proItem`: stores to `[sp, #imm]`,
     `sub` into `sp` or `x16`, `add x29, sp, …`, `and sp, x16, …`, the probe `ldr xzr, [sp]`
     (8 bytes at offset 0, `probeInstr`), `movz`/`movk x16`, `cbnz x16` to a probe loop label
     and the label, `paciasp`/`pacibsp`, the BTI entry pad `bti c`, all 64-bit, and notes)
     and then the canary store of the same slot (`StoredIn`: `storeItems sl`, the exact code
     of `canaryStoreProg sl`), with `sl.Fits` (`co < 2 ^ 64`);
2. *references* (`refs`): in every section, every item that names a reserved skip label `ok`
   (`mentions`: an instruction's or a data word's labels and relocation symbols, and a
   TLS-descriptor call marker's symbol) is
   a `b.eq ok` directly followed by `bl __stack_chk_fail` and the definition `ok:`;
3. *the failure handler* (`fail`): if any section calls it (`bl __stack_chk_fail`), the symbol
   table declares `__stack_chk_fail` an imported global function (`FailImport`: no definition in
   this object, global, of type function). So it is not nullable and its `bl` is a branch in
   every code model (`callAccess`). Which object supplies the definition (the C library, another
   linked object or an interposer) is not checked: the resolved handler is assumption A7's. A
   call is recognised with its target spelled `__stack_chk_fail` or with a zero addend,
   `__stack_chk_fail + 0` (`isFailCall`, through `AArch64.labelAddend`, as the encoder reads it);
   the return windows match only the exact `failCall`.

**What it gives, and what it does not.** It is about item lists, not runs: every return
instruction item of a code section has before it the check of the slot its procedure's prologue
stored, then only the epilogue, and the only items that name a check's skip label are that
check's `b.eq`. It does not see a return encoded otherwise (raw bytes or a data word in a code
section), and it does not follow paths. What the comparison means (the slot is the canary above
every local, at the `sp` the store used, so a sequential overwrite from the locals towards the
frame record crosses the slot before it reaches the record, and the check detects it only if it
leaves a value `v ≠ G` there, the guard `G`), and that the check is reached only after the
store, are step 21.7's: `function_correct_sp` for generated frames, not for arbitrary code that
happens to have this shape (`function_correct_dyn_sp` with a dynamic area). Not checked here:
* that `sp` (or for the `x29` slot, `x29`) is the same at the store and at the check (a
  generated static body does not move `sp`, and no generated body moves `x29`);
* branches by literal displacement, which name no label (`Frame.function` refuses them in a
  body), and jumps out of the function: a `br` (a tail call or a table dispatch) or a `b` to
  another function is not a return here;
* that `__stack_chk_fail` does not return, and that the guard keeps its value (assumption A7);
  that `__stack_chk_guard` is declared, and not weak, is the caller's (`AArch64Asm.Frame.Code`).
  Local labels are not symbols (`check` refuses one, `localLabelSymbol`), so no other object
  names `ok`, and `check` refuses a label defined twice.

**The check.** Each code section entry is scanned once, in order, with the items before the
current one in reverse (`rev`: a return's window is read from its head, and the reversed list
shares its cells), the items after it (`post`), and the procedure's state (`PState`, updated
item by item by `stepState`): outside a procedure; in one, `k` items after the first that is not
a prologue item; or after its prologue's canary store of `sl`. The store is recognised only
where it began at that first item, and no store is a proper prefix of another
(`storeItems_prefix`), so there is at most one slot to compare. A store or a check is recognised
from its last item: its slot is decoded from the access (`strSlot`, `ldrSlot`: `stur`/`ldur` at
`[x29, #-8]`, or through `slotCo`, `[sp, #co]` or `[x16]` after `movz` and at most three
`movk x16, #co` and `add x16, sp, x16, uxtx`) and the items are then
compared with the code `Frame` emits for that slot (`matchAt`), so the decoding needs no proof
for soundness. Each return costs its epilogue and window before it and its notes after it, which
for different returns do not overlap, and each item before a store one recognition of a few
dozen items, so the returns' scan is linear in the number of items. The references are a second
pass over every section, each item looking at the two after it and at its labels (`mentions`,
through Kraken's `usedLabels`/`usedSymbols`): that is linear for operand expressions of bounded
size, such as the frame code's and the relocation forms', but Kraken's lists append at each node
of an expression tree, so a raw program's left-nested sum of `n` labels costs `n²`. The failure
handler is one pass for its first call and one lookup.
-/

@[expose] public section

open VerifiedAsm Kraken.AArch64

namespace AArch64Asm.Protector

open AArch64Asm.Frame

/-! ## The forms -/

/-- The canary store of the slot `sl`, as items. -/
def storeItems (sl : CanarySlot) : List Item := Emit.items (canaryStoreProg sl)

/-- The canary check of the slot `sl`, skipping its failure call to `ok`, as items:
`canaryCheckProg sl ok`, ending with `b.eq ok; bl __stack_chk_fail; ok:`. -/
def checkItems (sl : CanarySlot) (ok : Kraken.Label) : List Item :=
  Emit.items (canaryCheckProg sl ok)

/-- A return instruction: `ret`, `retaa` or `retab`, through any register. -/
def isRet : Instr → Bool
  | ⟨_, .RET _⟩ | ⟨_, .RETA _⟩ => true
  | _ => false

/-- A procedure's bound: `.cfi_startproc` or `.cfi_endproc`. -/
def procItem : Item → Bool
  | .cfi .startproc | .cfi .endproc => true
  | _ => false

/-- **A note**: an item that occupies no bytes and bounds nothing: CFI other than a procedure's
bounds and an early exit's (`.cfi_remember_state`, `.cfi_restore_state`), a comment, `.loc` or a
TLS-descriptor call marker. -/
def noteItem : Item → Bool
  | .cfi .startproc | .cfi .endproc | .cfi .rememberState | .cfi .restoreState => false
  | .cfi _ | .comment _ | .loc .. | .tlsdescCall _ => true
  | _ => false

/-- `sp`, as a register-or-`sp` operand. -/
def isSp {w : RegWidth} : RegOrSp w → Bool
  | .low .SP _ => true
  | _ => false

/-- The register `r`, as a register-or-`sp` operand. -/
def isRegSp {w : RegWidth} (r : XReg) : RegOrSp w → Bool
  | .low (.reg r') _ => r' == r
  | _ => false

/-- The register `r`, as a register-or-zero operand. -/
def isRegZr {w : RegWidth} (r : XReg) : RegOrZr w → Bool
  | .low (.reg r') _ => r' == r
  | _ => false

/-- The zero register, as a register-or-zero operand. -/
def isZr {w : RegWidth} : RegOrZr w → Bool
  | .low .XZR _ => true
  | _ => false

/-- A callee-saved register `x19`–`x28` (`CalleeSaved.xreg`), the registers `Frame` saves and
reloads. -/
def isSavedX : XReg → Bool
  | .X19 | .X20 | .X21 | .X22 | .X23 | .X24 | .X25 | .X26 | .X27 | .X28 => true
  | _ => false

/-- A callee-saved register `x19`–`x28` (`isSavedX`), as a register-or-zero operand. -/
def isSavedReg {w : RegWidth} : RegOrZr w → Bool
  | .low (.reg r) _ => isSavedX r
  | _ => false

/-- The writeback of an access `[sp, #imm]` (`none`, `.Pre` or `.Post`), if the access is one. -/
def spIndex (m : AddrExpr) : Option (Option Index) :=
  match m with
  | { base := .low .SP _, off := .imm { index := i, .. } } => some i
  | _ => none

/-- An access `[sp, #imm]` with no writeback. -/
def spPlain (m : AddrExpr) : Bool :=
  match spIndex m with
  | some none => true
  | _ => false

/-- An access `[sp], #imm` (a post-index). -/
def spPost (m : AddrExpr) : Bool :=
  match spIndex m with
  | some (some .Post) => true
  | _ => false

/-- **An operation of a prologue** (64-bit, `proItem`): a store to `[sp, #imm]` (`stp`, `str`,
with any writeback), `sub` into `sp` or `x16` from `sp` or `x16`, `add x29, sp, …`,
`and sp, x16, …`, the probe `ldr xzr, [sp]` (`probeInstr`: offset 0, no writeback),
`movz`/`movk x16`, `cbnz x16` to a probe loop label (`isProbeName`), `paciasp`/`pacibsp`, and
`bti c` (`Frame.entryPad`: the BTI entry pad without `pacRet`). -/
def proOp {w : RegWidth} : Operation w → Bool
  | .STP _ _ m | .STR _ m => (spIndex m).isSome
  | .SUB_e d s _ => (isSp d || isRegSp .X16 d) && (isSp s || isRegSp .X16 s)
  | .ADD_e d s _ => isRegSp .X29 d && isSp s
  | .AND_i d s _ => isSp d && isRegZr .X16 s
  | .LDR d (.addr m) => isZr d && decide (m = spAddr 0)
  | .MOVZ d _ _ | .MOVK d _ _ => isRegZr .X16 d
  | .CBNZ r (.label l) => isRegZr .X16 r && isProbeName l
  | .PACISP _ => true
  | .BTI t => decide (t = some .C)
  | _ => false

/-- **An item of a prologue**: a 64-bit instruction of a prologue's kind (`proOp`), a probe
loop's label, or a note. -/
def proItem : Item → Bool
  | .kraken (.instr ⟨.W64, op⟩) => proOp op
  | .kraken (.instr _) => false
  | .kraken (.label l) => isProbeName l
  | x => noteItem x

/-- The amount of an adjustment of `sp` (`addSp`): an immediate, or `x16, uxtx`. -/
def adjAmount : ExtOrImmReg → Bool
  | .imm _ => true
  | o => decide (o = x16uxtx)

/-- **An operation of an epilogue** (64-bit, `epiItem`), the forms `Frame`'s epilogue emits:
`add sp, sp, #imm` or `add sp, sp, x16, uxtx` (`addSp`), `add sp, x29, #0` (`fromFp`), the
reloads of callee-saved registers `x19`–`x28` (`isSavedReg`), `ldr Xn, [sp, #imm]` and
`ldp Xn, Xm, [sp, #imm]` with no writeback (`Geometry.reloadProg`), the frame record's reload
`ldp x29, x30, [sp], #imm` with a post-index only (`popProg`), `movz`/`movk x16` (a large
adjustment's amount) and `autiasp`/`autibsp`. None of them stores, branches, or writes a register
other than `sp`, `x16`, `x19`–`x30`. -/
def epiOp {w : RegWidth} : Operation w → Bool
  | .ADD_e d s o => isSp d &&
    ((isSp s && adjAmount o) || (isRegSp .X29 s && decide (o = imm12 0)))
  | .LDR d (.addr m) => isSavedReg d && spPlain m
  | .LDP d1 d2 m => (isSavedReg d1 && isSavedReg d2 && spPlain m) ||
    (isRegZr .X29 d1 && isRegZr .X30 d2 && spPost m)
  | .MOVZ d _ _ | .MOVK d _ _ => isRegZr .X16 d
  | .AUTISP _ => true
  | _ => false

/-- **An item of an epilogue**: a 64-bit instruction of an epilogue's kind (`epiOp`), or a
note. -/
def epiItem : Item → Bool
  | .kraken (.instr ⟨.W64, op⟩) => epiOp op
  | .kraken (.instr _) => false
  | x => noteItem x

/-- **The labels an item names**: a directive's labels (`Directive.usedLabels`: an instruction's
operands and a literal load's label, a data word's expression) and the symbols under its
relocation operators (`Directive.usedSymbols`: `:got:`, `:got_lo12:`, the TLS ones), and a
TLS-descriptor call marker's symbol (its `R_AARCH64_TLSDESC_CALL` relocation's). A `.comm`
defines a symbol, it does not name one. -/
def mentions : Item → List Kraken.Label
  | .kraken d => Directive.usedLabels d ++ (Directive.usedSymbols d).map (·.2)
  | .tlsdescCall s => [s]
  | _ => []

/-- The directive of an item, if it is one. -/
def dirOf : Item → Option Directive
  | .kraken d => some d
  | _ => none

/-- What an exit puts between its check and its epilogue: `.cfi_remember_state` for an early
exit (`early`), nothing for the last. -/
def exitOpen : Bool → List Item
  | true => [.cfi .rememberState]
  | false => []

/-- What ends an exit, after its return and notes: `.cfi_restore_state` for an early exit,
`.cfi_endproc` for the last. -/
def exitClose : Bool → Item
  | true => .cfi .restoreState
  | false => .cfi .endproc

/-! ## The specification -/

/-- **The prologue of the procedure of `pre` stored the guard into the slot `sl`**: `pre` ends
inside a procedure (a `.cfi_startproc`, and no procedure bound since) that begins with prologue
items (`proItem`) and then the canary store of `sl` (`storeItems sl`), and `sl` fits
(`CanarySlot.Fits`: `co < 2 ^ 64` above `sp`). -/
def StoredIn (pre : List Item) (sl : CanarySlot) : Prop :=
  sl.Fits ∧ ∃ a b c, pre = a ++ .cfi .startproc :: (b ++ storeItems sl ++ c) ∧
    (∀ x ∈ b, proItem x = true) ∧ ∀ x ∈ c, procItem x = false

/-- **A return between `pre` and `post` is an exit checking the slot `sl`**: `pre` ends with the
check, skipping to a reserved label `ok`, then for an early exit `.cfi_remember_state`
(`exitOpen`), then only epilogue items (`epiItem`); `post` starts with notes and then
`.cfi_restore_state` for an early exit, `.cfi_endproc` for the last (`exitClose`). -/
def Window (pre post : List Item) (sl : CanarySlot) : Prop :=
  ∃ q ok early E, pre = q ++ checkItems sl ok ++ exitOpen early ++ E ∧ isOkName ok = true ∧
    (∀ x ∈ E, epiItem x = true) ∧
    ∃ R post', post = R ++ exitClose early :: post' ∧ ∀ x ∈ R, noteItem x = true

/-- **A return between the items `pre` and `post` is guarded**: it is an exit checking a slot
that the prologue of its procedure stored. -/
def Guarded (pre post : List Item) : Prop := ∃ sl, Window pre post sl ∧ StoredIn pre sl

/-- **An item `it`, followed by `post`, names reserved skip labels only as their check does**:
every reserved label `l` it names (`isOkName`), it is `b.eq l`, followed by
`bl __stack_chk_fail` and `l:`. -/
def FailRef (it : Item) (post : List Item) : Prop :=
  ∀ l ∈ mentions it, isOkName l = true →
    it = .kraken (beqOk l) ∧ ∃ post', post = .kraken failCall :: .kraken (.label l) :: post'

/-- **An acceptable failure handler**: an imported function (no definition in this object), global,
so not nullable. -/
def failImport (s : Symbol) : Bool :=
  s.definition.isNone && decide (s.binding = .global) && decide (s.type = .function)

/-- **The failure handler is an import**: the symbol table declares `__stack_chk_fail` a
`failImport`. -/
def FailImport (syms : List Symbol) : Prop :=
  ∃ s, syms.find? (·.name == stackChkFail) = some s ∧ failImport s = true

/-- **A failure call**: a `bl` whose target is `__stack_chk_fail` with a zero addend
(`AArch64.labelAddend`: `__stack_chk_fail`, `__stack_chk_fail + 0` or `__stack_chk_fail - 0`,
which the encoder emits alike). Broader than `failCall`, which the return windows match. -/
def isFailCall : Item → Bool
  | .kraken (.instr ⟨_, .BL t⟩) => AArch64.labelAddend t == some (stackChkFail, 0)
  | _ => false

/-- **The stack-protector specification** (see the module documentation). -/
structure ProtectorSpec (p : Program) : Prop where
  /-- Clause 1: every return in code is guarded. -/
  rets : ∀ s ∈ p.sections, s.name.isCode = true → ∀ pre i post,
    s.items = pre ++ .kraken (.instr i) :: post → isRet i = true → Guarded pre post
  /-- Clause 2: reserved skip labels are named only by their checks' `b.eq`. -/
  refs : ∀ s ∈ p.sections, ∀ pre it post, s.items = pre ++ it :: post → FailRef it post
  /-- Clause 3: if any section calls the failure handler, it is an imported global function, so
  not defined here and not nullable: its call is a branch to the symbol's definition, whichever
  object supplies it. -/
  fail : (∃ s ∈ p.sections, ∃ x ∈ s.items, isFailCall x = true) → FailImport p.symbols

/-! ## Recognising a store and a check

On the items before a point, in reverse (`r`, the most recent first). -/

/-- `r` (reversed items) starts with the code `c`, reversed. -/
def endsWith (r : List Item) (c : Code) : Bool :=
  decide ((r.take c.length).map dirOf = c.reverse.map some)

/-- The shift of a `movz`/`movk`. -/
def shiftOf {w : RegWidth} : MovShift w → Nat
  | .LSL0 => 0
  | .LSL16 => 16
  | .LSL32 => 32
  | .LSL48 => 48

/-- The value a `movz` and at most `k` `movk`s after it put in their register, read in reverse
from the last `movk`: each halfword at its shift, added up. -/
def movRev : Nat → List Item → Option Nat
  | k + 1, .kraken (.instr ⟨_, .MOVK _ (.int64 v) sh⟩) :: r =>
    (movRev k r).map (· + v.toBitVec.toNat * 2 ^ shiftOf sh)
  | _, .kraken (.instr ⟨_, .MOVZ _ (.int64 v) sh⟩) :: _ => some (v.toBitVec.toNat * 2 ^ shiftOf sh)
  | _, _ => none

/-- **The slot an access `m` names**, `r` the reversed items before the access: `[sp, #co]`, or
`[x16]` after `movz`/`movk x16, #co` (at most three `movk`s, as `movInto` emits) and
`add x16, sp, x16, uxtx` (`canaryAddrProg`). A candidate only: the caller compares the items with
the code of the slot it gives. -/
def slotCo (m : AddrExpr) (r : List Item) : Option Nat :=
  match m with
  | { base := .low .SP _, off := .imm { imm := .int64 v, index := none } } => some v.toBitVec.toNat
  | _ => match r with
    | _ :: r' => movRev 3 r'
    | [] => none

/-- A candidate slot `sl`, kept if it fits and `r` starts with `code sl`, reversed. -/
def matchAt (cand : Option CanarySlot) (code : CanarySlot → Code) (r : List Item) :
    Option CanarySlot :=
  match cand with
  | some sl => if sl.Fits ∧ endsWith r (code sl) = true then some sl else none
  | none => none

/-- The slot a `str` (`slotCo` of its address, `r` the reversed items before it) or a `stur`
(`x29 − 8`) names, if the item is one. A candidate only, as `slotCo`'s. -/
def strSlot : Item → List Item → Option CanarySlot
  | .kraken (.instr ⟨_, .STR _ m⟩), r => (slotCo m r).map .sp
  | .kraken (.instr ⟨_, .STUR _ _⟩), _ => some .fp
  | _, _ => none

/-- The slot an `ldr` from memory or an `ldur` names, if the item is one (as `strSlot`). -/
def ldrSlot : Item → List Item → Option CanarySlot
  | .kraken (.instr ⟨_, .LDR _ (.addr m)⟩), r => (slotCo m r).map .sp
  | .kraken (.instr ⟨_, .LDUR _ _⟩), _ => some .fp
  | _, _ => none

/-- **The slot whose canary store `r` (reversed) starts with**, if any: the store ends with
`str x17, m; mov x17, #0` (`stur x17, m` for `x29 − 8`). -/
def storeEnd (r : List Item) : Option CanarySlot :=
  matchAt (match r with
    | _ :: s :: r' => strSlot s r'
    | _ => none) canaryStoreProg r

/-- **The slot whose canary check `w` (reversed) starts with**, if any: the check ends with
`ok:` (a reserved label), after `b.eq ok` and `bl __stack_chk_fail`, and the comparison's
`ldr x17, m` (`ldur` for `x29 − 8`) is 6 instructions before them. -/
def checkEnd (w : List Item) : Option CanarySlot :=
  match w with
  | .kraken (.label ok) :: _ :: _ :: r' =>
    if isOkName ok then
      matchAt (match r'.drop 6 with
        | s :: r'' => ldrSlot s r''
        | [] => none) (canaryCheckProg · ok) w
    else none
  | _ => none

/-- **The exit before a return**, `r` the reversed items before it: after the epilogue items,
`.cfi_remember_state` for an early exit (`true`), then the check of the slot. -/
def retWindow (r : List Item) : Option (CanarySlot × Bool) :=
  match r.dropWhile epiItem with
  | .cfi .rememberState :: w => (checkEnd w).map (·, true)
  | w => (checkEnd w).map (·, false)

/-- **The end of the exit after a return**, `post` the items after it: after notes,
`.cfi_restore_state` for an early exit (`true`) or `.cfi_endproc` for the last (`false`). -/
def closeOf (post : List Item) : Option Bool :=
  match post.dropWhile noteItem with
  | .cfi .restoreState :: _ => some true
  | .cfi .endproc :: _ => some false
  | _ => none

/-! ## The procedure's state -/

/-- **Where the scan is**: outside a procedure (`out`); in one whose canary store has not
ended, `k` items after the first that is not a prologue item (`pre k`, `pre 0` while every item
since `.cfi_startproc` is one); after the procedure's canary store of `sl` (`stored sl`). -/
inductive PState
  | out
  | pre (k : Nat)
  | stored (sl : CanarySlot)

/-- The state at the `k`-th item after the prologue's items, `r` the reversed items up to it:
`stored sl` if they end with the store of `sl` and the store began right after the prologue's
items. -/
def afterBody (k : Nat) (r : List Item) : PState :=
  match storeEnd r with
  | some sl => if (storeItems sl).length = k then .stored sl else .pre k
  | none => .pre k

/-- One item of the procedure's state, `r` the reversed items up to it (it first). -/
def stepState (st : PState) (r : List Item) : PState :=
  match r with
  | .cfi .startproc :: _ => .pre 0
  | .cfi .endproc :: _ => .out
  | x :: _ => match st with
    | .out => .out
    | .pre 0 => if proItem x then .pre 0 else afterBody 1 r
    | .pre (k + 1) => afterBody (k + 2) r
    | .stored sl => .stored sl
  | [] => st

/-- **The state of the procedure the reversed items `r` end in.** -/
def pstate : List Item → PState
  | [] => .out
  | x :: r => stepState (pstate r) (x :: r)

/-- Why the return between the reversed items `r` and the items `post` is not guarded, `st`
the state after `r`. -/
def retIssue (r post : List Item) (st : PState) : Option String :=
  match retWindow r with
  | none =>
    some "a return without the stack protector's canary check right before it (the canary \
      compared with __stack_chk_guard, b.eq to a .Lssp_ok label after bl __stack_chk_fail, then \
      only the epilogue)"
  | some (sl, early) =>
    if closeOf post = some early then
      match st with
      | .stored sl' =>
        if sl' = sl then none
        else some s!"a canary check of the slot {sl.describe}, but the procedure's prologue \
          stores the guard into {sl'.describe}"
      | .pre _ =>
        some s!"a canary check of the slot {sl.describe} in a procedure whose prologue does not \
          end with the canary store"
      | .out => some "a return outside a procedure (no .cfi_startproc before it)"
    else if early then
      some "an early exit (.cfi_remember_state after its canary check) whose return is not \
        followed by .cfi_restore_state"
    else
      some "a return after a canary check that is neither an early exit (.cfi_remember_state \
        after the check, .cfi_restore_state after the return) nor the last (.cfi_endproc after \
        the return)"

/-! ## The check -/

/-- Why the item `x`, between the reversed items `rev` and the items `post`, is an unguarded
return, `st` the state after `rev`. -/
def itemRetIssue (x : Item) (rev post : List Item) (st : PState) : Option String :=
  match x with
  | .kraken (.instr i) => if isRet i then retIssue rev post st else none
  | _ => none

/-- The returns' issues of the `si`-th section entry, from the item at index `ii`: `rev` the
items before it, reversed, `st` the state after them, `acc` the issues so far, reversed. -/
def retScan (si : Nat) : List (Pos × String) → Nat → List Item → PState → List Item →
    List (Pos × String)
  | acc, _, _, _, [] => acc.reverse
  | acc, ii, rev, st, x :: xs =>
    let acc := match itemRetIssue x rev xs st with
      | some e => (Pos.item si ii, e) :: acc
      | none => acc
    retScan si acc (ii + 1) (x :: rev) (stepState st (x :: rev)) xs

/-- The item `it`, followed by `post`, names the reserved label `l` as its check does. -/
def refOk (l : Kraken.Label) (it : Item) (post : List Item) : Bool :=
  decide (dirOf it = some (beqOk l)) && match post with
    | a :: b :: _ => decide (dirOf a = some failCall) && decide (dirOf b = some (.label l))
    | _ => false

/-- A reserved label the item `it`, followed by `post`, names other than as its check does. -/
def itemRefIssue (it : Item) (post : List Item) : Option Kraken.Label :=
  (mentions it).find? fun l => isOkName l && !refOk l it post

/-- The references' issues of the `si`-th section entry, from the item at index `ii`. -/
def refScan (si : Nat) : List (Pos × String) → Nat → List Item → List (Pos × String)
  | acc, _, [] => acc.reverse
  | acc, ii, it :: post =>
    let acc := match itemRefIssue it post with
      | some l => (Pos.item si ii, s!"a reference to {l}, a stack protector check's skip label, \
          other than its check's b.eq (directly before bl __stack_chk_fail and {l}:)") :: acc
      | none => acc
    refScan si acc (ii + 1) post

/-- The issues of a section entry, the `si`-th: its returns' if it is code, and its
references'. -/
def sectionIssues (si : Nat) (s : Section) : List (Pos × String) :=
  (if s.name.isCode then retScan si [] 0 [] .out s.items else []) ++ refScan si [] 0 s.items

/-- The position of the first failure call of the section entries, from the `si`-th. -/
def firstFailCall : Nat → List Section → Option Pos
  | _, [] => none
  | si, s :: ss => match s.items.findIdx? isFailCall with
    | some ii => some (.item si ii)
    | none => firstFailCall (si + 1) ss

/-- The failure handler's issue: a failure call, and `__stack_chk_fail` not an imported global
function (reported at its symbol, or at the first call if it is not declared). -/
def failIssues (p : Program) : List (Pos × String) :=
  match firstFailCall 0 p.sections with
  | none => []
  | some pos =>
    match p.symbols.find? (·.name == stackChkFail) with
    | none => [(pos, "a call to __stack_chk_fail, the stack protector's failure handler, which \
        the symbol table does not declare: it must be an imported global function")]
    | some s =>
      if failImport s then []
      else [(.symbol (p.symbols.findIdx (·.name == stackChkFail)), "__stack_chk_fail, the stack \
        protector's failure handler, is not an imported global function: it must not be defined \
        in this object, weak or not a function, so that it is not nullable and its call is a \
        branch")]

/-- **The stack-protector check** (`ProtectorSpec`): the failure handler's issue and every section
entry's issues (`sectionIssues`). -/
def protectorIssues (p : Program) : List (Pos × String) :=
  failIssues p ++ p.sections.zipIdx.flatMap fun (s, si) => sectionIssues si s

/-! ## The check decides the specification

The recognisers first: `endsWith` is a prefix (`endsWith_iff`), `slotCo` decodes the slots
`Frame` emits (`slotCo_canary`, through `movRev_movInto`), so `storeEnd`, `checkEnd`, `retWindow`
and `closeOf` recognise exactly the reversed store, check, exit and exit's end
(`storeEnd_eq_some`, `checkEnd_eq_some`, `retWindow_eq_some`, `closeOf_eq_some`). Then the state
is the procedure's (`pstate_inv`): a store is recognised only where it begins at the first item
after the prologue's, and no store is a proper prefix of another (`storeItems_prefix`), so the
state is `stored co` exactly when the prologue stored `co` (`stored_iff`). So `retIssue` decides
`Guarded` (`retIssue_eq_none`, `guarded_iff`), and the scans decide the clauses
(`retScan_eq_nil`, `refScan_eq_nil`). -/

theorem dirOf_eq_some {it : Item} {d : Directive} : dirOf it = some d ↔ it = .kraken d := by
  cases it <;> simp [dirOf]

theorem take_map_dirOf_iff : ∀ (d : List Directive) (r : List Item),
    (r.take d.length).map dirOf = d.map some ↔ ∃ t, r = d.map (Item.kraken (A := aarch64)) ++ t
  | [], r => by simp
  | x :: d, [] => by simp
  | x :: d, y :: r => by
    simp only [List.length_cons, List.take_succ_cons, List.map_cons, List.cons.injEq,
      take_map_dirOf_iff d r, dirOf_eq_some, List.cons_append]
    constructor
    · rintro ⟨rfl, t, rfl⟩; exact ⟨t, rfl, rfl⟩
    · rintro ⟨t, h1, h2⟩; exact ⟨h1, t, h2⟩

theorem endsWith_iff {r : List Item} {c : Code} :
    endsWith r c = true ↔ ∃ t, r = (Emit.items c).reverse ++ t := by
  rw [endsWith, decide_eq_true_iff, ← List.length_reverse, take_map_dirOf_iff]
  simp [Emit.items, List.map_reverse]

theorem matchAt_eq_some {cand : Option CanarySlot} {code : CanarySlot → Code} {r : List Item}
    {sl : CanarySlot} :
    matchAt cand code r = some sl ↔ cand = some sl ∧ sl.Fits ∧ endsWith r (code sl) = true := by
  unfold matchAt
  cases cand with
  | none => simp
  | some c =>
    by_cases h : c.Fits ∧ endsWith r (code c) = true
    · simp only [h, and_self, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨rfl, h⟩
      · rintro ⟨rfl, -⟩; rfl
    · simp only [h, ↓reduceIte, reduceCtorEq, Option.some.injEq, false_iff, not_and]
      rintro rfl h1 h2; exact h ⟨h1, h2⟩

theorem shiftOf_movShift {s : Nat} (h : s ∈ [0, 16, 32, 48]) : shiftOf (movShift s) = s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem toNat_ofNat_half {v : Nat} (h : v < 2 ^ 16) : (Int64.ofNat v).toBitVec.toNat = v := by
  simp; omega

/-- A `movk x16` of `(v, s)`, as an item. -/
abbrev movkItem (q : Nat × Nat) : Item :=
  .kraken (Emit.ins (.MOVK (xz .X16) (.int64 (.ofNat q.1)) (movShift q.2)))

theorem movRev_run {v0 s0 : Nat} (hv0 : v0 < 2 ^ 16) (hs0 : s0 ∈ [0, 16, 32, 48]) (t : List Item) :
    ∀ (qs : List (Nat × Nat)) (k : Nat), qs.length ≤ k →
    (∀ q ∈ qs, q.1 < 2 ^ 16 ∧ q.2 ∈ [0, 16, 32, 48]) →
    movRev k (qs.map movkItem ++
        .kraken (Emit.ins (.MOVZ (xz .X16) (.int64 (.ofNat v0)) (movShift s0))) :: t) =
      some (v0 * 2 ^ s0 + (qs.map fun q => q.1 * 2 ^ q.2).sum)
  | [], k, _, _ => by
    cases k <;>
    simp only [List.map_nil, List.nil_append, Emit.ins, movRev, List.sum_nil, Nat.add_zero] <;>
    rw [toNat_ofNat_half hv0, shiftOf_movShift hs0]
  | q :: qs, k + 1, hk, h => by
    have hq := h q List.mem_cons_self
    have ih := movRev_run hv0 hs0 t qs k (by simp at hk; omega)
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.cons_append, movkItem, Emit.ins, movRev] at ih ⊢
    rw [ih]
    simp only [Option.map_some, List.sum_cons, toNat_ofNat_half hq.1,
      shiftOf_movShift hq.2, Option.some.injEq]
    omega
  | _ :: _, 0, hk, _ => by simp at hk

theorem movValue_eq_sum : ∀ ps : List (Nat × Nat),
    Adjust.movValue ps = (ps.map fun q => q.1 * 2 ^ q.2).sum
  | [] => rfl
  | p :: ps => by simp [Adjust.movValue, ← movValue_eq_sum ps]

theorem movPart_ok (n s : Nat) (hs : s ∈ [0, 16, 32, 48]) :
    ∀ q ∈ Adjust.movPart n s, q.1 < 2 ^ 16 ∧ q.2 ∈ [0, 16, 32, 48] := by
  unfold Adjust.movPart
  split
  · simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q rfl
    exact ⟨Nat.mod_lt _ (by decide), by simpa using hs⟩

theorem movPart_length (n s : Nat) : (Adjust.movPart n s).length ≤ 1 := by
  unfold Adjust.movPart
  split <;> simp

theorem movRev_movInto {co : Nat} (h : co < 2 ^ 64) (t : List Item) :
    movRev 3 ((Emit.items (movInto .X16 co)).reverse ++ t) = some co := by
  have hrest : ∀ q ∈ Adjust.movPart co 16 ++ Adjust.movPart co 32 ++ Adjust.movPart co 48,
      q.1 < 2 ^ 16 ∧ q.2 ∈ [0, 16, 32, 48] := by
    intro q hq
    simp only [List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · exact movPart_ok co 16 (by decide) q hq
    · exact movPart_ok co 32 (by decide) q hq
    · exact movPart_ok co 48 (by decide) q hq
  have hlen : (Adjust.movPart co 16 ++ Adjust.movPart co 32 ++ Adjust.movPart co 48).reverse.length
      ≤ 3 := by
    have := movPart_length co 16
    have := movPart_length co 32
    have := movPart_length co 48
    simp only [List.length_reverse, List.length_append]
    omega
  have e := movRev_run (v0 := co % 2 ^ 16) (s0 := 0) (Nat.mod_lt _ (by decide)) (by decide) t
    (Adjust.movPart co 16 ++ Adjust.movPart co 32 ++ Adjust.movPart co 48).reverse 3 hlen
    (fun q hq => hrest q (List.mem_reverse.mp hq))
  have hv := Adjust.movValue_movParts h
  rw [movValue_eq_sum] at hv
  simp only [Adjust.movParts, List.map_cons, List.sum_cons] at hv
  simp only [movInto, Adjust.movParts, Emit.items, List.map_cons, List.reverse_cons,
    List.append_assoc, List.singleton_append, List.map_map]
  simp only [List.map_reverse, List.sum_reverse, List.append_assoc] at e hv
  rw [hv] at e
  exact e

theorem toNat_ofInt_small {k : Nat} (h : k ≤ scaledMax) : (Int64.ofInt k).toBitVec.toNat = k := by
  simp [Int64.toBitVec_ofInt]
  simp [scaledMax] at h
  omega

theorem slotCo_canary {co : Nat} (h : co < 2 ^ 64) (t : List Item) :
    slotCo (canaryMem co) ((Emit.items (canaryAddrProg co)).reverse ++ t) = some co := by
  unfold canaryMem canaryAddrProg
  by_cases hs : co ≤ scaledMax
  · simp only [hs, ↓reduceIte, spAddr, spReg, slotCo]
    rw [toNat_ofInt_small hs]
  · simp only [hs, ↓reduceIte, Emit.items, List.map_append, List.reverse_append, List.map_cons,
      List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      slotCo, xs]
    have := movRev_movInto h t
    simp only [Emit.items] at this
    exact this

/-- `strSlot` decodes the store of every slot that fits, after its address code. -/
theorem strSlot_canary {sl : CanarySlot} (h : sl.Fits) (t : List Item) :
    strSlot (.kraken (canaryStr sl)) ((Emit.items (slotAddrProg sl)).reverse ++ t) = some sl := by
  cases sl with
  | sp co =>
    simp only [canaryStr, slotAddrProg, Emit.ins, strSlot]
    rw [slotCo_canary h]; rfl
  | fp => rfl

/-- `ldrSlot` decodes the load of every slot that fits, after its address code. -/
theorem ldrSlot_canary {sl : CanarySlot} (h : sl.Fits) (t : List Item) :
    ldrSlot (.kraken (canaryLdr sl)) ((Emit.items (slotAddrProg sl)).reverse ++ t) = some sl := by
  cases sl with
  | sp co =>
    simp only [canaryLdr, slotAddrProg, Emit.ins, ldrSlot]
    rw [slotCo_canary h]; rfl
  | fp => rfl

theorem storeItems_rev (sl : CanarySlot) : (storeItems sl).reverse =
    [.kraken (movZero .X17), .kraken (canaryStr sl)] ++
      (Emit.items (slotAddrProg sl)).reverse ++
      (Emit.items (guardAddrProg ++ [Emit.ldr .X17 .X16 (.int64 0)])).reverse := by
  simp [storeItems, canaryStoreProg, Emit.items, List.reverse_append]

theorem storeEnd_eq_some {r : List Item} {sl : CanarySlot} :
    storeEnd r = some sl ↔ sl.Fits ∧ ∃ t, r = (storeItems sl).reverse ++ t := by
  constructor
  · intro h
    obtain ⟨-, h1, h2⟩ := matchAt_eq_some.mp h
    exact ⟨h1, endsWith_iff.mp h2⟩
  · rintro ⟨h1, t, rfl⟩
    refine matchAt_eq_some.mpr ⟨?_, h1, endsWith_iff.mpr ⟨t, rfl⟩⟩
    rw [storeItems_rev]
    simp only [List.cons_append, List.append_assoc]
    exact strSlot_canary h1 _

theorem checkItems_rev (sl : CanarySlot) (ok : Kraken.Label) : (checkItems sl ok).reverse =
    [.kraken (.label ok), .kraken failCall, .kraken (beqOk ok), .kraken (movZero .X17),
      .kraken (movZero .X16),
      .kraken (Emit.ins (.SUBS_s (.low .XZR .W64) (xz .X17) ⟨xz .X16, 0, .LSL⟩)),
      .kraken (Emit.ldr .X16 .X16 (.int64 0))] ++ (Emit.items guardAddrProg).reverse ++
      [.kraken (canaryLdr sl)] ++
      (Emit.items (slotAddrProg sl)).reverse := by
  simp [checkItems, canaryCheckProg, canaryCmpProg, Emit.items, List.reverse_append]

theorem checkEnd_eq_some {w : List Item} {sl : CanarySlot} :
    checkEnd w = some sl ↔
      sl.Fits ∧ ∃ ok t, w = (checkItems sl ok).reverse ++ t ∧ isOkName ok = true := by
  constructor
  · intro h
    unfold checkEnd at h
    split at h
    · rename_i ok _ _ r'
      by_cases hok : isOkName ok = true
      · simp only [hok, ↓reduceIte] at h
        obtain ⟨-, h1, h2⟩ := matchAt_eq_some.mp h
        obtain ⟨t, ht⟩ := endsWith_iff.mp h2
        exact ⟨h1, ok, t, ht, hok⟩
      · simp [hok] at h
    · cases h
  · rintro ⟨h1, ok, t, rfl, hok⟩
    rw [checkItems_rev]
    simp only [List.cons_append, List.append_assoc, checkEnd, hok,
      ↓reduceIte]
    refine matchAt_eq_some.mpr ⟨?_, h1, endsWith_iff.mpr ⟨t, ?_⟩⟩
    · simp only [guardAddrProg, Emit.gotLoad, Emit.items, List.map_cons, List.map_nil,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.singleton_append, List.drop_succ_cons, List.drop_zero, List.append_assoc]
      exact ldrSlot_canary h1 _
    · have := checkItems_rev sl ok
      simp only [checkItems] at this
      rw [this]; simp

theorem dropWhile_append_of_neg {p : Item → Bool} {y : Item} (hy : p y = false) :
    ∀ (E t : List Item), (∀ x ∈ E, p x = true) → (E ++ y :: t).dropWhile p = y :: t
  | [], t, _ => by simp [hy]
  | x :: E, t, h => by
    rw [List.cons_append, List.dropWhile_cons, h x List.mem_cons_self]
    exact dropWhile_append_of_neg hy E t fun z hz => h z (List.mem_cons_of_mem _ hz)

theorem mem_takeWhile {p : Item → Bool} {x : Item} :
    ∀ {l : List Item}, x ∈ l.takeWhile p → p x = true
  | [], h => by simp at h
  | y :: l, h => by
    rw [List.takeWhile_cons] at h
    cases hy : p y
    · simp [hy] at h
    · simp only [hy, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | h
      · exact hy
      · exact mem_takeWhile h

theorem exitOpen_reverse (early : Bool) : (exitOpen early).reverse = exitOpen early := by
  cases early <;> rfl

theorem retWindow_eq_some {r : List Item} {sl : CanarySlot} {early : Bool} :
    retWindow r = some (sl, early) ↔ sl.Fits ∧ ∃ ok E t,
      r = E ++ exitOpen early ++ (checkItems sl ok).reverse ++ t ∧ isOkName ok = true ∧
        ∀ x ∈ E, epiItem x = true := by
  have hsplit := (List.takeWhile_append_dropWhile (p := epiItem) (l := r)).symm
  constructor
  · intro h
    unfold retWindow at h
    split at h
    · rename_i w hw
      obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      obtain ⟨h1, ok, t, ht, hok⟩ := checkEnd_eq_some.mp hc
      refine ⟨h1, ok, r.takeWhile epiItem, t, hsplit.trans ?_, hok, fun x hx => mem_takeWhile hx⟩
      rw [hw, ht]
      simp [exitOpen]
    · rename_i w _
      obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      obtain ⟨h1, ok, t, ht, hok⟩ := checkEnd_eq_some.mp hc
      refine ⟨h1, ok, r.takeWhile epiItem, t, hsplit.trans ?_, hok, fun x hx => mem_takeWhile hx⟩
      rw [ht]
      simp [exitOpen]
  · rintro ⟨h1, ok, E, t, rfl, hok, hE⟩
    have hc : checkEnd ((checkItems sl ok).reverse ++ t) = some sl :=
      checkEnd_eq_some.mpr ⟨h1, ok, t, rfl, hok⟩
    unfold retWindow
    cases early
    · have : (E ++ exitOpen false ++ (checkItems sl ok).reverse ++ t).dropWhile epiItem =
          (checkItems sl ok).reverse ++ t := by
        rw [checkItems_rev]
        simp only [exitOpen, List.append_nil, List.append_assoc, List.cons_append]
        exact dropWhile_append_of_neg rfl E _ hE
      rw [this]
      rw [checkItems_rev] at hc ⊢
      simp only [List.cons_append, List.append_assoc, List.nil_append] at hc ⊢
      simp [hc]
    · have : (E ++ exitOpen true ++ (checkItems sl ok).reverse ++ t).dropWhile epiItem =
          .cfi .rememberState :: ((checkItems sl ok).reverse ++ t) := by
        simp only [exitOpen, List.append_assoc, List.cons_append, List.nil_append]
        exact dropWhile_append_of_neg rfl E _ hE
      rw [this]
      simp [hc]

theorem exitClose_note (early : Bool) : noteItem (exitClose early) = false := by
  cases early <;> rfl

theorem closeOf_eq_some {post : List Item} {early : Bool} :
    closeOf post = some early ↔ ∃ R post', post = R ++ exitClose early :: post' ∧
      ∀ x ∈ R, noteItem x = true := by
  have hsplit := (List.takeWhile_append_dropWhile (p := noteItem) (l := post)).symm
  constructor
  · intro h
    unfold closeOf at h
    split at h
    · rename_i post' hw
      cases h
      exact ⟨post.takeWhile noteItem, post', hsplit.trans (by rw [hw]; rfl),
        fun x hx => mem_takeWhile hx⟩
    · rename_i post' hw
      cases h
      exact ⟨post.takeWhile noteItem, post', hsplit.trans (by rw [hw]; rfl),
        fun x hx => mem_takeWhile hx⟩
    · cases h
  · rintro ⟨R, post', rfl, hR⟩
    unfold closeOf
    rw [dropWhile_append_of_neg (exitClose_note early) R post' hR]
    cases early <;> rfl

/-! ## The procedure's state, characterised -/

/-- The reversed items `r` end inside a procedure. -/
def InProcR (r : List Item) : Prop :=
  ∃ b a, r = b ++ .cfi .startproc :: a ∧ ∀ x ∈ b, procItem x = false

/-- `StoredIn`, on the reversed items. -/
def StoredInR (r : List Item) (sl : CanarySlot) : Prop :=
  sl.Fits ∧ ∃ c b a, r = c ++ (storeItems sl).reverse ++ b ++ .cfi .startproc :: a ∧
    (∀ x ∈ b, proItem x = true) ∧ ∀ x ∈ c, procItem x = false

theorem inProcR_cons {x : Item} {r : List Item} (hx : procItem x = false) :
    InProcR (x :: r) ↔ InProcR r := by
  constructor
  · rintro ⟨b, a, h, hb⟩
    cases b with
    | nil => cases h; cases hx
    | cons y b =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact ⟨b, a, h.2, fun z hz => hb z (List.mem_cons_of_mem _ hz)⟩
  · rintro ⟨b, a, rfl, hb⟩
    refine ⟨x :: b, a, rfl, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · exact hb z hz

theorem not_inProcR_endproc (r : List Item) : ¬ InProcR (.cfi .endproc :: r) := by
  rintro ⟨b, a, h, hb⟩
  cases b with
  | nil => cases h
  | cons y b =>
    simp only [List.cons_append, List.cons.injEq] at h
    have := hb y List.mem_cons_self
    rw [← h.1] at this; cases this

theorem proItem_procItem {x : Item} (h : proItem x = true) : procItem x = false := by
  cases x with
  | cfi c => cases c <;> first | rfl | cases h
  | _ => rfl

theorem storeItems_noProc (sl : CanarySlot) : ∀ y ∈ storeItems sl, procItem y = false := by
  intro y hy
  simp only [storeItems, Emit.items, List.mem_map] at hy
  obtain ⟨_, _, rfl⟩ := hy
  rfl

/-- The store's first item, `adrp x16, :got:__stack_chk_guard`. -/
abbrev adrpItem : Item := .kraken (Emit.adrp .X16 (.got_entry .got stackChkGuard))

theorem storeItems_cons (sl : CanarySlot) : ∃ S, storeItems sl = adrpItem :: S := ⟨_, rfl⟩

/-- The store's first item is not a prologue item. -/
theorem adrp_not_pro : proItem adrpItem = false := rfl

theorem storeItems_rev_ne_nil (sl : CanarySlot) : (storeItems sl).reverse ≠ [] := by
  rw [storeItems_rev]; simp

/-- The store's items before its last, `mov x17, #0`, are not it. -/
theorem storeItems_init (sl : CanarySlot) : ∃ I, storeItems sl = I ++ [.kraken (movZero .X17)] ∧
    .kraken (movZero .X17) ∉ I := by
  refine ⟨Emit.items (guardAddrProg ++ [Emit.ldr .X17 .X16 (.int64 0)] ++ slotAddrProg sl ++
    [canaryStr sl]), by simp [storeItems, canaryStoreProg, Emit.items], ?_⟩
  intro h
  simp only [Emit.items, List.map_append, List.mem_append, List.mem_map] at h
  rcases h with ((⟨d, hd, he⟩ | ⟨d, hd, he⟩) | ⟨d, hd, he⟩) | ⟨d, hd, he⟩
  · simp [guardAddrProg, Emit.gotLoad, Emit.adrp, Emit.ldr] at hd
    rcases hd with rfl | rfl <;> simp [movZero, Emit.ins, xz] at he
  · simp at hd; subst hd; simp [movZero, Emit.ins, Emit.ldr] at he
  · cases sl with
    | fp => cases hd
    | sp co =>
    simp only [slotAddrProg] at hd
    unfold canaryAddrProg at hd
    split at hd
    · cases hd
    · rcases List.mem_append.mp hd with hd | hd
      · unfold movInto at hd
        split at hd
        · cases hd
        · simp only [List.mem_cons, List.mem_map] at hd
          rcases hd with rfl | ⟨_, -, rfl⟩ <;> simp [movZero, Emit.ins, xz] at he
      · simp at hd; subst hd; simp [movZero, Emit.ins, xz] at he
  · simp at hd; subst hd; cases sl <;> simp [canaryStr, movZero, Emit.ins, xz] at he

/-- **No canary store is a proper prefix of another.** -/
theorem storeItems_prefix {sl sl' : CanarySlot} {u : List Item}
    (h : storeItems sl = storeItems sl' ++ u) : u = [] := by
  obtain ⟨I, hI, hn⟩ := storeItems_init sl
  obtain ⟨I', hI', -⟩ := storeItems_init sl'
  rcases List.eq_nil_or_concat u with rfl | ⟨u', y, rfl⟩
  · rfl
  · exfalso
    rw [hI, hI', List.concat_eq_append, ← List.append_assoc] at h
    have h' := List.append_inj' h rfl
    apply hn
    rw [h'.1]
    simp

theorem storeEnd_unique {sl sl' : CanarySlot}
    (h : (storeItems sl).reverse = (storeItems sl').reverse) (h1 : sl.Fits) (h2 : sl'.Fits) :
    sl = sl' := by
  have e1 : storeEnd ((storeItems sl).reverse ++ []) = some sl := storeEnd_eq_some.mpr ⟨h1, _, rfl⟩
  have e2 : storeEnd ((storeItems sl').reverse ++ []) = some sl' :=
    storeEnd_eq_some.mpr ⟨h2, _, rfl⟩
  rw [h] at e1
  rw [e1] at e2
  exact Option.some.inj e2

/-- The last `.cfi_startproc` of a list is unique. -/
theorem startproc_unique {X X' a a' : List Item} (hX : ∀ x ∈ X, procItem x = false)
    (hX' : ∀ x ∈ X', procItem x = false)
    (h : X ++ .cfi .startproc :: a = X' ++ .cfi .startproc :: a') : X = X' := by
  rcases List.append_eq_append_iff.mp h with ⟨d, rfl, hd⟩ | ⟨d, rfl, hd⟩
  · cases d with
    | nil => simp
    | cons y d =>
      simp only [List.cons_append, List.cons.injEq] at hd
      have := hX' y (by simp [← hd.1])
      rw [← hd.1] at this; cases this
  · cases d with
    | nil => simp
    | cons y d =>
      simp only [List.cons_append, List.cons.injEq] at hd
      have := hX y (by simp [← hd.1])
      rw [← hd.1] at this; cases this

/-- The prologue part before a procedure's first other item is unique. -/
theorem pro_unique {x1 b1 x2 b2 : List Item} (h : x1 ++ b1 = x2 ++ b2)
    (hb1 : ∀ y ∈ b1, proItem y = true) (hb2 : ∀ y ∈ b2, proItem y = true)
    (hx1 : ∀ m n, x1 = m ++ [n] → proItem n = false)
    (hx2 : ∀ m n, x2 = m ++ [n] → proItem n = false) : x1 = x2 := by
  rcases List.append_eq_append_iff.mp h with ⟨d, rfl, hd⟩ | ⟨d, rfl, hd⟩
  · rcases List.eq_nil_or_concat d with rfl | ⟨d', n, rfl⟩
    · simp
    · have h1 := hx2 (x1 ++ d') n (by simp)
      have h2 := hb1 n (by rw [hd]; simp)
      rw [h1] at h2; cases h2
  · rcases List.eq_nil_or_concat d with rfl | ⟨d', n, rfl⟩
    · simp
    · have h1 := hx1 (x2 ++ d') n (by simp)
      have h2 := hb2 n (by rw [hd]; simp)
      rw [h1] at h2; cases h2

/-- What the state says of the reversed items. -/
def Inv (r : List Item) : PState → Prop
  | .out => ¬ InProcR r
  | .pre k => ∃ m b a, r = m ++ b ++ .cfi .startproc :: a ∧ m.length = k ∧
      (∀ x ∈ m, procItem x = false) ∧ (∀ x ∈ b, proItem x = true) ∧
      (∀ m' n, m = m' ++ [n] → proItem n = false) ∧
      ∀ sl t, sl.Fits → m ≠ t ++ (storeItems sl).reverse
  | .stored sl => StoredInR r sl

theorem afterBody_inv {x : Item} {r m b a : List Item} {k : Nat}
    (hr : x :: r = (x :: m) ++ b ++ .cfi .startproc :: a) (hk : (x :: m).length = k)
    (hm : ∀ y ∈ x :: m, procItem y = false) (hb : ∀ y ∈ b, proItem y = true)
    (hl : ∀ m' n, x :: m = m' ++ [n] → proItem n = false)
    (hs : ∀ sl t, sl.Fits → m ≠ t ++ (storeItems sl).reverse) :
    Inv (x :: r) (afterBody k (x :: r)) := by
  unfold afterBody
  have hpre : Inv (x :: r) (.pre k) ∨
      ∃ sl, sl.Fits ∧ x :: m = (storeItems sl).reverse := by
    by_cases hc : ∃ sl, sl.Fits ∧ x :: m = (storeItems sl).reverse
    · exact .inr hc
    · refine .inl ⟨x :: m, b, a, hr, hk, hm, hb, hl, fun sl t h64 he => ?_⟩
      cases t with
      | nil => exact hc ⟨sl, h64, by simpa using he⟩
      | cons y t =>
        simp only [List.cons_append, List.cons.injEq] at he
        exact hs sl t h64 he.2
  cases he : storeEnd (x :: r) with
  | none =>
    rcases hpre with h | ⟨sl, h64, hc⟩
    · exact h
    · exfalso
      have := (storeEnd_eq_some (r := x :: r)).mpr
        ⟨h64, b ++ .cfi .startproc :: a, by rw [hr, hc]; simp⟩
      rw [he] at this; cases this
  | some sl =>
    obtain ⟨h64, t, ht⟩ := storeEnd_eq_some.mp he
    by_cases hl' : (storeItems sl).length = k
    · simp only [hl', ↓reduceIte]
      have : x :: m = (storeItems sl).reverse := by
        rw [hr, List.append_assoc] at ht
        exact (List.append_inj ht (by simp [hk, hl'])).1
      exact ⟨h64, [], b, a, by rw [hr, this]; simp, hb, by simp⟩
    · simp only [hl', ↓reduceIte]
      rcases hpre with h | ⟨sl', h64', hc⟩
      · exact h
      · exfalso
        have e : storeEnd (x :: r) = some sl' :=
          (storeEnd_eq_some (r := x :: r)).mpr
            ⟨h64', b ++ .cfi .startproc :: a, by rw [hr, hc]; simp⟩
        rw [he] at e
        cases e
        apply hl'
        rw [← hk, hc, List.length_reverse]

theorem stepState_cons {x : Item} {r : List Item} (st : PState) (hx : procItem x = false) :
    stepState st (x :: r) = match st with
      | .out => .out
      | .pre 0 => if proItem x then .pre 0 else afterBody 1 (x :: r)
      | .pre (k + 1) => afterBody (k + 2) (x :: r)
      | .stored sl => .stored sl := by
  cases x with
  | cfi c => cases c <;> first | rfl | cases hx
  | _ => rfl

/-- **The state is the procedure's.** -/
theorem pstate_inv : ∀ r : List Item, Inv r (pstate r)
  | [] => by
    show ¬ InProcR []
    rintro ⟨b, a, h, -⟩
    cases b <;> cases h
  | x :: r => by
    have ih := pstate_inv r
    by_cases hsp : x = .cfi .startproc
    · subst hsp
      exact ⟨[], [], r, rfl, rfl, nofun, nofun, fun m n h => by simp at h,
        fun sl t _ h => storeItems_rev_ne_nil sl (List.append_eq_nil_iff.mp h.symm).2⟩
    by_cases hep : x = .cfi .endproc
    · subst hep
      exact not_inProcR_endproc r
    have hx : procItem x = false := by
      cases x with
      | cfi c => cases c <;> first | rfl | simp_all
      | _ => rfl
    have hst : pstate (x :: r) = stepState (pstate r) (x :: r) := rfl
    rw [hst, stepState_cons _ hx]
    revert ih
    cases pstate r with
    | out =>
      intro ih
      exact fun h => ih ((inProcR_cons hx).mp h)
    | stored sl =>
      rintro ⟨h64, c, b, a, rfl, hb, hc⟩
      refine ⟨h64, x :: c, b, a, rfl, hb, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hc y hy
    | pre k =>
      rintro ⟨m, b, a, rfl, hk, hm, hb, hl, hs⟩
      have hm' : ∀ y ∈ x :: m, procItem y = false := fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact hm y hy
      cases k with
      | zero =>
        have hm0 : m = [] := List.eq_nil_of_length_eq_zero hk
        subst hm0
        dsimp only
        cases hpx : proItem x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine afterBody_inv (m := []) (b := b) (a := a) rfl rfl hm' hb ?_
            (fun sl t _ h => storeItems_rev_ne_nil sl (List.append_eq_nil_iff.mp h.symm).2)
          intro m' n h
          rcases List.eq_nil_or_concat m' with rfl | ⟨m'', y, rfl⟩
          · simp only [List.nil_append, List.cons.injEq] at h
            rw [← h.1]; exact hpx
          · have := congrArg List.length h; simp at this
        · simp only [↓reduceIte]
          refine ⟨[], x :: b, a, by simp, rfl, nofun, fun y hy => ?_, fun m n h => by simp at h,
            fun sl t _ h => storeItems_rev_ne_nil sl (List.append_eq_nil_iff.mp h.symm).2⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hpx
          · exact hb y hy
      | succ k =>
        dsimp only
        refine afterBody_inv (m := m) (b := b) (a := a) (by simp) (by simp [hk]) hm' hb ?_ hs
        intro m' n h
        rcases List.eq_nil_or_concat m' with rfl | ⟨m'', y, rfl⟩
        · simp only [List.nil_append, List.cons.injEq] at h
          rw [h.2] at hk; simp at hk
        · cases m'' with
          | nil =>
            simp only [List.nil_append, List.concat_eq_append, List.cons_append,
              List.cons.injEq] at h
            exact hl [] n (by simp [h.2])
          | cons z m'' =>
            simp only [List.concat_eq_append, List.cons_append, List.cons.injEq] at h
            exact hl (m'' ++ [y]) n (by rw [h.2])

theorem storeTail {c : List Item} {sl : CanarySlot} :
    ∀ m n, c ++ (storeItems sl).reverse = m ++ [n] → proItem n = false := by
  intro m n h
  obtain ⟨S, hS⟩ := storeItems_cons sl
  rw [hS, List.reverse_cons, ← List.append_assoc] at h
  have := (List.append_inj' h rfl).2
  simp only [List.cons.injEq, and_true] at this
  rw [← this]; exact adrp_not_pro

/-- **The state is `stored sl` exactly when the prologue stored `sl`.** -/
theorem stored_iff {r : List Item} {sl : CanarySlot} : pstate r = .stored sl ↔ StoredInR r sl := by
  have hi := pstate_inv r
  constructor
  · intro h; rw [h] at hi; exact hi
  · intro hS
    obtain ⟨h64, c, b, a, hr, hb, hc⟩ := hS
    have hX : ∀ x ∈ c ++ (storeItems sl).reverse ++ b, procItem x = false := by
      intro x hx
      simp only [List.mem_append, List.mem_reverse] at hx
      rcases hx with (hx | hx) | hx
      · exact hc x hx
      · exact storeItems_noProc sl x hx
      · exact proItem_procItem (hb x hx)
    revert hi
    cases pstate r with
    | out =>
      intro hi
      exact absurd ⟨_, a, by rw [hr], hX⟩ hi
    | pre k =>
      rintro ⟨m, b', a', hr', -, hm, hb', hl, hs⟩
      exfalso
      have hX' : ∀ x ∈ m ++ b', procItem x = false := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hm x hx
        · exact proItem_procItem (hb' x hx)
      have e1 := startproc_unique hX hX' (by rw [← hr, hr'])
      have e2 := pro_unique e1 hb hb' storeTail hl
      exact hs sl c h64 e2.symm
    | stored sl' =>
      rintro ⟨h64', c', b', a', hr', hb', hc'⟩
      have hX' : ∀ x ∈ c' ++ (storeItems sl').reverse ++ b', procItem x = false := by
        intro x hx
        simp only [List.mem_append, List.mem_reverse] at hx
        rcases hx with (hx | hx) | hx
        · exact hc' x hx
        · exact storeItems_noProc sl' x hx
        · exact proItem_procItem (hb' x hx)
      have e1 := startproc_unique hX hX' (by rw [← hr, hr'])
      have e2 := pro_unique e1 hb hb' storeTail storeTail
      have key : (storeItems sl).reverse = (storeItems sl').reverse := by
        rcases List.append_eq_append_iff.mp e2 with ⟨d, rfl, hd⟩ | ⟨d, rfl, hd⟩
        · have := congrArg List.reverse hd
          simp only [List.reverse_append, List.reverse_reverse] at this
          rw [List.reverse_eq_nil_iff.mp (storeItems_prefix this)] at hd
          simpa using hd
        · have := congrArg List.reverse hd
          simp only [List.reverse_append, List.reverse_reverse] at this
          rw [List.reverse_eq_nil_iff.mp (storeItems_prefix this)] at hd
          simpa using hd.symm
      rw [storeEnd_unique key h64 h64']

/-- `Window`, on the reversed items before the return. -/
def WindowR (r post : List Item) (sl : CanarySlot) : Prop :=
  ∃ ok early E t, r = E ++ exitOpen early ++ (checkItems sl ok).reverse ++ t ∧
    isOkName ok = true ∧ (∀ x ∈ E, epiItem x = true) ∧
    ∃ R post', post = R ++ exitClose early :: post' ∧ ∀ x ∈ R, noteItem x = true

/-- `Guarded`, on the reversed items before the return. -/
def GuardedR (r post : List Item) : Prop := ∃ sl, WindowR r post sl ∧ StoredInR r sl

theorem retIssue_eq_none {r post : List Item} :
    retIssue r post (pstate r) = none ↔ GuardedR r post := by
  constructor
  · intro h
    unfold retIssue at h
    split at h
    · cases h
    · rename_i sl early hw
      by_cases hc : closeOf post = some early
      · simp only [hc, ↓reduceIte] at h
        split at h
        · rename_i sl' hs
          by_cases he : sl' = sl
          · subst he
            obtain ⟨-, ok, E, t, ht, hok, hE⟩ := retWindow_eq_some.mp hw
            obtain ⟨R, post', hp, hR⟩ := closeOf_eq_some.mp hc
            exact ⟨sl', ⟨ok, early, E, t, ht, hok, hE, R, post', hp, hR⟩, stored_iff.mp hs⟩
          · simp [he] at h
        · cases h
        · cases h
      · simp only [hc, ↓reduceIte] at h
        split at h <;> cases h
  · rintro ⟨sl, ⟨ok, early, E, t, ht, hok, hE, R, post', hp, hR⟩, hS⟩
    have hw : retWindow r = some (sl, early) := retWindow_eq_some.mpr ⟨hS.1, ok, E, t, ht, hok, hE⟩
    have hc : closeOf post = some early := closeOf_eq_some.mpr ⟨R, post', hp, hR⟩
    simp [retIssue, hw, hc, stored_iff.mpr hS]

theorem window_iff {pre post : List Item} {sl : CanarySlot} :
    Window pre post sl ↔ WindowR pre.reverse post sl := by
  constructor
  · rintro ⟨q, ok, early, E, rfl, hok, hE, hp⟩
    refine ⟨ok, early, E.reverse, q.reverse, ?_, hok, fun x hx => hE x (List.mem_reverse.mp hx), hp⟩
    simp [checkItems, exitOpen_reverse]
  · rintro ⟨ok, early, E, t, ht, hok, hE, hp⟩
    have ht' := congrArg List.reverse ht
    simp only [List.reverse_reverse, List.reverse_append, exitOpen_reverse,
      List.append_assoc] at ht'
    exact ⟨t.reverse, ok, early, E.reverse, by simp [ht', checkItems], hok,
      fun x hx => hE x (List.mem_reverse.mp hx), hp⟩

theorem storedIn_iff {pre : List Item} {sl : CanarySlot} :
    StoredIn pre sl ↔ StoredInR pre.reverse sl := by
  constructor
  · rintro ⟨h64, a, b, c, rfl, hb, hc⟩
    exact ⟨h64, c.reverse, b.reverse, a.reverse, by simp,
      fun x hx => hb x (List.mem_reverse.mp hx), fun x hx => hc x (List.mem_reverse.mp hx)⟩
  · rintro ⟨h64, c, b, a, h, hb, hc⟩
    have h' := congrArg List.reverse h
    simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons,
      List.append_assoc] at h'
    exact ⟨h64, a.reverse, b.reverse, c.reverse, by simp [h'],
      fun x hx => hb x (List.mem_reverse.mp hx), fun x hx => hc x (List.mem_reverse.mp hx)⟩

theorem guarded_iff (pre post : List Item) : Guarded pre post ↔ GuardedR pre.reverse post := by
  unfold Guarded GuardedR
  simp only [window_iff, storedIn_iff]

/-! ### The scans -/

theorem split_cons {x y : Item} {xs pre post : List Item} :
    x :: xs = pre ++ y :: post ↔ (pre = [] ∧ x = y ∧ xs = post) ∨
      ∃ pre', pre = x :: pre' ∧ xs = pre' ++ y :: post := by
  cases pre with
  | nil => simp [eq_comm]
  | cons z pre =>
    simp only [List.cons_append, List.cons.injEq, reduceCtorEq, false_and, false_or]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨pre, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨pre', ⟨rfl, rfl⟩, h⟩; exact ⟨rfl, h⟩

theorem itemRetIssue_eq_none {x : Item} {rev post : List Item} :
    itemRetIssue x rev post (pstate rev) = none ↔
      ∀ i, x = .kraken (.instr i) → isRet i = true → GuardedR rev post := by
  unfold itemRetIssue
  split
  · rename_i i
    cases hr : isRet i
    · simp [hr]
    · simp [hr, retIssue_eq_none]
  · rename_i h
    simp only [true_iff]
    rintro i rfl
    exact absurd rfl (h i)

theorem retScan_eq_nil (si : Nat) : ∀ (xs : List Item) (acc : List (Pos × String)) (ii : Nat)
    (rev : List Item), retScan si acc ii rev (pstate rev) xs = [] ↔ acc = [] ∧
      ∀ pre i post, xs = pre ++ .kraken (.instr i) :: post → isRet i = true →
        GuardedR (pre.reverse ++ rev) post
  | [], acc, ii, rev => by simp [retScan]
  | x :: xs, acc, ii, rev => by
    have e : pstate (x :: rev) = stepState (pstate rev) (x :: rev) := rfl
    simp only [retScan, ← e]
    rw [retScan_eq_nil si xs]
    have hacc : (match itemRetIssue x rev xs (pstate rev) with
        | some e => (Pos.item si ii, e) :: acc
        | none => acc) = [] ↔ acc = [] ∧ itemRetIssue x rev xs (pstate rev) = none := by
      cases itemRetIssue x rev xs (pstate rev) <;> simp
    rw [hacc, itemRetIssue_eq_none, and_assoc]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨h0, h1⟩ pre i post hs hr
      rcases split_cons.mp hs with ⟨rfl, rfl, rfl⟩ | ⟨pre', rfl, rfl⟩
      · simpa using h0 i rfl hr
      · simpa using h1 pre' i post rfl hr
    · intro h
      refine ⟨fun i hx hr => by simpa using h [] i xs (by simp [hx]) hr,
        fun pre i post hs hr => by simpa using h (x :: pre) i post (by simp [hs]) hr⟩

theorem refOk_iff {l : Kraken.Label} {it : Item} {post : List Item} :
    refOk l it post = true ↔
      it = .kraken (beqOk l) ∧ ∃ post', post = .kraken failCall :: .kraken (.label l) :: post' := by
  unfold refOk
  rw [Bool.and_eq_true, decide_eq_true_iff, dirOf_eq_some]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    split at h
    · rename_i a b post'
      simp only [Bool.and_eq_true, decide_eq_true_iff, dirOf_eq_some] at h
      exact ⟨post', by rw [h.1, h.2]⟩
    · cases h
  · rintro ⟨post', rfl⟩
    simp [dirOf]

theorem itemRefIssue_eq_none {it : Item} {post : List Item} :
    itemRefIssue it post = none ↔ FailRef it post := by
  unfold itemRefIssue FailRef
  rw [List.find?_eq_none]
  refine forall_congr' fun l => forall_congr' fun _ => ?_
  rw [← refOk_iff]
  cases isOkName l <;> cases refOk l it post <;> simp

theorem refScan_eq_nil (si : Nat) : ∀ (L : List Item) (acc : List (Pos × String)) (ii : Nat),
    refScan si acc ii L = [] ↔ acc = [] ∧ ∀ pre it post, L = pre ++ it :: post → FailRef it post
  | [], acc, ii => by simp [refScan]
  | it :: L, acc, ii => by
    simp only [refScan]
    rw [refScan_eq_nil si L]
    have hacc : (match itemRefIssue it L with
        | some l => (Pos.item si ii, s!"a reference to {l}, a stack protector check's skip \
            label, other than its check's b.eq (directly before bl __stack_chk_fail and \
            {l}:)") :: acc
        | none => acc) = [] ↔ acc = [] ∧ itemRefIssue it L = none := by
      cases itemRefIssue it L <;> simp
    rw [hacc, itemRefIssue_eq_none, and_assoc]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨h0, h1⟩ pre y post hs
      rcases split_cons.mp hs with ⟨rfl, rfl, rfl⟩ | ⟨pre', rfl, rfl⟩
      · exact h0
      · exact h1 pre' y post rfl
    · intro h
      exact ⟨h [] it L rfl, fun pre y post hs => h (it :: pre) y post (by simp [hs])⟩

/-! ### The program -/

theorem sectionIssues_eq_nil (si : Nat) (s : Section) : sectionIssues si s = [] ↔
    (s.name.isCode = true → ∀ pre i post, s.items = pre ++ .kraken (.instr i) :: post →
      isRet i = true → Guarded pre post) ∧
    ∀ pre it post, s.items = pre ++ it :: post → FailRef it post := by
  unfold sectionIssues
  rw [List.append_eq_nil_iff, refScan_eq_nil]
  simp only [true_and]
  refine and_congr_left fun _ => ?_
  cases hc : s.name.isCode
  · simp
  · have := retScan_eq_nil si s.items [] 0 []
    simp only [pstate, true_and, List.append_nil] at this
    simp only [↓reduceIte, this, forall_const, guarded_iff]

theorem firstFailCall_eq_none : ∀ (si : Nat) (ss : List Section),
    firstFailCall si ss = none ↔ ∀ s ∈ ss, ∀ x ∈ s.items, isFailCall x = false
  | _, [] => by simp [firstFailCall]
  | si, s :: ss => by
    unfold firstFailCall
    cases h : s.items.findIdx? isFailCall with
    | none =>
      rw [List.findIdx?_eq_none_iff] at h
      simp only [firstFailCall_eq_none (si + 1) ss, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
    | some ii =>
      simp only [reduceCtorEq, false_iff, List.mem_cons, forall_eq_or_imp, not_and]
      intro h'
      obtain ⟨hl, hi, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
      have := h' _ (List.getElem_mem hl)
      rw [hi] at this; cases this

theorem failIssues_eq_nil (p : Program) : failIssues p = [] ↔
    ((∃ s ∈ p.sections, ∃ x ∈ s.items, isFailCall x = true) → FailImport p.symbols) := by
  unfold failIssues
  have hu : (∃ s ∈ p.sections, ∃ x ∈ s.items, isFailCall x = true) ↔
      firstFailCall 0 p.sections ≠ none := by
    rw [Ne, firstFailCall_eq_none]
    simp
  cases hf : firstFailCall 0 p.sections with
  | none =>
    simp only [hf, ne_eq, not_true_eq_false, iff_false, not_exists, not_and] at hu
    simp only [true_iff]
    rintro ⟨s, hs, x, hx, h⟩
    exact absurd h (hu s hs x hx)
  | some pos =>
    simp only [hf, ne_eq, reduceCtorEq, not_false_eq_true, iff_true] at hu
    simp only [hu, forall_const, FailImport]
    cases hs : p.symbols.find? (·.name == stackChkFail) with
    | none => simp
    | some s => cases hi : failImport s <;> simp [hi]

/-- **The check decides the specification**: `protectorIssues p` is empty exactly when
`ProtectorSpec p` holds. -/
theorem protectorIssues_eq_nil_iff (p : Program) :
    protectorIssues p = [] ↔ ProtectorSpec p := by
  unfold protectorIssues
  rw [List.append_eq_nil_iff, failIssues_eq_nil, List.flatMap_eq_nil_iff]
  constructor
  · rintro ⟨hn, h⟩
    have h' : ∀ s ∈ p.sections, ∃ si, sectionIssues si s = [] := by
      intro s hs
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hs
      exact ⟨i, h (s, i) (List.mem_zipIdx_iff_getElem?.mpr hi)⟩
    refine ⟨fun s hs hc pre i post he hr => ?_, fun s hs pre it post he => ?_, hn⟩
    · obtain ⟨si, h1⟩ := h' s hs
      exact ((sectionIssues_eq_nil si s).mp h1).1 hc pre i post he hr
    · obtain ⟨si, h1⟩ := h' s hs
      exact ((sectionIssues_eq_nil si s).mp h1).2 pre it post he
  · rintro ⟨hr, hf, hn⟩
    refine ⟨hn, fun ⟨s, si⟩ hm => ?_⟩
    have hs : s ∈ p.sections := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hm)
    exact (sectionIssues_eq_nil si s).mpr ⟨hr s hs, hf s hs⟩

/-- **Soundness**: a program the check passes meets `ProtectorSpec`. -/
theorem protectorIssues_sound {p : Program} (h : protectorIssues p = []) : ProtectorSpec p :=
  (protectorIssues_eq_nil_iff p).mp h

end AArch64Asm.Protector
