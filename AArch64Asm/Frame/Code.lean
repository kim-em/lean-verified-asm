/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Layout
public import AArch64Asm.Frame.Reserved
public import AArch64Asm.Clobbers
public import AArch64Asm.Guarded
public import AArch64Asm.Program.CodeModel
public import VerifiedAsm.Program.Names
public import Std.Data.HashSet
public import Kraken.AArch64.LabelSet

/-!
# AArch64 prologue, epilogue and CFI

The code `Frame.enter` and `Frame.leave` emit for a checked `FrameConfig`, with its CFI, and
the checks of a body's directives; `Frame.function` (`AArch64Asm.Frame.Function`) wraps a body
in them. Every emitter reads only the frame's `Geometry`
(`AArch64Asm.Frame.Layout`): the steps that move `sp` or set `x29` (`Geometry.prologue`,
`Geometry.epilogue`) with their operands, the CFA after each (`cfaAt`, `cfaLeaveAt`), the
record's place (`recordFromE`), the saved registers' slots (`saveSlots`, at `storeDepth`) and the
general-purpose save area (`gpFromE`, `gpSlot`). So the instructions and the `.cfi_*`
directives come from the same numbers, and no emitter recomputes an address.

The prologue lowers the first step, then stores the saved registers (in pairs, `stp`, and an
odd last one with `str`) and the general-purpose save area of a variadic function
(`x_NGRN`–`x7`, likewise), then lowers the other steps:

| Step | Code |
|---|---|
| `pushRecord n` | `stp x29, x30, [sp, #-n]!` |
| `down n` | `sub sp, sp, #n`; `sub sp, sp, #(n >> 12), lsl #12`; or `movz`/`movk x16` and `sub sp, sp, x16, uxtx` (`allocProg`, the class of `Adjust.of n`) |
| `setFp` | `add x29, sp, #0` |
| `realign a k` | `x16 := sp − n` by `a` (`sub x16, sp, …`), then `and sp, x16, #-2^k` (`realignProg`) |
| `probe` | `ldr xzr, [sp]` (`probeInstr`) |
| `probeLoop q` | `movz`/`movk x16, #q`, then `lbl: sub sp, sp, #1, lsl #12; ldr xzr, [sp]; sub x16, x16, #1; cbnz x16, lbl` (`loopProg`) |

The epilogue lowers its steps the same way (`fromFp` is `add sp, x29, #0`, `up n` the `add`
counterparts of `down n`, `popRecord n` is `ldp x29, x30, [sp], #n`), with the reloads of the
saved registers before its last step, and `ret` after it. Each piece of an `Adjust` is a step of
its own (`Adjust.pieces`), so each lowers to one instruction that moves `sp`, preceded by the
`movz`/`movk x16` of the register class.

**CFI** (the CIE: CFA = `sp + 0`, return-address column 30, data alignment −8; DWARF numbers
from AADWARF64, `sp` 31, `x29` 29, `x30` 30). After each step, the change of the CFA from
`cfaAt k` to `cfaAt (k + 1)` (`cfaLeaveAt` in the epilogue): `.cfi_def_cfa reg, off` when its
register changes (`add x29, sp, #0`, `add sp, x29, #0`, and reloading the record while the CFA
is `x29`-based), else `.cfi_def_cfa_offset off` when its offset does. After the record push,
`.cfi_offset 29, −r` and `.cfi_offset 30, −r + 8` (the record at `E − r`, `recordFromE`); after
each save, `.cfi_offset reg, −k` (its slot at `E − k`). The general-purpose save area gets no
rule. After each reload, `.cfi_restore reg`. An epilogue that is not the function's last is
bracketed by `.cfi_remember_state`/`.cfi_restore_state`, so the code after it unwinds as the
body does.

**Registers.** The scratch register is `x16`; the frame code never writes `x0`–`x8`, and never
uses `x18`. Outside the stack protector it never uses `x17`, and no instruction of it sets NZCV:
the probe loop counts its pages down in `x16` and branches with `cbnz`. The stack protector's
store and check (below) also write `x17`, and the check sets NZCV.

**Stack probes** (milestone 21, step 21.3; `AArch64Asm.Frame.Layout`'s `descentSteps`): a body
area of 1 KiB or more is allocated a page (`probeInterval`) at a time, each `sub sp` followed by
`ldr xzr, [sp]`, so after the first gap (at most 1024 + 4096 below the caller's touch, which the
caller convention bounds by `E + 1024`) each new lowest touch is at most a page below the
previous lowest, and the descent ends on a touched address; from 64 KiB (`loopMin`, where a
frame pointer is forced, so the CFA is on `x29`) the pages are a loop. A dynamic frame probes
its body area whatever its size (`bodyDescent`), so its body starts on a touched `sp` and its
first allocation keeps the page stride (step 21.5a). The loop's head is a `.L`
label (`Frame.enter`'s `lbl`; `Frame.function` uses `probeLabel name`), so the code does not
depend on instruction sizes.

**`Frame.function`.** A body is a list of `FnPart`s: code fragments, `earlyReturn`s, which
`Frame.function` replaces by `epilogue c (last := false)`, and the dynamic area's parts
(`AArch64Asm.Frame.Function`), the only ones that may write `sp`. `FnPart.ok` is the body's
control-flow obligation, which `Frame.function` checks: every direct branch (`b`, `b.cond`,
`cbz`/`cbnz`, `tbz`/`tbnz`) targets exactly a `.L` local label defined in the body (not a
label with an addend, not a literal or `.`-relative displacement, and no other kind of name,
since a non-`.L` label can be preempted or replaced at link time while `as` keeps no `.L` name
in the symbol table); no data (`Directive.byteArray`, `Directive.word`) is in a code part, since
data executed as code would bypass the other rules; no `br`, `ret`, `retaa` or `retab` is in a
code part (the body leaves only through the generated epilogues), except a `br` in a `dispatch`
part, a code part that declares the labels its `br`s reach (a jump table's cases,
`Jump.tablePart`): each declared target must be a `.L` label defined in the body, as a direct
branch's must, and `FunctionContract` requires that every `br` of the body lands on one of
the targets its own part declares (`BodyInv`); no CFI directive is in a code
part, so the row at each generated epilogue is the one `Geometry` predicts; and in a leaf
configuration no call (`isCall`: `bl` or `blr`, a TLS descriptor call's included) is in the
body. A code part is a `Fragment`, a list of Kraken directives, so it cannot switch section or
hold the core's `.zero`/`.align` items.

The body must also keep the row valid at every instruction boundary, which `FnPart.ok` checks
syntactically by what each instruction writes (`Writes.ofInstr`: destination registers, and the
base of a pre- or post-indexed access): no write to `sp` (the CFA's base in a frame without a
frame pointer, and the base of the epilogue's reloads in every frame), and no write to a register
of `x19`–`x30` the row says is unchanged or uses as the CFA's base (`FnPart.keeps`: every
register but the saved ones, `x30` with a record, and `x29` with a record but no frame pointer).
A direct call `bl` must target exactly a label (no addend, literal or `.`-relative displacement)
that is not defined in the function, or the function's own entry symbol (`name`, recursion):
a call into the body or the prologue would run them with the frame already set up.

That the body does not overwrite the record or the saved registers' slots in memory, and that
every other call (a `bl` to a name defined elsewhere, `blr`, the TLS descriptor call) enters a
valid callee, are semantic: they are the body's obligations in the contracts of milestone 17,
step 17.5, not checked here.

The function's name may not start with `.Lprobe` (`probePrefix`) or `.Lssp_ok`
(`okPrefix`), nor may a body define such a label or name one in an instruction (as a branch's
or a call's target, an address, a literal load's label or a relocation operator's symbol:
`reservedMention`; a code part has no data words), nor carry a TLS-descriptor call marker of one
(`FnPart.markProblem`): the prefixes are reserved for the prologues'
loop labels (`probeLabel`) and the labels the stack protector's checks skip their failure calls
to (`okLabel`), so two `Frame.function`s of a unit never define the same label, and only the
frame code names them.
(A raw fragment of the unit that
defines one is reported by `Program.check` as a duplicate label.)
-/

@[expose] public section

open Kraken.AArch64
open VerifiedAsm

namespace AArch64Asm

/-- The code part of an AArch64 fragment: directives, CFI, clobbers. -/
abbrev Fragment := VerifiedAsm.Fragment aarch64 Clobbers

namespace Frame

open Emit (ins)

/-! ## Instruction builders -/

/-- `Xn` as a register-or-`sp` operand. -/
def xs (r : XReg) : RegOrSp .W64 := .low (.reg r) .W64
/-- `sp`. -/
def spReg : RegOrSp .W64 := .low .SP .W64
/-- `Xn` as a register-or-zero operand. -/
def xz (r : XReg) : RegOrZr .W64 := .low (.reg r) .W64

/-- A 12-bit immediate, shifted left by 12 when `hi`. -/
def imm12 (n : Nat) (hi : Bool := false) : ExtOrImmReg :=
  .imm { imm := .int64 (.ofNat n), shift := if hi then .S12 else .S0 }

/-- `x16, uxtx`, the extended-register operand of a large adjustment. -/
def x16uxtx : ExtOrImmReg :=
  .ext { reg := ⟨.W64, xz .X16⟩, ext := { type := .UXTX, amount := .E0 } }

/-- `sub d, s, #n` (with `lsl #12` when `hi`). -/
def subImm (d s : RegOrSp .W64) (n : Nat) (hi : Bool := false) : Directive :=
  ins (.SUB_e d s (imm12 n hi))
/-- `add d, s, #n` (with `lsl #12` when `hi`). -/
def addImm (d s : RegOrSp .W64) (n : Nat) (hi : Bool := false) : Directive :=
  ins (.ADD_e d s (imm12 n hi))

/-- `sp, …` as a memory operand: `[sp, #off]`, `[sp, #off]!` (`.Pre`) or `[sp], #off`
(`.Post`). -/
def spAddr (off : Int) (index : Option Index := none) : AddrExpr :=
  { base := spReg, off := .imm { imm := .int64 (.ofInt off), index } }

/-- `stp a, b, [sp, #off]`. -/
def stpSp (a b : XReg) (off : Int) (index : Option Index := none) : Directive :=
  ins (.STP (xz a) (xz b) (spAddr off index))
/-- `ldp a, b, [sp, #off]`. -/
def ldpSp (a b : XReg) (off : Int) (index : Option Index := none) : Directive :=
  ins (.LDP (xz a) (xz b) (spAddr off index))
/-- `str a, [sp, #off]`. -/
def strSp (a : XReg) (off : Nat) : Directive := ins (.STR (xz a) (spAddr off))
/-- `ldr a, [sp, #off]`. -/
def ldrSp (a : XReg) (off : Nat) : Directive := ins (.LDR (xz a) (.addr (spAddr off)))

/-- The `MOVZ`/`MOVK` shift of a halfword at bit `s` (0, 16, 32 or 48). -/
def movShift : Nat → MovShift .W64
  | 16 => .LSL16 | 32 => .LSL32 | 48 => .LSL48 | _ => .LSL0

/-- `movz`/`movk r` putting `n` (modulo `2^64`) into `r` (`Adjust.movParts`: halfword 0 by
`movz`, then each nonzero halfword above it by `movk`). The frame code uses `x16`; `va_start`
(`Varargs.addrInto`) its value scratch. -/
def movInto (r : XReg) (n : Nat) : Code :=
  match Adjust.movParts n with
  | [] => []
  | (v, s) :: rest =>
    ins (.MOVZ (xz r) (.int64 (.ofNat v)) (movShift s)) ::
      rest.map fun (v, s) => ins (.MOVK (xz r) (.int64 (.ofNat v)) (movShift s))

/-- `ret`. -/
def retInstr : Directive := ins (.RET (xz .X30))

/-- `paciasp`: sign `x30` with key A, `sp` the modifier. -/
def paciaspInstr : Directive := ins (.PACISP .A)

/-- `autiasp`: authenticate `x30` with key A, `sp` the modifier. -/
def autiaspInstr : Directive := ins (.AUTISP .A)

/-- `retaa`: authenticate `x30` with key A, `sp` the modifier, and return to the result. -/
def retaaInstr : Directive := ins (.RETA .A)

/-- **The return**, the epilogue's instructions after it has reloaded `x30` and restored `sp`:
`ret` without signing; with it (`PacRet`), `autiasp; ret`, adjacent, or `retaa`. -/
def retProg : Option PacRet → Code
  | none => [retInstr]
  | some .adjacent => [autiaspInstr, retInstr]
  | some .combined => [retaaInstr]

/-- **The signing**, the function's first instruction with signing (`paciasp`), nothing
without. -/
def signProg : Option PacRet → Code
  | none => []
  | some _ => [paciaspInstr]

/-- `ldr xzr, [sp]`: a stack probe, an 8-byte read at `sp` whose value is discarded. -/
def probeInstr : Directive := ins (.LDR (.low .XZR .W64) (.addr (spAddr 0)))

/-- The probe loop of `q` pages, with its head at the label `lbl`: `movz`/`movk x16, #q`, then
`lbl: sub sp, sp, #1, lsl #12; ldr xzr, [sp]; sub x16, x16, #1; cbnz x16, lbl`. For `q > 0` it
moves `sp` down by `q` pages, probing each, and leaves `x16 = 0`. -/
def loopProg (lbl : Kraken.Label) (q : Nat) : Code :=
  movInto .X16 q ++ [.label lbl, subImm spReg spReg 1 true, probeInstr,
    subImm (xs .X16) (xs .X16) 1, ins (.CBNZ (xz .X16) (.label lbl))]

/-- The label of the prologue's probe loop when none is given (`Frame.enter`'s default). -/
def defaultProbeLabel : Kraken.Label := probePrefix

/-- The hex digit of `n < 16`. -/
def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- A label of the frame code of the function `name`, with the reserved prefix `pre`:
`pre.name` when that is a plain name, otherwise `pre$` and the hex digits of `name`'s UTF-8
bytes. Always plain (an instruction may branch to it unquoted), and different for different
names. -/
def frameLabel (pre name : String) : Kraken.Label :=
  let l := pre ++ "." ++ name
  if Names.isPlain l then l
  else pre ++ "$" ++ String.ofList (name.toUTF8.toList.flatMap fun b =>
    [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)])

/-- The label of the probe loop in the prologue of the function `name` (`Frame.function`):
`.Lprobe.name` when that is a plain name, otherwise `.Lprobe$` and the hex digits of `name`'s
UTF-8 bytes (`frameLabel`). -/
def probeLabel (name : String) : Kraken.Label := frameLabel probePrefix name

/-- The label after the failure call of the `k`-th canary check of the function `name`
(`Frame.function`; the early exits from 0, then the final one): `.Lssp_ok<k>.name` when that
is a plain name (`frameLabel`). Different for different `name`s and `k`s. -/
def okLabel (name : String) (k : Nat) : Kraken.Label := frameLabel (okPrefix ++ toString k) name

/-! ## The steps -/

/-- Move `sp` down by the adjustment `a` (`sub sp, sp, …`). -/
def subSp : Adjust → Code
  | .none => []
  | .imm n => [subImm spReg spReg n]
  | .shifted hi lo =>
    subImm spReg spReg hi true :: (if lo = 0 then [] else [subImm spReg spReg lo])
  | .reg n => movInto .X16 n ++ [ins (.SUB_e spReg spReg x16uxtx)]

/-- Move `sp` up by the adjustment `a` (`add sp, sp, …`), the low part first. -/
def addSp : Adjust → Code
  | .none => []
  | .imm n => [addImm spReg spReg n]
  | .shifted hi lo =>
    (if lo = 0 then [] else [addImm spReg spReg lo]) ++ [addImm spReg spReg hi true]
  | .reg n => movInto .X16 n ++ [ins (.ADD_e spReg spReg x16uxtx)]

/-- Allocate `n` bytes: `sub sp, sp, …` in `n`'s class (`Adjust.of`). For a step's amount (a
piece of an `Adjust`), this is one instruction that moves `sp`, after the `movz`/`movk x16` of
the register class. -/
def allocProg (n : Nat) : Code := subSp (Adjust.of n)

/-- Deallocate `n` bytes: `add sp, sp, …` in `n`'s class. -/
def deallocProg (n : Nat) : Code := addSp (Adjust.of n)

/-- The realignment: `x16 := sp − n` by `a` (`Adjust.fromSp n`: `sub x16, sp, #n`, which for
`n = 0` is `mov x16, sp`; `sub x16, sp, #hi, lsl #12` then `sub x16, x16, #lo`; or
`movz`/`movk x16` and `sub x16, sp, x16, uxtx`), then `and sp, x16, #-2^k`. -/
def realignProg (a : Adjust) (k : Nat) : Code :=
  let x16 := xs .X16
  let comp : Code := match a with
    | .none => [subImm x16 spReg 0]
    | .imm n => [subImm x16 spReg n]
    | .shifted hi lo => subImm x16 spReg hi true :: (if lo = 0 then [] else [subImm x16 x16 lo])
    | .reg n => movInto .X16 n ++ [ins (.SUB_e x16 spReg x16uxtx)]
  comp ++ [ins (.AND_i spReg (xz .X16) (.int64 (-(.ofNat (2 ^ k)))))]

/-- Store the frame record and move `sp` down by `n`: `stp x29, x30, [sp, #-n]!`. -/
def pushProg (n : Nat) : Code := [stpSp .X29 .X30 (-(n : Int)) (some .Pre)]

/-- Reload the frame record and move `sp` up by `n`: `ldp x29, x30, [sp], #n`. -/
def popProg (n : Nat) : Code := [ldpSp .X29 .X30 n (some .Post)]

/-- A step's code, with `lbl` the probe loop's label. -/
def stepProg (lbl : Kraken.Label) : Step → Code
  | .pushRecord n => pushProg n
  | .down n => allocProg n
  | .setFp => [addImm (xs .X29) spReg 0]
  | .realign a k => realignProg a k
  | .probe => [probeInstr]
  | .probeLoop q => loopProg lbl q
  | .fromFp => [addImm spReg (xs .X29) 0]
  | .up n => deallocProg n
  | .popRecord n => popProg n

/-- What an adjustment's code writes besides `sp`: `x16` in the register class. -/
def Adjust.x16 : Adjust → List XReg
  | .reg _ => [.X16]
  | _ => []

/-- What a step's code writes (`stepProg`): `sp`, `x16` for a register-class amount, for the
realignment and for the probe loop, `x29` for `setFp`, and `x29` and `x30` for the record's
reload; a probe writes nothing. -/
def stepClobbers : Step → Clobbers
  | .pushRecord _ | .fromFp => { sp := true }
  | .down n | .up n => { xregs := (Adjust.of n).x16, sp := true }
  | .setFp => { xregs := [.X29] }
  | .realign _ _ | .probeLoop _ => { xregs := [.X16], sp := true }
  | .probe => {}
  | .popRecord _ => { xregs := [.X29, .X30], sp := true }

/-! ## Fragments from code and CFI -/

/-- Code that writes `w`, with CFI directives after its last directive. -/
def piece (c : Code) (w : Clobbers) (d : List CfiDirective := []) : Fragment :=
  { prog := c, cfi := d.map (c.length, ·), clobbers := w }

theorem foldl_push_toList {α : Type} (b : Array α) (xs : List α) :
    (xs.foldl Array.push b).toList = b.toList ++ xs := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih => simp

/-- The arrays of `concat`, the fragments one after another in one pass: each fragment's
directives, CFI and TLS-descriptor call markers are copied once, the CFI and the markers shifted
by the running length, and the clobbers are the union (as `++` does, without rebuilding the
prefix): the registers are pushed onto one array, and the rest of each fragment's clobbers
(`sp`, NZCV, the monitor, and any field added later) is joined with `∪`. -/
def concatArrays (l : List Fragment) :
    Array Directive × Array (Nat × CfiDirective) × Array (Nat × Kraken.Label) × Array XReg ×
      Clobbers := Id.run do
  let mut prog : Array Directive := #[]
  let mut cfi : Array (Nat × CfiDirective) := #[]
  let mut tls : Array (Nat × Kraken.Label) := #[]
  let mut xregs : Array XReg := #[]
  let mut rest : Clobbers := {}
  for f in l do
    let n := prog.size
    cfi := f.cfi.foldl (fun a (k, d) => a.push (k + n, d)) cfi
    tls := f.tlsdescCalls.foldl (fun a (k, s) => a.push (k + n, s)) tls
    prog := f.prog.foldl Array.push prog
    xregs := f.clobbers.xregs.foldl Array.push xregs
    rest := rest ∪ { f.clobbers with xregs := [] }
  return (prog, cfi, tls, xregs, rest)

theorem foldl_push_map_toList {α β : Type} (g : α → β) (xs : List α) (b : Array β) :
    (xs.foldl (fun a x => a.push (g x)) b).toList = b.toList ++ xs.map g := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih => simp

theorem concat_tls_aux (l : List Fragment) (a : Array Directive)
    (b : Array (Nat × VerifiedAsm.CfiDirective)) (t : Array (Nat × Kraken.Label))
    (c : Array XReg) (d : Clobbers) (ht : ∀ m ∈ t.toList, m.1 < a.size) :
    let r := List.foldl
      (fun b a =>
        (List.foldl Array.push b.fst a.prog,
          List.foldl (fun a x => a.push (x.fst + b.fst.size, x.snd)) b.snd.fst a.cfi,
          List.foldl (fun a x => a.push (x.fst + b.fst.size, x.snd)) b.snd.snd.fst
            a.tlsdescCalls,
          List.foldl Array.push b.snd.snd.snd.fst a.clobbers.xregs,
          b.snd.snd.snd.snd ∪ { a.clobbers with xregs := [] }))
      (a, b, t, c, d) l
    ∀ m ∈ r.2.2.1.toList, m.1 < r.1.size := by
  induction l generalizing a b t c d with
  | nil => exact ht
  | cons f l ih =>
    simp only [List.foldl_cons]
    apply ih
    intro m hm
    rw [foldl_push_map_toList, List.mem_append, List.mem_map] at hm
    have hs : (f.prog.foldl Array.push a).size = a.size + f.prog.length := by
      rw [← Array.length_toList, foldl_push_toList]; simp
    rw [hs]
    rcases hm with hm | ⟨⟨k, s⟩, hk, rfl⟩
    · exact Nat.lt_add_right _ (ht m hm)
    · have := f.tlsdescCalls_lt _ hk
      simp only at this ⊢
      omega

theorem concat_cfi_aux (l : List Fragment) (a : Array Directive)
    (b : Array (Nat × VerifiedAsm.CfiDirective)) (t : Array (Nat × Kraken.Label))
    (c : Array XReg) (d : Clobbers) (hb : ∀ e ∈ b.toList, e.1 ≤ a.size) :
    let r := List.foldl
      (fun b a =>
        (List.foldl Array.push b.fst a.prog,
          List.foldl (fun a x => a.push (x.fst + b.fst.size, x.snd)) b.snd.fst a.cfi,
          List.foldl (fun a x => a.push (x.fst + b.fst.size, x.snd)) b.snd.snd.fst
            a.tlsdescCalls,
          List.foldl Array.push b.snd.snd.snd.fst a.clobbers.xregs,
          b.snd.snd.snd.snd ∪ { a.clobbers with xregs := [] }))
      (a, b, t, c, d) l
    ∀ e ∈ r.2.1.toList, e.1 ≤ r.1.size := by
  induction l generalizing a b t c d with
  | nil => exact hb
  | cons f l ih =>
    simp only [List.foldl_cons]
    apply ih
    intro e he
    rw [foldl_push_map_toList, List.mem_append, List.mem_map] at he
    have hs : (f.prog.foldl Array.push a).size = a.size + f.prog.length := by
      rw [← Array.length_toList, foldl_push_toList]; simp
    rw [hs]
    rcases he with he | ⟨⟨k, x⟩, hk, rfl⟩
    · exact Nat.le_add_right_of_le (hb e he)
    · have := f.cfi_le _ hk
      simp only at this ⊢
      omega

/-- `concatArrays`' CFI entries are at its positions. -/
theorem concatArrays_le (l : List Fragment) :
    ∀ e ∈ (concatArrays l).2.1.toList, e.1 ≤ (concatArrays l).1.toList.length := by
  unfold concatArrays
  simp only [Id.run, List.forIn_pure_yield_eq_foldl, Array.length_toList]
  exact concat_cfi_aux l #[] #[] #[] #[] {} (by simp)

/-- `concatArrays`' markers mark its directives. -/
theorem concatArrays_lt (l : List Fragment) :
    ∀ m ∈ (concatArrays l).2.2.1.toList, m.1 < (concatArrays l).1.toList.length := by
  unfold concatArrays
  simp only [Id.run, List.forIn_pure_yield_eq_foldl, Array.length_toList]
  exact concat_tls_aux l #[] #[] #[] #[] {} (by simp)

/-- Fragments one after another, in one pass (`concatArrays`). Its CFI entries are at its
positions (`concatArrays_le`) and its markers mark its directives (`concatArrays_lt`), as `++`'s
do. -/
def concat (l : List Fragment) : Fragment :=
  let r := concatArrays l
  { prog := r.1.toList, cfi := r.2.1.toList, cfi_le := concatArrays_le l,
    tlsdescCalls := r.2.2.1.toList, tlsdescCalls_lt := concatArrays_lt l, clobbers := { r.2.2.2.2 with xregs := r.2.2.2.1.toList } }


theorem concat_aux (l : List Fragment) (a : Array Directive)
    (b : Array (Nat × VerifiedAsm.CfiDirective)) (t : Array (Nat × Kraken.Label))
    (c : Array XReg) (d : Clobbers) :
    let r := List.foldl
      (fun b a =>
        (List.foldl Array.push b.fst a.prog,
          List.foldl (fun a x => a.push (x.fst + b.fst.size, x.snd)) b.snd.fst a.cfi,
          List.foldl (fun a x => a.push (x.fst + b.fst.size, x.snd)) b.snd.snd.fst
            a.tlsdescCalls,
          List.foldl Array.push b.snd.snd.snd.fst a.clobbers.xregs,
          b.snd.snd.snd.snd ∪ { a.clobbers with xregs := [] }))
      (a, b, t, c, d) l
    r.1.toList = a.toList ++ l.flatMap (·.prog) ∧
      r.2.2.2.1.toList = c.toList ++ l.flatMap (·.clobbers.xregs) ∧
      ∀ xs, { r.2.2.2.2 with xregs := xs } =
        { d ∪ l.foldr (fun f c => f.clobbers ∪ c) {} with xregs := xs } := by
  induction l generalizing a b t c d with
  | nil =>
    refine ⟨by simp, by simp, fun xs => ?_⟩
    simp [Union.union]
  | cons f l ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ :=
      ih (List.foldl Array.push a f.prog) _ _ (List.foldl Array.push c f.clobbers.xregs) _
    refine ⟨?_, ?_, fun xs => ?_⟩
    · rw [h1, foldl_push_toList]; simp
    · rw [h2, foldl_push_toList]; simp
    · rw [h3]
      simp [Union.union, Bool.or_assoc]

/-- **`concat` is `++`** on the code. -/
theorem concat_prog (l : List Fragment) : (concat l).prog = l.flatMap (·.prog) := by
  unfold concat concatArrays
  simp only [Id.run, List.forIn_pure_yield_eq_foldl]
  exact (concat_aux l #[] #[] #[] #[] {}).1

theorem foldr_union_xregs (l : List Fragment) :
    (l.foldr (fun f c => f.clobbers ∪ c) ({} : Clobbers)).xregs = l.flatMap (·.clobbers.xregs) := by
  induction l with
  | nil => rfl
  | cons f l ih => simp [ih]

/-- **`concat`'s clobbers are the union of its parts'**, as `++`'s are. -/
theorem concat_clobbers (l : List Fragment) :
    (concat l).clobbers = l.foldr (fun f c => f.clobbers ∪ c) {} := by
  unfold concat concatArrays
  simp only [Id.run, List.forIn_pure_yield_eq_foldl]
  obtain ⟨-, h2, h3⟩ := concat_aux l #[] #[] #[] #[] {}
  simp only [pure, bind] at h2 h3 ⊢
  rw [h3, h2, ← foldr_union_xregs l]
  simp [Union.union]

theorem concat_shape_aux : ∀ (l l' : List Fragment) (a a' : Array Directive)
    (b : Array (Nat × VerifiedAsm.CfiDirective)) (t t' : Array (Nat × Kraken.Label))
    (c c' : Array XReg) (d d' : Clobbers),
    l.map (fun f => (f.prog.length, f.cfi)) = l'.map (fun f => (f.prog.length, f.cfi)) →
    a.size = a'.size →
    let F := fun (b : Array Directive × Array (Nat × VerifiedAsm.CfiDirective) ×
        Array (Nat × Kraken.Label) × Array XReg × Clobbers) (a : Fragment) =>
      (List.foldl Array.push b.fst a.prog,
        List.foldl (fun a x => a.push (x.fst + b.fst.size, x.snd)) b.snd.fst a.cfi,
        List.foldl (fun a x => a.push (x.fst + b.fst.size, x.snd)) b.snd.snd.fst a.tlsdescCalls,
        List.foldl Array.push b.snd.snd.snd.fst a.clobbers.xregs,
        b.snd.snd.snd.snd ∪ { a.clobbers with xregs := [] })
    (List.foldl F (a, b, t, c, d) l).1.size = (List.foldl F (a', b, t', c', d') l').1.size ∧
      (List.foldl F (a, b, t, c, d) l).2.1 = (List.foldl F (a', b, t', c', d') l').2.1
  | [], [], _, _, _, _, _, _, _, _, _, _, ha => ⟨ha, rfl⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, _, h, _
  | _ :: _, [], _, _, _, _, _, _, _, _, _, h, _ => by
    simp at h
  | f :: l, f' :: l', a, a', b, t, t', c, c', d, d', h, ha => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨hl, hc⟩, h⟩ := h
    simp only [List.foldl_cons]
    rw [hc, ha]
    refine concat_shape_aux l l' _ _ _ _ _ _ _ _ _ h ?_
    rw [← Array.length_toList, ← Array.length_toList, foldl_push_toList, foldl_push_toList]
    simp [hl, ha]

/-- **`concat`'s CFI and length depend only on its parts' lengths and CFI.** -/
theorem concat_shape {l l' : List Fragment}
    (h : l.map (fun f => (f.prog.length, f.cfi)) = l'.map (fun f => (f.prog.length, f.cfi))) :
    (concat l).prog.length = (concat l').prog.length ∧ (concat l).cfi = (concat l').cfi := by
  unfold concat concatArrays
  simp only [Id.run, List.forIn_pure_yield_eq_foldl]
  obtain ⟨h1, h2⟩ := concat_shape_aux l l' #[] #[] #[] #[] #[] #[] #[] {} {} h rfl
  simp only [pure, bind] at h1 h2 ⊢
  exact ⟨by simpa using h1, by rw [h2]⟩

/-- The CFI for a change of the CFA rule from `a` to `b`: `.cfi_def_cfa` when the register
changes, `.cfi_def_cfa_offset` when only the offset does, nothing otherwise. -/
def cfaChange (a b : Cfa) : List CfiDirective :=
  if a.reg ≠ b.reg then [.defCfa b.reg b.offset]
  else if a.offset ≠ b.offset then [.defCfaOffset b.offset]
  else []

/-- Pair up a list: `[a, b, c]` as `[(a, some b), (c, none)]`. -/
def pairs {α : Type} : List α → List (α × Option α)
  | [] => []
  | [a] => [(a, none)]
  | a :: b :: rest => (a, some b) :: pairs rest

/-- Store registers (`(reg, k, cfi)`: `reg` at `E − k`, with the CFI `cfi` after its store) from
`sp = E − depth`: in pairs (`stp`) and an odd last one (`str`). The registers are in order of
increasing address, so each pair's second is 8 above its first. Stores write no register. -/
def storesProg (depth : Nat) (regs : List (XReg × Nat × List CfiDirective)) : Fragment :=
  concat <| (pairs regs).map fun
    | ((a, ka, ca), some (b, _, cb)) => piece [stpSp a b (depth - ka : Nat)] {} (ca ++ cb)
    | ((a, ka, ca), none) => piece [strSp a (depth - ka)] {} ca

/-- Reload registers stored by `storesProg`, in the reverse order, each pair or single followed
by the CFI of its registers. Each reload writes its registers. -/
def reloadsProg (depth : Nat) (regs : List (XReg × Nat × List CfiDirective)) : Fragment :=
  concat <| (pairs regs).reverse.map fun
    | ((a, ka, ca), some (b, _, cb)) =>
      piece [ldpSp a b (depth - ka : Nat)] { xregs := [a, b] } (ca ++ cb)
    | ((a, ka, ca), none) => piece [ldrSp a (depth - ka)] { xregs := [a] } ca

/-! ## The prologue and the epilogue, from the geometry -/

namespace Geometry

variable (g : AArch64Asm.Frame.Geometry)

/-- The number of registers in the general-purpose save area (`x_NGRN`–`x7`). -/
def gpCount : Nat := g.gpFromE / 8

/-- The general-purpose argument registers, `x0`–`x7`. -/
def argRegs : List XReg := [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7]

/-- The general-purpose save area: `x_(8 − gpCount + i)` at `E − gpSlot i`, with no CFI rule. -/
def gpRegs : List (XReg × Nat × List CfiDirective) :=
  (List.range g.gpCount).map fun i => (argRegs.getD (8 - g.gpCount + i) .X7, g.gpSlot i, [])

/-- Store the saved registers, each followed by its `.cfi_offset`. -/
def saveProg : Fragment :=
  storesProg g.storeDepth <|
    g.saveSlots.map fun (r, k) => (r.xreg, k, [.offset r.dwarf (-(k : Int))])

/-- Store the general-purpose save area of a variadic function (no CFI rule). -/
def gpSaveProg : Fragment := storesProg g.storeDepth g.gpRegs

/-- Reload the saved registers, each followed by its `.cfi_restore`. -/
def reloadProg : Fragment :=
  reloadsProg g.storeDepth <| g.saveSlots.map fun (r, k) => (r.xreg, k, [.restore r.dwarf])

/-- A prologue step's code (`lbl` the probe loop's label), with its CFI: the CFA change from
`cfaAt k` to `cfaAt (k + 1)`, and the record's two rules after its push. -/
def enterStep (lbl : Kraken.Label) (k : Nat) (s : Step) : Fragment :=
  let rec_ : List CfiDirective := match s, g.recordFromE with
    | .pushRecord _, some r => [.offset dwarfFp (-(r : Int)), .offset dwarfLr (-(r : Int) + 8)]
    | _, _ => []
  piece (stepProg lbl s) (stepClobbers s) (cfaChange (g.cfaAt k) (g.cfaAt (k + 1)) ++ rec_)

/-- An epilogue step's code, with its CFI: the record's two restores after its reload, and the
CFA change from `cfaLeaveAt k` to `cfaLeaveAt (k + 1)`. -/
def leaveStep (k : Nat) (s : Step) : Fragment :=
  let rec_ : List CfiDirective := match s with
    | .popRecord _ => [.restore dwarfLr, .restore dwarfFp]
    | _ => []
  piece (stepProg defaultProbeLabel s) (stepClobbers s)
    (rec_ ++ cfaChange (g.cfaLeaveAt k) (g.cfaLeaveAt (k + 1)))

/-- The prologue (`lbl` the probe loop's label): the first step, the saves and the
general-purpose save area, the other steps. Its clobbers are exactly what its code writes;
`enter` reports `enterClobbers`, which includes them. -/
def enterFrag (lbl : Kraken.Label := defaultProbeLabel) : Fragment :=
  let steps := g.prologue.zipIdx.map fun (s, k) => g.enterStep lbl k s
  match steps with
  | [] => g.saveProg ++ g.gpSaveProg
  | first :: rest => concat (first :: g.saveProg :: g.gpSaveProg :: rest)

/-- The epilogue without `ret`: the steps, with the reloads before the last. Its clobbers are
exactly what its code writes; `leave` reports `leaveClobbers`, which includes them. -/
def leaveFrag : Fragment :=
  let steps := g.epilogue.zipIdx.map fun (s, k) => g.leaveStep k s
  match steps.reverse with
  | [] => g.reloadProg
  | last :: init => concat (init.reverse ++ [g.reloadProg, last])

/-- The prologue's directives. -/
def enterProg (lbl : Kraken.Label := defaultProbeLabel) : Code := (g.enterFrag lbl).prog
/-- The prologue's CFI, indexed by `enterProg`'s directives. -/
def enterCfi (lbl : Kraken.Label := defaultProbeLabel) : List (Nat × CfiDirective) :=
  (g.enterFrag lbl).cfi
/-- The epilogue's directives (without `ret`). -/
def leaveProg : Code := g.leaveFrag.prog
/-- The epilogue's CFI, indexed by `leaveProg`'s directives. -/
def leaveCfi : List (Nat × CfiDirective) := g.leaveFrag.cfi

/-- The frame has a record. -/
def record : Bool := g.recordFromE.isSome

/-- What the prologue may change: `sp`, `x16`, and `x29` when there is a record. -/
def enterClobbers : Clobbers :=
  { xregs := .X16 :: (if g.record then [.X29] else []), sp := true }

/-- What the epilogue may change: `sp`, `x16`, `x29` and `x30` when there is a record, and every
saved register (each reload changes its live value whenever the body used it). -/
def leaveClobbers : Clobbers :=
  { xregs := .X16 :: (if g.record then [.X29, .X30] else []) ++ g.saveSlots.map (·.1.xreg),
    sp := true }

end Geometry

/-- **The return with its CFI**: after `autiasp` the return address is no longer signed
(`.cfi_negate_ra_state` before the `ret`); `retaa` leaves `x30` signed, so its row stays signed.
What it writes: `x30`, by `autiasp`. -/
def retFrag (p : Option PacRet) : Fragment :=
  { prog := retProg p,
    cfi := if p = some .adjacent then [(1, .negateRaState)] else [],
    cfi_le := by cases p with
      | none => simp
      | some q => cases q <;> simp [retProg],
    clobbers := if p = some .adjacent then { xregs := [.X30] } else {} }

/-- **The signing with its CFI**: from the instruction after `paciasp` the return address is
signed (`.cfi_negate_ra_state`, AADWARF64's `RA_SIGN_STATE`). What it writes: `x30`. -/
def signFrag (p : Option PacRet) : Fragment :=
  { prog := signProg p,
    cfi := if p.isSome then [(1, .negateRaState)] else [],
    cfi_le := by cases p <;> simp [signProg],
    clobbers := if p.isSome then { xregs := [.X30] } else {} }

namespace Geometry

variable (g : AArch64Asm.Frame.Geometry)

/-- The prologue fragment of the geometry, `lbl` its probe loop's label. -/
def enter (lbl : Kraken.Label := defaultProbeLabel) : Fragment :=
  { prog := g.enterProg lbl, cfi := g.enterCfi lbl, cfi_le := (g.enterFrag lbl).cfi_le,
    clobbers := g.enterClobbers }

/-- The epilogue fragment of the geometry, without the `ret`. -/
def leave : Fragment :=
  { prog := g.leaveProg, cfi := g.leaveCfi, cfi_le := g.leaveFrag.cfi_le,
    clobbers := g.leaveClobbers }

/-- The epilogue and the return (`retFrag`); unless `last`, bracketed by
`.cfi_remember_state` and `.cfi_restore_state`, which also restore the return address's signing
state. -/
def epilogueFrag (last : Bool := true) : Fragment :=
  let f := g.leave ++ retFrag g.pacRet
  if last then f
  else f.bracketState

end Geometry

/-! ## The stack protector

With `FrameConfig.stackProtector` (step 21.7), the canary is the top 8 bytes of the body area,
at `B + bodyBase + canaryOff` (`Geometry.canaryOff`). Its slot (`CanarySlot`, `Geometry.canarySlot`)
is where the store and the check address it: in a static frame `co` bytes above `sp`, which is
`B` in the body (`.sp co`); in a dynamic frame, whose body moves `sp`, at `x29 − 8` (`.fp`), just
below the frame record that `x29` points at (`FrameConfig.canary_dyn`). The guard is glibc's
AArch64 `__stack_chk_guard`, data the C library defines, so it is reached through its GOT slot in
every code model (no copy relocation):

* **the store**, at the end of the prologue: `adrp x16, :got:__stack_chk_guard;
  ldr x16, [x16, :got_lo12:__stack_chk_guard]; ldr x17, [x16]`, then `str x17, [sp, #co]`
  (`stur x17, [x29, #-8]` in a dynamic frame) and `mov x17, #0` (`canaryStoreProg`), so the
  guard is not left in a register;
* **the check**, first in every epilogue, before `sp` moves (in a dynamic frame, with the
  dynamic area still live): `ldr x17, [sp, #co]` (`ldur x17, [x29, #-8]`), the guard's value
  into `x16` the same way, `cmp x17, x16; mov x16, #0; mov x17, #0` (so neither register holds
  the canary, the guard or their difference), then `b.eq ok; bl __stack_chk_fail; ok:`
  (`canaryCheckProg`, with `ok` the check's own `okLabel`): the failure call is inline, under
  the body's unwind row, and the `b.eq` skips exactly it. Its target is a label 8 bytes on, so
  branch relaxation never needs to rewrite it and keeps it right when other branches of the
  section grow; `__stack_chk_fail` is a non-nullable import, so a `bl` in every model
  (`CodeModel.callAccess`), which the linker may route through a veneer.

The program must declare `__stack_chk_guard` an imported object (global, not weak: its address
is loaded from its GOT slot unchecked; `check` does not refuse a weak guard import, so this is
the caller's to keep) and `__stack_chk_fail` an imported function (not weak; `check` refuses a
weak one); `Frame.function` does not declare them. The link must provide a guard that keeps
its value while the function runs and a handler that does not return (assumption A7 of
milestone 21): the contracts (`function_correct_sp`, `function_correct_dyn_sp`) stop at the call.

Beyond `ldr`/`str`'s scaled range (`co > 32760`) the canary's address is put in `x16` first
(`canaryAddrProg`: `movz`/`movk x16, #co; add x16, sp, x16, uxtx`), and accessed as `[x16]`.
`x29 − 8` is always within `ldur`/`stur`'s unscaled range. -/

/-- glibc's AArch64 stack guard (an object of `ld.so`, `__stack_chk_guard@@GLIBC_2.17`). -/
def stackChkGuard : Kraken.Label := "__stack_chk_guard"

/-- The function called on a canary mismatch (`__stack_chk_fail@@GLIBC_2.17`); it does not
return. -/
def stackChkFail : Kraken.Label := "__stack_chk_fail"

/-- The largest offset of an 8-byte `ldr`/`str` with a scaled unsigned immediate (4095 × 8). -/
def scaledMax : Nat := 32760

/-- `x16 := sp + co` when `co` is beyond the scaled range; nothing otherwise. -/
def canaryAddrProg (co : Nat) : Code :=
  if co ≤ scaledMax then [] else movInto .X16 co ++ [ins (.ADD_e (xs .X16) spReg x16uxtx)]

/-- The canary's memory operand: `[sp, #co]`, or `[x16]` after `canaryAddrProg co`. -/
def canaryMem (co : Nat) : AddrExpr :=
  if co ≤ scaledMax then spAddr co
  else { base := xs .X16, off := .imm { imm := .int64 0, index := none } }

/-- `mov r, #0` (`movz`). -/
def movZero (r : XReg) : Directive := ins (.MOVZ (xz r) (.int64 0) (movShift 0))

/-- The guard's address into `x16`: `adrp x16, :got:__stack_chk_guard;
ldr x16, [x16, :got_lo12:__stack_chk_guard]`. -/
def guardAddrProg : Code := Emit.gotLoad stackChkGuard .X16

/-- **Where the canary is addressed from**: `co` bytes above `sp` (`sp co`: a static frame,
whose body's `sp` is `B`), or `x29 − 8` (`fp`: a dynamic frame, whose body moves `sp`). -/
inductive CanarySlot where
  | sp (co : Nat)
  | fp
  deriving DecidableEq, Repr, Inhabited

/-- A slot the stack-protector check decodes (`AArch64Asm.Protector`): `co < 2 ^ 64` bytes
above `sp`, or `x29 − 8`. -/
def CanarySlot.Fits : CanarySlot → Prop
  | .sp co => co < 2 ^ 64
  | .fp => True

instance : DecidablePred CanarySlot.Fits := fun sl => by
  cases sl <;> unfold CanarySlot.Fits <;> infer_instance

/-- A slot, for a message: `sp + co` or `x29 - 8`. -/
def CanarySlot.describe : CanarySlot → String
  | .sp co => s!"sp + {co}"
  | .fp => "x29 - 8"

/-- `[x29, #-8]`, the canary's operand in a dynamic frame (`ldur`/`stur`). -/
def fpCanaryMem : UnscaledAddrExpr := ⟨xs .X29, .int64 (.ofInt (-8))⟩

/-- The canary's address into `x16`, for a slot beyond the scaled range (`canaryAddrProg`);
nothing otherwise. -/
def slotAddrProg : CanarySlot → Code
  | .sp co => canaryAddrProg co
  | .fp => []

/-- The canary's store from `x17`: `str x17, [sp, #co]` (or `[x16]`), or `stur x17, [x29, #-8]`. -/
def canaryStr : CanarySlot → Directive
  | .sp co => ins (.STR (xz .X17) (canaryMem co))
  | .fp => ins (.STUR (xz .X17) fpCanaryMem)

/-- The canary's load into `x17`: `ldr x17, [sp, #co]` (or `[x16]`), or `ldur x17, [x29, #-8]`. -/
def canaryLdr : CanarySlot → Directive
  | .sp co => ins (.LDR (xz .X17) (.addr (canaryMem co)))
  | .fp => ins (.LDUR (xz .X17) fpCanaryMem)

/-- **The canary store**, to the slot `sl`: the guard's value through `x16` into `x17`, stored at
the canary, and `x17` cleared. -/
def canaryStoreProg (sl : CanarySlot) : Code :=
  guardAddrProg ++ [Emit.ldr .X17 .X16 (.int64 0)] ++ slotAddrProg sl ++
    [canaryStr sl, movZero .X17]

/-- **The canary comparison**: the canary into `x17`, the guard's value into `x16`,
`cmp x17, x16` (`Z` set exactly when they are equal), and both registers cleared. -/
def canaryCmpProg (sl : CanarySlot) : Code :=
  slotAddrProg sl ++ [canaryLdr sl] ++ guardAddrProg ++
    [Emit.ldr .X16 .X16 (.int64 0),
     ins (.SUBS_s (.low .XZR .W64) (xz .X17) ⟨xz .X16, 0, .LSL⟩), movZero .X16, movZero .X17]

/-- `b.eq ok`. -/
def beqOk (ok : Kraken.Label) : Directive := ins (.B_cond .EQ (.label ok))

/-- The failure call, `bl __stack_chk_fail`. -/
def failCall : Directive := Emit.bl (.label stackChkFail)

/-- **The canary check**: the comparison, then `b.eq ok; bl __stack_chk_fail; ok:`. -/
def canaryCheckProg (sl : CanarySlot) (ok : Kraken.Label) : Code :=
  canaryCmpProg sl ++ [beqOk ok, failCall, .label ok]

/-- What the canary store writes: `x16` and `x17` (and the canary, in memory). -/
def storeClobbers : Clobbers := { xregs := [.X16, .X17] }

/-- What the canary check writes when the canary is intact: `x16`, `x17` and NZCV. -/
def checkClobbers : Clobbers := { xregs := [.X16, .X17], nzcv := true }

namespace Geometry

variable (g : AArch64Asm.Frame.Geometry)

/-- The canary's slot, for the canary `o` bytes above the body area's base: `o` above `sp` (and
`bodyBase`) in a static frame, `x29 − 8` in a dynamic one. -/
def canarySlot (o : Nat) : CanarySlot := if g.dynamic then .fp else .sp (g.bodyBase + o)

/-- The canary store at the end of the prologue, with a stack protector (nothing without). -/
def canaryStore : Fragment := match g.canaryOff with
  | some o => { prog := canaryStoreProg (g.canarySlot o), clobbers := storeClobbers }
  | none => { prog := [] }

/-- The canary check, with its inline failure call and the label `ok` after it, with a stack
protector (nothing without).
Its clobbers are `checkClobbers` and, at the failure call, which does not return, `x30`. -/
def canaryCheck (ok : Kraken.Label) : Fragment := match g.canaryOff with
  | some o => { prog := canaryCheckProg (g.canarySlot o) ok,
                clobbers := { checkClobbers with xregs := [.X16, .X17, .X30] } }
  | none => { prog := [] }

/-- **An exit of the function**, the epilogue's place in `Frame.function`: the canary check
skipping to `ok` (nothing without a stack protector), then `epilogueFrag last`. -/
def exitFrag (ok : Kraken.Label) (last : Bool := true) : Fragment :=
  g.canaryCheck ok ++ g.epilogueFrag last

end Geometry

/-- **A protected frame's canary slot** (`Geometry.canarySlot` of its geometry): `x29 − 8` with
a dynamic area, `canaryOff` above `sp` otherwise. -/
def FrameConfig.canarySlot (cfg : FrameConfig) : CanarySlot :=
  if cfg.dynamic then .fp else .sp cfg.canaryOff

/-- The signing at the function's entry (`signFrag`), for a checked configuration. -/
def sign (c : CheckedFrameConfig) : Fragment := signFrag c.cfg.pacRet

/-- The prologue fragment, for a checked configuration, with `lbl` the label of its probe loop
(defined by the prologue of a body area `A_b` of 64 KiB or more, which loops; `Frame.function`
passes `probeLabel name`). Its length,
CFI and clobbers do not depend on `lbl` (`enter_length`, `enter_cfi`). -/
def enter (c : CheckedFrameConfig) (lbl : Kraken.Label := defaultProbeLabel) : Fragment :=
  (geometry c.cfg).enter lbl

/-- **The head's length**: the signing's and the prologue's, so the index in the function's code
(`fnProg`) of the body's first directive. Without `pacRet` it is the prologue's length. -/
def headLen (c : CheckedFrameConfig) : Nat := (sign c).prog.length + (enter c).prog.length

/-- The epilogue fragment, without the `ret` (for a checked configuration). -/
def leave (c : CheckedFrameConfig) : Fragment := (geometry c.cfg).leave

/-- The epilogue and `ret`. Unless it is the function's last, the unwind state is saved before
it and restored after it, so the code that follows it unwinds as the body does. -/
def epilogue (c : CheckedFrameConfig) (last : Bool := true) : Fragment :=
  (geometry c.cfg).epilogueFrag last

/-! ## The prologue's executed indices

The prologue is straight-line code but for the probe loop, whose four instructions after its head
run `q` times. Its run is indexed by executed instruction: `Geometry.proPcs` lists, for each, the
index of its directive in `enterProg` (the loop's head, a label, is never one: the instruction
before it and a taken `cbnz` reach the address of the instruction after it). -/

/-- The loop's iterations' indices, from the instruction after its head: `0, 1, 2, 3` per
iteration. -/
def iterPcs : Nat → List Nat
  | 0 => []
  | r + 1 => [0, 1, 2, 3] ++ iterPcs r

/-- `iterPcs`, tail-recursive, in constant stack. -/
def iterPcsTR (r : Nat) : List Nat := go r []
where
  /-- `n` iterations still to prepend. -/
  go : Nat → List Nat → List Nat
    | 0, acc => acc
    | n + 1, acc => go n ([0, 1, 2, 3] ++ acc)

theorem iterPcsTR.go_eq : ∀ (n i : Nat), go n (iterPcs i) = iterPcs (i + n)
  | 0, _ => rfl
  | n + 1, i => by
    rw [go, show [0, 1, 2, 3] ++ iterPcs i = iterPcs (i + 1) from rfl, go_eq n (i + 1),
      Nat.add_right_comm, Nat.add_assoc]

/-- The compiler evaluates `iterPcs` as `iterPcsTR`. -/
@[csimp] theorem iterPcs_eq_iterPcsTR : @iterPcs = @iterPcsTR := by
  funext r
  have h := iterPcsTR.go_eq r 0
  rw [Nat.zero_add] at h
  exact h.symm

/-- **The indices of a step's code its run executes**, in order: every index, but for the probe
loop, its `movz`/`movk`s once, then its four instructions after the head `q` times. -/
def Step.pcs : Step → List Nat
  | .probeLoop q => List.range (movInto .X16 q).length ++
      (iterPcs q).map ((movInto .X16 q).length + 1 + ·)
  | st => List.range (stepProg defaultProbeLabel st).length

/-- The executed indices of consecutive code segments, each given by its own executed indices
and its length. -/
def segPcs : List (List Nat × Nat) → List Nat
  | [] => []
  | (p, n) :: rest => p ++ (segPcs rest).map (n + ·)

/-- A step's segment: its executed indices and its code's length. -/
def Step.seg (st : Step) : List Nat × Nat := (st.pcs, (stepProg defaultProbeLabel st).length)

namespace Geometry

variable (g : AArch64Asm.Frame.Geometry)

/-- The prologue's segments, in `enterFrag`'s order: the first step, the saves, the
general-purpose save area, the other steps. -/
def enterSegs : List (List Nat × Nat) :=
  let sv := g.saveProg.prog.length
  let gp := g.gpSaveProg.prog.length
  match g.prologue with
  | [] => [(List.range sv, sv), (List.range gp, gp)]
  | s :: rest => s.seg :: (List.range sv, sv) :: (List.range gp, gp) :: rest.map Step.seg

/-- **The prologue's executed indices**: the `n`-th executed instruction's index in
`enterProg`. -/
def proPcs : List Nat := segPcs g.enterSegs

/-- The number of instructions the prologue's run executes. -/
def enterSteps : Nat := g.proPcs.length

/-- The index of the prologue's `n`-th executed instruction; its end, `enterProg`'s length, from
`enterSteps` on. -/
def proPc (n : Nat) : Nat := g.proPcs.getD n g.enterProg.length

end Geometry

/-- The number of instructions the prologue's run executes, for a checked configuration (its
length, unless it loops). -/
def enterSteps (c : CheckedFrameConfig) : Nat := (geometry c.cfg).enterSteps

/-- The index of the prologue's `n`-th executed instruction, for a checked configuration. -/
def proPc (c : CheckedFrameConfig) (n : Nat) : Nat := (geometry c.cfg).proPc n

/-! ## What an instruction writes -/

/-- What an instruction writes, of the general-purpose registers and `sp`. -/
structure Writes where
  /-- The general-purpose registers written. -/
  xregs : List XReg := []
  /-- `sp` is written. -/
  sp : Bool := false
  deriving Repr, Inhabited

namespace Writes

instance : Append Writes where append a b := ⟨a.xregs ++ b.xregs, a.sp || b.sp⟩

/-- A destination `Xn|SP`. -/
def ofSp {w : RegWidth} : RegOrSp w → Writes
  | .low .SP _ => { sp := true }
  | .low (.reg r) _ => { xregs := [r] }

/-- A destination `Xn|XZR` (`xzr` discards the result). -/
def ofZr {w : RegWidth} : RegOrZr w → Writes
  | .low .XZR _ => {}
  | .low (.reg r) _ => { xregs := [r] }

/-- The base writeback of a pre- or post-indexed access (`[b, #o]!`, `[b], #o`). -/
def ofAddr (a : AddrExpr) : Writes :=
  match a.off with
  | .imm { index := some _, .. } => ofSp a.base
  | _ => {}

/-- The base writeback of an access that may be a literal (which has none). -/
def ofAddrOrLit : AddrOrLit → Writes
  | .addr a => ofAddr a
  | .lit _ => {}

/-- What an operation writes: its destination registers, the base register of a pre- or
post-indexed access (unscaled `ldur`/`stur` forms have no writeback), `x30` for `bl`, `blr`,
`pacisp` and `autisp` (a TLS descriptor call is a `blr`). Milestone 20's atomic forms
write their destinations: a load's, a store-exclusive's status, the old value of an atomic memory
operation, and a compare and swap's comparison registers. Flags, memory, the exclusive monitor
and the `pc` are not counted. -/
def ofOp {w : RegWidth} : Operation w → Writes
  | .LDR d a => ofZr d ++ ofAddrOrLit a
  | .STR _ a => ofAddr a
  | .LDUR d _ => ofZr d
  | .STUR _ _ => {}
  | .LDP d₁ d₂ a => ofZr d₁ ++ ofZr d₂ ++ ofAddr a
  | .STP _ _ a => ofAddr a
  | .LDRB d a => ofZr d ++ ofAddr a
  | .LDURB d _ => ofZr d
  | .STRB _ a => ofAddr a
  | .STURB _ _ => {}
  | .LDRSB d a => ofZr d ++ ofAddr a
  | .LDURSB d _ => ofZr d
  | .LDRH d a => ofZr d ++ ofAddr a
  | .LDURH d _ => ofZr d
  | .STRH _ a => ofAddr a
  | .STURH _ _ => {}
  | .LDRSH d a => ofZr d ++ ofAddr a
  | .LDURSH d _ => ofZr d
  | .LDRSW d a => ofZr d ++ ofAddrOrLit a
  | .LDURSW d _ => ofZr d
  | .LDPSW d₁ d₂ a => ofZr d₁ ++ ofZr d₂ ++ ofAddr a
  | .ADD_e d _ _ => ofSp d
  | .ADD_s d _ _ => ofZr d
  | .ADDS_e d _ _ => ofZr d
  | .ADDS_s d _ _ => ofZr d
  | .SUB_e d _ _ => ofSp d
  | .SUB_s d _ _ => ofZr d
  | .SUBS_e d _ _ => ofZr d
  | .SUBS_s d _ _ => ofZr d
  | .ADC d _ _ | .ADCS d _ _ | .SBC d _ _ | .SBCS d _ _ | .SDIV d _ _ | .UDIV d _ _ => ofZr d
  | .MADD d _ _ _ | .MSUB d _ _ _ => ofZr d
  | .SMULH d _ _ | .UMULH d _ _ => ofZr d
  | .SMADDL d _ _ _ | .UMADDL d _ _ _ | .SMSUBL d _ _ _ | .UMSUBL d _ _ _ => ofZr d
  | .AND_i d _ _ => ofSp d
  | .AND_s d _ _ => ofZr d
  | .ANDS_i d _ _ => ofZr d
  | .ANDS_s d _ _ => ofZr d
  | .ORR_i d _ _ => ofSp d
  | .ORR_s d _ _ => ofZr d
  | .ORN_s d _ _ => ofZr d
  | .EOR_i d _ _ => ofSp d
  | .EOR_s d _ _ | .EON_s d _ _ | .BIC_s d _ _ | .BICS_s d _ _ => ofZr d
  | .BFM d _ _ _ | .SBFM d _ _ _ | .UBFM d _ _ _ => ofZr d
  | .CLZ d _ | .CLS d _ | .RBIT d _ | .REV d _ | .REV16 d _ => ofZr d
  | .REV32 d _ => ofZr d
  | .EXTR d _ _ _ => ofZr d
  | .MOVZ d _ _ | .MOVK d _ _ | .MOVN d _ _ => ofZr d
  | .LSLV d _ _ | .LSRV d _ _ | .ASRV d _ _ | .RORV d _ _ => ofZr d
  | .CSEL d _ _ _ | .CSINC d _ _ _ | .CSINV d _ _ _ | .CSNEG d _ _ _ => ofZr d
  | .CCMP_reg _ _ _ _ | .CCMP_imm _ _ _ _ | .CCMN_reg _ _ _ _ | .CCMN_imm _ _ _ _ => {}
  | .ADR d _ | .ADRP d _ => ofZr d
  | .B _ | .B_cond _ _ => {}
  | .BL _ | .BLR _ => { xregs := [.X30] }
  | .BR _ | .RET _ | .RETA _ => {}
  | .CBZ _ _ | .CBNZ _ _ | .TBZ _ _ _ | .TBNZ _ _ _ => {}
  | .NOP | .PRFM _ _ | .BTI _ => {}
  | .PACISP _ | .AUTISP _ => { xregs := [.X30] }
  | .MRS d _ => ofZr d
  | .BRK _ | .UDF _ => {}
  | .DMB _ | .CLREX => {}
  | .LDAR d _ | .LDARB d _ | .LDARH d _ | .LDAPR d _ | .LDAPRB d _ | .LDAPRH d _ => ofZr d
  | .STLR _ _ | .STLRB _ _ | .STLRH _ _ => {}
  | .LDXR d _ | .LDXRB d _ | .LDXRH d _ | .LDAXR d _ | .LDAXRB d _ | .LDAXRH d _ => ofZr d
  | .LDXP d₁ d₂ _ | .LDAXP d₁ d₂ _ => ofZr d₁ ++ ofZr d₂
  | .STXR st _ _ | .STXRB st _ _ | .STXRH st _ _ | .STLXR st _ _ | .STLXRB st _ _
  | .STLXRH st _ _ | .STXP st _ _ _ | .STLXP st _ _ _ => ofZr st
  | .ATOMIC _ _ _ d _ | .ATOMICB _ _ _ d _ | .ATOMICH _ _ _ d _ => ofZr d
  | .CAS _ c _ _ | .CASB _ c _ _ | .CASH _ c _ _ => ofZr c
  | .CASP _ c₁ c₂ _ _ _ => ofZr c₁ ++ ofZr c₂

/-- What an instruction writes (`ofOp`). -/
def ofInstr : Instr → Writes
  | ⟨_, op⟩ => ofOp op

end Writes

/-! ## The body's checks

What `Frame.function` (`AArch64Asm.Frame.Function`) checks of each directive of a body's code
parts. -/

/-- **A frame's dynamic-area context**, computed once per frame (`DynCtx.of`): the frame, its
geometry, its slots as an array (constant-time lookup) and its layout check. The builders
`Frame.dynAlloc`, `alloca`, `mark` and `release` (`AArch64Asm.Frame.Dynamic`) are the `…In`
builders at `DynCtx.of cfg`; `FnPart.ok` builds one context per body, so checking `P` dynamic
parts of a frame of `S` slots walks the slots once, not once per part. -/
structure DynCtx where
  cfg : FrameConfig
  g : Geometry
  slots : Array VerifiedAsm.Frame.SlotSpec
  layout : Except String Unit

/-- The context of `cfg`: `geometry cfg`, the slots and `cfg.check`, each computed once. -/
def DynCtx.of (cfg : FrameConfig) : DynCtx :=
  { cfg, g := geometry cfg, slots := cfg.slots.toArray, layout := cfg.check }

/-- Slot `i` of the context's frame (`slotAt`, from the array). -/
def DynCtx.slot (d : DynCtx) (i : Nat) : VerifiedAsm.Frame.SlotSpec :=
  d.slots[i]?.getD { size := 0 }

@[simp] theorem DynCtx.of_cfg (cfg : FrameConfig) : (DynCtx.of cfg).cfg = cfg := rfl
@[simp] theorem DynCtx.of_g (cfg : FrameConfig) : (DynCtx.of cfg).g = geometry cfg := rfl
@[simp] theorem DynCtx.of_layout (cfg : FrameConfig) :
    (DynCtx.of cfg).layout = cfg.check := rfl
@[simp] theorem DynCtx.of_size (cfg : FrameConfig) :
    (DynCtx.of cfg).slots.size = cfg.slots.length := List.size_toArray
@[simp] theorem DynCtx.of_slot (cfg : FrameConfig) (i : Nat) :
    (DynCtx.of cfg).slot i = VerifiedAsm.Frame.slotAt cfg.slots i := by
  simp [DynCtx.slot, DynCtx.of, VerifiedAsm.Frame.slotAt]

namespace FnPart

/-- The direct branch target of an instruction (`b`, `b.cond`, `cbz`, `cbnz`, `tbz`, `tbnz`),
if it is one. -/
def branchTarget? : Instr → Option ConstExpr
  | ⟨_, .B t⟩ | ⟨_, .B_cond _ t⟩ | ⟨_, .CBZ _ t⟩ | ⟨_, .CBNZ _ t⟩ | ⟨_, .TBZ _ _ t⟩
  | ⟨_, .TBNZ _ _ t⟩ => some t
  | _ => none

/-- The instruction leaves the function by a register: `br`, `ret`, `retaa`, `retab`. -/
def isReturn : Instr → Bool
  | ⟨_, .BR _⟩ | ⟨_, .RET _⟩ | ⟨_, .RETA _⟩ => true
  | _ => false

/-- The instruction is a register branch `br` (allowed in a `dispatch` part). -/
def isBr : Instr → Bool
  | ⟨_, .BR _⟩ => true
  | _ => false

/-- The registers `x19`–`x30`, with their names: the CIE gives each the same-value rule. -/
def rowRegs : List (XReg × String) :=
  [(.X19, "x19"), (.X20, "x20"), (.X21, "x21"), (.X22, "x22"), (.X23, "x23"), (.X24, "x24"),
   (.X25, "x25"), (.X26, "x26"), (.X27, "x27"), (.X28, "x28"), (.X29, "x29"), (.X30, "x30")]

/-- The registers of `x19`–`x30` a body may write in a frame of geometry `g`: each saved
register (its rule is its slot, and the epilogue reloads it), `x30` with a record (its rule is
the record's slot), and `x29` with a record but no frame pointer. With a frame pointer `x29` is
the CFA's base; without a record, `x29` and `x30` keep the same-value rule (and `ret` uses
`x30`). -/
def mayWrite (g : Geometry) : List XReg :=
  g.saveSlots.map (·.1.xreg) ++ (if g.record then [.X30] else []) ++
    (if g.record && g.fpToCfa.isNone then [.X29] else [])

/-- The registers the body must leave as they are, with their names: those of `rowRegs` it may
not write (`mayWrite`). -/
def keeps (g : Geometry) : List (XReg × String) :=
  let may := mayWrite g
  rowRegs.filter fun (r, _) => !may.contains r

/-- What the checks of a body read: the configuration's `leaf`, the registers the body must
leave as they are (`keeps`), the function's entry symbol, the labels the body defines that its
branches may target (`defs`: the code parts'), the frame's dynamic-area context (`DynCtx`: a
dynamic-area part's fragment must be the one its builder makes for it), and how many times each
label of the
dynamic-area parts is defined (`dynCount`: each must be defined once, and none may be a branch's
or a call's target). -/
structure Ctx where
  leaf : Bool
  keep : List (XReg × String)
  entry : Kraken.Label
  defs : Std.HashSet Kraken.Label
  dyn : Frame.DynCtx
  dynCount : Std.HashMap Kraken.Label Nat

/-- **The labels a directive names** (Kraken's `Directive.usedLabels`: an instruction's operands
and a literal load's label; and the symbols under its relocation operators,
`Directive.usedSymbols`: `:got:`, `:got_lo12:`, the TLS ones). -/
def namedLabels (d : Kraken.AArch64.Directive) : List Kraken.Label :=
  Kraken.AArch64.Directive.usedLabels d ++ (Kraken.AArch64.Directive.usedSymbols d).map (·.2)

/-- A name with one of the frame code's reserved prefixes (`probePrefix`, `okPrefix`). -/
def isReservedName (l : Kraken.Label) : Bool := isProbeName l || isOkName l

/-- The first label with a reserved prefix that a directive names (`namedLabels`), if any. -/
def reservedMention (d : Kraken.AArch64.Directive) : Option Kraken.Label :=
  (namedLabels d).find? isReservedName

/-- Why a direct call `bl t` breaks the body's obligations: its target must be exactly a label
(no addend, literal or `.`-relative displacement), and not one this function defines, except
its own entry `cx.entry` (a recursive call enters the function at its prologue, as any caller
does), nor a label of a dynamic-area part (`cx.dynCount`). A call to a reserved label (a
prologue's probe loop or a protector check's) is refused before, as any mention of one
(`reservedMention`). A call to a label of the body would run the body's code as a callee's, with
the frame's `sp`, CFA and epilogue for a frame already set up; one into a dynamic-area part
would also enter it past its checks. -/
def callProblem (cx : Ctx) (d : Kraken.AArch64.Directive) : Kraken.AArch64.ConstExpr →
    Option String
  | .label l =>
    if l == cx.entry then none
    else if cx.defs.contains l || cx.dynCount.contains l then
      some s!"a call to {l}, a label of the function's body: {Print.directive d}"
    else none
  | _ => some s!"a call whose target is not exactly a label: {Print.directive d}"

/-- Why a branch to the label `l` breaks the body's obligations: it must be a `.L` local label
that the body defines. `what` names the branch in the message. -/
def targetProblem (cx : Ctx) (what : String) (l : Kraken.Label) : Option String :=
  if !Names.isLocalLabel l then
    some s!"a branch to {l}, which is not a .L local label: {what}"
  else if !cx.defs.contains l then
    some s!"a branch to {l}, which the body does not define: {what}"
  else none

/-- Why a directive of a code part breaks the body's obligations (see the module docstring),
in the context `cx`; `none` if it does not. With `br` (a `dispatch` part), a `br` is allowed. -/
def directiveProblem (cx : Ctx) (br : Bool := false) : Kraken.AArch64.Directive → Option String
  | .byteArray _ => some "data (raw bytes) in a code part"
  | .word n _ => some s!"data (a {n}-byte word) in a code part"
  | .label l =>
    if isProbeName l then
      some s!"a definition of {l}: the prefix {probePrefix} is reserved for the prologue's probe \
        loop"
    else if isOkName l then
      some s!"a definition of {l}: the prefix {okPrefix} is reserved for the stack \
        protector's checks"
    else none
  | d@(.instr i) =>
    let w := Writes.ofInstr i
    if cx.leaf && isCall d then some s!"a call in a leaf function: {Print.directive d}"
    else if isReturn i && !(br && isBr i) then
      some s!"a return or register branch in the body: {Print.directive d}"
    else if w.sp then some s!"a write to sp in the body: {Print.directive d}"
    else if let some (_, n) := cx.keep.find? (w.xregs.contains ·.1) then
      some s!"a write to {n}, which the body must keep: {Print.directive d}"
    else if let some l := reservedMention d then
      some s!"a mention of {l}, whose prefix is reserved for the frame code (the prologue's \
        probe loop, {probePrefix}, or the stack protector's checks, {okPrefix}): \
        {Print.directive d}"
    else if let ⟨_, .BL t⟩ := i then callProblem cx d t
    else match branchTarget? i with
      | none => none
      | some (.label l) => targetProblem cx (Print.directive d) l
      | some _ =>
        some s!"a branch whose target is not exactly a label of the body: {Print.directive d}"

end FnPart

end Frame

end AArch64Asm
