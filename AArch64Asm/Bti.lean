/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.AArch64.Syntax

/-!
# BTI: branch types and landing pads (AArch64)

Milestone 21, step 21.9 (decision 45, Q1 a: BTI is modelled here, not in Kraken). Kraken executes
`bti` as `nop` and has no `PSTATE.BTYPE` and no guarded pages (`docs/KRAKEN.md`, gap L4), so
nothing in a Kraken run says whether an indirect branch would fault. This module states the
architecture's rule as a relation on instructions, which the whole-object check
(`AArch64Asm.Bti.btiIssues`), the frame's entry pad (`AArch64Asm.Frame.functionWith`) and the
jump table's landing theorem (`AArch64Asm.Jump.dispatch_lands_compatible`) are stated against.

**The hardware rule** (Arm ARM, `BTypeCompatible`, `BTypeCompatible_BTI`,
`BTypeCompatible_PACIXSP`). An indirect branch sets `PSTATE.BTYPE` for the next instruction:
`blr` (and `blraa`…) sets `10`; `br x16` and `br x17` set `01`; any other `br` sets `11` when the
branch is on a guarded page and `01` when it is not; a return (`ret`, `retaa`) and every other
instruction set `00`. On a guarded page, an instruction executed with a nonzero `BTYPE` faults
(Branch Target exception) unless it is compatible with it:

| instruction | `00` | `01` | `10` | `11` |
|---|---|---|---|---|
| `bti c` | yes | yes | yes | no |
| `bti j` | yes | yes | no | yes |
| `bti jc` | yes | yes | yes | yes |
| bare `bti` (hint 32) | yes | no | no | no |
| `paciasp`, `pacibsp` | yes | yes | yes | only if `SCTLR_ELx.BT` is 0 |
| `brk`, `hlt` | yes | yes | yes | yes |
| anything else | yes | no | no | no |

That is `hwCompat`, whose `bt` is the `SCTLR_ELx.BT` bit of the executing level (`BT0` at EL0).
Linux sets `SCTLR_EL1.BT0` (`bti_enable` in `arch/arm64/kernel/cpufeature.c`, "forbid other BRs
using other registers to jump onto a PACIxSP instruction"), as QEMU's user mode does; the 21.0
probes measured `br x0` to `paciasp` faulting under QEMU 10.2.1 and 11.1.4 `-cpu max`, and
`br x16` and `blr x0` to it running.

**The relation the proofs use** is `compat`: `hwCompat` for `bt = true` without `brk` (the
program never relies on a breakpoint as a landing pad). It is sufficient for either value of the
bit (`compat_hw`), and with `bt = true`, Linux's, it is exact but for `brk` (`compat_iff_hw`).

**Which `BTYPE` a branch sets** is `btypeOf`, the worst case: every `br` other than through
`x16`/`x17` is taken to be on a guarded page (`11`), so an unguarded caller is never stricter
(it sets `01`, which every pad `compat` accepts for `11` also accepts: `compat_b01_of_b11`).
`isEntryPad` is a pad for both `01` and `10` (`bti c`, `bti jc`, `paciasp`, `pacibsp`): an
address that other code reaches by `blr` or `br x16`/`br x17` (assumption BT1, GCC's convention).
`isJumpPad` is a pad for every `br` (`01` and `11`: `bti j`, `bti jc`), what a jump table's cases
need, and is exactly `Program.LandingPads`' `AArch64.isBtiJ` (`isBtiJ_eq_isJumpPad`).
-/

@[expose] public section

namespace AArch64Asm

open Kraken.AArch64

/-- **`PSTATE.BTYPE`**, the branch type an instruction sets for the next one: `00` (no
indirect branch), `01`, `10` (`blr`) and `11`. -/
inductive Btype where
  | b00 | b01 | b10 | b11
  deriving DecidableEq, Repr, Inhabited

namespace Bti

/-- What an instruction is to the landing rule: one of the four `bti` forms, `paciasp` or
`pacibsp`, `brk`, or anything else. -/
inductive PadKind where
  | btiC | btiJ | btiJC | btiBare | pac | brk | other
  deriving DecidableEq, Repr

/-- The landing kind of an instruction. -/
def padKind : Instr → PadKind
  | ⟨_, .BTI (some .C)⟩ => .btiC
  | ⟨_, .BTI (some .J)⟩ => .btiJ
  | ⟨_, .BTI (some .JC)⟩ => .btiJC
  | ⟨_, .BTI none⟩ => .btiBare
  | ⟨_, .PACISP _⟩ => .pac
  | ⟨_, .BRK _⟩ => .brk
  | _ => .other

/-- The landing rule on kinds (Arm ARM `BTypeCompatible`), `bt` being `SCTLR_ELx.BT`. -/
def hwKind (bt : Bool) : PadKind → Btype → Bool
  | _, .b00 => true
  | .btiC, b => b != .b11
  | .btiJ, b => b != .b10
  | .btiJC, _ => true
  | .pac, b => b != .b11 || !bt
  | .brk, _ => true
  | .btiBare, _ | .other, _ => false

/-- **The architecture's landing rule** (Arm ARM `BTypeCompatible`, `BTypeCompatible_BTI`,
`BTypeCompatible_PACIXSP`): whether `i`, executed on a guarded page with `BTYPE = b`, is
compatible with it, `bt` being `SCTLR_ELx.BT` of the executing level (see the module
documentation). -/
def hwCompat (bt : Bool) (i : Instr) (b : Btype) : Bool := hwKind bt (padKind i) b

/-- The relation of the proofs on kinds: `hwKind true` without `brk`. -/
def compatKind : PadKind → Btype → Bool
  | _, .b00 => true
  | .btiC, b => b != .b11
  | .btiJ, b => b != .b10
  | .btiJC, _ => true
  | .pac, b => b != .b11
  | .btiBare, _ | .brk, _ | .other, _ => false

/-- **The landing relation of the proofs** (sufficient): `i` is compatible with `BTYPE = b`
whatever `SCTLR_ELx.BT` is (`compat_hw`). `bti c` admits `00`, `01` and `10`; `bti j` admits
`00`, `01` and `11`; `bti jc` admits all four; `paciasp` and `pacibsp` admit `00`, `01` and
`10`; bare `bti` and every other instruction only `00`. `brk` is not counted as a pad. -/
def compat (i : Instr) (b : Btype) : Bool := compatKind (padKind i) b

/-- `brk`, which the hardware accepts after any branch and `compat` does not count. -/
def isBrk (i : Instr) : Bool := padKind i == .brk

/-- What an instruction is to the branch-type rule: `blr`, `br x16`/`br x17`, another `br`, a
return, or anything else. -/
inductive BrKind where
  | blr | brVeneer | br | ret | other
  deriving DecidableEq, Repr

/-- The branch kind of an instruction. -/
def brKind : Instr → BrKind
  | ⟨_, .BLR _⟩ => .blr
  | ⟨_, .BR (.low (.reg .X16) _)⟩ | ⟨_, .BR (.low (.reg .X17) _)⟩ => .brVeneer
  | ⟨_, .BR _⟩ => .br
  | ⟨_, .RET _⟩ | ⟨_, .RETA _⟩ => .ret
  | _ => .other

/-- **`br`** (any register, `xzr` included). -/
def isBr (i : Instr) : Bool := brKind i == .brVeneer || brKind i == .br

/-- **`br x16` or `br x17`**, the veneer registers (AAPCS64 "Use of IP0 and IP1"), which set
`BTYPE = 01` from any page. -/
def isVeneerBr (i : Instr) : Bool := brKind i == .brVeneer

/-- The branch type of a branch kind, in the worst case. -/
def btypeKind : BrKind → Option Btype
  | .blr => some .b10
  | .brVeneer => some .b01
  | .br => some .b11
  | .ret => some .b00
  | .other => none

/-- **The branch type an instruction sets**, in the worst case (a guarded source page): `blr`
`10`, `br x16`/`br x17` `01`, every other `br` `11`, `ret`/`retaa`/`retab` `00`; `none` for an
instruction that is not an indirect branch (it sets `00` too). -/
def btypeOf (i : Instr) : Option Btype := btypeKind (brKind i)

/-- **A function-entry pad**: compatible with `01` and `10`, the branch types a call (`blr`) and a
veneer or tail call (`br x16`, `br x17`) set: `bti c`, `bti jc`, `paciasp`, `pacibsp`. -/
def isEntryPad (i : Instr) : Bool := compat i .b01 && compat i .b10

/-- **A jump pad**: compatible with every branch type a `br` sets (`01` and `11`): `bti j`,
`bti jc`. -/
def isJumpPad (i : Instr) : Bool := compat i .b01 && compat i .b11

/-- `bti c`. -/
def btiC : Instr := ⟨.W64, .BTI (some .C)⟩

/-- `bti j`. -/
def btiJ : Instr := ⟨.W64, .BTI (some .J)⟩

/-- `bti jc`. -/
def btiJC : Instr := ⟨.W64, .BTI (some .JC)⟩

/-! ## The relation's lemmas, by `decide` over the kinds -/

/-- Every instruction is compatible with `00`: a return, a direct branch or straight-line code
never faults on its target. -/
@[simp] theorem compat_b00 (i : Instr) : compat i .b00 = true := by
  unfold compat; cases padKind i <;> rfl

theorem compat_btiC (b : Btype) : compat btiC b = (b != .b11) := by cases b <;> rfl
theorem compat_btiJ (b : Btype) : compat btiJ b = (b != .b10) := by cases b <;> rfl
theorem compat_btiJC (b : Btype) : compat btiJC b = true := by cases b <;> rfl
theorem compat_btiBare (b : Btype) : compat ⟨.W64, .BTI none⟩ b = (b == .b00) := by
  cases b <;> rfl
theorem compat_pacisp (k : PACKey) (b : Btype) : compat ⟨.W64, .PACISP k⟩ b = (b != .b11) := by
  cases b <;> rfl

/-- **`compat` is sufficient**: whatever `SCTLR_ELx.BT` is, an instruction `compat` admits after
`BTYPE = b` is one the hardware admits. -/
theorem compat_hw {i : Instr} {b : Btype} (h : compat i b = true) (bt : Bool) :
    hwCompat bt i b = true := by
  unfold compat at h; unfold hwCompat
  revert h; generalize padKind i = k
  cases k <;> cases b <;> cases bt <;> decide

/-- **`compat` is exact for `SCTLR_ELx.BT = 1`** (Linux, QEMU's user mode), `brk` aside: the
hardware admits `i` after `BTYPE = b` exactly when `compat` does or `i` is `brk`. -/
theorem compat_iff_hw (i : Instr) (b : Btype) :
    hwCompat true i b = (compat i b || isBrk i) := by
  unfold hwCompat compat isBrk
  generalize padKind i = k
  cases k <;> cases b <;> decide

/-- **`paciasp` is not a jump pad** under `SCTLR_ELx.BT = 1`: after a `br` through a register other
than `x16`/`x17` on a guarded page (`11`) it faults, which the 21.0 probes measured. Under
`BT = 0` it would land. -/
theorem pacisp_b11 (k : PACKey) (bt : Bool) : hwCompat bt ⟨.W64, .PACISP k⟩ .b11 = !bt := by
  cases bt <;> rfl

/-- A pad for `11` is a pad for `01`: an unguarded caller's `br` (which sets `01`) is never
stricter than a guarded one's. -/
theorem compat_b01_of_b11 {i : Instr} (h : compat i .b11 = true) : compat i .b01 = true := by
  unfold compat at h ⊢; revert h; generalize padKind i = k
  cases k <;> decide

theorem isEntryPad_btiC : isEntryPad btiC = true := rfl
theorem isEntryPad_btiJC : isEntryPad btiJC = true := rfl
theorem isEntryPad_pacisp (k : PACKey) : isEntryPad ⟨.W64, .PACISP k⟩ = true := rfl
theorem isJumpPad_btiJ : isJumpPad btiJ = true := rfl
theorem isJumpPad_btiJC : isJumpPad btiJC = true := rfl

/-- `bti c` and `paciasp` are not jump pads, and `bti j` is not an entry pad. -/
theorem isJumpPad_btiC : isJumpPad btiC = false := rfl
theorem isJumpPad_pacisp (k : PACKey) : isJumpPad ⟨.W64, .PACISP k⟩ = false := rfl
theorem isEntryPad_btiJ : isEntryPad btiJ = false := rfl

/-- **An entry pad lands every call and veneer branch**: an instruction setting `10` (`blr`) or
`01` (`br x16`, `br x17`). -/
theorem isEntryPad_compat {i : Instr} (h : isEntryPad i = true) {b : Btype}
    (hb : b = .b10 ∨ b = .b01) : compat i b = true := by
  simp only [isEntryPad, Bool.and_eq_true] at h
  rcases hb with rfl | rfl
  · exact h.2
  · exact h.1

/-- **The branch type of a `br`** is `01` (`x16`, `x17`) or `11`. -/
theorem btypeOf_br {i : Instr} (h : isBr i = true) :
    btypeOf i = some .b01 ∨ btypeOf i = some .b11 := by
  unfold isBr at h; unfold btypeOf; revert h; generalize brKind i = k
  cases k <;> decide

/-- **The branch type of `blr`** is `10`. -/
theorem btypeOf_blr (r : RegOrZr .W64) : btypeOf ⟨.W64, .BLR r⟩ = some .b10 := rfl

/-- **A jump pad lands every `br`**, whatever its register and page. -/
theorem isJumpPad_compat {i j : Instr} (h : isJumpPad i = true) (hj : isBr j = true) {b : Btype}
    (hb : btypeOf j = some b) : compat i b = true := by
  simp only [isJumpPad, Bool.and_eq_true] at h
  rcases btypeOf_br hj with h' | h' <;> rw [h'] at hb <;> cases hb
  · exact h.1
  · exact h.2

/-- A jump pad is `bti j` or `bti jc` (by its kind). -/
theorem isJumpPad_kind (i : Instr) :
    isJumpPad i = (padKind i == .btiJ || padKind i == .btiJC) := by
  unfold isJumpPad compat; generalize padKind i = k
  cases k <;> rfl

/-- An entry pad is `bti c`, `bti jc`, `paciasp` or `pacibsp` (by its kind). -/
theorem isEntryPad_kind (i : Instr) :
    isEntryPad i = (padKind i == .btiC || padKind i == .btiJC || padKind i == .pac) := by
  unfold isEntryPad compat; generalize padKind i = k
  cases k <;> rfl

end Bti

end AArch64Asm
