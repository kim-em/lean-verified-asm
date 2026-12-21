/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Decode.Basic
public import AArch64Asm.Feature

/-!
# The Arm ARM's tables for the atomic forms' classes

The specification the class theorems of milestone 20, step 20.6b
(`AArch64Asm.Decode.Inverse.AtomicClass`) hold the decoder and the checker to. Every table
here is written from the Arm ARM's A64 encoding index and its instruction pages, not from
the decoder (`AArch64Asm.Decode.Atomic`) or the encoder (`AArch64Asm.Encode.Atomic`), and
that includes the register numbering. `gprs` lists the general registers in the order of
their architectural numbers. A register field `n` is the operand `gprZr w n` or `gprSp w n`
(31 the zero register or `sp`, as the position says), and an operand's field is `gprNo` or
`baseNo`. The decoder's `zr`, `sp` and the encoder's `zrNum`, `spNum` are proved to agree
with them, in `AArch64Asm.Decode.Inverse.AtomicClass`.

* **Raw words.** Three classes, each by its fields:
  - `exclSpec`: "Load/store exclusive register", "Load/store exclusive pair", "Compare and
    swap pair", "Load/store ordered" and "Compare and swap", `size 001000 o2 L o1 Rs o0 Rt2 Rn
    Rt`: a row for each value of the small fields `size o2 L o1 o0` (64), each a form or
    `none`, and the form's condition on the register fields `Rs Rt2 Rn Rt`;
  - `lseSpec`: "Atomic memory operations", `size 111 0 00 A R 1 Rs o3 opc 00 Rn Rt`: a row for
    each value of `size A R o3 opc` (256). This is the integer slice, `VR` (bit 26) clear; the
    `VR = 1` forms (`ldfadda` and its kin) are outside step 20.5;
  - `barrierSpec`: "Barriers", `11010101000000110011 CRm op2 Rt`: `dmb` and `clrex`.

  `atomicClass` is the three classes' words, and `exclPack`, `lsePack` and `barrierPack` lay
  the fields out as the class's word.
* **Typed instructions.** `atomicForm` names the 34 constructors of step 20.5; for each,
  `legal` is the Arm ARM's condition on its registers, `specWord` its word, packed from the
  same fields as the rows give them, and `specFeatures` the features it needs (from the
  constructor alone, not `AArch64Asm.features`). `refusal` is the encoder error the checker
  must give an instruction that is not `legal`.

Kraken's subset leaves out encodings the Arm ARM has: these are rows of `none`. They are
`ldlar`/`stllr` (FEAT_LOR); `ldsmax`, `ldsmin`, `ldumax` and `ldumin`; the `o3 = 1`
operations other than `swp` (`opc = 000`) and `ldapr` (`opc = 100` with `A = 1`, `R = 0`,
`Rs = 11111`), such as `st64b`; `dsb`, `isb` and `sb`; `dmb` with no option name (`CRm` 0, 4,
8 and 12); and `clrex` with an immediate other than 15. A register field the Arm ARM marks
`(1)` or fixes at `11111` must be 31. Encodings the Arm ARM makes CONSTRAINED UNPREDICTABLE are `none` too.
These are a store-exclusive whose status register is a transferred register, or the base
other than `sp`, and a load-exclusive pair into one register twice. So is `casp` with an odd
register, which the Arm ARM makes UNDEFINED.
-/

@[expose] public section

namespace AArch64Asm.Decode.Spec

open Kraken.AArch64
open AArch64Asm.Encode (EncodeError)

/-! ## Registers -/

/-- The general registers in the order of their architectural numbers: `Xn` (and `Wn`, its
low half) is the Arm ARM's register `n`, `X[n]`, for `n` from 0 to 30. Number 31 is not a
general register: it is `XZR`/`WZR` or `SP`, as the operand's position says. -/
def gprs : List XReg :=
  [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15,
    .X16, .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29, .X30]

/-- The operand of register field `n` in a position where 31 is the zero register. -/
def gprZr (w : RegWidth) (n : Nat) : RegOrZr w :=
  .low (match gprs[n]? with | some r => .reg r | none => .XZR) w

/-- The operand of register field `n` in a position where 31 is the stack pointer. -/
def gprSp (w : RegWidth) (n : Nat) : RegOrSp w :=
  .low (match gprs[n]? with | some r => .reg r | none => .SP) w

/-- The register field of an operand in a zero-register position. -/
def gprNo {w : RegWidth} : RegOrZr w → Nat
  | .low (.reg r) _ => gprs.idxOf r
  | .low .XZR _ => 31

/-- The register field of an operand in a stack-pointer position. -/
def baseNo {w : RegWidth} : RegOrSp w → Nat
  | .low (.reg r) _ => gprs.idxOf r
  | .low .SP _ => 31

/-! ## Fields -/

/-- The ordering of an acquire bit (`A`, or `L` in the exclusive class) and a release bit
(`R`, or `o0`): no suffix, `A`, `L` or `AL`. -/
def ordering : Nat → Nat → AtomicOrder
  | 0, 0 => .plain
  | 1, 0 => .acquire
  | 0, 1 => .release
  | _, _ => .acquireRelease

/-- The acquire bit of an ordering (`A`). -/
def acqBit : AtomicOrder → Nat
  | .plain => 0 | .acquire => 1 | .release => 0 | .acquireRelease => 1

/-- The release bit of an ordering (`R`). -/
def relBit : AtomicOrder → Nat
  | .plain => 0 | .acquire => 0 | .release => 1 | .acquireRelease => 1

/-- `DMB`'s option of `CRm`, the Arm ARM's table (`none`: no name). -/
def dmbOption : Nat → Option BarrierOp
  | 0b1111 => some .SY | 0b1110 => some .ST | 0b1101 => some .LD
  | 0b1011 => some .ISH | 0b1010 => some .ISHST | 0b1001 => some .ISHLD
  | 0b0111 => some .NSH | 0b0110 => some .NSHST | 0b0101 => some .NSHLD
  | 0b0011 => some .OSH | 0b0010 => some .OSHST | 0b0001 => some .OSHLD
  | _ => none

/-- `DMB`'s `CRm` of an option, the same table. -/
def dmbCRm : BarrierOp → Nat
  | .SY => 0b1111 | .ST => 0b1110 | .LD => 0b1101
  | .ISH => 0b1011 | .ISHST => 0b1010 | .ISHLD => 0b1001
  | .NSH => 0b0111 | .NSHST => 0b0110 | .NSHLD => 0b0101
  | .OSH => 0b0011 | .OSHST => 0b0010 | .OSHLD => 0b0001

/-- An atomic memory operation's `o3` (`SWP` is the one with `o3 = 1`). -/
def amoO3 : AtomicOp → Nat
  | .ADD => 0 | .CLR => 0 | .EOR => 0 | .SET => 0 | .SWP => 1

/-- An atomic memory operation's `opc`. -/
def amoOpc : AtomicOp → Nat
  | .ADD => 0b000 | .CLR => 0b001 | .EOR => 0b010 | .SET => 0b011 | .SWP => 0b000

/-- The `size` of a W (`10`) or X (`11`) register access. -/
def wordSize : RegWidth → Nat
  | .W32 => 0b10 | .W64 => 0b11

/-- `casp`'s `sz` (the low bit of `size`): W `0`, X `1`. -/
def pairSz : RegWidth → Nat
  | .W32 => 0 | .W64 => 1

/-- The instruction of an access of `2 ^ size` bytes: the byte form `b` (`size = 00`), the
halfword form `h` (`01`), or the register form `r` at W (`10`) or X (`11`). -/
def sized (size : Nat) (b h : Operation .W32) (r : (w : RegWidth) → Operation w) : Instr :=
  match size with
  | 0 => ⟨.W32, b⟩
  | 1 => ⟨.W32, h⟩
  | 2 => ⟨.W32, r .W32⟩
  | _ => ⟨.W64, r .W64⟩

/-- The instruction of a W (`sz = 0`) or X (`sz = 1`) form `r`. -/
def bySz (sz : Nat) (r : (w : RegWidth) → Operation w) : Instr :=
  match sz with
  | 0 => ⟨.W32, r .W32⟩
  | _ => ⟨.W64, r .W64⟩

/-- `p`'s form `i`, or `none`. -/
def onlyIf (p : Prop) [Decidable p] (i : Instr) : Option Instr := if p then some i else none

/-! ## Raw words -/

/-- "Load/store exclusive register", "Load/store exclusive pair", "Compare and swap pair",
"Load/store ordered" and "Compare and swap": `size 001000 o2 L o1 Rs o0 Rt2 Rn Rt`, by its
fields, with the base `[Xn|SP]` of `Rn`.

* `o2 = 0, o1 = 0`, the exclusive register forms, `L` load and `o0` acquire or release
  (`STXR`, `STLXR`, `LDXR`, `LDAXR`, by `size`). `Rt2` is `(1)`, and so is `Rs` in a load.
  A store is CONSTRAINED UNPREDICTABLE if `s == t || (s == n && n != 31)`.
* `o2 = 0, o1 = 1`: with `size = 0x`, `CASP` (`sz`, `size<0>`, the width, `L` acquire, `o0`
  release), `Rt2 = 11111`, UNDEFINED if `Rs<0>` or `Rt<0>` is set; with `size = 1x`, the
  exclusive pair forms (`STXP`, `STLXP`, `LDXP`, `LDAXP`, `size<0>` the width). `Rs` is `(1)`
  in a load, which is CONSTRAINED UNPREDICTABLE if `t == t2`; a store is if `s == t || s == t2
  || (s == n && n != 31)`.
* `o2 = 1, o1 = 0`: "Load/store ordered", `L` load: `o0 = 1` is `STLR` and `LDAR`, `o0 = 0`
  `STLLR` and `LDLAR` (FEAT_LOR). `Rs` and `Rt2` are `(1)`.
* `o2 = 1, o1 = 1`: `CAS` (`L` acquire, `o0` release, by `size`), `Rt2 = 11111`. -/
def exclSpec (size o2 l o1 rs o0 rt2 rn rt : Nat) : Option Instr :=
  let a : BaseAddrExpr := ⟨gprSp .W64 rn⟩
  let storeOk : Prop := ¬ (rs = rt ∨ (rs = rn ∧ rn ≠ 31))
  let pairStoreOk : Prop := ¬ (rs = rt ∨ rs = rt2 ∨ (rs = rn ∧ rn ≠ 31))
  match o2, o1, l, o0 with
  | 0, 0, 0, 0 => onlyIf (rt2 = 31 ∧ storeOk) <| sized size
      (.STXRB (gprZr _ rs) (gprZr _ rt) a) (.STXRH (gprZr _ rs) (gprZr _ rt) a)
      fun w => .STXR (gprZr _ rs) (gprZr w rt) a
  | 0, 0, 0, _ => onlyIf (rt2 = 31 ∧ storeOk) <| sized size
      (.STLXRB (gprZr _ rs) (gprZr _ rt) a) (.STLXRH (gprZr _ rs) (gprZr _ rt) a)
      fun w => .STLXR (gprZr _ rs) (gprZr w rt) a
  | 0, 0, _, 0 => onlyIf (rs = 31 ∧ rt2 = 31) <| sized size
      (.LDXRB (gprZr _ rt) a) (.LDXRH (gprZr _ rt) a) fun w => .LDXR (gprZr w rt) a
  | 0, 0, _, _ => onlyIf (rs = 31 ∧ rt2 = 31) <| sized size
      (.LDAXRB (gprZr _ rt) a) (.LDAXRH (gprZr _ rt) a) fun w => .LDAXR (gprZr w rt) a
  | 0, _, l, o0 =>
    if size < 2 then
      onlyIf (rt2 = 31 ∧ rs % 2 = 0 ∧ rt % 2 = 0) <| bySz (size % 2) fun w =>
        .CASP (ordering l o0) (gprZr w rs) (gprZr w (rs + 1)) (gprZr w rt) (gprZr w (rt + 1)) a
    else match l, o0 with
      | 0, 0 => onlyIf pairStoreOk <| bySz (size % 2) fun w =>
          .STXP (gprZr _ rs) (gprZr w rt) (gprZr w rt2) a
      | 0, _ => onlyIf pairStoreOk <| bySz (size % 2) fun w =>
          .STLXP (gprZr _ rs) (gprZr w rt) (gprZr w rt2) a
      | _, 0 => onlyIf (rs = 31 ∧ rt ≠ rt2) <| bySz (size % 2) fun w =>
          .LDXP (gprZr w rt) (gprZr w rt2) a
      | _, _ => onlyIf (rs = 31 ∧ rt ≠ rt2) <| bySz (size % 2) fun w =>
          .LDAXP (gprZr w rt) (gprZr w rt2) a
  | _, 0, _, 0 => none
  | _, 0, 0, _ => onlyIf (rs = 31 ∧ rt2 = 31) <| sized size
      (.STLRB (gprZr _ rt) a) (.STLRH (gprZr _ rt) a) fun w => .STLR (gprZr w rt) a
  | _, 0, _, _ => onlyIf (rs = 31 ∧ rt2 = 31) <| sized size
      (.LDARB (gprZr _ rt) a) (.LDARH (gprZr _ rt) a) fun w => .LDAR (gprZr w rt) a
  | _, _, l, o0 => onlyIf (rt2 = 31) <| sized size
      (.CASB (ordering l o0) (gprZr _ rs) (gprZr _ rt) a)
      (.CASH (ordering l o0) (gprZr _ rs) (gprZr _ rt) a)
      fun w => .CAS (ordering l o0) (gprZr w rs) (gprZr w rt) a

/-- "Atomic memory operations": `size 111 0 00 A R 1 Rs o3 opc 00 Rn Rt`, by its fields, with
the base `[Xn|SP]` of `Rn`. `o3 = 0` is `LDADD` (`opc = 000`), `LDCLR` (`001`), `LDEOR`
(`010`) and `LDSET` (`011`), then `LDSMAX`, `LDSMIN`, `LDUMAX` and `LDUMIN`; `o3 = 1, opc =
000` is `SWP`; and `o3 = 1, opc = 100` with `A = 1, R = 0` and `Rs = 11111` is `LDAPR` (by
`size`). The operations have every ordering (`A` acquire, `R` release) and any registers. -/
def lseSpec (size a r rs o3 opc rn rt : Nat) : Option Instr :=
  let b : BaseAddrExpr := ⟨gprSp .W64 rn⟩
  let amo (op : AtomicOp) : Option Instr := some <| sized size
    (.ATOMICB op (ordering a r) (gprZr _ rs) (gprZr _ rt) b)
    (.ATOMICH op (ordering a r) (gprZr _ rs) (gprZr _ rt) b)
    fun w => .ATOMIC op (ordering a r) (gprZr w rs) (gprZr w rt) b
  match o3, opc with
  | 0, 0b000 => amo .ADD
  | 0, 0b001 => amo .CLR
  | 0, 0b010 => amo .EOR
  | 0, 0b011 => amo .SET
  | 0, _ => none
  | _, 0b000 => amo .SWP
  | _, 0b100 => onlyIf (a = 1 ∧ r = 0 ∧ rs = 31) <| sized size
      (.LDAPRB (gprZr _ rt) b) (.LDAPRH (gprZr _ rt) b) fun w => .LDAPR (gprZr w rt) b
  | _, _ => none

/-- "Barriers": `11010101000000110011 CRm op2 Rt`, by its fields. `Rt` is fixed at `11111`
(the encoding index makes `Rt ≠ 11111` unallocated), not a `(1)` field. `op2 = 010`
is `CLREX #CRm`, of which Kraken has the bare `clrex` (`CRm = 1111`); `op2 = 101` is `DMB`
with the option of `CRm`; the others (`DSB`, `ISB`, `SB`, …) are none of these forms. -/
def barrierSpec (crm op2 rt : Nat) : Option Instr :=
  if rt ≠ 31 then none
  else match op2 with
    | 0b010 => onlyIf (crm = 0b1111) ⟨.W64, .CLREX⟩
    | 0b101 => (dmbOption crm).map fun o => ⟨.W64, .DMB o⟩
    | _ => none

/-- The exclusive class's word of its fields. -/
def exclPack (size o2 l o1 rs o0 rt2 rn rt : Nat) : Nat :=
  size * 2 ^ 30 + 0b001000 * 2 ^ 24 + o2 * 2 ^ 23 + l * 2 ^ 22 + o1 * 2 ^ 21 + rs * 2 ^ 16 +
    o0 * 2 ^ 15 + rt2 * 2 ^ 10 + rn * 2 ^ 5 + rt

/-- The atomic memory operations' word of their fields. -/
def lsePack (size a r rs o3 opc rn rt : Nat) : Nat :=
  size * 2 ^ 30 + 0b111000 * 2 ^ 24 + a * 2 ^ 23 + r * 2 ^ 22 + 1 * 2 ^ 21 + rs * 2 ^ 16 +
    o3 * 2 ^ 15 + opc * 2 ^ 12 + rn * 2 ^ 5 + rt

/-- The barrier class's word of its fields. -/
def barrierPack (crm op2 rt : Nat) : Nat :=
  0b11010101000000110011 * 2 ^ 12 + crm * 2 ^ 8 + op2 * 2 ^ 5 + rt

/-- The words of the three classes: "Load/store exclusive" and its neighbours (bits 29:24 =
`001000`), "Atomic memory operations" (bits 29:24 = `111000`, so `VR = 0`, the integer slice;
bit 21 set, bits 11:10 clear)
and "Barriers" (bits 31:12 = `11010101000000110011`). -/
def atomicClass (x : Nat) : Prop :=
  field x 24 6 = 0b001000 ∨ (field x 24 6 = 0b111000 ∧ field x 21 1 = 1 ∧ field x 10 2 = 0) ∨
    field x 12 20 = 0b11010101000000110011

/-! ## Typed instructions -/

/-- The constructors of step 20.5 (34). -/
def atomicForm : Instr → Bool
  | ⟨_, .DMB _⟩ | ⟨_, .CLREX⟩
  | ⟨_, .LDAR ..⟩ | ⟨_, .LDARB ..⟩ | ⟨_, .LDARH ..⟩
  | ⟨_, .STLR ..⟩ | ⟨_, .STLRB ..⟩ | ⟨_, .STLRH ..⟩
  | ⟨_, .LDAPR ..⟩ | ⟨_, .LDAPRB ..⟩ | ⟨_, .LDAPRH ..⟩
  | ⟨_, .LDXR ..⟩ | ⟨_, .LDXRB ..⟩ | ⟨_, .LDXRH ..⟩
  | ⟨_, .LDAXR ..⟩ | ⟨_, .LDAXRB ..⟩ | ⟨_, .LDAXRH ..⟩
  | ⟨_, .STXR ..⟩ | ⟨_, .STXRB ..⟩ | ⟨_, .STXRH ..⟩
  | ⟨_, .STLXR ..⟩ | ⟨_, .STLXRB ..⟩ | ⟨_, .STLXRH ..⟩
  | ⟨_, .LDXP ..⟩ | ⟨_, .LDAXP ..⟩ | ⟨_, .STXP ..⟩ | ⟨_, .STLXP ..⟩
  | ⟨_, .ATOMIC ..⟩ | ⟨_, .ATOMICB ..⟩ | ⟨_, .ATOMICH ..⟩
  | ⟨_, .CAS ..⟩ | ⟨_, .CASB ..⟩ | ⟨_, .CASH ..⟩ | ⟨_, .CASP ..⟩ => true
  | _ => false

/-- The Arm ARM's condition on a form's registers (`True` where it has none). A store-exclusive
is CONSTRAINED UNPREDICTABLE if its status register `s` is a transferred register or the base
`n` other than `sp` (`s == t || (s == n && n != 31)`, `s == t2` too in a pair); a load-exclusive
pair if `t == t2`. `CASP`'s registers are two pairs, each an even-numbered register and the
next: the word has fields for the first of each only (UNDEFINED if odd), and the second is
the next by the instruction's syntax, `<Ws>, <W(s+1)>`. -/
def legal : Instr → Prop
  | ⟨_, .STXR s t a⟩ | ⟨_, .STXRB s t a⟩ | ⟨_, .STXRH s t a⟩
  | ⟨_, .STLXR s t a⟩ | ⟨_, .STLXRB s t a⟩ | ⟨_, .STLXRH s t a⟩ =>
    ¬ (gprNo s = gprNo t ∨ (gprNo s = baseNo a.base ∧ baseNo a.base ≠ 31))
  | ⟨_, .STXP s t t2 a⟩ | ⟨_, .STLXP s t t2 a⟩ =>
    ¬ (gprNo s = gprNo t ∨ gprNo s = gprNo t2 ∨ (gprNo s = baseNo a.base ∧ baseNo a.base ≠ 31))
  | ⟨_, .LDXP t t2 _⟩ | ⟨_, .LDAXP t t2 _⟩ => gprNo t ≠ gprNo t2
  | ⟨_, .CASP _ s s2 t t2 _⟩ =>
    gprNo s % 2 = 0 ∧ gprNo s2 = gprNo s + 1 ∧ gprNo t % 2 = 0 ∧ gprNo t2 = gprNo t + 1
  | _ => True

/-- The encoder error the checker must refuse a form that is not `legal` with (`False` for a
form with no condition): `invalidOperands` for `CASP`, `pairOverlap` for a load-exclusive
pair and `statusOverlap` for a store-exclusive. -/
def refusal : Instr → EncodeError → Prop
  | ⟨_, .CASP ..⟩, e => ∃ s, e = .invalidOperands s
  | ⟨_, .LDXP ..⟩, e | ⟨_, .LDAXP ..⟩, e => ∃ s, e = .pairOverlap s
  | ⟨_, .STXR ..⟩, e | ⟨_, .STXRB ..⟩, e | ⟨_, .STXRH ..⟩, e
  | ⟨_, .STLXR ..⟩, e | ⟨_, .STLXRB ..⟩, e | ⟨_, .STLXRH ..⟩, e
  | ⟨_, .STXP ..⟩, e | ⟨_, .STLXP ..⟩, e => ∃ s, e = .statusOverlap s
  | _, _ => False

/-- The features a form needs, from its constructor: FEAT_LSE for the atomic memory
operations, `CAS` and `CASP`, FEAT_LRCPC for `LDAPR`; the others are Armv8.0. -/
def specFeatures : Instr → List Feature
  | ⟨_, .ATOMIC ..⟩ | ⟨_, .ATOMICB ..⟩ | ⟨_, .ATOMICH ..⟩ => [.lse]
  | ⟨_, .CAS ..⟩ | ⟨_, .CASB ..⟩ | ⟨_, .CASH ..⟩ | ⟨_, .CASP ..⟩ => [.lse]
  | ⟨_, .LDAPR ..⟩ | ⟨_, .LDAPRB ..⟩ | ⟨_, .LDAPRH ..⟩ => [.rcpc]
  | _ => []

/-- A form's word, its fields as the rows of `exclSpec`, `lseSpec` and `barrierSpec` give them
(`0` for an instruction outside step 20.5). -/
def specWord : Instr → Nat
  | ⟨_, .DMB o⟩ => barrierPack (dmbCRm o) 0b101 31
  | ⟨_, .CLREX⟩ => barrierPack 0b1111 0b010 31
  | ⟨_, .STXRB s t a⟩ => exclPack 0 0 0 0 (gprNo s) 0 31 (baseNo a.base) (gprNo t)
  | ⟨_, .STXRH s t a⟩ => exclPack 1 0 0 0 (gprNo s) 0 31 (baseNo a.base) (gprNo t)
  | ⟨w, .STXR s t a⟩ => exclPack (wordSize w) 0 0 0 (gprNo s) 0 31 (baseNo a.base) (gprNo t)
  | ⟨_, .STLXRB s t a⟩ => exclPack 0 0 0 0 (gprNo s) 1 31 (baseNo a.base) (gprNo t)
  | ⟨_, .STLXRH s t a⟩ => exclPack 1 0 0 0 (gprNo s) 1 31 (baseNo a.base) (gprNo t)
  | ⟨w, .STLXR s t a⟩ => exclPack (wordSize w) 0 0 0 (gprNo s) 1 31 (baseNo a.base) (gprNo t)
  | ⟨_, .LDXRB t a⟩ => exclPack 0 0 1 0 31 0 31 (baseNo a.base) (gprNo t)
  | ⟨_, .LDXRH t a⟩ => exclPack 1 0 1 0 31 0 31 (baseNo a.base) (gprNo t)
  | ⟨w, .LDXR t a⟩ => exclPack (wordSize w) 0 1 0 31 0 31 (baseNo a.base) (gprNo t)
  | ⟨_, .LDAXRB t a⟩ => exclPack 0 0 1 0 31 1 31 (baseNo a.base) (gprNo t)
  | ⟨_, .LDAXRH t a⟩ => exclPack 1 0 1 0 31 1 31 (baseNo a.base) (gprNo t)
  | ⟨w, .LDAXR t a⟩ => exclPack (wordSize w) 0 1 0 31 1 31 (baseNo a.base) (gprNo t)
  | ⟨w, .CASP o s _ t _ a⟩ =>
    exclPack (pairSz w) 0 (acqBit o) 1 (gprNo s) (relBit o) 31 (baseNo a.base) (gprNo t)
  | ⟨w, .STXP s t t2 a⟩ =>
    exclPack (wordSize w) 0 0 1 (gprNo s) 0 (gprNo t2) (baseNo a.base) (gprNo t)
  | ⟨w, .STLXP s t t2 a⟩ =>
    exclPack (wordSize w) 0 0 1 (gprNo s) 1 (gprNo t2) (baseNo a.base) (gprNo t)
  | ⟨w, .LDXP t t2 a⟩ => exclPack (wordSize w) 0 1 1 31 0 (gprNo t2) (baseNo a.base) (gprNo t)
  | ⟨w, .LDAXP t t2 a⟩ => exclPack (wordSize w) 0 1 1 31 1 (gprNo t2) (baseNo a.base) (gprNo t)
  | ⟨_, .STLRB t a⟩ => exclPack 0 1 0 0 31 1 31 (baseNo a.base) (gprNo t)
  | ⟨_, .STLRH t a⟩ => exclPack 1 1 0 0 31 1 31 (baseNo a.base) (gprNo t)
  | ⟨w, .STLR t a⟩ => exclPack (wordSize w) 1 0 0 31 1 31 (baseNo a.base) (gprNo t)
  | ⟨_, .LDARB t a⟩ => exclPack 0 1 1 0 31 1 31 (baseNo a.base) (gprNo t)
  | ⟨_, .LDARH t a⟩ => exclPack 1 1 1 0 31 1 31 (baseNo a.base) (gprNo t)
  | ⟨w, .LDAR t a⟩ => exclPack (wordSize w) 1 1 0 31 1 31 (baseNo a.base) (gprNo t)
  | ⟨_, .CASB o s t a⟩ =>
    exclPack 0 1 (acqBit o) 1 (gprNo s) (relBit o) 31 (baseNo a.base) (gprNo t)
  | ⟨_, .CASH o s t a⟩ =>
    exclPack 1 1 (acqBit o) 1 (gprNo s) (relBit o) 31 (baseNo a.base) (gprNo t)
  | ⟨w, .CAS o s t a⟩ =>
    exclPack (wordSize w) 1 (acqBit o) 1 (gprNo s) (relBit o) 31 (baseNo a.base) (gprNo t)
  | ⟨_, .ATOMICB op o s t a⟩ =>
    lsePack 0 (acqBit o) (relBit o) (gprNo s) (amoO3 op) (amoOpc op) (baseNo a.base) (gprNo t)
  | ⟨_, .ATOMICH op o s t a⟩ =>
    lsePack 1 (acqBit o) (relBit o) (gprNo s) (amoO3 op) (amoOpc op) (baseNo a.base) (gprNo t)
  | ⟨w, .ATOMIC op o s t a⟩ =>
    lsePack (wordSize w) (acqBit o) (relBit o) (gprNo s) (amoO3 op) (amoOpc op) (baseNo a.base)
      (gprNo t)
  | ⟨_, .LDAPRB t a⟩ => lsePack 0 1 0 31 1 0b100 (baseNo a.base) (gprNo t)
  | ⟨_, .LDAPRH t a⟩ => lsePack 1 1 0 31 1 0b100 (baseNo a.base) (gprNo t)
  | ⟨w, .LDAPR t a⟩ => lsePack (wordSize w) 1 0 31 1 0b100 (baseNo a.base) (gprNo t)
  | _ => 0

end AArch64Asm.Decode.Spec
