/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.AArch64.Syntax
public import Kraken.AArch64.Print
public import VerifiedAsm.Encode

/-!
# AArch64 encoder basics

The hardware numbers of Kraken's registers, the values of instruction fields (constants or
symbol references), the AArch64 relocation kinds of milestones 15, 16 and 20 with their
`RelocInfo` (AAELF64: the formula, the patched field, its range and scaling), and encoding
errors.

A field's value comes from a Kraken `ConstExpr`. `Value.ofConstExpr` accepts exactly a
constant (folded with Kraken's 64-bit arithmetic) or `sym + k` (`sym - k`, `k + sym`), with
every label it names occurring once and added; anything else (label differences, even ones
that cancel, such as `8 + (l - l)`, the instruction's position, the relocation modifiers `ConstExpr.sym`,
the operators `pg_hi21`, `lo12`, `hi12`) is `EncodeError.unsupportedExpr`. The operators are
recognised by the encoder where an instruction field takes them (`:lo12:` in `add` and in a
load or store's unsigned offset, `:pg_hi21:` in `adrp`), never inside an expression. So are the
two GOT forms (milestone 16), each of a bare symbol: `:got:s` (`pg_hi21 (sym got s)`) as an
`adrp` target, and `:got_lo12:s` (`lo12 (sym got s)`) as the unsigned offset of a 64-bit `ldr`.
Their relocation's addend is 0, as AAELF64's `GDAT(S + A)` needs for a slot of `S` itself (and
Kraken's printer writes only these two forms as `:got:`/`:got_lo12:`). So are the TLS forms
(milestone 20): `:gottprel:s` and `:tlsdesc:s` as an `adrp` target, `:gottprel_lo12:s` and
`:tlsdesc_lo12:s` as the unsigned offset of a 64-bit `ldr`, and in `add` without `lsl #12`
`:tlsdesc_lo12:s` (`lo12 (sym tlsdesc s)`), each of a bare symbol, with addend 0 (AAELF64's
`GTPREL(S)` and `GTLSDESC(S)` take none); and the local-exec ones, `:tprel_lo12_nc:(s + k)` in
`add` without `lsl #12` and `:tprel_hi12:(s + k)` in `add` with it (`lo12`, `hi12` of
`sym tprel s + k`, `tprelOf`), whose addend is `k`, since `TPREL(S + A)` is `TPREL(S) + A`. A
`blr` marked `.tlsdesccall s` is the `blr` word with a `TLSDESC_CALL` marker against `s`. Every
other use of a modifier is `unsupportedExpr`.
-/

@[expose] public section

namespace AArch64Asm.Encode

open Kraken.AArch64
open VerifiedAsm.Encode (Fragment Fixup RelocInfo packField)

/-! ## Register numbers -/

/-- The hardware number of `x0`–`x30`. -/
def xregNum : XReg → Nat
  | .X0 => 0 | .X1 => 1 | .X2 => 2 | .X3 => 3 | .X4 => 4 | .X5 => 5 | .X6 => 6 | .X7 => 7
  | .X8 => 8 | .X9 => 9 | .X10 => 10 | .X11 => 11 | .X12 => 12 | .X13 => 13 | .X14 => 14
  | .X15 => 15 | .X16 => 16 | .X17 => 17 | .X18 => 18 | .X19 => 19 | .X20 => 20 | .X21 => 21
  | .X22 => 22 | .X23 => 23 | .X24 => 24 | .X25 => 25 | .X26 => 26 | .X27 => 27 | .X28 => 28
  | .X29 => 29 | .X30 => 30

theorem xregNum_lt (r : XReg) : xregNum r < 31 := by cases r <;> decide

/-- The number of a register in a position where 31 is the stack pointer. -/
def spNum {w} : RegOrSp w → Nat
  | .low (.reg r) _ => xregNum r
  | .low .SP _ => 31

/-- The number of a register in a position where 31 is the zero register. -/
def zrNum {w} : RegOrZr w → Nat
  | .low (.reg r) _ => xregNum r
  | .low .XZR _ => 31

/-- The general register behind a base register, if it is not `sp`. -/
def spReg? {w} : RegOrSp w → Option XReg
  | .low (.reg r) _ => some r
  | .low .SP _ => none

/-- The general register behind a register, if it is not the zero register. -/
def zrReg? {w} : RegOrZr w → Option XReg
  | .low (.reg r) _ => some r
  | .low .XZR _ => none

/-- `sf`, bit 31 of most data-processing words: 1 for a 64-bit operation. -/
def sf : RegWidth → Nat
  | .W32 => 0
  | .W64 => 1

/-- The condition field (`EQ` = 0 … `NV` = 15). -/
def condNum : CondCode → Nat
  | .EQ => 0 | .NE => 1 | .CS => 2 | .CC => 3 | .MI => 4 | .PL => 5 | .VS => 6 | .VC => 7
  | .HI => 8 | .LS => 9 | .GE => 10 | .LT => 11 | .GT => 12 | .LE => 13 | .AL => 14 | .NV => 15

/-! ## Field values -/

/-- The value of an encoder field: a constant, or a symbol plus an addend. -/
inductive Value where
  | const (v : Int)
  | sym (s : Kraken.Label) (addend : Int)
  deriving DecidableEq, Repr, Inhabited

/-- The linear form of a constant expression: a constant and its label occurrences, each with
its sign (nothing is combined or cancelled), or `none` for anything that is not a sum of labels
and constants. -/
def lin : ConstExpr → Option (Int × List (Kraken.Label × Int))
  | .int64 i => some (i.toInt, [])
  | .label l => some (0, [(l, 1)])
  | .add a b => do
    let (k, s) ← lin a
    let (k', s') ← lin b
    return (k + k', s ++ s')
  | .sub a b => do
    let (k, s) ← lin a
    let (k', s') ← lin b
    return (k - k', s ++ s'.map fun (l, c) => (l, -c))
  | _ => none

/-! ## Relocation kinds -/

/-- The AArch64 relocation kinds of milestones 15, 16 and 20, named after the ELF relocation
types they become (AAELF64, "Relocation codes"). `S` is the symbol's value, `A` the addend, `P`
the address of the patched instruction or data word, `Page(x)` is `x` with its low 12 bits
clear, and `G(GDAT(S + A))` the address of the GOT slot holding `S + A` (the GOT kinds' `S`,
through `RelocInfo.targetClass`; their addend is always 0). The TLS kinds' `S` is likewise their
class's entry (`RelocKind.targetClass`): `TPREL(S)`, the symbol's offset from the thread pointer
(`TPREL(S + A)` is `TPREL(S) + A`); `G(GTPREL(S))`, the GOT slot holding it; and
`G(GTLSDESC(S))`, the symbol's TLS descriptor, a pair of GOT slots (both with addend 0).
The instruction kinds patch a 4-byte word; the bit fields are the instructions' own. As in
AAELF64 and the static linker, the value is computed in 64-bit arithmetic (`RelocKind.value`
reads it as a signed 64-bit number) before the field's range is checked. The ranges are
AAELF64's, except `PREL32`'s, which is the signed `[-2^31, 2^31)` of PLAN.md's link model
(*Code models*): a positive displacement from `2^31` up would read back negative. -/
inductive RelocKind where
  /-- `R_AARCH64_CALL26` (`bl`): `S + A - P`, a multiple of 4 in `[-2^27, 2^27)`, as `imm26`. -/
  | call26
  /-- `R_AARCH64_JUMP26` (`b`): as `CALL26`. -/
  | jump26
  /-- `R_AARCH64_CONDBR19` (`b.cond`, `cbz`, `cbnz`): `S + A - P`, a multiple of 4 in
  `[-2^20, 2^20)`, as `imm19` (bits 23 to 5). -/
  | condbr19
  /-- `R_AARCH64_TSTBR14` (`tbz`, `tbnz`): `S + A - P`, a multiple of 4 in `[-2^15, 2^15)`, as
  `imm14` (bits 18 to 5). -/
  | tstbr14
  /-- `R_AARCH64_ADR_PREL_LO21` (`adr`): `S + A - P` in `[-2^20, 2^20)`, as `immhi:immlo`. -/
  | adrPrelLo21
  /-- `R_AARCH64_ADR_PREL_PG_HI21` (`adrp`): `Page(S + A) - Page(P)` in `[-2^32, 2^32)`, its
  bits 32 to 12 as `immhi:immlo`. -/
  | adrPrelPgHi21
  /-- `R_AARCH64_ADD_ABS_LO12_NC` (`add`): bits 11 to 0 of `S + A`, as `imm12`; no check. -/
  | addAbsLo12Nc
  /-- `R_AARCH64_LDST8_ABS_LO12_NC` (a byte load or store): bits 11 to 0 of `S + A`, as
  `imm12`; no check. -/
  | ldst8AbsLo12Nc
  /-- `R_AARCH64_LDST16_ABS_LO12_NC`: bits 11 to 1 of `S + A`, as `imm12`; bit 0 must be 0. -/
  | ldst16AbsLo12Nc
  /-- `R_AARCH64_LDST32_ABS_LO12_NC`: bits 11 to 2 of `S + A`; bits 1 and 0 must be 0. -/
  | ldst32AbsLo12Nc
  /-- `R_AARCH64_LDST64_ABS_LO12_NC` (also `prfm`): bits 11 to 3 of `S + A`; bits 2 to 0 must
  be 0. -/
  | ldst64AbsLo12Nc
  /-- `R_AARCH64_ABS64`: `S + A`, 64 bits; no check. -/
  | abs64
  /-- `R_AARCH64_ABS32`: `S + A`, 32 bits, in `[-2^31, 2^32)`. -/
  | abs32
  /-- `R_AARCH64_PREL32`: `S + A - P`, 32 bits, signed: in `[-2^31, 2^31)`. -/
  | prel32
  /-- `R_AARCH64_PREL64`: `S + A - P`, 64 bits; no check. -/
  | prel64
  /-- `R_AARCH64_ADR_GOT_PAGE` (`adrp Xd, :got:s`): `Page(G(GDAT(S + A))) - Page(P)` in
  `[-2^32, 2^32)`, its bits 32 to 12 as `immhi:immlo`, as `ADR_PREL_PG_HI21`'s. -/
  | adrGotPage
  /-- `R_AARCH64_LD64_GOT_LO12_NC` (`ldr Xt, [Xn, :got_lo12:s]`): bits 11 to 3 of
  `G(GDAT(S + A))`, as `imm12`; the slot must be 8-aligned (bits 2 to 0 zero), as
  `LDST64_ABS_LO12_NC`'s. -/
  | ld64GotLo12Nc
  /-- `R_AARCH64_TLSLE_ADD_TPREL_HI12` (`add Xd, Xn, #:tprel_hi12:s, lsl #12`): bits 23 to 12 of
  `TPREL(S + A)`, as `imm12`, in `[0, 2^24)`. -/
  | tlsleAddTprelHi12
  /-- `R_AARCH64_TLSLE_ADD_TPREL_LO12_NC` (`add Xd, Xn, #:tprel_lo12_nc:s`): bits 11 to 0 of
  `TPREL(S + A)`, as `imm12`; no check. -/
  | tlsleAddTprelLo12Nc
  /-- `R_AARCH64_TLSIE_ADR_GOTTPREL_PAGE21` (`adrp Xd, :gottprel:s`):
  `Page(G(GTPREL(S))) - Page(P)` in `[-2^32, 2^32)`, as `ADR_PREL_PG_HI21`'s. -/
  | tlsieAdrGottprelPage21
  /-- `R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC` (`ldr Xt, [Xn, #:gottprel_lo12:s]`): bits 11 to 3
  of `G(GTPREL(S))`, as `imm12`; the slot must be 8-aligned. -/
  | tlsieLd64GottprelLo12Nc
  /-- `R_AARCH64_TLSDESC_ADR_PAGE21` (`adrp Xd, :tlsdesc:s`): `Page(G(GTLSDESC(S))) - Page(P)` in
  `[-2^32, 2^32)`, as `ADR_PREL_PG_HI21`'s. -/
  | tlsdescAdrPage21
  /-- `R_AARCH64_TLSDESC_LD64_LO12` (`ldr Xt, [Xn, #:tlsdesc_lo12:s]`): bits 11 to 3 of
  `G(GTLSDESC(S))`, as `imm12`; the descriptor must be 8-aligned. -/
  | tlsdescLd64Lo12
  /-- `R_AARCH64_TLSDESC_ADD_LO12` (`add Xd, Xn, #:tlsdesc_lo12:s`): bits 11 to 0 of
  `G(GTLSDESC(S))`, as `imm12`; no check. -/
  | tlsdescAddLo12
  /-- `R_AARCH64_TLSDESC_CALL` (`.tlsdesccall s` before `blr Xn`): a marker for the linker's TLS
  relaxations, with no value: the word is unchanged. It still needs `s`'s descriptor. -/
  | tlsdescCall
  deriving DecidableEq, Repr, Inhabited

/-- The ELF relocation type name, as `readelf -r` prints it. -/
def RelocKind.elfName : RelocKind → String
  | .call26 => "R_AARCH64_CALL26" | .jump26 => "R_AARCH64_JUMP26"
  | .condbr19 => "R_AARCH64_CONDBR19" | .tstbr14 => "R_AARCH64_TSTBR14"
  | .adrPrelLo21 => "R_AARCH64_ADR_PREL_LO21" | .adrPrelPgHi21 => "R_AARCH64_ADR_PREL_PG_HI21"
  | .addAbsLo12Nc => "R_AARCH64_ADD_ABS_LO12_NC"
  | .ldst8AbsLo12Nc => "R_AARCH64_LDST8_ABS_LO12_NC"
  | .ldst16AbsLo12Nc => "R_AARCH64_LDST16_ABS_LO12_NC"
  | .ldst32AbsLo12Nc => "R_AARCH64_LDST32_ABS_LO12_NC"
  | .ldst64AbsLo12Nc => "R_AARCH64_LDST64_ABS_LO12_NC"
  | .abs64 => "R_AARCH64_ABS64" | .abs32 => "R_AARCH64_ABS32"
  | .prel32 => "R_AARCH64_PREL32" | .prel64 => "R_AARCH64_PREL64"
  | .adrGotPage => "R_AARCH64_ADR_GOT_PAGE" | .ld64GotLo12Nc => "R_AARCH64_LD64_GOT_LO12_NC"
  | .tlsleAddTprelHi12 => "R_AARCH64_TLSLE_ADD_TPREL_HI12"
  | .tlsleAddTprelLo12Nc => "R_AARCH64_TLSLE_ADD_TPREL_LO12_NC"
  | .tlsieAdrGottprelPage21 => "R_AARCH64_TLSIE_ADR_GOTTPREL_PAGE21"
  | .tlsieLd64GottprelLo12Nc => "R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC"
  | .tlsdescAdrPage21 => "R_AARCH64_TLSDESC_ADR_PAGE21"
  | .tlsdescLd64Lo12 => "R_AARCH64_TLSDESC_LD64_LO12"
  | .tlsdescAddLo12 => "R_AARCH64_TLSDESC_ADD_LO12"
  | .tlsdescCall => "R_AARCH64_TLSDESC_CALL"

/-- The ELF relocation type (AAELF64). -/
def RelocKind.elfType : RelocKind → Nat
  | .call26 => 283 | .jump26 => 282 | .condbr19 => 280 | .tstbr14 => 279
  | .adrPrelLo21 => 274 | .adrPrelPgHi21 => 275 | .addAbsLo12Nc => 277
  | .ldst8AbsLo12Nc => 278 | .ldst16AbsLo12Nc => 284 | .ldst32AbsLo12Nc => 285
  | .ldst64AbsLo12Nc => 286 | .abs64 => 257 | .abs32 => 258 | .prel32 => 261 | .prel64 => 260
  | .adrGotPage => 311 | .ld64GotLo12Nc => 312
  | .tlsleAddTprelHi12 => 549 | .tlsleAddTprelLo12Nc => 551
  | .tlsieAdrGottprelPage21 => 541 | .tlsieLd64GottprelLo12Nc => 542
  | .tlsdescAdrPage21 => 562 | .tlsdescLd64Lo12 => 563 | .tlsdescAddLo12 => 564
  | .tlsdescCall => 569

/-- Whether the relocation subtracts the address of the patched field. -/
def RelocKind.pcrel : RelocKind → Bool
  | .call26 | .jump26 | .condbr19 | .tstbr14 | .adrPrelLo21 | .adrPrelPgHi21 | .prel32
  | .prel64 | .adrGotPage | .tlsieAdrGottprelPage21 | .tlsdescAdrPage21 => true
  | _ => false

/-- What the relocation's `S` is (`TargetClass`): the GOT slot (`G(GDAT(S))`) for the GOT kinds,
`TPREL(S)` for the local-exec kinds, `G(GTPREL(S))` for the initial-exec ones, and
`G(GTLSDESC(S))` for the descriptor ones (`TLSDESC_CALL` too, which needs the descriptor though
it writes nothing); the symbol's address for the rest. -/
def RelocKind.targetClass : RelocKind → VerifiedAsm.Encode.TargetClass
  | .adrGotPage | .ld64GotLo12Nc => .got
  | .tlsleAddTprelHi12 | .tlsleAddTprelLo12Nc => .tprel
  | .tlsieAdrGottprelPage21 | .tlsieLd64GottprelLo12Nc => .gottprel
  | .tlsdescAdrPage21 | .tlsdescLd64Lo12 | .tlsdescAddLo12 | .tlsdescCall => .tlsdesc
  | _ => .plain

/-- Whether the relocation takes no addend: AAELF64 defines the GOT kinds with `GDAT(S + A)`,
the slot of `S + A`, and only for `A = 0`, and the `GTPREL(S)` and `GTLSDESC(S)` kinds only with
a zero addend (`TLSDESC_CALL`, whose marker GNU `as` writes with none, too). -/
def RelocKind.addendZero : RelocKind → Bool
  | .adrGotPage | .ld64GotLo12Nc | .tlsieAdrGottprelPage21 | .tlsieLd64GottprelLo12Nc
  | .tlsdescAdrPage21 | .tlsdescLd64Lo12 | .tlsdescAddLo12 | .tlsdescCall => true
  | _ => false

/-- The width of the patched field, in bytes. -/
def RelocKind.bytes : RelocKind → Nat
  | .abs64 | .prel64 => 8
  | _ => 4

/-- The 4 KiB page of an address. -/
def page (x : Int) : Int := x / 4096 * 4096

/-- The value of the relocation, from the target `S + A` and the place `P`, in 64-bit
arithmetic: the result is read as a signed 64-bit number (so `S + A - P` wraps as the linker's
does; `Page` commutes with the wraparound, since `2^64` is a multiple of the page size). -/
def RelocKind.value (k : RelocKind) (target place : Int) : Int :=
  Int.bmod (match k with
    | .adrPrelPgHi21 | .adrGotPage | .tlsieAdrGottprelPage21 | .tlsdescAdrPage21 =>
      page target - page place
    | k => if k.pcrel then target - place else target) (2 ^ 64)

/-- Pack a 32-bit `ABS32` value, checked against AAELF64's `[-2^31, 2^32)` (signed or
unsigned). -/
def packWord32 (w : List UInt8) (v : Int) : Except String (List UInt8) := do
  unless -2 ^ 31 ≤ v ∧ v < 2 ^ 32 do throw s!"{v} is out of range for a 32-bit field"
  packField w v 0 0 32 .truncate

/-- Patch the field of `k` in `w` with the relocation's value `v`. `adr`'s and `adrp`'s
`immlo` (bits 30 and 29) holds the low two bits of the (page-scaled) value, `immhi` (bits 23
to 5) the rest. `TLSLE_ADD_TPREL_HI12` writes bits 23 to 12 of a value in `[0, 2^24)` (the
quotient by `2^12` of its value less its low bits, unsigned in 12 bits), and `TLSDESC_CALL`
writes nothing. -/
def RelocKind.apply (k : RelocKind) (v : Int) (w : List UInt8) : Except String (List UInt8) :=
  match k with
  | .call26 | .jump26 => packField w v 2 0 26 .signed
  | .condbr19 => packField w v 2 5 19 .signed
  | .tstbr14 => packField w v 2 5 14 .signed
  | .adrPrelLo21 => do
    let w ← packField w v 0 29 2 .truncate
    packField w (v - v % 4) 2 5 19 .signed
  | .adrPrelPgHi21 | .adrGotPage | .tlsieAdrGottprelPage21 | .tlsdescAdrPage21 => do
    let w ← packField w v 12 29 2 .truncate
    packField w (v - v % 2 ^ 14) 14 5 19 .signed
  | .addAbsLo12Nc | .ldst8AbsLo12Nc | .tlsleAddTprelLo12Nc | .tlsdescAddLo12 =>
    packField w (v % 4096) 0 10 12 .truncate
  | .tlsleAddTprelHi12 => packField w (v - v % 4096) 12 10 12 .unsigned
  | .ldst16AbsLo12Nc => packField w (v % 4096) 1 10 12 .truncate
  | .ldst32AbsLo12Nc => packField w (v % 4096) 2 10 12 .truncate
  | .ldst64AbsLo12Nc | .ld64GotLo12Nc | .tlsieLd64GottprelLo12Nc | .tlsdescLd64Lo12 =>
    packField w (v % 4096) 3 10 12 .truncate
  | .abs64 | .prel64 => packField w v 0 0 64 .truncate
  | .abs32 => packWord32 w v
  | .prel32 => packField w v 0 0 32 .signed
  | .tlsdescCall => .ok w

instance : RelocInfo RelocKind where
  elfName := RelocKind.elfName
  elfType := RelocKind.elfType
  pcrel := RelocKind.pcrel
  bytes := RelocKind.bytes
  value := RelocKind.value
  targetClass := RelocKind.targetClass
  addendZero := RelocKind.addendZero
  apply := RelocKind.apply

/-- The `adrp` kind of a modifier's page (`pg_hi21 (sym m s)`): `:got:s` (`ADR_GOT_PAGE`),
`:gottprel:s` (`TLSIE_ADR_GOTTPREL_PAGE21`) and `:tlsdesc:s` (`TLSDESC_ADR_PAGE21`); `TPREL`
has no page. -/
def RelocKind.modPage : SymModifier → Option RelocKind
  | .got => some .adrGotPage
  | .gottprel => some .tlsieAdrGottprelPage21
  | .tlsdesc => some .tlsdescAdrPage21
  | .tprel => none

/-- The kind of a modifier's low 12 bits as a 64-bit `ldr`'s offset (`lo12 (sym m s)`):
`:got_lo12:s` (`LD64_GOT_LO12_NC`), `:gottprel_lo12:s` (`TLSIE_LD64_GOTTPREL_LO12_NC`) and
`:tlsdesc_lo12:s` (`TLSDESC_LD64_LO12`); `:tprel_lo12_nc:` is an `add`'s only. -/
def RelocKind.modLd64 : SymModifier → Option RelocKind
  | .got => some .ld64GotLo12Nc
  | .gottprel => some .tlsieLd64GottprelLo12Nc
  | .tlsdesc => some .tlsdescLd64Lo12
  | .tprel => none

/-- The `:lo12:` kind of a load or store of `2 ^ size` bytes. -/
def RelocKind.ldstLo12 : Nat → RelocKind
  | 0 => .ldst8AbsLo12Nc
  | 1 => .ldst16AbsLo12Nc
  | 2 => .ldst32AbsLo12Nc
  | _ => .ldst64AbsLo12Nc

/-! ## Errors -/

/-- Why an instruction can't be encoded. `unsupported` and `unsupportedExpr` are forms outside
milestone 15's instruction set (GNU `as` may well accept them); every other error is a form
with no A64 encoding, or one GNU `as` would silently assemble as another instruction (see
`EncodeError.isUnsupported` and `docs/ASM-aarch64.md`). -/
inductive EncodeError where
  /-- Outside the supported set: literal loads. -/
  | unsupported (what : String)
  /-- A constant expression no field of this instruction takes: a label difference, the
  instruction's position, a relocation modifier, an operator where the field takes none, a
  symbol in a plain immediate, or an integer branch target other than a literal (which Kraken
  reads as absolute). -/
  | unsupportedExpr (e : ConstExpr)
  /-- No encoding for these operands: a register of the wrong width, `ror` in an arithmetic
  shift, a register offset in a pair, a prefetch with writeback, and so on. -/
  | invalidOperands (what : String)
  /-- An immediate outside the range of its field. `field` names the field, and the
  instruction GNU `as` would substitute, if any. -/
  | immOutOfRange (field : String) (v lo hi : Int)
  /-- An immediate that is not a multiple of the field's scale. -/
  | misaligned (field : String) (v : Int) (align : Nat)
  /-- A logical immediate that is not a bitmask pattern of the operation's width. -/
  | notBitmask (v : Int) (bits : Nat)
  /-- An unsigned-offset load or store whose byte offset is not a multiple of the access size
  in `[0, 4095 × size]`: GNU `as` assembles `ldur`/`stur` (or `prfum`) instead. -/
  | unscaledOffset (mnemonic : String) (v : Int) (bytes : Nat)
  /-- Writeback to the base register of a register the instruction also transfers
  (CONSTRAINED UNPREDICTABLE; GNU `as` warns). -/
  | writebackOverlap (what : String)
  /-- A pair load into the same register twice (CONSTRAINED UNPREDICTABLE; GNU `as` warns). -/
  | pairOverlap (what : String)
  /-- A store-exclusive whose status register is also a register it stores, or its base other
  than `sp` (CONSTRAINED UNPREDICTABLE; GNU `as` warns). -/
  | statusOverlap (what : String)
  /-- A literal branch or `adr`/`adrp` displacement out of range. -/
  | relOutOfRange (what : String) (v lo hi : Int)
  deriving Repr, Inhabited

/-- Whether the error says the form is outside the supported set, rather than unencodable. -/
def EncodeError.isUnsupported : EncodeError → Bool
  | .unsupported _ | .unsupportedExpr _ => true
  | _ => false

/-- `s` with each control character (below `0x20`, `0x7f` and `0x85`) written as `\xNN`, and
the Unicode line and paragraph separators (U+2028, U+2029) as `\uNNNN`, so that a diagnostic
naming a label stays on one line. -/
def escapeControl (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    let n := c.toNat
    if n < 0x20 || n == 0x7f || n == 0x85 then
      let h := Nat.toDigits 16 n
      acc ++ "\\x" ++ String.ofList (if h.length < 2 then '0' :: h else h)
    else if n == 0x2028 || n == 0x2029 then acc ++ "\\u" ++ String.ofList (Nat.toDigits 16 n)
    else acc.push c

instance : ToString EncodeError where
  toString
    | .unsupported w => w
    | .unsupportedExpr e => s!"{escapeControl (Kraken.AArch64.Print.constRaw e)} in this field"
    | .invalidOperands w => s!"no encoding for {w}"
    | .immOutOfRange f v lo hi => s!"{f}: {v} outside [{lo}, {hi}]"
    | .misaligned f v a => s!"{f}: {v} is not a multiple of {a}"
    | .notBitmask v b => s!"{v} is not a {b}-bit logical immediate (a replicated, rotated run \
        of ones)"
    | .unscaledOffset m v b => s!"{m}: offset {v} is not a multiple of {b} in \
        [0, {4095 * b}] (GNU as would silently assemble the unscaled form: write it, \
        ldur/stur, explicitly)"
    | .writebackOverlap w => s!"{w}: writeback to a register the instruction transfers is \
        unpredictable"
    | .pairOverlap w => s!"{w}: loading the same register twice is unpredictable"
    | .statusOverlap w => s!"{w}: a status register that is also a stored register or the base \
        is unpredictable"
    | .relOutOfRange w v lo hi => s!"{w}: displacement {v} outside [{lo}, {hi}]"

/-- The field value of a constant expression (see the module docstring). Constants are folded
with Kraken's 64-bit wrapping arithmetic. Labels are never cancelled: the expression must
mention no label at all, or exactly one, once, added. So `8 + (l - l)`, `l + l - l` and
`k - l` are refused, not folded (Kraken would still resolve every label they name, and no
relocation records it). -/
def Value.ofConstExpr (e : ConstExpr) : Except EncodeError Value :=
  match lin e with
  | none => .error (.unsupportedExpr e)
  | some (k, s) =>
    let k := Int.bmod k (2 ^ 64)
    match s with
    | [] => .ok (.const k)
    | [(l, 1)] => .ok (.sym l k)
    | _ => .error (.unsupportedExpr e)

/-- The constant of a plain immediate field: a symbol is refused. -/
def constOf (e : ConstExpr) : Except EncodeError Int :=
  match Value.ofConstExpr e with
  | .ok (.const v) => .ok v
  | .ok (.sym ..) | .error _ => .error (.unsupportedExpr e)

/-- The symbol and addend of an operator's operand (`:lo12:`, `:pg_hi21:`): a constant is
refused. -/
def symOf (outer e : ConstExpr) : Except EncodeError (Kraken.Label × Int) :=
  match Value.ofConstExpr e with
  | .ok (.sym s a) => .ok (s, a)
  | .ok (.const _) | .error _ => .error (.unsupportedExpr outer)

/-- The linear form of a local-exec operand: a constant and its occurrences of `TPREL` of a
label (`sym tprel l`), each with its sign, as `lin` (which refuses every modifier) gives
labels; `none` for anything else, a plain label included. -/
def linTprel : ConstExpr → Option (Int × List (Kraken.Label × Int))
  | .int64 i => some (i.toInt, [])
  | .sym .tprel l => some (0, [(l, 1)])
  | .add a b => do
    let (k, s) ← linTprel a
    let (k', s') ← linTprel b
    return (k + k', s ++ s')
  | .sub a b => do
    let (k, s) ← linTprel a
    let (k', s') ← linTprel b
    return (k - k', s ++ s'.map fun (l, c) => (l, -c))
  | _ => none

/-- The symbol and addend of a local-exec operator's operand (`:tprel_hi12:`,
`:tprel_lo12_nc:`): `TPREL(s) + k` (`sym tprel s + k`, `sym tprel s - k`, `k + sym tprel s`),
`TPREL(s)` occurring once and added, the constant folded in 64-bit arithmetic as
`Value.ofConstExpr` folds it, since `TPREL(S + A)` is `TPREL(S) + A`. Anything else is refused. -/
def tprelOf (outer e : ConstExpr) : Except EncodeError (Kraken.Label × Int) :=
  match linTprel e with
  | some (k, [(l, 1)]) => .ok (l, Int.bmod k (2 ^ 64))
  | _ => .error (.unsupportedExpr outer)

/-- A PC-relative target (branches, `adr`, `adrp`): a literal `.int64 k` is the displacement
`k`, which is how both Kraken (`ConstExpr.evalBranchTarget`) and GNU `as` read it; `sym + k` is
a relocation. Any other constant expression is absolute in Kraken and refused. -/
def relTarget (e : ConstExpr) : Except EncodeError (Int ⊕ (Kraken.Label × Int)) :=
  match e with
  | .int64 k => .ok (.inl k.toInt)
  | e =>
    match Value.ofConstExpr e with
    | .ok (.sym s a) => .ok (.inr (s, a))
    | .ok (.const _) | .error _ => .error (.unsupportedExpr e)

/-! ## Words -/

/-- The fragment of one instruction word, with no fixup. -/
def word (w : Nat) : Fragment RelocKind := { bytes := VerifiedAsm.Elf.le 4 w }

/-- The fragment of one instruction word with a fixup of kind `k` against `s + a`. -/
def wordFix (w : Nat) (k : RelocKind) (s : Kraken.Label) (a : Int) : Fragment RelocKind :=
  { bytes := VerifiedAsm.Elf.le 4 w, fixups := [{ offset := 0, kind := k, symbol := s, addend := a }] }

/-- The low `n` bits of `v`, two's complement. -/
def bitsOf (v : Int) (n : Nat) : Nat := (v % (2 ^ n : Int)).toNat

/-- Fail with `e` unless `b`. -/
def require (b : Bool) (e : EncodeError) : Except EncodeError Unit :=
  if b then .ok () else .error e

/-- `v` in `[lo, hi]`, or `immOutOfRange`. -/
def inRange (field : String) (v lo hi : Int) : Except EncodeError Unit :=
  require (decide (lo ≤ v ∧ v ≤ hi)) (.immOutOfRange field v lo hi)

end AArch64Asm.Encode
