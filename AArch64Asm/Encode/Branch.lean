/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Encode.Basic

/-!
# Branch, PC-relative and system encodings

"PC-rel. addressing" (`adr`, `adrp`), "Unconditional branch (immediate)", "Conditional branch
(immediate)", "Compare and branch (immediate)", "Test and branch (immediate)", "Unconditional
branch (register)", "Hints", "System register move" and "Exception generation", from the Arm
ARM's A64 encoding index.

A target is a literal displacement (`.int64 k`, relative to the instruction, as Kraken and
GNU `as` both read it) or `sym + k`, which becomes a fixup of the instruction's relocation kind;
`Fragment.resolve` applies it, checking the range (`RelocKind.apply`). A literal displacement
is checked here.
-/

@[expose] public section

namespace AArch64Asm.Encode

open Kraken.AArch64
open VerifiedAsm.Encode (Fragment)

/-- A PC-relative branch whose word is `base` with a `bits`-bit field at bit `lo` holding the
displacement divided by 4, of relocation kind `k` for a symbol. -/
def branchRel (mn : String) (base : Nat) (k : RelocKind) (lo bits : Nat) (t : ConstExpr) :
    Except EncodeError (Fragment RelocKind) := do
  match ← relTarget t with
  | .inr (l, a) => return wordFix base k l a
  | .inl d =>
    require (d % 4 = 0) (.misaligned s!"{mn} displacement" d 4)
    let lim : Int := 2 ^ (bits + 1)
    require (decide (-lim ≤ d ∧ d < lim)) (.relOutOfRange mn d (-lim) (lim - 4))
    return word (base ||| bitsOf (d / 4) bits <<< lo)

/-- `ADR`: `0 immlo 10000 immhi Rd`, a displacement in `[-2^20, 2^20)`. -/
def adr (rd : Nat) (t : ConstExpr) : Except EncodeError (Fragment RelocKind) := do
  let base := 0x10000000 ||| rd
  match ← relTarget t with
  | .inr (l, a) => return wordFix base .adrPrelLo21 l a
  | .inl d =>
    require (decide (-2 ^ 20 ≤ d ∧ d < 2 ^ 20)) (.relOutOfRange "adr" d (-2 ^ 20) (2 ^ 20 - 1))
    let x := bitsOf d 21
    return word (base ||| (x % 4) <<< 29 ||| (x / 4) <<< 5)

/-- `ADRP`: `1 immlo 10000 immhi Rd`. A literal target is a page displacement (a multiple of
4096 in `[-2^32, 2^32)`: Kraken's `(pc + k) & ~0xfff` is the hardware's
`(pc & ~0xfff) + k` only then); `sym + k` and `:pg_hi21:(sym + k)` are `ADR_PREL_PG_HI21`, and
a modifier's page of a bare symbol is its kind (`RelocKind.modPage`): `:got:s`
(`pg_hi21 (sym got s)`) is `ADR_GOT_PAGE`, `:gottprel:s` `TLSIE_ADR_GOTTPREL_PAGE21` and
`:tlsdesc:s` `TLSDESC_ADR_PAGE21`, each with addend 0. -/
def adrp (rd : Nat) (t : ConstExpr) : Except EncodeError (Fragment RelocKind) := do
  let base := 0x90000000 ||| rd
  if let .pg_hi21 (.sym m s) := t then
    match RelocKind.modPage m with
    | some k => return wordFix base k s 0
    | none => throw (.unsupportedExpr (.sym m s))
  let t' := match t with | .pg_hi21 e => e | e => e
  match t with
  | .pg_hi21 (.int64 _) => throw (.unsupportedExpr t)
  | _ => pure ()
  match ← relTarget t' with
  | .inr (l, a) => return wordFix base .adrPrelPgHi21 l a
  | .inl d =>
    require (d % 4096 = 0) (.misaligned "adrp displacement" d 4096)
    require (decide (-2 ^ 32 ≤ d ∧ d < 2 ^ 32)) (.relOutOfRange "adrp" d (-2 ^ 32) (2 ^ 32 - 4096))
    let x := bitsOf (d / 4096) 21
    return word (base ||| (x % 4) <<< 29 ||| (x / 4) <<< 5)

/-- `TBZ`/`TBNZ`: `b5 011011 op b40 imm14 Rt`, the bit below the register's width. -/
def testBranch (mn : String) (w : RegWidth) (op : Nat) (rt bit : Nat) (t : ConstExpr) :
    Except EncodeError (Fragment RelocKind) := do
  inRange s!"{mn} bit" bit 0 (if w = .W64 then 63 else 31)
  branchRel mn ((bit / 32) <<< 31 ||| 0x36000000 ||| op <<< 24 ||| (bit % 32) <<< 19 ||| rt) .tstbr14 5
    14 t

/-- A 16-bit immediate (`brk`, `udf`). -/
def imm16 (mn : String) (v : Nat) : Except EncodeError Nat := do
  inRange s!"{mn} immediate" v 0 65535
  return v

end AArch64Asm.Encode
