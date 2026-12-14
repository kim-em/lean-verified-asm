/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Encode.Format

/-!
# Resolving fixups

`Fragment.resolve L pc f R` places the fragment `f` at address `pc` and patches each fixup with
the address of its symbol under `L`, as a static linker would apply the corresponding ELF
relocation (`S + A`, or `S + A - P` for the PC-relative kinds, with `P` the field's address). A
GOT, PLT or TLS kind takes, in place of `S`, the value `R m sym` of its modifier `m`
(`RelocKind.modifier?`): the address of the GOT slot or the PLT entry, or the TLS offset, as
Kraken's `SymbolResolver` gives them. This is the relocation as written; for the relaxable GOT
kinds (`R_X86_64_GOTPCRELX`, `R_X86_64_REX_GOTPCRELX`) a linker may instead rewrite the
instruction to one with the same effect (as the psABI allows), which is not modelled. It fails if a
symbol is undefined or a value overflows its field. A layout pass will use it for
local labels; tests use it to compare resolved bytes with resolved instructions.
-/

@[expose] public section

namespace X86Asm.Encode

/-- Why a fixup can't be applied. -/
inductive ResolveError where
  | undefined (sym : Kraken.Label)
  | undefinedModifier (m : SymModifier) (sym : Kraken.Label)
  | overflow (f : Fixup) (value : Int)
  deriving Repr

instance : ToString ResolveError where
  toString
    | .undefined s => s!"undefined symbol {s}"
    | .undefinedModifier m s => s!"no value for {s}@{m}"
    | .overflow f v => s!"value {v} overflows {f.kind.elfName} at offset {f.offset}"

/-- The values a relocated field of this kind can hold (as the linker checks them). -/
def RelocKind.range : RelocKind → Option (Int × Int)
  -- `R_X86_64_8`/`_16`: GNU `ld` (run as a black box) applies its bit-field overflow rule,
  -- accepting `[-2^n, 2^n)`: the low bits of any `n`-bit signed or unsigned value.
  | .abs8 => some (-2 ^ 8, 2 ^ 8 - 1)
  | .abs16 => some (-2 ^ 16, 2 ^ 16 - 1)
  | .abs32 => some (0, 2 ^ 32 - 1)
  | .abs32s => some (-2 ^ 31, 2 ^ 31 - 1)
  | .pc8 => some (-2 ^ 7, 2 ^ 7 - 1)
  -- `R_X86_64_PC16` too (checked with `ld` the same way); `_PC8` and `_PC32` are signed.
  | .pc16 => some (-2 ^ 16, 2 ^ 16 - 1)
  | .pc32 => some (-2 ^ 31, 2 ^ 31 - 1)
  -- The GOT, PLT and TLS kinds are signed 32-bit fields (`R_X86_64_TPOFF32` and `_DTPOFF32`
  -- fill sign-extended displacements and immediates).
  | .gotpcrel | .gotpcrelx | .rexGotpcrelx | .plt32 | .gottpoff | .tlsgd | .tlsld | .tpoff32
  | .dtpoff32 => some (-2 ^ 31, 2 ^ 31 - 1)
  | .abs64 | .pc64 | .tpoff64 | .dtpoff64 => none

/-- Replace the bytes of `bs` from `off` by `new`. -/
def patch (bs : List UInt8) (off : Nat) (new : List UInt8) : List UInt8 :=
  bs.take off ++ new ++ bs.drop (off + new.length)

/-- No values for relocation modifiers. -/
def noModifiers : SymModifier → Kraken.Label → Option Int := fun _ _ => none

/-- The value a fixup puts in its field, for a fragment at `pc`, with symbols at `L` and the
values of modifiers `R`. -/
def Fixup.value (L : Kraken.Label → Option Int) (pc : Int) (f : Fixup)
    (R : SymModifier → Kraken.Label → Option Int := noModifiers) :
    Except ResolveError Int := do
  let s ← match f.kind.modifier? with
    | none => match L f.symbol with | some s => pure s | none => throw (.undefined f.symbol)
    | some m => match R m f.symbol with
      | some s => pure s
      | none => throw (.undefinedModifier m f.symbol)
  let v := s + f.addend - (if f.kind.pcrel then pc + f.offset else 0)
  -- The linker computes modulo 2^64, so a value may be spelled signed or unsigned: a
  -- zero-extended 32-bit field checks the unsigned 64-bit pattern, every other kind the signed
  -- one (so `0xffffffff80000000` and `-2^31` both fit `R_X86_64_32S`, `0xffffffffffffffff` fits
  -- `R_X86_64_8`, and a PC-relative displacement wraps around the address space).
  let v := match f.kind with
    | .abs32 => v % 2 ^ 64
    | _ => signed 64 v
  match f.kind.range with
  | some (lo, hi) => if lo ≤ v ∧ v ≤ hi then return v else throw (.overflow f v)
  | none => return signed 64 v

/-- Apply every fixup of `f`, placed at `pc`. -/
def Fragment.resolve (L : Kraken.Label → Option Int) (pc : Int) (f : Fragment)
    (R : SymModifier → Kraken.Label → Option Int := noModifiers) :
    Except ResolveError (List UInt8) :=
  f.fixups.foldlM (fun bs x => do
    return patch bs x.offset (leBytes x.kind.bytes (← x.value L pc R))) f.bytes

end X86Asm.Encode
