/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Decode.Decode
import LeanX86Asm.Encode.Resolve

/-!
# Normalisation

`normalise L pc i` is the normalised, resolved instruction that decoding the resolved encoding
of `i` at address `pc` must give: `i`'s canonical `NormInstr` (`lower`) with every field value
evaluated (labels by `L`, `sym@m` by `R m sym`, the instruction's start as `pc` and its end as `pc`
plus its encoded length) and reduced to the canonical representation of its field.

The encoder/decoder agreement is then

  `encode i bs = .ok f → f.resolve L pc R = .ok bytes →
     decodeList bytes = .ok (normalise L pc i bs (R := R), f.size)`

This is not proved yet (tracked for milestone 8): `LeanX86Asm.Decode.Proofs` proves only the
narrower `decodeList ∘ encodeNorm` inverse, for fixup-free encodings of a few families. The
tests check the full statement on generated instances of every family.
-/

namespace LeanX86Asm.Decode

open LeanX86Asm.Encode

/-- Why an instruction can't be normalised. -/
inductive NormaliseError where
  | encode (e : EncodeError)
  | undefined (sym : Kraken.Label)
  | undefinedModifier (m : SymModifier) (sym : Kraken.Label)
  deriving Repr

instance : ToString NormaliseError where
  toString
    | .encode e => toString e
    | .undefined s => s!"undefined symbol {s}"
    | .undefinedModifier m s => s!"no value for {s}@{m}"

/-- The value of a field, for an instruction from `start` to `finish`. -/
def Value.eval (L : Kraken.Label → Option Int) (R : SymModifier → Kraken.Label → Option Int)
    (start finish : Int) : Value → Except NormaliseError Int
  | .const v => .ok v
  | .sym s k a m => do
    let x ← match m with
      | none => match L s with | some x => pure x | none => throw (.undefined s)
      | some m => match R m s with | some x => pure x | none => throw (.undefinedModifier m s)
    let base : Int := match a with
      | none => 0
      | some .start => start
      | some .finish => finish
    return signed 64 (x + k - base)

/-- Evaluate the fields of a normalised instruction and make them canonical. -/
def NormInstr.resolve (L : Kraken.Label → Option Int) (start finish : Int)
    (n : NormInstr Value) (wideDisp : Bool := false) (R : SymModifier → Kraken.Label → Option Int := noModifiers) :
    Except NormaliseError (NormInstr Int) := do
  let k := immKind n.mnem n.size
  let arg : Arg Value → Except NormaliseError (Arg Int)
    | .reg r => .ok (.reg r)
    | .xmm x => .ok (.xmm x)
    | .imm v => do return .imm (k.canon (← Value.eval L R start finish v))
    | .mem m => do
      -- Constant displacements are canonical already (`lower`); a symbolic one fills a 32-bit
      -- field, or a 64-bit one in a `moffs` form (`wideDisp`).
      let disp ← match m.disp with
        | .const v => pure v
        | v => do
          let x ← Value.eval L R start finish v
          pure (if wideDisp then x else signed 32 x)
      return .mem { m with disp }
  return { n with args := ← n.args.mapM arg }

/-- The normalised, resolved form of `i` at address `pc`, with branches to labels in form
`bs`. -/
def normalise (L : Kraken.Label → Option Int) (pc : Int) (i : Instr)
    (bs : BranchSize := .near) (movabs : Bool := false)
    (R : SymModifier → Kraken.Label → Option Int := noModifiers) :
    Except NormaliseError (NormInstr Int) := do
  let n ← (lower i).mapError .encode
  let e ← (encodeNorm bs n movabs).mapError .encode
  NormInstr.resolve L pc (pc + e.size) n (wideDisp := n.usesMoffs movabs) (R := R)

end LeanX86Asm.Decode
