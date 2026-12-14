/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Json.RoundTripAArch64
public import VerifiedAsm.Json.RoundTrip
public import AArch64Asm.Program.AArch64

/-!
# The JSON program format over AArch64

The program format is the core's (`VerifiedAsm.Json.Program`), with `"target": "aarch64"` and
AArch64's instruction codec (`A64.encInstr`/`A64.decInstr` and `A64.encConst`/`A64.decConst`, in
`AArch64Asm.Json.AArch64`). The format is described in `docs/ASM-aarch64.md` ("JSON on
AArch64") and by the `aarch64` branch of the JSON Schema `schema/program.schema.json`.

The codec is given for any architecture `A` whose instructions and constants are Kraken's AArch64
`Instr` and `ConstExpr` (`codecOf A hI hC`, with `hI : A.Instr = Instr` and
`hC : A.Const = ConstExpr`), and is lawful for every such `A` (`lawfulCodecOf`), so the core's
round trip applies (`decodeJson_encodeJson`). The AArch64 architecture `aarch64 : Arch`
(`AArch64Asm.Program.AArch64`) declares those types, so its instances are `codec := codecOf
aarch64 rfl rfl` and `lawfulCodec := lawfulCodecOf aarch64 rfl rfl`, and the casts reduce away
(`cast rfl i` is `i`); `fromJson_toJson` is the round trip of `AArch64Asm.Program`.

Decoding checks only what the types need. Symbol resolution, operand legality and everything
else are the checker's job.
-/

@[expose] public section

open Lean
open VerifiedAsm VerifiedAsm.JsonFmt
open Kraken.AArch64

namespace AArch64Asm.JsonFmt

/-- The value of the top-level `"target"` field of an AArch64 program. -/
def target : String := "aarch64"

/-- AArch64's codec, for an architecture whose instructions and constants are Kraken's AArch64
ones: `"target": "aarch64"`, and the instructions and constants as in `AArch64Asm.Json.AArch64`. -/
@[reducible] def codecOf (A : Arch) (hI : A.Instr = Instr) (hC : A.Const = ConstExpr) :
    Codec A where
  target := target
  encInstr i := A64.encInstr (cast hI i)
  decInstr j := (A64.decInstr j).map (cast hI.symm)
  encConst c := A64.encConst (cast hC c)
  decConst j := (A64.decConst j).map (cast hC.symm)

/-- AArch64's codec decodes what it encodes. -/
theorem lawfulCodecOf (A : Arch) (hI : A.Instr = Instr) (hC : A.Const = ConstExpr) :
    @LawfulCodec A (codecOf A hI hC) := by
  refine @LawfulCodec.mk A (codecOf A hI hC) ?_ ?_
  · intro i
    show (A64.decInstr (A64.encInstr (cast hI i))).map (cast hI.symm) = .ok i
    rw [A64.decInstr_encInstr]
    simp [Except.map]
  · intro c
    show (A64.decConst (A64.encConst (cast hC c))).map (cast hC.symm) = .ok c
    rw [A64.decConst_enc]
    simp [Except.map]

/-- **Round trip** of the program encoding over AArch64, at the level of `Lean.Json` values. -/
theorem decodeJson_encodeJson (A : Arch) (hI : A.Instr = Instr) (hC : A.Const = ConstExpr)
    (p : VerifiedAsm.Program A) :
    @VerifiedAsm.Program.decodeJson A (codecOf A hI hC)
      (@VerifiedAsm.Program.encodeJson A (codecOf A hI hC) p) = .ok p :=
  @VerifiedAsm.Program.decodeJson_encodeJson A (codecOf A hI hC) (lawfulCodecOf A hI hC) p

/-- AArch64's codec: `codecOf` at `aarch64`. -/
instance codec : Codec aarch64 := codecOf aarch64 rfl rfl

/-- AArch64's codec decodes what it encodes. -/
instance lawfulCodec : LawfulCodec aarch64 := lawfulCodecOf aarch64 rfl rfl

/-- **Round trip** of the program encoding over `aarch64`, at the level of `Lean.Json` values. -/
theorem fromJson_toJson (p : AArch64Asm.Program) :
    VerifiedAsm.Program.decodeJson (A := aarch64) p.encodeJson = .ok p :=
  VerifiedAsm.Program.decodeJson_encodeJson p

end AArch64Asm.JsonFmt
