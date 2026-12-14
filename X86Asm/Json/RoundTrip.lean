/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Json.Program
public import X86Asm.Json.RoundTripX86
public import VerifiedAsm.Json.RoundTrip

/-!
# Round trip of the program encoding

**`fromJson_toJson`**: `Program.fromJson (Program.toJson p) = .ok p` for every x86-64 program
`p`: the core's round trip (`VerifiedAsm.Program.decodeJson_encodeJson`), with x86-64's codec lawful
by `X64.decInstr_encInstr` and `X64.decConst_enc`.

This is the round trip at the level of `Lean.Json` values. The text layer (Lean core's JSON
printer and parser, `Program.toJsonString` and `Program.fromJsonString`) is not proved; the
tests check it on generated programs (`tests/JsonTests.lean`).
-/

@[expose] public section

open Lean
open VerifiedAsm VerifiedAsm.JsonFmt

namespace X86Asm.JsonFmt

/-- x86-64's codec decodes what it encodes. -/
instance lawfulCodec : LawfulCodec x86_64 where
  decInstr_encInstr := X64.decInstr_encInstr
  decConst_encConst := X64.decConst_enc

/-- **Round trip** of the program encoding, at the level of `Lean.Json` values. -/
theorem fromJson_toJson (p : Program) : Program.fromJson p.toJson = .ok p :=
  VerifiedAsm.Program.decodeJson_encodeJson p

end X86Asm.JsonFmt
