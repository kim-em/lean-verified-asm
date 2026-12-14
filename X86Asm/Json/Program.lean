/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Json.X86
public import X86Asm.Program.X86
public import VerifiedAsm.Json.Program

/-!
# The JSON program format over x86-64

The program format is the core's (`VerifiedAsm.Json.Program`), over x86-64's instruction codec
`codec` (`X64.encInstr`/`X64.decInstr` and `X64.encConst`/`X64.decConst`, in
`X86Asm.Json.X86`; `"arch": "x86_64"`). `Program.toJson : Program → Json` and
`Program.fromJson : Json → Except String Program` (and `Program.toJsonString`,
`Program.fromJsonString`) are the core's `Program.encodeJson`, `decodeJson`,
`encodeJsonString` and `decodeJsonString` at `x86_64`. The format is described in
`docs/ASM.md` ("JSON") and by the JSON Schema `schema/program.schema.json` (which describes this
x86-64 instance); the round trip
`X86Asm.JsonFmt.fromJson_toJson` is in `X86Asm.Json.RoundTrip`.

Decoding checks only what the types need. Symbol resolution, operand legality and everything
else are `check`'s job (`X86Asm.Interface`), which every decoded program goes through.
-/

@[expose] public section

open Lean
open VerifiedAsm VerifiedAsm.JsonFmt

namespace X86Asm.JsonFmt

/-- x86-64's instruction codec: Kraken's instructions and constant expressions as in
`X86Asm.Json.X86`, and `"arch": "x86_64"`. -/
instance codec : Codec x86_64 where
  arch := "x86_64"
  encInstr := X64.encInstr
  decInstr := X64.decInstr
  encConst := X64.encConst
  decConst := X64.decConst

/-- A program as JSON (format version `formatVersion`). -/
def _root_.X86Asm.Program.toJson (p : Program) : Json := VerifiedAsm.Program.encodeJson p

/-- The decoder, with errors as `withCtx` paths (see `Program.fromJson`). -/
def _root_.X86Asm.Program.fromJsonRaw (j : Json) : Except String Program :=
  VerifiedAsm.Program.decodeJsonRaw x86_64 j

/-- Decode a program (see `Program.toJson`), refusing unknown versions (`checkVersion`). Errors
are `path: message`. -/
def _root_.X86Asm.Program.fromJson (j : Json) : Except String Program :=
  VerifiedAsm.Program.decodeJson x86_64 j

/-- The program as JSON text: pretty-printed, keys in sorted order, so equal programs give
byte-identical text (`VerifiedAsm.Program.encodeJsonString`, which refuses a program nesting deeper
than `maxNesting`). -/
def _root_.X86Asm.Program.toJsonString (p : Program) : Except String String :=
  VerifiedAsm.Program.encodeJsonString p

/-- Parse and decode JSON text. -/
def _root_.X86Asm.Program.fromJsonString (s : String) : Except String Program :=
  VerifiedAsm.Program.decodeJsonString x86_64 s

end X86Asm.JsonFmt
