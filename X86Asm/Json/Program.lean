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
`X86Asm.Json.X86`; `"target": "x86_64"`). `Program.toJson : Program → Json` and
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
`X86Asm.Json.X86`, and `"target": "x86_64"`. -/
instance codec : Codec x86_64 where
  target := "x86_64"
  encInstr := X64.encInstr
  decInstr := X64.decInstr
  encConst := X64.encConst
  decConst := X64.decConst

/-- A program as JSON (format version `formatVersion`). -/
def _root_.X86Asm.Program.toJson (p : Program) : Json := VerifiedAsm.Program.encodeJson p

/-- The decoder, with errors as `withCtx` paths (see `Program.fromJson`). -/
def _root_.X86Asm.Program.fromJsonRaw (j : Json) : Except String Program :=
  VerifiedAsm.Program.decodeJsonRaw x86_64 j

/-! `toJson` and `fromJsonRaw` are the core's functions at `x86_64`, so unfolding them shows the
core's names; these equations give their bodies over x86-64, as they were written before the
format moved to the core (rewrite with them where a proof unfolded the definitions). -/

theorem _root_.X86Asm.Program.toJson_eq (p : Program) :
    p.toJson =
      obj [("format", .str formatName), ("version", nat formatVersion), ("target", .str "x86_64"),
           ("files", arr (p.files.map .str)), ("symbols", arr (p.symbols.map encSymbol)),
           ("sections", arr (p.sections.map encSection))] := rfl

theorem _root_.X86Asm.Program.fromJsonRaw_eq (j : Json) :
    Program.fromJsonRaw j = do
      checkVersion j
      checkKeys j ["format", "version", "target", "files", "symbols", "sections"]
      let target ← fieldAs j "target" getStr
      unless target == "x86_64" do throw s!"target: expected \"x86_64\", got {quoteUser target}"
      return { files := ← fieldD j "files" [] (getList getStr),
               symbols := ← fieldD j "symbols" [] (getList decSymbol),
               sections := ← fieldD j "sections" [] (getList decSection) } := rfl

/-- Decode a program (see `Program.toJson`), refusing unknown versions (`checkVersion`). Errors
are `path: message`. -/
def _root_.X86Asm.Program.fromJson (j : Json) : Except String Program :=
  (Program.fromJsonRaw j).mapError renderError

/-! The text functions are written over the x86-64 functions above, as the core's are over the
core's (`VerifiedAsm.Program.encodeJsonString`, `decodeJsonString`; `tests/JsonTests.lean`
checks they agree), so that unfolding one exposes `Program.toJson`/`Program.fromJson`. -/

/-- The program as JSON text: pretty-printed, keys in sorted order, so equal programs give
byte-identical text. A program whose JSON nests deeper than `maxNesting` (a data word with a
very deeply nested expression) is refused, since `fromJsonString` could not read it back. -/
def _root_.X86Asm.Program.toJsonString (p : Program) : Except String String :=
  let j := p.toJson
  let d := textDepth j.compress
  if d ≤ maxNesting then .ok (j.pretty ++ "\n")
  else .error s!"the JSON nests {d} levels deep; the JSON parser reads at most {maxNesting}"

/-- Parse and decode JSON text. -/
def _root_.X86Asm.Program.fromJsonString (s : String) : Except String Program := do
  let j ← match Json.parse s with
    | .ok j => pure j
    | .error e => throw s!"invalid JSON: {e}"
  Program.fromJson j

end X86Asm.JsonFmt
