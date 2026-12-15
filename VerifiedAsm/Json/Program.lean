/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Json.Basic
public import VerifiedAsm.Program.Basic
public import Lean.Data.Json.Parser
public import Lean.Data.Json.Printer

/-!
# The versioned JSON program format

`Program.encodeJson : Program A → Json` and
`Program.decodeJson A : Json → Except String (Program A)` encode a whole program over an
architecture `A`: format tag and version, target, source files, symbols and sections with
their items. Everything but the instructions and the constants of data words is the same for
every architecture; those come from the architecture's instruction codec, an instance of
`Codec A` (for x86-64, `X86Asm.Json.X86` and `X86Asm.Json.Program`). The names differ from the
x86-64 functions `X86Asm.Program.toJson`, `fromJson`, `toJsonString` and `fromJsonString`
(which are these at `x86_64`), so that `Program.toJson p` stays unambiguous where both
`X86Asm` and `VerifiedAsm` are open. The format is described in `docs/ASM.md` ("JSON"). The
JSON Schema `schema/program.schema.json` describes the x86-64 and AArch64 instances: it requires
`"target": "x86_64"` or `"aarch64"`, which selects that architecture's instruction payloads, so
it cannot validate the output of another architecture's codec.

* **Versioning.** The top-level object carries `"format": "lean-verified-asm"`,
  `"version": 2` (`formatVersion`) and `"target"`, the architecture's name (`Codec.target`).
  A decoder refuses any other version with a clear error before looking at anything else, so a
  newer file is never half-read; version 1 (`"format": "lean-x86-64-asm"`, with `"arch"` in
  place of `"target"`) gets its own message (`checkVersion`), naming the script that converts
  it, `scripts/json-v1-to-v2.py`.
* **Target.** `Program.decodeJson A` reads only programs whose `"target"` is `A`'s
  (`Codec.target A`), so the decoder's architecture argument is the target it expects.
  `header` reads the format, the version and the target alone, for a caller (the command-line
  driver, `VerifiedAsm.Driver`) that dispatches on the target before decoding.
* **Round trip.** `Program.decodeJson A (Program.encodeJson p) = .ok p` for every program,
  given the codec's own round trip (`LawfulCodec`): `VerifiedAsm.Program.decodeJson_encodeJson`,
  in `VerifiedAsm.Json.RoundTrip`. The encoder writes every field, and data as raw bytes; the
  decoder also accepts the shorthands listed in `docs/ASM.md` (optional fields with defaults,
  and data items `int`, `float32`, `float64`, `string` and `cstring`, which are the `Item`
  constructors of the same names).
* **Strictness.** In the objects this module decodes (the program, its sections, items,
  symbols, definitions, flags and CFI directives), unknown fields are errors (a misspelt
  optional field would otherwise be silently ignored); errors name the path of the offending
  value, as in
  `sections[0].items[3].instr: mov: dst: "rax" is not a 32-bit general-purpose register`.
  An instruction or a data word's constant is passed whole to the codec (`Codec.decInstr`,
  `Codec.decConst`), and checking its fields is the codec's job: a codec may accept fields it
  does not know and still be lawful. The x86-64 codec refuses them.

Decoding checks only what the types need. Symbol resolution, operand legality and everything
else are the checker's job, and decoding does not run it: `Program.decodeJson` and
`Program.decodeJsonString` return `.ok` for a program with, say, an undefined symbol. The x86-64
command-line tool checks every program it decodes (`X86Asm.Interface`); a library caller must
call the architecture's checker itself.
-/

@[expose] public section

open Lean

namespace VerifiedAsm.JsonFmt

/-- An architecture's JSON codec: how its instructions and the constants of its data words are
written and read, and the name of the architecture in the top-level `"target"` field. The rest of
the program format is the same for every architecture (this module). The decoders' errors are
`withCtx` paths (see `renderError`).

`LawfulCodec` (decoding what it encodes, as `Json` values) is what the round trip needs. Reading
back the *text* of `Program.encodeJsonString` needs more, and `LawfulCodec` does not say it:
for every instruction `i`, `Codec.decInstr` must accept what Lean's parser returns for the
printed `Codec.encInstr i` (`Json.parse (Codec.encInstr i).pretty`) and decode it to `i`, and
likewise `Codec.decConst` for every constant. The printer and parser normalise every value of
the payload, at any depth inside its arrays and objects: a number `.num ⟨10, 1⟩` prints as `1`
and is read back as `.num ⟨1, 0⟩`, and an object comes back with the same keys and values in a
rebuilt map (Lean prints keys sorted, and the parser builds a new `TreeMap.Raw`). So the
encoders should write canonical values (integers by `JsonFmt.int`/`nat`, strings, booleans,
arrays, objects of those), and the decoders read objects by key (`JsonFmt.lookup?`, `field`,
`checkKeys`) and never depend on the map's shape, as the x86-64 and toy codecs do;
`tests/JsonTests.lean` checks the text round trip of the x86-64 codec. This requirement is
separate from the nesting limit (`maxNesting`). -/
class Codec (A : Arch) where
  /-- The value of the top-level `"target"` field: the architecture's name, as in the command
  line's `--target=` (`"x86_64"`). -/
  target : String
  encInstr : A.Instr → Json
  decInstr : Json → Except String A.Instr
  encConst : A.Const → Json
  decConst : Json → Except String A.Const

/-- The codec decodes what it encodes: the hypothesis of the program round trip
(`VerifiedAsm.Program.decodeJson_encodeJson`). -/
class LawfulCodec (A : Arch) [Codec A] : Prop where
  decInstr_encInstr (i : A.Instr) : Codec.decInstr (Codec.encInstr i : Json) = .ok i
  decConst_encConst (c : A.Const) : Codec.decConst (Codec.encConst c : Json) = .ok c

/-- The value of the top-level `"format"` field. -/
def formatName : String := "lean-verified-asm"

/-- The format version this library writes and reads. -/
def formatVersion : Nat := 2

/-- The value of the `"format"` field in format version 1, which this library no longer reads
(`checkVersion`). -/
def formatNameV1 : String := "lean-x86-64-asm"

/-! ## Tables -/

def bindingTable : List (String × Binding) :=
  [("local", .local), ("global", .global), ("weak", .weak)]

def bindingName : Binding → String
  | .local => "local" | .global => "global" | .weak => "weak"

def visibilityTable : List (String × Visibility) :=
  [("default", .default), ("protected", .protected), ("hidden", .hidden), ("internal", .internal)]

def visibilityName : Visibility → String
  | .default => "default" | .protected => "protected" | .hidden => "hidden"
  | .internal => "internal"

def symTypeTable : List (String × SymType) :=
  [("function", .function), ("object", .object), ("tls_object", .tlsObject), ("notype", .notype)]

def symTypeName : SymType → String
  | .function => "function" | .object => "object" | .tlsObject => "tls_object"
  | .notype => "notype"

/-- The standard sections by their ELF names. -/
def sectionTable : List (String × SectionName) :=
  [(".text", .text), (".data", .data), (".rodata", .rodata), (".rodata.str1.1", .rodataStr),
   (".rodata.cst8", .rodataCst8), (".rodata.cst16", .rodataCst16), (".bss", .bss),
   (".tdata", .tdata), (".tbss", .tbss)]

/-! ## Encoding -/

section
variable {A : Arch} [Codec A]

def encFlags (f : SectionFlags) : Json :=
  obj [("alloc", .bool f.alloc), ("write", .bool f.write), ("exec", .bool f.exec),
       ("merge", .bool f.merge), ("strings", .bool f.strings), ("tls", .bool f.tls),
       ("entsize", nat f.entsize), ("nobits", .bool f.nobits)]

/-- A section name: the ELF name of a standard section, or `{"custom": name, "flags": …}`. -/
def encSectionName : SectionName → Json
  | .custom n f => obj [("custom", .str n), ("flags", encFlags f)]
  | s => .str s.name

def encCfi : CfiDirective → Json
  | .startproc => obj [("op", .str "startproc")]
  | .endproc => obj [("op", .str "endproc")]
  | .defCfa r o => obj [("op", .str "defCfa"), ("reg", nat r), ("offset", int o)]
  | .defCfaRegister r => obj [("op", .str "defCfaRegister"), ("reg", nat r)]
  | .defCfaOffset o => obj [("op", .str "defCfaOffset"), ("offset", int o)]
  | .offset r o => obj [("op", .str "offset"), ("reg", nat r), ("offset", int o)]
  | .restore r => obj [("op", .str "restore"), ("reg", nat r)]
  | .rememberState => obj [("op", .str "rememberState")]
  | .restoreState => obj [("op", .str "restoreState")]
  | .adjustCfaOffset d => obj [("op", .str "adjustCfaOffset"), ("offset", int d)]
  | .relOffset r o => obj [("op", .str "relOffset"), ("reg", nat r), ("offset", int o)]

/-- Raw bytes: an array of integers 0–255. -/
def encBytes (b : ByteArray) : Json := arr (b.data.toList.map fun x => nat x.toNat)

/-- An item: a one-field object naming its kind. -/
def encItem : Item A → Json
  | .kraken (.instr i) => obj [("instr", Codec.encInstr i)]
  | .kraken (.label l) => obj [("label", .str l)]
  | .kraken (.byteArray b) => obj [("bytes", encBytes b)]
  | .kraken (.word n e) => obj [("word", obj [("size", nat n), ("value", Codec.encConst e)])]
  | .zero n => obj [("zero", nat n)]
  | .align k .explicit => obj [("align", nat k)]
  | .align k .assembler => obj [("alignAssemblerFill", nat k)]
  | .loc f l c => obj [("loc", obj [("file", nat f), ("line", nat l), ("column", nat c)])]
  | .cfi c => obj [("cfi", encCfi c)]
  | .comment t => obj [("comment", .str t)]
  | .comm l => obj [("comm", .str l)]

def encSection (s : Section A) : Json :=
  obj [("name", encSectionName s.name), ("items", arr (s.items.map encItem))]

def encSymSize : SymSize → Json
  | .bytes n => obj [("bytes", nat n)]
  | .untilLabel l => obj [("untilLabel", .str l)]

def encDefinition : Definition → Json
  | .atLabel sz a => obj [("atLabel", obj [("size", encSymSize sz), ("log2Align", nat a)])]
  | .common sz a => obj [("common", obj [("size", nat sz), ("align", nat a)])]

def encSymbol (s : Symbol) : Json :=
  obj [("name", .str s.name), ("binding", .str (bindingName s.binding)),
       ("visibility", .str (visibilityName s.visibility)), ("type", .str (symTypeName s.type)),
       ("definition", opt encDefinition s.definition)]

/-- A program as JSON (format version `formatVersion`). -/
def _root_.VerifiedAsm.Program.encodeJson (p : Program A) : Json :=
  obj [("format", .str formatName), ("version", nat formatVersion), ("target", .str (Codec.target A)),
       ("files", arr (p.files.map .str)), ("symbols", arr (p.symbols.map encSymbol)),
       ("sections", arr (p.sections.map encSection))]

end

/-! ## Decoding -/

def decFlags (j : Json) : Except String SectionFlags := do
  checkKeys j ["alloc", "write", "exec", "merge", "strings", "tls", "entsize", "nobits"]
  return { alloc := ← fieldD j "alloc" true getBool, write := ← fieldD j "write" false getBool,
           exec := ← fieldD j "exec" false getBool, merge := ← fieldD j "merge" false getBool,
           strings := ← fieldD j "strings" false getBool, tls := ← fieldD j "tls" false getBool,
           entsize := ← fieldD j "entsize" 0 getNat, nobits := ← fieldD j "nobits" false getBool }

def decSectionName (j : Json) : Except String SectionName :=
  if isStr j then getEnum sectionTable "standard section" j
  else do
    checkKeys j ["custom", "flags"]
    return .custom (← fieldAs j "custom" getStr) (← fieldD j "flags" {} decFlags)

def decCfi (j : Json) : Except String CfiDirective := do
  let op ← fieldAs j "op" getStr
  let keys (ks : List String) := checkKeys j ("op" :: ks)
  let reg := fieldAs j "reg" getNat
  let off := fieldAs j "offset" getInt
  match op with
  | "startproc" => do keys []; return .startproc
  | "endproc" => do keys []; return .endproc
  | "defCfa" => do keys ["reg", "offset"]; return .defCfa (← reg) (← off)
  | "defCfaRegister" => do keys ["reg"]; return .defCfaRegister (← reg)
  | "defCfaOffset" => do keys ["offset"]; return .defCfaOffset (← off)
  | "offset" => do keys ["reg", "offset"]; return .offset (← reg) (← off)
  | "restore" => do keys ["reg"]; return .restore (← reg)
  | "rememberState" => do keys []; return .rememberState
  | "restoreState" => do keys []; return .restoreState
  | "adjustCfaOffset" => do keys ["offset"]; return .adjustCfaOffset (← off)
  | "relOffset" => do keys ["reg", "offset"]; return .relOffset (← reg) (← off)
  | _ => .error s!"unknown CFI directive {quoteUser op}"

def decByte (j : Json) : Except String UInt8 := do
  return UInt8.ofNat (← getIntIn 0 256 j).toNat

def decBytes (j : Json) : Except String ByteArray := do
  return ⟨(← getList decByte j).toArray⟩

/-- `{"size": n, "value": v}` for a data word or an `int` item. -/
def decSized {α} (dec : Json → Except String α) (j : Json) : Except String (Nat × α) := do
  checkKeys j ["size", "value"]
  return (← fieldAs j "size" getNat, ← fieldAs j "value" dec)

/-- The item kinds, in the order `decItem` tries them. -/
def itemKinds : List String :=
  ["instr", "label", "bytes", "word", "zero", "align", "alignAssemblerFill", "loc", "cfi", "comment",
   "comm", "int", "float32", "float64", "string", "cstring"]

/-- The one field of an item object, naming its kind. -/
def itemKind (j : Json) : Except String (String × Json) :=
  match itemKinds.findSome? fun k => (lookup? j k).map (k, ·) with
  | some (k, v) => do checkKeys j [k]; return (k, v)
  | none => .error s!"expected an item: an object with one of the fields {itemKinds}"

section
variable {A : Arch} [Codec A]

def decItem (j : Json) : Except String (Item A) := do
  let (k, v) ← itemKind j
  withCtx k do
  match k with
  | "instr" => return .kraken (.instr (← Codec.decInstr v))
  | "label" => return .kraken (.label (← getStr v))
  | "bytes" => return .kraken (.byteArray (← decBytes v))
  | "word" => do
    let (n, e) ← decSized Codec.decConst v
    return .kraken (.word n e)
  | "zero" => return .zero (← getNat v)
  | "align" => return .align (← getNat v) .explicit
  | "alignAssemblerFill" => return .align (← getNat v) .assembler
  | "loc" => do
    checkKeys v ["file", "line", "column"]
    return .loc (← fieldAs v "file" getNat) (← fieldAs v "line" getNat)
      (← fieldD v "column" 0 getNat)
  | "cfi" => return .cfi (← decCfi v)
  -- Any string: whether it is one printable line is the checker's (`badComment`).
  | "comment" => return .comment (← getStr v)
  | "comm" => return .comm (← getStr v)
  | "int" => do
    let (n, x) ← decSized getInt v
    match Item.int? n x with
    | some it => return it
    | none => throw s!"{x} does not fit in {n} bytes (sizes are 1, 2, 4 and 8)"
  | "float32" => return .float32Bits (UInt32.ofNat (← getIntIn 0 (2 ^ 32) v).toNat)
  | "float64" => return .float64Bits (UInt64.ofNat (← getIntIn 0 (2 ^ 64) v).toNat)
  | "string" => return .bytes (← getStr v).toUTF8
  | "cstring" => return .cstring (← getStr v)
  | _ => .error "unreachable"

def decSection (j : Json) : Except String (Section A) := do
  checkKeys j ["name", "items"]
  return { name := ← fieldAs j "name" decSectionName,
           items := ← fieldD j "items" [] (getList decItem) }

end

def decSymSize (j : Json) : Except String SymSize :=
  match lookup? j "bytes" with
  | some _ => do checkKeys j ["bytes"]; return .bytes (← fieldAs j "bytes" getNat)
  | none => do checkKeys j ["untilLabel"]; return .untilLabel (← fieldAs j "untilLabel" getStr)

def decDefinition (j : Json) : Except String Definition :=
  match lookup? j "atLabel" with
  | some v => do
    checkKeys j ["atLabel"]
    withCtx "atLabel" do
    checkKeys v ["size", "log2Align"]
    return .atLabel (← fieldAs v "size" decSymSize) (← fieldD v "log2Align" 0 getNat)
  | none => do
    checkKeys j ["common"]
    let v ← field j "common"
    withCtx "common" do
    checkKeys v ["size", "align"]
    return .common (← fieldAs v "size" getNat) (← fieldAs v "align" getNat)

def decSymbol (j : Json) : Except String Symbol := do
  checkKeys j ["name", "binding", "visibility", "type", "definition"]
  return { name := ← fieldAs j "name" getStr,
           binding := ← fieldD j "binding" .global (getEnum bindingTable "binding"),
           visibility := ← fieldD j "visibility" .default (getEnum visibilityTable "visibility"),
           type := ← fieldD j "type" .notype (getEnum symTypeTable "symbol type"),
           definition := ← fieldOpt j "definition" decDefinition }

/-- The message for a file in format version 1 (`"format": "lean-x86-64-asm"`). -/
def v1Message : String :=
  s!"format version 1 (\"format\": \"{formatNameV1}\") is no longer read: this decoder reads \
    version {formatVersion} (\"format\": \"{formatName}\", \"version\": {formatVersion}, with \
    \"target\" in place of \"arch\"); scripts/json-v1-to-v2.py converts a file"

/-- Check the format tag and version before anything else. A file of format version 1 is
refused with `v1Message`, whatever its `"version"` says. -/
def checkVersion (j : Json) : Except String Unit := do
  let f ← fieldAs j "format" getStr
  if f == formatNameV1 then throw v1Message
  unless f == formatName do
    throw s!"format: expected \"{formatName}\", got {quoteUser f}"
  let v ← fieldAs j "version" getInt
  unless v == formatVersion do
    throw s!"unsupported format version {v}: this decoder reads version {formatVersion} only"

section
variable (A : Arch) [Codec A]

/-- The decoder, with errors as `withCtx` paths (see `Program.decodeJson`). -/
def _root_.VerifiedAsm.Program.decodeJsonRaw (j : Json) : Except String (Program A) := do
  checkVersion j
  checkKeys j ["format", "version", "target", "files", "symbols", "sections"]
  let target ← fieldAs j "target" getStr
  unless target == Codec.target A do
    throw s!"target: expected \"{Codec.target A}\", got {quoteUser target}"
  return { files := ← fieldD j "files" [] (getList getStr),
           symbols := ← fieldD j "symbols" [] (getList decSymbol),
           sections := ← fieldD j "sections" [] (getList decSection) }

/-- Decode a program (see `Program.encodeJson`), refusing unknown versions (`checkVersion`). Errors
are `path: message`. -/
def _root_.VerifiedAsm.Program.decodeJson (j : Json) : Except String (Program A) :=
  (Program.decodeJsonRaw A j).mapError renderError

end

/-- The format, the version (`checkVersion`) and the target of a program's JSON, without
decoding the rest: the target, or the error `Program.decodeJson` would report for these fields
(`path: message`). For a caller that dispatches on the target (`VerifiedAsm.Driver`). -/
def header (j : Json) : Except String String :=
  (do checkVersion j; fieldAs j "target" getStr).mapError renderError

/-- The deepest nesting of arrays and objects that `Json.parse` (and so
`Program.decodeJsonString`) reads: deeper text is refused ("nesting deeper than 10000 levels"). -/
def maxNesting : Nat := 10000

/-- The nesting depth of arrays and objects in JSON text: the most `[`/`{` open at once,
outside string literals. -/
def textDepth (s : String) : Nat :=
  (s.foldl (init := ((0 : Nat), (0 : Nat), false, false)) fun (d, m, inStr, esc) c =>
    if inStr then
      if esc then (d, m, true, false)
      else if c == '\\' then (d, m, true, true)
      else (d, m, c != '"', false)
    else if c == '"' then (d, m, true, false)
    else if c == '[' || c == '{' then (d + 1, max m (d + 1), false, false)
    else if c == ']' || c == '}' then (d - 1, m, false, false)
    else (d, m, false, false)).2.1

/-- The program as JSON text: pretty-printed, keys in sorted order, so equal programs give
byte-identical text. A program whose JSON nests deeper than `maxNesting` (a data word with a
very deeply nested expression) is refused, since `Program.decodeJsonString` could not read it
back. -/
def _root_.VerifiedAsm.Program.encodeJsonString {A : Arch} [Codec A] (p : Program A) :
    Except String String :=
  let j := p.encodeJson
  let d := textDepth j.compress
  if d ≤ maxNesting then .ok (j.pretty ++ "\n")
  else .error s!"the JSON nests {d} levels deep; the JSON parser reads at most {maxNesting}"

/-- Parse and decode JSON text. -/
def _root_.VerifiedAsm.Program.decodeJsonString (A : Arch) [Codec A] (s : String) :
    Except String (Program A) := do
  let j ← match Json.parse s with
    | .ok j => pure j
    | .error e => throw s!"invalid JSON: {e}"
  Program.decodeJson A j

end VerifiedAsm.JsonFmt
