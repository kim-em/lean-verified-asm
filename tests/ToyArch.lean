/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import VerifiedAsm

/-!
# A toy architecture over the core alone

The program layer (`VerifiedAsm.Program`, its printer and its structural checker) is generic
over an `Arch`. This test instantiates it with an architecture whose instructions are strings
and whose constants are labels, importing only `VerifiedAsm`: it checks that the core builds,
prints and checks programs without any x86-64 code, runs the core's landing-pad check (with
`"pad"` as the landing pad) and symbol predicates over it, the comment item and the relative CFI
directives with the toy's comment prefix and CFA conventions, and writes and reads its programs
in the JSON format through a toy instruction codec.
-/

open VerifiedAsm

namespace ToyArch

/-- Instructions are their text; constants are labels. An instruction refers to the label it
names after `@` (`"jump @f"` refers to `f`), plainly. -/
def refOf (i : String) : List Kraken.Label :=
  match i.splitOn "@" with
  | [_, l] => [l]
  | _ => []

/-- The toy architecture. -/
def toy : Arch where
  Instr := String
  Const := Kraken.Label
  label := id
  instrRefs := refOf
  instrModRefs _ := []
  instrPltRefs _ := []
  instrPlainRefs := refOf
  instrDiffs _ := []
  maxInstrSize := 4
  instrIssues _ := []
  wordShape n l := if validWidth n then some (.abs l 0) else none
  printInstr i := i
  printWord n l := s!".{n}byte {l}"
  printCodeAlign k := [s!".p2align {k}"]
  cfiOffsetAlign := 4
  cfiInitialCfaOffset := 4
  commentPrefix := "//"
  cetNote _ := ["# no property note"]

/-- A function `f` calling `g`, and a data word holding `f`'s address. -/
def good : Program toy :=
  { symbols := [{ name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Lf_end")) },
                { name := "g" }],
    sections := [{ name := .text, items := [.label "f", .instr "call @g", .instr "ret",
                                            .label ".Lf_end"] },
                 { name := .data, items := [.kraken (.word 8 "f")] }] }

#guard good.check == []
#guard good.wellFormed
#guard good.print ==
  "\t.globl f\n\t.type f, @function\n\t.globl g\n\t.section .text,\"ax\",@progbits\nf:\n\
  \tcall @g\n\tret\n.Lf_end:\n\t.section .data,\"aw\",@progbits\n\t.8byte f\n\
  \t.size f, .Lf_end-f\n\t.section .note.GNU-stack,\"\",@progbits\n"
#guard good.print { cet := true } == good.print ++ "# no property note\n"

/-- An instruction referring to an undefined local label, and one in a data section. -/
def bad : Program toy :=
  { symbols := [],
    sections := [{ name := .text, items := [.instr "jump @.Lnowhere"] },
                 { name := .data, items := [.instr "ret"] }] }

#guard bad.check.map (·.kind) ==
  [.instrOutsideCode, .undefinedReference ".Lnowhere"]

-- The diagnostics, as the command-line tool prints them, without namespace qualifiers.
#guard bad.check.map (fun e => s!"{e.pos.describe}: {e.kind.describe}") ==
  ["sections[1].items[0]: instrOutsideCode",
   "sections[0].items[0]: undefinedReference \".Lnowhere\""]


-- The landing-pad check, with the toy's landing pad `"pad"`.
def isPad (i : String) : Bool := i == "pad"

def pads : Program toy :=
  { symbols := [],
    sections := [{ name := .text, items := [.label ".La", .align 0 .explicit, .instr "pad", .instr "ret",
                                            .label ".Lb", .instr "ret"] },
                 { name := .data, items := [.label ".Lc", .instr "pad"] }] }

#guard pads.checkLandingPadsWith isPad [".La"] == []
#guard pads.isLandingPadWith isPad ".La" && !pads.isLandingPadWith isPad ".Lb"
#guard pads.checkLandingPadsWith isPad [".Lb", ".Lc", ".Lx", ".Lb"] ==
  [⟨.item 0 4, .missingLandingPad ".Lb"⟩, ⟨.item 1 0, .missingLandingPad ".Lc"⟩,
   ⟨.section 0, .missingLandingPad ".Lx"⟩]

-- A comment is transparent to the landing-pad check, and prints with the toy's prefix `//`.
def commented : Program toy :=
  { symbols := [],
    sections := [{ name := .text, items := [.label ".La", .comment "entry", .instr "pad",
                                            .comment "two\nlines"] }] }

#guard commented.isLandingPadWith isPad ".La"
#guard commented.check.map (·.kind) == [.badComment "two\nlines"]
#guard (commented.print.splitOn "\n").contains "\t// entry"

-- The relative CFI directives are checked from the toy's initial CFA offset, 4, and its CFI
-- alignment, 4: `rel_offset r, 0` is `offset r, -4`, then `-6` after `adjust 2`.
def relCfi (d : Int) : Program toy :=
  { symbols := [],
    sections := [{ name := .text, items := [.cfi .startproc, .cfi (.relOffset 1 0),
                                            .cfi (.adjustCfaOffset d), .cfi (.relOffset 1 0),
                                            .cfi .endproc] }] }

#guard (relCfi 4).check == []
#guard (relCfi 2).check.map (·.kind) == [.badCfiOffset (-6)]

-- What the code-model checker knows of `g` (undefined, global) and `f` (defined) in `good`.
#guard good.symInfo .pie .text "g" ==
  { pre := true, nullable := false, here := false, global := true }
#guard good.symInfo .pie .text "f" ==
  { pre := false, nullable := false, here := true, global := true }


-- The JSON program format over the toy: its instruction codec writes instructions and constants
-- as JSON strings, and the core's round trip holds for it.
instance : JsonFmt.Codec toy where
  target := "toy"
  encInstr i := .str i
  decInstr := JsonFmt.getStr
  encConst l := .str l
  decConst := JsonFmt.getStr

instance : JsonFmt.LawfulCodec toy where
  decInstr_encInstr _ := rfl
  decConst_encConst _ := rfl

theorem good_decodeJson_encodeJson : Program.decodeJson toy good.encodeJson = .ok good :=
  Program.decodeJson_encodeJson good

#guard good.encodeJson.compress ==
  "{\"files\":[],\"format\":\"lean-verified-asm\",\"sections\":[{\"items\":\
  [{\"label\":\"f\"},{\"instr\":\"call @g\"},{\"instr\":\"ret\"},{\"label\":\".Lf_end\"}],\
  \"name\":\".text\"},{\"items\":[{\"word\":{\"size\":8,\"value\":\"f\"}}],\"name\":\".data\"}],\
  \"symbols\":[{\"binding\":\"global\",\"definition\":{\"atLabel\":{\"log2Align\":0,\
  \"size\":{\"untilLabel\":\".Lf_end\"}}},\"name\":\"f\",\"type\":\"function\",\
  \"visibility\":\"default\"},{\"binding\":\"global\",\"definition\":null,\"name\":\"g\",\
  \"type\":\"notype\",\"visibility\":\"default\"}],\"target\":\"toy\",\"version\":2}"
-- The text round trip, and the decoder's errors: another architecture's program, and an
-- instruction the toy's codec does not read.
-- (Programs have no `BEq`: the decoded program is compared by its JSON, which records every
-- field, as `JsonTests.roundTrips` does.)
#guard ((good.encodeJsonString.toOption.bind (Program.decodeJsonString toy · |>.toOption)).map
  (·.encodeJson.compress)) == some good.encodeJson.compress
#guard (Program.decodeJsonString toy
  "{\"format\": \"lean-verified-asm\", \"version\": 2, \"target\": \"x86_64\"}" |>.map (·.print))
  matches .error "target: expected \"toy\", got \"x86_64\""
#guard (Program.decodeJsonString toy
  "{\"format\": \"lean-verified-asm\", \"version\": 2, \"target\": \"toy\", \
  \"sections\": [{\"name\": \".text\", \"items\": [{\"instr\": 1}]}]}" |>.map (·.print))
  matches .error "sections[0].items[0].instr: expected a string"

end ToyArch
