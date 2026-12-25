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
directives with the toy's comment prefix and CFA conventions, its own form issue and checker
error (`FormIssue.arch`, `ErrorKind.arch`), and writes and reads its programs in the JSON
format through a toy instruction codec. It encodes its instructions as the core's machine-code
fragments (`VerifiedAsm.Encode.Fragment`) over a few AArch64 relocation kinds of its own
(`ToyReloc`, a `RelocInfo`), and resolves them (`Fragment.resolve`) with their range, scaling
and alignment checks.

It also writes an ELF object for another machine through the core's generic object writer
(`VerifiedAsm.Elf.writeObject`): `toyObject`, a function for AArch64 (`EM_AARCH64`, its
relocation types and CFI convention, from the AArch64 ELF and DWARF supplements of the Arm ABI),
laid out by hand since the toy has no assembler (its code and relocations are the fragments'), with the mapping symbol `$x` AAELF64 requires
at the start of its code. `tests/elf/toy.sh` checks it with `readelf`. The writer refuses CFI
that the toy's code and data alignment factors cannot encode exactly, procedures too large for
an FDE, and relocations against sections without a section symbol (`refuses`).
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
  instrIssues i := if i.startsWith "unprintable" then [.arch "the toy prints no such instruction"] else []
  InstrFormOk i := i.startsWith "unprintable" = false
  instrIssues_eq_nil_iff i := by cases h : i.startsWith "unprintable" <;> simp [h]
  wordShape n l := if validWidth n then some (.abs l 0) else none
  printInstr i := i
  printWord n l := s!".{n}byte {l}"
  printCodeAlign k := [s!".p2align {k}"]
  -- AArch64's: saved registers 8-byte aligned (the CIE's data alignment factor, `-8`), and the
  -- CFA `sp + 0` on entry (`DW_CFA_def_cfa sp, 0`), as in `aarch64Elf` below.
  cfiOffsetAlign := 8
  cfiInitialCfaOffset := 0
  commentPrefix := "//"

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
-- The toy declares no property, so a mask prints no note.
#guard good.print { featureAnd := some 1 } == good.print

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

-- An architecture's own form issue (`FormIssue.arch`) and checker error (`ErrorKind.arch`), as
-- the command-line tool prints them.
def unprintable : Program toy :=
  { symbols := [], sections := [{ name := .text, items := [.instr "unprintable x", .instr "ret"] }] }

#guard unprintable.check.map (·.kind) == [.form (.arch "the toy prints no such instruction")]
#guard unprintable.check.map (fun e => s!"{e.pos.describe}: {e.kind.describe}") ==
  ["sections[0].items[0]: form (FormIssue.arch \"the toy prints no such instruction\")"]
#guard (ErrorKind.arch "a toy rule: VerifiedAsm.x").describe == "arch \"a toy rule: VerifiedAsm.x\""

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

-- The relative CFI directives are checked from the toy's initial CFA offset, 0, and its CFI
-- alignment, 8: `rel_offset r, -8` is `offset r, -8`, then `-12` after `adjust 4`.
def relCfi (d : Int) : Program toy :=
  { symbols := [],
    sections := [{ name := .text, items := [.cfi .startproc, .cfi (.relOffset 1 (-8)),
                                            .cfi (.adjustCfaOffset d), .cfi (.relOffset 1 (-8)),
                                            .cfi .endproc] }] }

#guard (relCfi 8).check == []
#guard (relCfi 4).check.map (·.kind) == [.badCfiOffset (-12)]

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
  \"type\":\"notype\",\"visibility\":\"default\"}],\"target\":\"toy\",\"version\":1}"
-- The text round trip, and the decoder's errors: another architecture's program, and an
-- instruction the toy's codec does not read.
-- (Programs have no `BEq`: the decoded program is compared by its JSON, which records every
-- field, as `JsonTests.roundTrips` does.)
#guard ((good.encodeJsonString.toOption.bind (Program.decodeJsonString toy · |>.toOption)).map
  (·.encodeJson.compress)) == some good.encodeJson.compress
#guard (Program.decodeJsonString toy
  "{\"format\": \"lean-verified-asm\", \"version\": 1, \"target\": \"x86_64\"}" |>.map (·.print))
  matches .error "target: expected \"toy\", got \"x86_64\""
#guard (Program.decodeJsonString toy
  "{\"format\": \"lean-verified-asm\", \"version\": 1, \"target\": \"toy\", \
  \"sections\": [{\"name\": \".text\", \"items\": [{\"instr\": 1}]}]}" |>.map (·.print))
  matches .error "sections[0].items[0].instr: expected a string"

/-! ## Fragments over an architecture's relocation kinds (`VerifiedAsm.Encode`), for AArch64

The toy encodes the instructions of `callG` below as the core's `Encode.Fragment`s, over a few
AArch64 relocation kinds (`ToyReloc`, from AAELF64), and its object's code and relocations are
those fragments' (`callGLayout`). The kinds' `apply` packs the A64 immediate fields as AAELF64
describes them; `Fragment.resolve` is tested on each, with its range, scaling and alignment
checks. -/

open VerifiedAsm.Encode

/-- Some AArch64 relocation kinds, as AAELF64 numbers them. -/
inductive ToyReloc where
  /-- `R_AARCH64_CALL26` (`bl`): `S + A - P`, a multiple of 4 in `[-2^27, 2^27)`, as `imm26`. -/
  | call26
  /-- `R_AARCH64_ADR_PREL_PG_HI21` (`adrp`): `Page(S + A) - Page(P)` in `[-2^32, 2^32)`, as
  `immhi:immlo` (bits 32 to 12). -/
  | adrPrelPgHi21
  /-- `R_AARCH64_ADD_ABS_LO12_NC` (`add`): bits 11 to 0 of `S + A`, as `imm12`; no check. -/
  | addAbsLo12Nc
  /-- `R_AARCH64_LDST64_ABS_LO12_NC` (a 64-bit `ldr`/`str`): bits 11 to 3 of `S + A`, as
  `imm12`; the low 3 bits must be 0 (the offset is scaled by 8). -/
  | ldst64AbsLo12Nc
  /-- `R_AARCH64_ABS64`: `S + A`, 64 bits, with no overflow check (AAELF64). -/
  | abs64
  deriving DecidableEq, Repr, Inhabited

/-- The 4 KiB page of an address. -/
def page (x : Int) : Int := x / 4096 * 4096

instance : RelocInfo ToyReloc where
  elfName
    | .call26 => "R_AARCH64_CALL26" | .adrPrelPgHi21 => "R_AARCH64_ADR_PREL_PG_HI21"
    | .addAbsLo12Nc => "R_AARCH64_ADD_ABS_LO12_NC"
    | .ldst64AbsLo12Nc => "R_AARCH64_LDST64_ABS_LO12_NC" | .abs64 => "R_AARCH64_ABS64"
  elfType
    | .call26 => 283 | .adrPrelPgHi21 => 275 | .addAbsLo12Nc => 277 | .ldst64AbsLo12Nc => 286
    | .abs64 => 257
  pcrel
    | .call26 | .adrPrelPgHi21 => true
    | _ => false
  bytes
    | .abs64 => 8
    | _ => 4
  value
    | .call26, s, p => s - p
    | .adrPrelPgHi21, s, p => page s - page p
    | _, s, _ => s
  apply k v w :=
    match k with
    | .call26 => packField w v 2 0 26 .signed
    | .adrPrelPgHi21 => do
      -- `immlo` (bits 29 and 30) holds bits 13 and 12, `immhi` (bits 5 to 23) bits 32 to 14.
      let w ← packField w v 12 29 2 .truncate
      packField w (v - v % 2 ^ 14) 14 5 19 .signed
    | .addAbsLo12Nc => packField w (v % 4096) 0 10 12 .truncate
    | .ldst64AbsLo12Nc => packField w (v % 4096) 3 10 12 .truncate
    | .abs64 => packField w v 0 0 64 .truncate

/-- `bl sym`, `adrp x0, sym`, `add x0, x0, :lo12:sym` and `ldr x0, [x0, :lo12:sym]`, with the
field to patch. -/
def withFixup (word : Nat) (k : ToyReloc) (sym : Kraken.Label) (addend : Int := 0) :
    Fragment ToyReloc :=
  { bytes := Elf.le 4 word, fixups := [{ offset := 0, kind := k, symbol := sym, addend }] }

def bl (sym : Kraken.Label) : Fragment ToyReloc := withFixup 0x94000000 .call26 sym
def adrp (sym : Kraken.Label) (addend : Int := 0) : Fragment ToyReloc :=
  withFixup 0x90000000 .adrPrelPgHi21 sym addend
def addLo12 (sym : Kraken.Label) : Fragment ToyReloc := withFixup 0x91000000 .addAbsLo12Nc sym
def ldrLo12 (sym : Kraken.Label) : Fragment ToyReloc := withFixup 0xf9400000 .ldst64AbsLo12Nc sym

/-- The toy's encoder: the A64 words of the instructions `callG` uses, and `bl @sym` with its
`R_AARCH64_CALL26` fixup. -/
def toyEncode (i : String) : Option (Fragment ToyReloc) :=
  match i.splitOn "bl @" with
  | ["", l] => some (bl l)
  | _ => ([("stp x29, x30, [sp, #-16]!", 0xa9bf7bfd), ("mov x29, sp", 0x910003fd),
          ("ldp x29, x30, [sp], #16", 0xa8c17bfd), ("ret", 0xd65f03c0)].lookup i).map
            fun w => { bytes := Elf.le 4 w }

/-- Symbols at fixed addresses. -/
def at_ (l : Kraken.Label) (a : Int) : Kraken.Label → Option Int := fun x => if x == l then some a else none

/-- The word `f` resolves to, at `pc`, with `sym` at `a`. -/
def resolved (f : Fragment ToyReloc) (pc a : Int) (sym := "s") : Option Nat :=
  (f.resolve (at_ sym a) pc).toOption.map readLe

/-- Whether resolving `f` fails with an error mentioning `what`. -/
def resolveFails (f : Fragment ToyReloc) (pc a : Int) (what : String) (sym := "s") : Bool :=
  match f.resolve (at_ sym a) pc with
  | .error e => (e.splitOn what).length > 1
  | .ok _ => false

-- `bl`: backward and forward, at both ends of its range, out of range, and misaligned.
#guard resolved (bl "s") 8 0 == some 0x97fffffe
#guard resolved (bl "s") 0 0x100 == some 0x94000040
#guard resolved (bl "s") 0 (2 ^ 27 - 4) == some 0x95ffffff
#guard resolved (bl "s") (2 ^ 27) 0 == some 0x96000000
#guard resolveFails (bl "s") 0 (2 ^ 27) "R_AARCH64_CALL26 against s at offset 0: 134217728 is out of range for a 26-bit signed field, scaled by 4"
#guard resolveFails (bl "s") (2 ^ 27 + 4) 0 "out of range"
#guard resolveFails (bl "s") 0 2 "R_AARCH64_CALL26 against s at offset 0: 2 is not a multiple of 4"
-- `adrp`: the page difference, in `immlo` and `immhi`, forward and backward; its range.
#guard resolved (adrp "s" 0x10) 0x1004 0x3000 == some 0xd0000000
#guard resolved (adrp "s") 0 0x12345678 == some 0xb0091a20
#guard resolved (adrp "s") 0x5000 0x1000 == some 0x90ffffe0
#guard resolved (adrp "s") 0 (2 ^ 32 - 1) == some 0xf07fffe0
#guard resolved (adrp "s") (2 ^ 32) 0 == some 0x90800000
#guard resolveFails (adrp "s") 0 (2 ^ 32) "out of range for a 19-bit signed field"
-- `:lo12:`: the low 12 bits, unchecked in `add`, scaled by 8 and aligned in a 64-bit `ldr`.
#guard resolved (addLo12 "s") 0 0x12345678 == some 0x9119e000
#guard resolved (ldrLo12 "s") 0 0x12345678 == some 0xf9433c00
#guard resolveFails (ldrLo12 "s") 0 0x1234567c "R_AARCH64_LDST64_ABS_LO12_NC against s at offset 0: 1660 is not a multiple of 8"
-- `ABS64`: an 8-byte field, signed or unsigned; with an addend; out of range.
#guard (({ bytes := List.replicate 8 0, fixups := [{ offset := 0, kind := .abs64, symbol := "s", addend := 8 }] } :
    Fragment ToyReloc).resolve (at_ "s" 0x400000) 0).toOption == some (Elf.le 8 0x400008)
#guard (({ bytes := List.replicate 8 0, fixups := [{ offset := 0, kind := .abs64, symbol := "s", addend := 0 }] } :
    Fragment ToyReloc).resolve (at_ "s" (-1)) 0).toOption == some (List.replicate 8 0xff)
#guard (({ bytes := List.replicate 8 0, fixups := [{ offset := 0, kind := .abs64, symbol := "s", addend := 0 }] } :
    Fragment ToyReloc).resolve (at_ "s" (2 ^ 64)) 0).toOption == some (List.replicate 8 0)
-- A field past the fragment's end, and an undefined symbol.
#guard resolveFails { bytes := List.replicate 4 0, fixups := [{ offset := 0, kind := .abs64, symbol := "s", addend := 0 }] }
  0 0 "R_AARCH64_ABS64 against s at offset 0: a 8-byte field past the fragment's end (4)"
#guard resolveFails (bl "t") 0 0 "undefined symbol t"

/-! `Fixup.value` and `Fragment.resolve` are `Fixup.valueWith` and `Fragment.resolveWith` with
one symbol map for every kind (milestone 16, step 16.3), `resolve` refusing a fragment with a
fixup whose target is not `plain` (a GOT slot, milestone 16; a TLS table's entry, milestone 20)
and `value` such a fixup: their bodies before that change, here verbatim, are equal to them on
fixups and fragments of `plain` kinds only (`value` for every architecture, `resolve` for the
toy, all of whose kinds are `plain`), so every such caller is unchanged. -/

section
open VerifiedAsm.Encode
variable {K : Type} [RelocInfo K]

def valueBefore (L : Kraken.Label → Option Int) (pc : Int) (f : Fixup K) : Except String Int :=
  match L f.symbol with
  | some s => .ok (RelocInfo.value f.kind (s + f.addend) (pc + f.offset))
  | none => .error s!"undefined symbol {f.symbol}"

def resolveBefore (L : Kraken.Label → Option Int) (pc : Int) (f : Fragment K) :
    Except String (List UInt8) := do
  f.check
  f.fixups.foldlM (init := f.bytes) fun bs x => do
    let n := RelocInfo.bytes x.kind
    let at_ := x.describe
    let new ← match RelocInfo.apply x.kind (← valueBefore L pc x) ((bs.drop x.offset).take n) with
      | .ok b => pure b
      | .error e => throw s!"{at_}: {e}"
    unless new.length = n do
      throw s!"{at_}: the patched field has {new.length} bytes, not {n}"
    return bs.take x.offset ++ new ++ bs.drop (x.offset + n)

-- `value` refuses a fixup whose target is not `plain`, and `resolve` a fragment with one; on any
-- other they are unchanged.
example (L : Kraken.Label → Option Int) (pc : Int) (f : Fixup K)
    (h : RelocInfo.targetClass f.kind = .plain) : f.value L pc = valueBefore L pc f := by
  rw [Fixup.value_eq_valueWith L pc f h]
  simp only [Fixup.valueWith, valueBefore, h, TargetClass.missing]; rfl
-- Every toy kind is `plain` (the default), so no toy fragment has a fixup against a table: every
-- toy fragment resolves as before, and under `withLink L G T I D` (so `withGot L G`) as under `L`.
theorem toy_hasTable (f : Fragment ToyReloc) : f.hasTable = false :=
  List.any_eq_false.mpr fun _ _ h => by simp at h; exact h rfl
example (L : Kraken.Label → Option Int) (pc : Int) (f : Fixup ToyReloc) :
    f.value L pc = valueBefore L pc f := rfl
example (L : Kraken.Label → Option Int) (pc : Int) (f : Fragment ToyReloc) :
    f.resolve L pc = resolveBefore L pc f := by
  rw [Fragment.resolve_eq_resolveWith L pc f (toy_hasTable f)]; rfl
example (L G T I D : Kraken.Label → Option Int) (pc : Int) (f : Fragment ToyReloc) :
    f.resolveWith (withLink L G T I D) pc = f.resolve L pc := by
  rw [Fragment.resolveWith_withLink L G T I D pc f (toy_hasTable f),
    Fragment.resolve_eq_resolveWith L pc f (toy_hasTable f)]
example (L G : Kraken.Label → Option Int) (pc : Int) (f : Fragment ToyReloc) :
    f.resolveWith (withGot L G) pc = f.resolve L pc := by
  rw [withGot_eq_withLink, Fragment.resolveWith_withLink L G _ _ _ pc f (toy_hasTable f),
    Fragment.resolve_eq_resolveWith L pc f (toy_hasTable f)]

/-- `Fragment.check` before step 16.3 added `RelocInfo.addendZero`, verbatim. -/
def checkBefore (f : Fragment K) : Except String Unit :=
  f.fixups.forM fun x => do
    let n := RelocInfo.bytes x.kind
    unless x.offset + n ≤ f.bytes.length do
      throw s!"{x.describe}: a {n}-byte field past the fragment's end ({f.bytes.length})"

-- A kind with no `addendZero` (every toy kind, by the default) is checked as before.
example (f : Fragment ToyReloc) : f.check = checkBefore f := rfl

end
-- The fixups as ELF relocations, at the fragment's offset in its section.
#guard (((bl "g").relocs 8).toOption.map (·.map fun r => (r.offset, r.type, r.addend))) == some [(8, 283, 0)]
#guard (((adrp "g" 16).relocs 0).toOption.map (·.map fun r => (r.offset, r.type, r.addend))) == some [(0, 275, 16)]
-- `relocs` checks the fields' bounds as `resolve` does: an 8-byte field at offset 0 of 4 bytes,
-- and a 4-byte one at offset 1.
#guard match (({ bytes := List.replicate 4 0, fixups := [{ offset := 0, kind := .abs64, symbol := "s", addend := 0 }] } :
    Fragment ToyReloc).relocs 0) with
  | .error e => e == "R_AARCH64_ABS64 against s at offset 0: a 8-byte field past the fragment's end (4)"
  | .ok _ => false
#guard (({ bytes := List.replicate 4 0, fixups := [{ offset := 1, kind := .call26, symbol := "s", addend := 0 }] } :
    Fragment ToyReloc).relocs 0).toOption.isNone
-- `relocs` returns the relocations in offset order (the object writer's), keeping the order
-- of fixups at the same offset.
#guard ((({ bytes := List.replicate 16 0, fixups := [{ offset := 8, kind := .call26, symbol := "a", addend := 0 },
    { offset := 4, kind := .call26, symbol := "b", addend := 0 },
    { offset := 8, kind := .call26, symbol := "c", addend := 0 }] } : Fragment ToyReloc).relocs 0).toOption.map
    (·.map fun r => (r.offset, repr r.target |>.pretty))) ==
  some [(4, repr (Elf.Target.sym "b") |>.pretty), (8, repr (Elf.Target.sym "a") |>.pretty),
        (8, repr (Elf.Target.sym "c") |>.pretty)]
-- `packField` refuses a field of width 0 or one that does not lie inside the word.
#guard (packField [0, 0, 0, 0] 1 0 0 0 .truncate).toOption.isNone
#guard (packField [0, 0, 0, 0] 1 0 31 2 .truncate).toOption.isNone
#guard (packField [0, 0, 0, 0] 1 0 0 33 .truncate).toOption.isNone
#guard (packField [0, 0, 0, 0] 1 0 31 1 .truncate).toOption == some [0, 0, 0, 0x80]
#guard (packField [] 0 0 0 1 .truncate).toOption.isNone

/-! ## The generic object writer, for AArch64 -/

open VerifiedAsm.Elf

/-- AArch64 for the object writer. From ELF for the Arm 64-bit Architecture (AAELF64):
`EM_AARCH64` 183, `R_AARCH64_ABS64` 257, `R_AARCH64_ABS32` 258, `R_AARCH64_PREL32` 261. From
DWARF for the Arm 64-bit Architecture (AADWARF64), which fixes the register numbering and the
CFA's meaning: `x30` (DWARF register 30) as the return address column, and `sp` (DWARF register
31) as the CFA on entry, `DW_CFA_def_cfa sp, 0`. The CIE's code and data alignment factors, 4
and `-8`, are not the ABI's: they are an assembler's choice (the one GNU `as` makes for AArch64:
A64 instructions are 4 bytes, saved registers 8), which the toy adopts. -/
def aarch64Elf : ElfArch where
  machine := 183
  debugRelocs := { abs32 := 258, abs64 := 257 }
  cfi := { codeAlign := 4, dataAlign := -8, raColumn := 30, initial := [.defCfa 31 0],
           pcrel32 := 261 }
  -- The fields the toy's relocations patch: `CALL26` 4 bytes (an A64 instruction), `ABS64` 8,
  -- `ABS32` and `PREL32` 4.
  relocWidth
    | 283 | 258 | 261 => some 4
    | 257 => some 8
    | _ => none

/-- `R_AARCH64_CALL26`. -/
def rCall26 : Nat := 283

/-- A function `f` calling an undefined `g` with a frame record, with CFI and line rows, a
data word holding `f`'s address, and three more data words, zero in the program, that only the
layout's relocations fill (as an assembler's own relocations would): against `h`, a name
nothing declares, `w`, a declared undefined weak symbol, and the note section `.note.toy`. No
item refers to `h` or `w`, so the object's symbols must come from the relocations. -/
def callG : Program toy :=
  { symbols := [{ name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Lf_end")) },
                { name := "p", binding := .«local», type := .object,
                  definition := some (.atLabel (.bytes 8) 3) },
                { name := "w", binding := .weak }],
    sections := [{ name := .text, items := [.label "f", .cfi .startproc, .loc 1 1 0,
                    .instr "stp x29, x30, [sp, #-16]!", .cfi (.defCfaOffset 16),
                    .cfi (.offset 29 (-16)), .cfi (.offset 30 (-8)), .loc 1 2 0,
                    .instr "mov x29, sp", .loc 1 3 0, .instr "bl @g", .loc 1 4 0,
                    .instr "ldp x29, x30, [sp], #16", .cfi (.restore 30), .cfi (.restore 29),
                    .cfi (.defCfaOffset 0), .instr "ret", .cfi .endproc,
                    .label ".Lf_end"] },
                 { name := .data, items := [.align 3 .explicit, .label "p", .kraken (.word 8 "f"), .zero 24] }],
    files := ["toy.s"] }

/-- `callG`'s code: its instructions, encoded by `toyEncode`, each at its offset in `.text`. -/
def callGCode : List (Nat × Fragment ToyReloc) :=
  let frags := callG.sections.flatMap (·.items) |>.filterMap fun
    | .kraken (.instr i) => toyEncode i
    | _ => none
  (frags.foldl (fun (o, acc) f => (o + f.size, acc ++ [(o, f)])) (0, [])).2

-- Every instruction is encoded, to the A64 words of `stp`, `mov`, `bl`, `ldp` and `ret`, and
-- the `bl`'s fixup is the object's `R_AARCH64_CALL26` against `g` at offset 8.
#guard callGCode.length == 5
#guard callGCode.flatMap (·.2.bytes) ==
  [0xa9bf7bfd, 0x910003fd, 0x94000000, 0xa8c17bfd, 0xd65f03c0].flatMap (le 4)
/-- The relocations of `callGCode` (empty if a fixup lay outside its fragment; none does). -/
def callGRelocs : List Reloc :=
  ((callGCode.mapM fun (o, (f : Fragment ToyReloc)) => f.relocs o).toOption.map List.flatten).getD []
#guard (callGCode.mapM fun (o, (f : Fragment ToyReloc)) => f.relocs o).toOption.isSome
#guard callGRelocs.map (fun r => (r.offset, r.type, r.addend)) == [(8, rCall26, 0)]

/-- `callG`'s sections, as an AArch64 assembler lays them out (A64 encodings, little-endian):
the code and its relocations are `callGCode`'s. -/
def callGLayout : Assembly where
  secs := #[.text, .data, .bss]
  data := #[ByteArray.empty.pushList (callGCode.flatMap (·.2.bytes)), ByteArray.empty.pushN 32, .empty]
  sizes := #[20, 32, 0]
  aligns := #[4, 8, 1]
  labelOff := {("$x", (0, 0)), ("f", (0, 0)), (".Lf_end", (0, 20)), ("p", (1, 0))}
  relocs := #[callGRelocs.toArray,
              #[{ offset := 0, type := aarch64Elf.debugRelocs.abs64, target := .sym "f", addend := 0 },
                { offset := 8, type := aarch64Elf.debugRelocs.abs64, target := .sym "h", addend := 0 },
                { offset := 16, type := aarch64Elf.debugRelocs.abs64, target := .sym "w", addend := 0 },
                { offset := 24, type := aarch64Elf.debugRelocs.abs64, target := .sec ".note.toy",
                  addend := 0 }],
              #[]]
  -- AAELF64's mapping symbol at the start of the A64 code (the toy does not generate them).
  keepLabels := #["$x"]
  rows := #[(0, { addr := 0, file := 1, line := 1, col := 0 }),
            (0, { addr := 4, file := 1, line := 2, col := 0 }),
            (0, { addr := 8, file := 1, line := 3, col := 0 }),
            (0, { addr := 12, file := 1, line := 4, col := 0 })]
  fdes := #[{ sec := ".text", start := 0, stop := 20,
              ops := [(4, .defCfaOffset 16), (4, .offset 29 (-16)), (4, .offset 30 (-8)),
                      (16, .restore 30), (16, .restore 29), (16, .defCfaOffset 0)] }]
  bss := 2
  -- A note (name `"Toy"`, type 1, a 4-byte descriptor), which `.data` refers to.
  notes := #[{ name := ".note.toy", type := shtNote, addralign := 4,
               data := ByteArray.empty.pushList ([4, 4, 1].flatMap (le 4) ++
                 [0x54, 0x6f, 0x79, 0] ++ le 4 0x2a) }]

/-- The object. -/
def toyObject : Except String ByteArray := writeObject aarch64Elf callG refOf' callGLayout
where
  refOf' : Item toy → List Kraken.Label
    | .kraken (.instr i) => refOf i
    | .kraken (.word _ l) => [l]
    | _ => []

/-- A little-endian field of a byte array. -/
def field (b : ByteArray) (at_ n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => acc * 256 + (b.get! (at_ + i)).toNat) 0

-- An ELF64 little-endian relocatable object for `EM_AARCH64`, its section header table last.
#guard match toyObject with
  | .ok b => b.extract 0 7 == ⟨#[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1]⟩ && field b 16 2 == 1 &&
    field b 18 2 == 183 && field b 40 8 + 64 * field b 60 2 == b.size
  | .error _ => false
-- After the epilogue's `ldp` (`DW_CFA_advance_loc 3` to 16): `x30` and `x29` restored, the
-- CFA `sp + 0`.
#guard (ehFrame aarch64Elf.cfi callGLayout.fdes.toList |>.toOption |>.join).map
    (fun s => (s.data.toList.drop 0x2c).take 5) == some [0x43, 0xde, 0xdd, 0x0e, 0x00]

/-- `callGLayout` with the procedure's directives replaced by `ops`. -/
def withOps (ops : List (Nat × CfiDirective)) : Assembly :=
  { callGLayout with fdes := callGLayout.fdes.map ({ · with ops }) }

/-- Whether the object writer refuses the layout `l`, with an error mentioning `what`. -/
def refuses (l : Assembly) (what : String) : Bool :=
  match writeObject aarch64Elf callG toyObject.refOf' l with
  | .error e => (e.splitOn what).length > 1
  | .ok _ => false

-- CFI the toy's factors cannot encode exactly is refused, not rounded: a save offset not a
-- multiple of 8 (`-4` would be encoded as `cfa-8`), a negative CFA offset not a multiple of 8,
-- a directive 5 bytes into the procedure (it would be encoded at 4), and one out of order.
#guard refuses (withOps [(4, .offset 30 (-4))]) "data alignment factor"
#guard refuses (withOps [(4, .defCfa 31 (-12))]) "data alignment factor"
#guard refuses (withOps [(5, .defCfaOffset 16)]) "code alignment factor"
#guard refuses (withOps [(8, .defCfaOffset 16), (4, .offset 30 (-8))]) "before the previous"
-- A directive after the procedure's end. Procedures whose size the FDE's signed 4-byte range
-- (`DW_EH_PE_sdata4`) cannot hold (`2 ^ 31` would read as negative, `2 ^ 32` as 0) or that end
-- before they start are refused by `ehFrame` itself; the writer refuses them sooner, as
-- outside their section (`Assembly.issue`).
#guard refuses (withOps [(24, .defCfaOffset 16)]) "after the procedure's end"
/-- Whether `ehFrame` refuses the toy's FDE changed by `g`, with an error mentioning `what`. -/
def ehRefuses (g : Fde → Fde) (what : String) : Bool :=
  match ehFrame aarch64Elf.cfi (callGLayout.fdes.toList.map g) with
  | .error e => (e.splitOn what).length > 1
  | .ok _ => false
#guard ehRefuses ({ · with stop := 2 ^ 31 }) "signed 4-byte (sdata4) address range"
#guard ehRefuses ({ · with stop := 2 ^ 32 }) "signed 4-byte (sdata4) address range"
#guard ehRefuses ({ · with start := 8, stop := 4, ops := [] }) "ending before it starts"
#guard refuses { callGLayout with fdes := callGLayout.fdes.map ({ · with stop := 2 ^ 31 }) }
  "outside the section"
#guard refuses { callGLayout with fdes := callGLayout.fdes.map ({ · with start := 8, stop := 4, ops := [] }) }
  "outside the section"
#guard (ehFrame aarch64Elf.cfi (callGLayout.fdes.toList.map ({ · with stop := 2 ^ 31 }))).toOption.isNone
#guard (ehFrame aarch64Elf.cfi (callGLayout.fdes.toList.map ({ · with stop := 2 ^ 31 - 1 }))).toOption.isSome

-- Sections are found by name, so a supplied note whose name is a program section's (here
-- `.text`, which would take over `f`, `.rela.text`'s `sh_info` and the FDE's relocation) or a
-- generated section's is refused, as are two notes of one name.
#guard refuses { callGLayout with notes := callGLayout.notes.map ({ · with name := ".text" }) }
  "two sections named .text"
#guard refuses { callGLayout with notes := callGLayout.notes.map ({ · with name := ".rela.data" }) }
  "two sections named .rela.data"
#guard refuses { callGLayout with notes := callGLayout.notes.map ({ · with name := ".symtab" }) }
  "two sections named .symtab"
#guard refuses { callGLayout with notes := callGLayout.notes.map ({ · with name := ".note.GNU-stack" }) }
  "two sections named .note.GNU-stack"
#guard refuses { callGLayout with notes := callGLayout.notes ++ callGLayout.notes }
  "two sections named .note.toy"

/-- The symbols of an ELF64 object `b`, from its `.symtab` (the first `SHT_SYMTAB` section),
the null symbol left out: each one's name, binding and section index. -/
def symbolsOf (b : ByteArray) : List (String × Nat × Nat) :=
  let shoff := field b 40 8
  let shnum := field b 60 2
  let sh (i k n : Nat) := field b (shoff + 64 * i + k) n
  match (List.range shnum).find? (sh · 4 4 == 2) with
  | none => []
  | some i =>
    let (off, size, str) := (sh i 24 8, sh i 32 8, sh (sh i 40 4) 24 8)
    let name (at_ : Nat) : String :=
      let len := ((List.range (b.size - at_)).find? fun k => b.get! (at_ + k) == 0).getD 0
      String.fromUTF8! (b.extract at_ (at_ + len))
    (List.range (size / 24)).drop 1 |>.map fun j =>
      let e := off + 24 * j
      (name (str + field b e 4), field b (e + 4) 1 / 16, field b (e + 6) 2)

/-- `callG` with the GOT symbol `GOT` declared with binding `bind`, and the layout naming it as
the GOT symbol. -/
def withGot (bind : Binding) : Except String ByteArray :=
  writeObject aarch64Elf { callG with symbols := callG.symbols ++ [{ name := "GOT", binding := bind }] }
    toyObject.refOf' { callGLayout with gotSym := some "GOT" }

-- The GOT symbol: undefined and global when the program does not declare it; when it does,
-- its declaration, once (global or weak), not a second, global entry.
#guard ((writeObject aarch64Elf callG toyObject.refOf' { callGLayout with gotSym := some "GOT" }).toOption.map
    fun b => (symbolsOf b).filter (·.1 == "GOT")) == some [("GOT", 1, 0)]
#guard ((withGot .global).toOption.map fun b => (symbolsOf b).filter (·.1 == "GOT")) ==
  some [("GOT", 1, 0)]
#guard ((withGot .weak).toOption.map fun b => (symbolsOf b).filter (·.1 == "GOT")) ==
  some [("GOT", 2, 0)]
-- The toy object's symbols, as readelf lists them (tests/elf/toy.sh).
#guard (toyObject.toOption.map fun b => (symbolsOf b).map (·.1)) ==
  some ["", "", "", "", "", "", "p", "$x", "f", "w", "g", "h"]

/-- `callGLayout` with the relocation against `.note.toy` made against the section `s`. -/
def withNoteTarget (s : String) : Assembly :=
  { callGLayout with relocs := callGLayout.relocs.map (·.map fun r =>
      if r.target == .sec ".note.toy" then { r with target := .sec s } else r) }

-- Any section the writer lists before `.symtab` may be the target of a relocation, by its
-- section symbol, `.note.GNU-stack` included; the `.rela` sections, `.symtab` and `.strtab` are
-- refused, cleanly.
#guard (writeObject aarch64Elf callG toyObject.refOf' (withNoteTarget ".note.GNU-stack")).toOption.isSome
#guard (writeObject aarch64Elf callG toyObject.refOf' (withNoteTarget ".eh_frame")).toOption.isSome
#guard refuses (withNoteTarget ".symtab") "not one a relocation may target"
#guard refuses (withNoteTarget ".strtab") "not one a relocation may target"
#guard refuses (withNoteTarget ".rela.text") "not one a relocation may target"
#guard refuses (withNoteTarget ".nowhere") "not one a relocation may target"

-- Relative directives are resolved from the CIE's CFA offset, `sp + 0`, before anything else:
-- `adjust_cfa_offset 16` and `rel_offset x29, 0`/`x30, 8` are the prologue's
-- `def_cfa_offset 16` and `offset x29, -16`/`x30, -8`, so the section is the same; the checks
-- see the resolved offsets (`rel_offset x30, 4` is `offset x30, -12`); and a convention whose
-- CIE sets another CFA offset than the toy's `cfiInitialCfaOffset` is refused.
#guard (ehFrame aarch64Elf.cfi (withOps [(4, .adjustCfaOffset 16), (4, .relOffset 29 0),
    (4, .relOffset 30 8), (16, .restore 30), (16, .restore 29), (16, .adjustCfaOffset (-16))]).fdes.toList
    |>.toOption |>.join).map (·.data) ==
  (ehFrame aarch64Elf.cfi callGLayout.fdes.toList |>.toOption |>.join).map (·.data)
#guard refuses (withOps [(4, .adjustCfaOffset 16), (4, .relOffset 30 4)]) "data alignment factor"
#guard match writeObject { aarch64Elf with cfi := { aarch64Elf.cfi with initial := [.defCfa 31 16] } }
    callG toyObject.refOf' callGLayout with
  | .error e => (e.splitOn "initial CFA offset 16").length > 1
  | .ok _ => false

-- Line rows out of address order within a section, or past its end, are refused, not reordered
-- (the line program would clamp the step back to 0 and shift the later rows).
#guard refuses { callGLayout with rows := callGLayout.rows.swapIfInBounds 1 2 } "line rows out of address order"
#guard refuses { callGLayout with rows := callGLayout.rows.push (0, { addr := 24, file := 1, line := 5, col := 0 }) }
  "past the section's end"

-- Nothing in the layout is trusted (`Assembly.issue`): every index and range is checked
-- before the writer uses it, and refused with a message, not read out of bounds or defaulted.
-- An FDE past its section's end (`0..24` in a `.text` of 20 bytes), or in no program section.
#guard refuses { callGLayout with fdes := callGLayout.fdes.map ({ · with stop := 24 }) }
  "outside the section (0..20)"
#guard refuses { callGLayout with fdes := callGLayout.fdes.map ({ · with sec := ".nowhere" }) }
  "not a program section"
-- A line row in a section the layout does not have.
#guard refuses { callGLayout with rows := callGLayout.rows.push (7, { addr := 0, file := 1, line := 5, col := 0 }) }
  "a line row in section 7, of 3"
-- Relocations: patching bytes past the section's end, of a type whose width the machine does
-- not give, out of offset order, or in a `@nobits` section.
#guard refuses { callGLayout with relocs := callGLayout.relocs.modify 1 (·.push
    { offset := 28, type := aarch64Elf.debugRelocs.abs64, target := .sym "f", addend := 0 }) }
  "8-byte relocation past the section's end (32)"
#guard refuses { callGLayout with relocs := callGLayout.relocs.modify 0 (·.map ({ · with type := 999 })) }
  "whose width the machine does not give"
#guard refuses { callGLayout with relocs := callGLayout.relocs.modify 1 (·.reverse) }
  "out of offset order"
#guard refuses { callGLayout with relocs := callGLayout.relocs.modify 2 (·.push
    { offset := 0, type := aarch64Elf.debugRelocs.abs32, target := .sym "f", addend := 0 }) }
  "a relocation in a @nobits section"
-- Labels: in a section the layout does not have, or past its section's end; a kept label,
-- or a symbol defined at a label, without a place.
#guard refuses { callGLayout with labelOff := callGLayout.labelOff.insert "p" (5, 0) }
  "the label p in section 5, of 3"
#guard refuses { callGLayout with labelOff := callGLayout.labelOff.insert "p" (1, 33) }
  "past the section's end (32)"
#guard refuses { callGLayout with labelOff := callGLayout.labelOff.erase "$x" }
  "the kept label $x has no place"
#guard refuses { callGLayout with labelOff := callGLayout.labelOff.erase "f" }
  "the symbol f, defined at a label, has no place"
-- A symbol whose size runs to a label in another section, or to one with no place.
#guard refuses { callGLayout with labelOff := callGLayout.labelOff.insert ".Lf_end" (1, 0) }
  "not after it in its section"
#guard refuses { callGLayout with labelOff := callGLayout.labelOff.erase ".Lf_end" }
  "which has no place"
-- A local common symbol outside `bss`, and a `bss` the layout does not have.
/-- The object of `callG` with a local common symbol `c` of 4 bytes and alignment `al`, placed
at `place` (if anywhere) in a layout whose `bss` is `bss`, `bssSize` bytes long and aligned
to `bssAlign`. -/
def withCommon (place : Option (Nat × Nat)) (bss : Nat) (al : Nat := 4) (bssAlign : Nat := 4)
    (bssSize : Nat := 4) :
    Except String ByteArray :=
  let p : Program toy := { callG with symbols := callG.symbols ++
    [{ name := "c", binding := .«local», type := .object, definition := some (.common 4 al) }] }
  let labelOff := match place with
    | some pl => callGLayout.labelOff.insert "c" pl
    | none => callGLayout.labelOff
  let sizes := callGLayout.sizes.set! 2 bssSize
  let aligns := callGLayout.aligns.set! 2 bssAlign
  let lay := { callGLayout with bss := bss, sizes := sizes, aligns := aligns, labelOff := labelOff }
  writeObject aarch64Elf p toyObject.refOf' lay

/-- Whether `r` is an error mentioning `what`. -/
def errorWith (r : Except String ByteArray) (what : String) : Bool :=
  match r with
  | .error e => (e.splitOn what).length > 1
  | .ok _ => false

-- A local common symbol: outside `bss`, past its end, without a place, in a `bss` the layout
-- does not have, at an offset not a multiple of its alignment, in a `bss` less aligned than
-- it; and a common symbol whose alignment is not a power of 2.
#guard (withCommon (some (2, 0)) 2).toOption.isSome
#guard errorWith (withCommon (some (1, 0)) 2) "the local common symbol c outside .bss"
#guard errorWith (withCommon (some (2, 2)) 2) "the local common symbol c outside .bss"
#guard errorWith (withCommon none 2) "the local common symbol c has no place"
#guard errorWith (withCommon (some (2, 0)) 3) "local common symbols in section 3, of 3"
#guard errorWith (withCommon (some (2, 2)) 2 (al := 2)) "outside .bss"
#guard (withCommon (some (2, 0)) 2 (al := 2)).toOption.isSome
#guard errorWith (withCommon (some (2, 2)) 2 (bssSize := 8))
  "the local common symbol c at .bss+2, not a multiple of its alignment 4"
#guard errorWith (withCommon (some (2, 0)) 2 (al := 4) (bssAlign := 2))
  "the local common symbol c's alignment 4, more than .bss's (2)"
#guard errorWith (withCommon (some (2, 0)) 2 (al := 3)) "the common symbol c's alignment 3, not a power of 2"
-- The sections' arrays: one entry per section, contents matching sizes, alignments powers of 2.
#guard refuses { callGLayout with sizes := callGLayout.sizes.push 0 } "4 sizes entries for 3 sections"
#guard refuses { callGLayout with aligns := callGLayout.aligns.pop } "2 aligns entries for 3 sections"
#guard refuses { callGLayout with sizes := callGLayout.sizes.set! 1 40 } ".data: 32 bytes of contents for a size of 40"
#guard refuses { callGLayout with data := callGLayout.data.set! 2 (ByteArray.empty.pushN 4) }
  ".bss: @nobits, but with 4 bytes of contents"
#guard refuses { callGLayout with aligns := callGLayout.aligns.set! 1 6 } ".data: an alignment of 6, not a power of 2"
-- A note with a section cross-reference.
#guard refuses { callGLayout with notes := callGLayout.notes.map ({ · with link := 1 }) }
  "refers to other sections"

-- Line rows naming a file the program does not have (files are numbered from 1).
#guard refuses { callGLayout with rows := callGLayout.rows.modify 1 fun (si, r) => (si, { r with file := 0 }) }
  "in file 0, of 1"
#guard refuses { callGLayout with rows := callGLayout.rows.modify 1 fun (si, r) => (si, { r with file := 2 }) }
  "in file 2, of 1"
-- Relocations with an addend outside `r_addend`'s signed 64 bits, or a type outside `r_info`'s
-- 32 bits (under a machine that gives it a width).
#guard refuses { callGLayout with relocs := callGLayout.relocs.modify 0 (·.map ({ · with addend := 2 ^ 63 })) }
  "outside r_addend's signed 64 bits"
#guard refuses { callGLayout with relocs := callGLayout.relocs.modify 0 (·.map ({ · with addend := -2 ^ 63 - 1 })) }
  "outside r_addend's signed 64 bits"
#guard errorWith (writeObject { aarch64Elf with relocWidth := fun t => if t == 2 ^ 32 then some 4 else aarch64Elf.relocWidth t }
    callG toyObject.refOf' { callGLayout with relocs := callGLayout.relocs.modify 0 (·.map ({ · with type := 2 ^ 32 })) })
  "more than r_info's 32 bits hold"
-- The relocations the writer generates for `.eh_frame` and the line information: an addend
-- outside `r_addend`'s signed 64 bits (an FDE, or a line sequence, starting at `2 ^ 63` in a
-- large `@nobits` section) is refused; one just below it is written.
/-- `callGLayout` with a `.bss` of `size` bytes, and an FDE `[start, start + 4)` in it. -/
def bssFde (size start : Nat) : Assembly :=
  { callGLayout with sizes := callGLayout.sizes.set! 2 size,
                     fdes := callGLayout.fdes.push { sec := ".bss", start, stop := start + 4, ops := [] } }
/-- `callGLayout` with a `.bss` of `size` bytes, and a line row at `addr` in it. -/
def bssRow (size addr : Nat) : Assembly :=
  { callGLayout with sizes := callGLayout.sizes.set! 2 size,
                     rows := callGLayout.rows.push (2, { addr, file := 1, line := 5, col := 0 }) }
#guard refuses (bssFde (2 ^ 63 + 4) (2 ^ 63))
  ".eh_frame+60: a generated relocation addend 9223372036854775808, outside r_addend's signed 64 bits"
#guard (writeObject aarch64Elf callG toyObject.refOf' (bssFde (2 ^ 63 - 1) (2 ^ 63 - 5))).toOption.isSome
#guard refuses (bssRow (2 ^ 63 + 4) (2 ^ 63))
  ".debug_line+61: a generated relocation addend 9223372036854775808, outside r_addend's signed 64 bits"
#guard (writeObject aarch64Elf callG toyObject.refOf' (bssRow (2 ^ 63 - 1) (2 ^ 63 - 1))).toOption.isSome
-- Symbol sizes outside `st_size`'s 64 bits.
#guard errorWith (writeObject aarch64Elf { callG with symbols := callG.symbols.map fun s =>
    if s.name == "p" then { s with definition := some (.atLabel (.bytes (2 ^ 64)) 3) } else s }
    toyObject.refOf' callGLayout) "the symbol p's size 18446744073709551616, more than st_size holds"
#guard errorWith (writeObject aarch64Elf { callG with symbols := callG.symbols ++
    [{ name := "gc", type := .object, definition := some (.common (2 ^ 64) 8) }] } toyObject.refOf' callGLayout)
  "the common symbol gc's size 18446744073709551616, more than st_size holds"
-- Notes: an alignment that is not a power of 2; `SHT_NOTE` contents that are not note entries
-- at the note's alignment (the toy's 20-byte entry is 24 at alignment 8), cut short, or with a
-- name not NUL-terminated; a type outside `sh_type`'s 32 bits.
/-- `callGLayout` with its note changed by `g`. -/
def withNote (g : Section → Section) : Assembly := { callGLayout with notes := callGLayout.notes.map g }
#guard refuses (withNote ({ · with addralign := 3 })) "an alignment of 3, not a power of 2"
#guard refuses (withNote ({ · with addralign := 16 })) "an alignment of 16, not 4 or 8"
#guard refuses (withNote ({ · with addralign := 8 })) "the entry at 0 runs past the end (20)"
#guard refuses (withNote fun s => { s with data := s.data.extract 0 16 }) "runs past the end (16)"
#guard refuses (withNote fun s => { s with data := s.data.extract 0 8 }) "an entry header at 0 past the end (8)"
#guard refuses (withNote fun s => { s with data := s.data.set! 15 0x21 }) "a name that is not NUL-terminated"
#guard refuses (withNote fun s => { s with data := s.data ++ ByteArray.empty.pushN 4 })
  "an entry header at 20 past the end (24)"
#guard refuses (withNote ({ · with type := 2 ^ 32 })) "more than sh_type holds"
-- Two well-formed entries, and an empty note, are accepted.
#guard (writeObject aarch64Elf callG toyObject.refOf' (withNote fun s => { s with data := s.data ++ s.data })).toOption.isSome
#guard (writeObject aarch64Elf callG toyObject.refOf' (withNote ({ · with data := .empty }))).toOption.isSome
-- The machine: an `e_machine` outside 2 bytes; debug or `.eh_frame` relocation types outside
-- `r_info`'s 32 bits (even under a machine that gives them the field's width), or whose width
-- is not the field's.
/-- Whether the writer refuses the toy object under the machine `m`, with an error mentioning
`what`. -/
def refusesArch (m : ElfArch) (what : String) : Bool :=
  errorWith (writeObject m callG toyObject.refOf' callGLayout) what
#guard refusesArch { aarch64Elf with machine := 2 ^ 16 } "does not fit e_machine"
#guard refusesArch { aarch64Elf with debugRelocs := { aarch64Elf.debugRelocs with abs32 := 257 } }
  "the debug abs32 relocation type 257 is not one the machine gives a width of 4 bytes"
#guard refusesArch { aarch64Elf with debugRelocs := { aarch64Elf.debugRelocs with abs64 := 258 } }
  "the debug abs64 relocation type 258"
#guard refusesArch { aarch64Elf with cfi := { aarch64Elf.cfi with pcrel32 := 999 } }
  "the CFI pcrel32 relocation type 999"
/-- `aarch64Elf`, also giving relocation type `t` the width `w`. -/
def widthFor (t w : Nat) : ElfArch :=
  { aarch64Elf with relocWidth := fun t' => if t' == t then some w else aarch64Elf.relocWidth t' }
#guard refusesArch { widthFor (2 ^ 32) 4 with debugRelocs := { aarch64Elf.debugRelocs with abs32 := 2 ^ 32 } }
  "the debug abs32 relocation type 4294967296 does not fit r_info's 32 bits"
#guard refusesArch { widthFor (2 ^ 32 + 1) 8 with debugRelocs := { aarch64Elf.debugRelocs with abs64 := 2 ^ 32 + 1 } }
  "the debug abs64 relocation type 4294967297 does not fit r_info's 32 bits"
#guard refusesArch { widthFor (2 ^ 32) 4 with cfi := { aarch64Elf.cfi with pcrel32 := 2 ^ 32 } }
  "the CFI pcrel32 relocation type 4294967296 does not fit r_info's 32 bits"
-- The CFI convention: a return address column outside the version 1 CIE's byte, code or data
-- alignment factors of 0, initial instructions with a `startproc` or an unmatched
-- `restore_state` (`ehFrame` and the writer refuse them alike).
/-- Whether the writer and `ehFrame` both refuse the toy object under the CFI convention
`cfi`, with an error mentioning `what`. -/
def refusesCfi (cfi : CfiConvention) (what : String) : Bool :=
  refusesArch { aarch64Elf with cfi } what &&
  match ehFrame cfi callGLayout.fdes.toList with
  | .error e => (e.splitOn what).length > 1
  | .ok _ => false
#guard refusesCfi { aarch64Elf.cfi with raColumn := 256 } "return address column 256 does not fit the CIE's one-byte field"
#guard (writeObject { aarch64Elf with cfi := { aarch64Elf.cfi with raColumn := 255 } } callG toyObject.refOf' callGLayout).toOption.isSome
#guard refusesCfi { aarch64Elf.cfi with codeAlign := 0 } "code alignment factor is 0"
#guard refusesCfi { aarch64Elf.cfi with dataAlign := 0 } "data alignment factor is 0"
#guard refusesCfi { aarch64Elf.cfi with initial := aarch64Elf.cfi.initial ++ [.startproc] } "include a .cfi_startproc"
#guard refusesCfi { aarch64Elf.cfi with initial := aarch64Elf.cfi.initial ++ [.restoreState] }
  "restore a state nothing remembered"
-- A procedure's `restore_state` with no state remembered since its start, and `startproc`
-- or `endproc` among its directives; a matched pair is accepted.
#guard refuses (withOps [(4, .restoreState)]) "a .cfi_restore_state with no state remembered"
#guard refuses (withOps [(4, .rememberState), (8, .restoreState), (12, .restoreState)])
  ".text+12: a .cfi_restore_state with no state remembered"
#guard (writeObject aarch64Elf callG toyObject.refOf' (withOps [(4, .rememberState), (8, .restoreState)])).toOption.isSome
#guard refuses (withOps [(4, .endproc)]) "among a procedure's CFI directives"
-- `.cfi_negate_ra_state` (`DW_CFA_AARCH64_negate_ra_state`, `0x2d`): refused without the
-- return-address signing state (the toy's convention, like x86-64's, has none), even in a
-- raw layout the checker never saw; with it (column 34), encoded in the FDE, and any other rule
-- for the column refused; never among the CIE's initial instructions (a procedure starts
-- unsigned); and the convention's column must be the architecture's.
#guard refuses (withOps [(4, .negateRaState)])
  ".text+4: a DW_CFA_AARCH64_negate_ra_state on a machine without the return-address signing state"
#guard refusesCfi { aarch64Elf.cfi with initial := aarch64Elf.cfi.initial ++ [.negateRaState] }
  "toggle the return-address signing state"
#guard refusesArch { aarch64Elf with cfi := { aarch64Elf.cfi with raStateReg := some 34 } }
  "return-address signing state column (some 34) is not the architecture's (none)"
/-- The toy's convention with AArch64's signing state. -/
def raCfi : CfiConvention := { aarch64Elf.cfi with raStateReg := some 34 }
#guard match ehFrame raCfi (withOps [(4, .negateRaState)]).fdes.toList with
  | .ok (some d) => d.data.toList.contains 0x2d
  | _ => false
#guard match ehFrame raCfi (withOps [(4, .negateRaState), (8, .restore 34)]).fdes.toList with
  | .error e => (e.splitOn "a rule for the return-address signing state's column 34").length > 1
  | .ok _ => false
#guard match ehFrame { raCfi with initial := raCfi.initial ++ [.offset 34 (-8)] }
    (withOps [(4, .negateRaState)]).fdes.toList with
  | .error e => (e.splitOn "the CIE's initial instructions: the CFI directive").length > 1
  | .ok _ => false
#guard !foldable .negateRaState
#guard refuses (withOps [(0, .startproc)]) "among a procedure's CFI directives"

-- Positive CFA offsets are not factored, and any is accepted.
#guard (writeObject aarch64Elf callG toyObject.refOf' (withOps [(4, .defCfaOffset 12)])).toOption.isSome
-- The checker refuses the misaligned save offset too (`callG` has accepted CFI: its only
-- error is that it does not declare `g`).
#guard callG.check.map (·.kind) == [.undefinedReference "g"]
#guard ({ callG with sections := callG.sections.map fun s =>
    { s with items := s.items.map fun
      | .cfi (.offset 30 _) => .cfi (.offset 30 (-4))
      | it => it } } : Program toy).check.map (·.kind) ==
  [.badCfiOffset (-4), .undefinedReference "g"]

-- The CIE: code alignment 4, data alignment -8, return address column 30, `def_cfa sp, 0`;
-- the FDE advances by one 4-byte unit (`DW_CFA_advance_loc 1`) to the directives.
#guard (ehFrame aarch64Elf.cfi callGLayout.fdes.toList |>.toOption |>.join).map (·.data.toList.take 20) ==
  some [0x10, 0, 0, 0, 0, 0, 0, 0, 1, 0x7a, 0x52, 0, 4, 0x78, 30, 1, 0x1b, 0x0c, 31, 0]
#guard (ehFrame aarch64Elf.cfi callGLayout.fdes.toList |>.toOption |>.join).map
    (fun s => (s.data.toList.drop 0x25).take 6) == some [0x41, 0x0e, 0x10, 0x9d, 0x02, 0x9e]

end ToyArch
