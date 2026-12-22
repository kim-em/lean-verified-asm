/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Elf.Object

/-!
# Unit tests of the direct ELF writer

Checked when the library is built (`#guard`), next to the black-box comparison with `as`
(`tests/elf/compare.py`, run by every harness):

* the LEB128 encoders against their decoders on many values (the round trips are also proved,
  `Elf.ulebDecode_uleb` and `Elf.slebDecode_sleb`), and on the DWARF specification's examples;
* `.eh_frame` with several CIEs: the bytes `as` 2.41 writes for four procedures whose leading
  directives it moves into new or existing CIEs (`Elf.chooseCie`);
* the line-program opcodes `as` chooses for line and address steps (`Elf.advanceRow`);
* `Program.encodeObject` on a small program: an ELF64 little-endian relocatable object for
  x86-64, the same bytes on every run, with the section header table where the header says;
* regressions, each checked against `as` 2.41's object for the printed source:
  - an alignment item at a procedure's start keeps later CFI out of the CIE;
  - `call f + 1` stays `R_X86_64_PC32`;
  - branch growth absorbed by an alignment leaves a later branch short, also when the growth
    reaches that branch's target only through the alignment;
  - a reference whose value depends on bytes across a relaxable branch, or an alignment after
    one, is refused (Codex's programs), and one over fixed-size items or over alignment padding
    before the first relaxable branch is accepted;
  - a relative jump table as `Jump.table` writes it is accepted, and entries of any other
    shape there are refused;
  - `Item.align 0 .explicit` (no directive in code) does not end the directives moved into the CIE;
* `/root.c` in the line table's file table, and code padding built in linear time;
* at run time (`lake test`, `run`): the largest object without extended section numbering is
  written, and one more section is refused.
-/

namespace ElfTests

open X86Asm VerifiedAsm X86Asm.Elf VerifiedAsm.Elf

/-! ## LEB128 -/

#guard (List.range 70000).all fun n => ulebDecode (uleb n) == some (n, [])
#guard (List.range 70000).all fun n =>
  let i : Int := (n : Int) - 35000
  slebDecode (sleb (i * 1009)) == some (i * 1009, [])
-- DWARF 5, §7.6, Figures 7.3 and 7.4.
#guard uleb 2 == [2] && uleb 127 == [127] && uleb 128 == [0x80, 1] && uleb 129 == [0x81, 1] &&
  uleb 130 == [0x82, 1] && uleb 12857 == [0xb9, 0x64]
#guard sleb 2 == [2] && sleb (-2) == [0x7e] && sleb 127 == [0xff, 0] && sleb (-127) == [0x81, 0x7f] &&
  sleb 128 == [0x80, 1] && sleb (-128) == [0x80, 0x7f] && sleb 129 == [0x81, 1] &&
  sleb (-129) == [0xff, 0x7e]

/-! ## `.eh_frame` -/

/-- Hexadecimal digits to bytes. -/
def unhex (s : String) : List UInt8 :=
  let d (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let rec go : List Char → List UInt8
    | a :: b :: r => (16 * d a + d b).toUInt8 :: go r
    | _ => []
  go s.toList

/-- Four procedures in `.text` (`as` source):
`f1`: `def_cfa_offset 16; offset %rbp, -16`, one byte (a new CIE takes both);
`f2`: `def_cfa_offset 16`, a byte, `remember_state; def_cfa_offset 8`, a byte, `restore_state`
(a new CIE with the first directive);
`f3`: `def_cfa_offset 16; offset %rbp, -16; offset %rbx, -24`, a byte (the newest CIE whose
instructions start its own: `f2`'s);
`f4`: `remember_state`, a byte (not movable: a new CIE with the default instructions). -/
def fdes : List Fde := [
  { sec := ".text", start := 0, stop := 1, ops := [(0, .defCfaOffset 16), (0, .offset 6 (-16))] },
  { sec := ".text", start := 1, stop := 3,
    ops := [(1, .defCfaOffset 16), (2, .rememberState), (2, .defCfaOffset 8), (3, .restoreState)] },
  { sec := ".text", start := 3, stop := 4,
    ops := [(3, .defCfaOffset 16), (3, .offset 6 (-16)), (3, .offset 3 (-24))] },
  { sec := ".text", start := 4, stop := 5, ops := [(4, .rememberState)] } ]

/-- The section `as` 2.41 writes for them (`objcopy -O binary --only-section=.eh_frame`). -/
def asEhFrame : List UInt8 := unhex <|
  "1800000000000000017a5200017810011b0c070890010e108602000010000000200000000000000001000000" ++
  "000000001400000000000000017a5200017810011b0c070890010e10140000001c0000000000000002000000" ++
  "00410a0e08410b001400000034000000000000000100000000860283030000001400000000000000017a5200" ++
  "017810011b0c070890010000140000001c0000000000000001000000000a000000000000"

#guard (ehFrame cfi fdes |>.toOption |>.join).map (·.data.toList) == some asEhFrame
#guard ((ehFrame cfi fdes |>.toOption |>.join).map fun s => s.relocs.toList.map (·.offset)) == some [0x24, 0x50, 0x68, 0x98]

/-- The same procedures with relative directives (`adjust_cfa_offset`, `rel_offset`): `as` writes
the same section, since it resolves them, from the CIE's CFA offset 8 and through
`remember_state`/`restore_state`, before it chooses the CIEs. -/
def fdesRel : List Fde := [
  { sec := ".text", start := 0, stop := 1, ops := [(0, .adjustCfaOffset 8), (0, .relOffset 6 0)] },
  { sec := ".text", start := 1, stop := 3,
    ops := [(1, .adjustCfaOffset 8), (2, .rememberState), (2, .adjustCfaOffset (-8)),
            (3, .restoreState)] },
  { sec := ".text", start := 3, stop := 4,
    ops := [(3, .adjustCfaOffset 8), (3, .relOffset 6 0), (3, .relOffset 3 (-8))] },
  { sec := ".text", start := 4, stop := 5, ops := [(4, .rememberState)] } ]

#guard (ehFrame cfi fdesRel |>.toOption |>.join).map (·.data.toList) == some asEhFrame

/-! ## Line program steps -/

-- From line 100 at address 0 to line `100 + dl` at `da`, as `as` 2.41 encodes them.
#guard advanceRow 100 100 0 1 == [0x20]                       -- special opcode
#guard advanceRow 100 100 0 0 == [0x01]                       -- DW_LNS_copy
#guard advanceRow 100 105 0 0 == [0x17]
#guard advanceRow 100 120 0 0 == [0x03, 20, 0x01]             -- advance_line, copy
#guard advanceRow 100 120 0 18 == [0x03, 20, 0x08, 0x20]      -- const_add_pc, special
#guard advanceRow 100 100 0 34 == [0x02, 34, 0x12]            -- advance_pc, special
#guard advanceRow 100 120 0 34 == [0x03, 20, 0x02, 34, 0x01]  -- advance_line, advance_pc, copy
#guard advanceRow 100 95 0 17 == [0xfb]
#guard advanceRow 100 106 0 17 == [0x08, 0x18]

/-! ## Objects -/

def ret : Item := .instr (.regular .W64 .W64 .ret false)

def small : X86Asm.Program where
  sections := [
    { name := .text, items := [.label "f", .cfi .startproc, ret, .cfi .endproc, .label ".Lf"] },
    { name := .data, items := [Item.align 3 .explicit, .label "p", Item.symAbs 8 "f" 0] } ]
  symbols := [
    { name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Lf")) },
    { name := "p", binding := .«local», type := .object, definition := some (.atLabel (.bytes 8) 3) } ]

def smallObj : ByteArray := (small.encodeObject).toOption.getD .empty

/-- A little-endian field of the object. -/
def field (b : ByteArray) (at_ n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => acc * 256 + (b.get! (at_ + i)).toNat) 0

-- `\x7fELF`, 64-bit, little-endian, version 1; `ET_REL`, `EM_X86_64`, no program headers.
#guard smallObj.extract 0 7 == ⟨#[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1]⟩
#guard field smallObj 16 2 == 1 && field smallObj 18 2 == 62 && field smallObj 32 8 == 0
-- The section header table (64-byte entries) ends the object; `e_shstrndx` is the last entry.
#guard field smallObj 40 8 + 64 * field smallObj 60 2 == smallObj.size
#guard field smallObj 62 2 + 1 == field smallObj 60 2

/-- The contents of the section `name` of an object (by its section headers). -/
def sectionData (b : ByteArray) (name : String) : Option (List UInt8) := do
  let shoff := field b 40 8
  let shnum := field b 60 2
  let strHdr := shoff + 64 * field b 62 2
  let strOff := field b (strHdr + 24) 8
  let nameAt (o : Nat) : String :=
    String.fromUTF8! (b.extract (strOff + o) (strOff + o + ((List.range 256).find?
      (fun i => b.get! (strOff + o + i) == 0)).getD 0))
  let i ← (List.range shnum).find? fun i => nameAt (field b (shoff + 64 * i) 4) == name
  let h := shoff + 64 * i
  return (b.extract (field b (h + 24) 8) (field b (h + 24) 8 + field b (h + 32) 8)).toList

-- The writer succeeds on `small`, with its code and data (an independent expected value: the
-- CLI test compares the outputs of separate runs for determinism).
#guard sectionData smallObj ".text" == some [0xc3] &&
  sectionData smallObj ".data" == some (List.replicate 8 0)

/-- The relocation entries of a RELA section: (offset, type, addend). -/
def relas (b : ByteArray) (name : String) : List (Nat × Nat × Int) :=
  let d := ByteArray.mk ((sectionData b name).getD []).toArray
  (List.range (d.size / 24)).map fun k =>
    let a := field d (24 * k + 16) 8
    (field d (24 * k) 8, field d (24 * k + 8) 4, if a ≥ 2 ^ 63 then (a : Int) - 2 ^ 64 else a)

def callTo (l : String) (k : Int64) : Item :=
  .instr (.regular .W64 .W64 (.call (.rel (.sub (if k == 0 then .label l else .add (.label l) (.int64 k))
    .after_current_instruction)) false) false)

def jmpTo (l : String) : Item :=
  .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction)) false) false)

/-- An alignment item at a procedure's start ends the directives `as` moves into the CIE, even
when it adds no bytes; and `call f + 1` keeps `R_X86_64_PC32` (only `call f` becomes
`R_X86_64_PLT32`). The `.eh_frame` and relocations are those `as` 2.41 writes for the printed
source. -/
def cfiAlign : X86Asm.Program where
  sections := [
    { name := .text, items := [.label "f", .cfi .startproc, Item.align 2 .explicit, .cfi (.offset 6 (-16)),
        ret, .cfi .endproc, .label ".Lf"] },
    { name := .custom ".text.b" { exec := true }, items := [callTo "f" 1, callTo "f" 0] } ]
  symbols := [{ name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Lf")) }]

def cfiAlignObj : ByteArray := (cfiAlign.encodeObject).toOption.getD .empty

#guard cfiAlign.check == []

/-- `cfiAlign` with a `.cfi_negate_ra_state`, which x86-64 has no meaning for: the checker
refuses it, and so does the object writer on its own (the raw `encodeObject` path runs no
check): `0x2d` is never written into an x86-64 FDE. -/
def negateRa : X86Asm.Program :=
  { cfiAlign with sections := cfiAlign.sections.map fun s =>
      { s with items := s.items.flatMap fun it => match it with
          | .cfi .startproc => [it, .cfi .negateRaState]
          | _ => [it] } }

#guard negateRa.check.map (·.kind) == [.cfiNegateRaState]
#guard match negateRa.encodeObject with
  | .error e => (e.splitOn "DW_CFA_AARCH64_negate_ra_state on a machine without").length > 1
  | .ok _ => false
#guard sectionData cfiAlignObj ".eh_frame" == some (unhex <|
  "1400000000000000017a5200017810011b0c070890010000140000001c00000000000000010000000086020000" ++
  "000000")
#guard relas cfiAlignObj ".rela.text.b" == [(1, 2, -3), (6, 4, -4)]

/-- Growth absorbed by alignment: the first `jmp` is near, which moves the second to `0x81`,
where its target (aligned to 256) is in short range; `as` 2.41 writes `eb 7d` there. -/
def relaxAlign : X86Asm.Program where
  sections := [{ name := .text, items := [jmpTo ".Lfar", .zero 124, jmpTo ".La", Item.align 8 .explicit,
    .label ".La", .zero 200, .label ".Lfar", ret] }]
  symbols := []

#guard relaxAlign.check == []
#guard ((sectionData ((relaxAlign.encodeObject).toOption.getD .empty) ".text").map
  fun d => (d.take 5, (d.drop 0x81).take 2)) == some ([0xe9, 0xc3, 0x01, 0, 0], [0xeb, 0x7d])

/-- Growth carried through an alignment: the first `jmp` is near, and the alignment to 32 that
started at 220 absorbs the 3 bytes, so `.Lb` stays at 232 and `jmp .Lb` at 105 stays short
(`eb 7d`), as `as` 2.41 writes it; the previous address plus the growth (235) is out of reach.
Both layouts are valid: with that `jmp` near, the alignment moves `.Lb` to 264. -/
def relaxCross : X86Asm.Program where
  sections := [{ name := .text, items := [jmpTo ".Lfar", .zero 100, jmpTo ".Lb", .zero 116,
    Item.align 5 .explicit, .zero 8, .label ".Lb", .zero 200, .label ".Lfar", ret] }]
  symbols := []

#guard relaxCross.check == []
#guard ((sectionData ((relaxCross.encodeObject).toOption.getD .empty) ".text").map
  fun d => (d.take 5, (d.drop 105).take 2)) == some ([0xe9, 0xab, 1, 0, 0], [0xeb, 0x7d])

/-- `jmp label + k` (`k` a constant). -/
def jmpPlus (l : String) (k : Int64) : Item :=
  .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.add (.label l) (.int64 k))
    .after_current_instruction)) false) false)

/-- A reference whose target depends on branch sizes is refused (Codex's program: `as` makes
the `jmp` at `.Lb` near, so `.Lb + 5` is the `ret` after it, while another valid layout makes it
short and puts `.Lb + 5` in the alignment padding). -/
def layoutSensitive : X86Asm.Program where
  sections := [{ name := .text, items := [jmpTo ".Lf", .zero 35, ret, .zero 87, .label ".Lb",
    .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.sub (.label ".Lt") (.int64 216))
      .after_current_instruction)) false) false),
    ret, Item.align 7 .explicit, .label ".Lt", .zero 8, .label ".Lf", jmpPlus ".Lb" 5] }]
  symbols := []

#guard layoutSensitive.check == []
#guard match layoutSensitive.encodeObject with
  | .error e => (e.splitOn "use the `as` path").length == 2
  | .ok _ => false

/-- `jmp .Lb + 5` alone (no `.Lt - 216`) is refused too: `.Lb .. .Lb + 5` is the relaxable
branch. -/
def plusOverBranch : X86Asm.Program where
  sections := [{ name := .text, items := [.label ".Lb", jmpTo ".Lt", ret, Item.align 7 .explicit,
    .label ".Lt", jmpPlus ".Lb" 5] }]
  symbols := []

#guard plusOverBranch.check == []
#guard plusOverBranch.encodeObject matches .error _

/-- `label + k` over fixed-size items and over nonzero alignment padding before the section's
first relaxable branch is accepted (`.La` at 1, padding from 3 to 8, `.La + 7` the `ret`), as is
`.quad .Ld + 16` over an alignment in a section without relaxable branches. -/
def plusStable : X86Asm.Program where
  sections := [
    { name := .text, items := [.zero 1, .label ".La", .zero 2, Item.align 3 .explicit, ret, jmpTo ".Lt",
        jmpPlus ".La" 7, .label ".Lt", ret] },
    { name := .data, items := [.label ".Ld", .zero 3, Item.align 3 .explicit, .zero 8,
        .kraken (.word 8 (.add (.label ".Ld") (.int64 16)))] }]
  symbols := []

#guard plusStable.check == []
#guard plusStable.encodeObject matches .ok _

/-- Whether `encodeObject` refuses a program, naming the `as` path. -/
def refused (p : X86Asm.Program) : Bool :=
  match p.encodeObject with
  | .error e => (e.splitOn "use the `as` path").length == 2
  | .ok _ => false

/-- Codex's programs (round 4), each refused: an alignment that adds no bytes here starts
exactly at `.Lafter`, the end of `.Lafter - 1 .. .Lafter`, and may add some in `as`'s layout; a
PC-relative `.Lb + 5 - .` in `.data`, whose word-side span is stable but whose target span holds
a relaxable branch; and a label difference over a relaxable branch. -/
def emptyAlignAtEnd : X86Asm.Program where
  sections := [
    { name := .text, items := [jmpTo ".Lx", .zero 5, .kraken (.byteArray (ByteArray.mk #[0x5a])),
        Item.align 3 .explicit, .label ".Lafter", ret, .label ".Lx", ret] },
    { name := .data, items := [.kraken (.word 8 (.sub (.label ".Lafter") (.int64 1)))] }]
  symbols := []

def pcRelTarget : X86Asm.Program where
  sections := [
    { name := .text, items := [.label ".Lb", jmpTo ".Lt", ret, .label ".Lt", ret] },
    { name := .data, items := [.kraken (.word 4 (.sub (.add (.label ".Lb") (.int64 5))
        .before_current_instruction))] }]
  symbols := []

def diffOverBranch : X86Asm.Program where
  sections := [
    { name := .text, items := [.label ".Lb", jmpTo ".Lend", ret, .label ".Lend", ret] },
    { name := .data, items := [.kraken (.word 8 (.sub (.label ".Lend") (.label ".Lb")))] }]
  symbols := []

#guard [emptyAlignAtEnd, pcRelTarget, diffOverBranch].all (·.check == [])
#guard [emptyAlignAtEnd, pcRelTarget, diffOverBranch].all refused

/-- An instruction the checker accepts but the encoder does not have (a label difference as an
immediate, `btq $.Lb-.La, %rax`) is refused with the `as` path. -/
def labelDiffImmProgram : X86Asm.Program where
  sections := [{ name := .text, items := [.label ".La", .instr (.regular .W64 .W64
    (.bt (.reg .rax) (.imm (.sub (.label ".Lb") (.label ".La")))) false), .label ".Lb", ret] }]
  symbols := []

#guard labelDiffImmProgram.check == []
#guard labelDiffImmProgram.encodeObject matches .error _
#guard match labelDiffImmProgram.encodeObject with
  | .error e => (e.splitOn "use the `as` path").length == 2
  | .ok _ => false

/-- ADX and BMI2 (`adcx`, `adox`, `mulx`, `rorx`, `shlx`, `sarx`, `shrx`) are written directly,
with GNU `as`'s bytes. -/
def adxBmi2Program : X86Asm.Program where
  sections := [{ name := .text, items := [
    .instr (.regular .W64 .W64 (.adcx .rax (.reg .rbx)) false),
    .instr (.regular .W64 .W32 (.adox (.low .r9 .W32) (.mem { base := some (.reg .r12), idx := none })) false),
    .instr (.regular .W64 .W64 (.mulx .r8 .r15 (.reg .rcx)) false),
    .instr (.regular .W64 .W32 (.rorx (.low .rax .W32) (.reg (.low .r13 .W32)) (.int64 7)) false),
    .instr (.regular .W64 .W64 (.shlx .rax (.reg .rbx) .r10) false),
    .instr (.regular .W64 .W32 (.sarx (.low .rax .W32) (.reg (.low .rbx .W32)) (.low .rcx .W32)) false),
    .instr (.regular .W64 .W64 (.shrx .r11 (.mem { base := some (.reg .rsp), idx := none }) .rdx) false),
    ret] }]
  symbols := []

#guard adxBmi2Program.check == []
-- GNU `as` 2.41's `.text` for the same instructions.
#guard (sectionData ((adxBmi2Program.encodeObject).toOption.getD .empty) ".text") ==
  some [102, 72, 15, 56, 246, 195, 243, 69, 15, 56, 246, 12, 36, 196, 98, 131, 246, 193, 196, 195,
    123, 240, 197, 7, 196, 226, 169, 247, 195, 196, 226, 114, 247, 195, 196, 98, 235, 247, 28, 36, 195]

/-- Scalar SSE and the conversions are written directly, with GNU `as`'s bytes. -/
def sseScalarProgram : X86Asm.Program where
  sections := [{ name := .text, items := [
    .instr (.avx .W64 .W128 (.addsd (.xmm .mm1) (.avx (.xmm .mm2)))),
    .instr (.avx .W64 .W128 (.cvtsi2sd .W64 (.xmm .mm0) (.reg .rax))),
    .instr (.avx .W64 .W128 (.cvttss2si .W64 .r8 (.mem { base := some (.reg .rax), idx := none }))),
    .instr (.avx .W64 .W128 (.comisd (.xmm .mm12) (.avx (.xmm .mm11)))),
    .instr (.avx .W64 .W128 (.sqrtsd (.xmm .mm0) (.avx (.xmm .mm15)))),
    ret] }]
  symbols := []

#guard sseScalarProgram.check == []
-- GNU `as` 2.41's `.text` for the same instructions.
#guard (sectionData ((sseScalarProgram.encodeObject).toOption.getD .empty) ".text") ==
  some [0xf2, 0x0f, 0x58, 0xca, 0xf2, 0x48, 0x0f, 0x2a, 0xc0, 0xf3, 0x4c, 0x0f, 0x2c, 0x00,
    0x66, 0x45, 0x0f, 0x2f, 0xe3, 0xf2, 0x41, 0x0f, 0x51, 0xc7, 0xc3]

/-- The FMA3 scalar forms are written directly, with GNU `as`'s bytes. -/
def fmaProgram : X86Asm.Program where
  sections := [{ name := .text, items := [
    .instr (.avx .W64 .W128 (.vfmadd231sd (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2)))),
    .instr (.avx .W64 .W128 (.vfmsub132ss (.xmm .mm3) (.xmm .mm9) (.mem { base := some (.reg .rax), idx := none }))),
    .instr (.avx .W64 .W128 (.vfnmadd213sd (.xmm .mm12) (.xmm .mm15)
      (.mem { base := some (.reg .rsp), idx := none, disp := .int64 8 }))),
    .instr (.avx .W64 .W128 (.vfnmsub231ss (.xmm .mm5) (.xmm .mm4) (.avx (.xmm .mm8)))),
    ret] }]
  symbols := []

#guard fmaProgram.check == []
-- GNU `as` 2.46's `.text` for the same instructions.
#guard (sectionData ((fmaProgram.encodeObject).toOption.getD .empty) ".text") ==
  some [0xc4, 0xe2, 0xf1, 0xb9, 0xc2, 0xc4, 0xe2, 0x31, 0x9b, 0x18, 0xc4, 0x62, 0x81, 0xad, 0x64,
    0x24, 0x08, 0xc4, 0xc2, 0x59, 0xbf, 0xe8, 0xc3]

/-! ## Relative jump tables -/

/-- `.long c + k - .`. -/
def relWord (c : String) (k : Int64) : Item :=
  .kraken (.word 4 (.sub (.add (.label c) (.int64 k)) .before_current_instruction))

/-- Cases with relaxable branches between them, so `.Lc0 .. .Lc0 + 4` and `.Lc0 .. .Lc0 + 8`
are unstable. -/
def cases : List Item :=
  [.label ".Lc0", jmpTo ".Lend", .label ".Lc1", jmpTo ".Lend", .label ".Lc2", jmpTo ".Lend",
   .label ".Lend", ret]

def withTable (text table : List Item) : X86Asm.Program where
  sections := [{ name := .text, items := cases ++ text }, { name := .rodata, items := table }]
  symbols := []

/-- A table as `Jump.table` writes it: accepted, each entry read as `c - .Ltab`. -/
def genuineTable : X86Asm.Program :=
  withTable [] [.label ".Ltab", relWord ".Lc0" 0, relWord ".Lc1" 4, relWord ".Lc2" 8]

#guard genuineTable.check == []
#guard genuineTable.encodeObject matches .ok _

/-- Entries whose dispatch-relative form does not match are refused: the first entry with
addend 4 (its anchor would be `.Ltab - 4`), a stride of 8, a gap between `.Ltab` and the
entries, and a table in a section with a relaxable branch. -/
def wrongAnchor : X86Asm.Program := withTable [] [.label ".Ltab", relWord ".Lc1" 4]
def wrongStride : X86Asm.Program :=
  withTable [] [.label ".Ltab", relWord ".Lc0" 0, relWord ".Lc2" 8]
def notAdjacent : X86Asm.Program := withTable [] [.label ".Ltab", .zero 4, relWord ".Lc1" 4]
def tableBesideBranch : X86Asm.Program where
  sections := [{ name := .text, items := cases ++ [.label ".Ltab", relWord ".Lc0" 0,
    relWord ".Lc1" 4] }]
  symbols := []

#guard [wrongAnchor, wrongStride, notAdjacent, tableBesideBranch].all (·.check == [])
#guard [wrongAnchor, wrongStride, notAdjacent, tableBesideBranch].all refused

/-! ## Codex round on 6fa6926 -/

def insn (w : Width) (op : Operation w) (aw : Width := .W64) : Item :=
  .instr (.regular aw w op false)

/-- `as` writes `xchg` of `%rax` or `%ax` with itself as `90`/`66 90`, a different length from
the encoder's `87 /r`, so `jmp .Lt + 1` would land elsewhere: refused. `xchg %eax, %eax` is
`87 c0` in both (it clears the upper half), and is accepted. -/
def selfXchg (w : Width) : X86Asm.Program where
  sections := [{ name := .text, items := [jmpPlus ".Lt" 1, .label ".Lt",
    insn w (.xchg (.reg (.low .rax w)) (.low .rax w)), ret] }]
  symbols := []

#guard [Width.W16, .W32, .W64].all fun w => (selfXchg w).check == []
#guard refused (selfXchg .W64) && refused (selfXchg .W16)
#guard (selfXchg .W32).encodeObject matches .ok _

/-- A displacement written out of the signed 32-bit range at a 32-bit address size, narrowed
to `disp8` by the encoder (`as` keeps `disp32`): refused. -/
def narrowedDisp : X86Asm.Program where
  sections := [{ name := .text, items := [insn .W32 (.lea (.low .rcx .W32)
    { base := some (.reg .rax), idx := none, disp := .int64 (-4294967295) }) .W32, ret] }]
  symbols := []

#guard narrowedDisp.check == []
#guard refused narrowedDisp

/-- `movzbl 4294967287(%eip), %eax` reads 9 bytes back, into the relaxable `jmp` before it: its
span is the narrowed displacement's, so it is refused (the literal reaches 4 GiB forward,
past every unstable item). -/
def eipBack : X86Asm.Program where
  sections := [{ name := .text, items := [jmpTo ".Lend",
    insn .W32 (.movzx (w' := .W8) (.reg (.low .rax .W32))
      (.mem { base := some .rip, idx := none, disp := .int64 4294967287 })) .W32,
    .zero 200, .label ".Lend", ret] }]
  symbols := []

#guard eipBack.check == []
#guard refused eipBack

/-- An instruction alone in `.text`. -/
def solo (i : Item) : X86Asm.Program where
  sections := [{ name := .text, items := [i, ret] }, { name := .data, items := [.label "dat",
    .zero 8] }]
  symbols := []

def mem (base : Option RegOrRip) (d : ConstExpr) : AddrExpr :=
  { base, idx := none, disp := d }

def leaEcx (aw : Width) (w : Width) (base : RegOrRip) (d : Int64) : Item :=
  insn w (.lea (.low .rcx w) (mem (some base) (.int64 d))) aw

/-! A `lea` into a 16- or 32-bit register keeps the low bits of the address, so the encoder
narrows `-4294967295(%rax)` to `1(%rax)` (`disp8`) at a 64-bit address size too; `as` keeps a
`disp32`: refused. Unsigned spellings, which `as` also shortens (`4294967295(%eax)` is
`-1(%eax)`, `disp8`), are accepted, as is a negative one that needs `disp32` either way. -/
#guard refused (solo (leaEcx .W64 .W32 (.reg .rax) (-4294967295)))
#guard refused (solo (leaEcx .W64 .W16 (.reg .rax) (-4294967295)))
#guard refused (solo (leaEcx .W32 .W16 (.reg .rax) (-4294967295)))
#guard [(Width.W64, Width.W32, 4294967295), (.W64, .W16, 4294967295), (.W32, .W32, 4294967295),
    (.W32, .W32, -4294967168), (.W64, .W32, -4294967168), (.W32, .W32, 2147483648)].all
  fun (aw, w, d) => (solo (leaEcx aw w (.reg .rax) d)).encodeObject matches .ok _

/-- The accumulator to or from an absolute address at a 32-bit address size: `as` writes the
`moffs32` form (`67 A1 imm32`, 6 bytes), the encoder a ModRM operand (8 bytes): refused, for
loads, stores and symbolic addresses. Another register, or a 64-bit address size, is accepted. -/
def absMov (aw : Width) (store : Bool) (r : Reg64) (d : ConstExpr) : Item :=
  let a := mem none d
  if store then insn .W32 (.mov (.mem a) (.regOrMem (.reg (.low r .W32)))) aw
  else insn .W32 (.mov (.reg (.low r .W32)) (.regOrMem (.mem a))) aw

#guard refused (solo (absMov .W32 false .rax (.int64 15)))
#guard refused (solo (absMov .W32 true .rax (.int64 15)))
#guard refused (solo (absMov .W32 false .rax (.label "dat")))
#guard (solo (absMov .W32 false .rcx (.int64 15))).encodeObject matches .ok _
#guard (solo (absMov .W64 false .rax (.int64 15))).encodeObject matches .ok _
#guard (solo (absMov .W64 true .rax (.label "dat"))).encodeObject matches .ok _

/-- `lea 4294967289(%rip), %ecx` is `lea -7(%rip), %ecx`: it reaches back into the relaxable
`jmp` before it, so its span is the narrowed one and it is refused. -/
def ripLeaBack : X86Asm.Program where
  sections := [{ name := .text, items := [jmpTo ".Lend", leaEcx .W64 .W32 .rip 4294967289,
    .zero 200, .label ".Lend", ret] }]
  symbols := []

#guard ripLeaBack.check == []
#guard refused ripLeaBack

/-- `.long .Lstart - .` in the same section is a number, `.Lstart`'s distance from the word,
also with no addend: across a relaxable branch, refused. -/
def pcRelZero : X86Asm.Program where
  sections := [{ name := .text, items := [.label ".Lstart", jmpTo ".Lend", ret, .label ".Lend",
    relWord ".Lstart" 0] }]
  symbols := []

#guard pcRelZero.check == []
#guard refused pcRelZero

/-- `Item.align 0 .explicit` adds no bytes and prints nothing in code: `.quad .Lt + 1` across one is
accepted (and matches `as`, which never sees it). -/
def alignZeroSpan : X86Asm.Program where
  sections := [
    { name := .text, items := [jmpTo ".Lt", .label ".Lt", Item.align 0 .explicit,
        insn .W64 (.nop 1), ret] },
    { name := .data, items := [.kraken (.word 8 (.add (.label ".Lt") (.int64 1)))] }]
  symbols := []

#guard alignZeroSpan.check == []
#guard alignZeroSpan.encodeObject matches .ok _

/-- `Item.align 0 .explicit` prints nothing in a code section, so it does not keep the following CFI out
of the CIE (`as` 2.41's bytes for the printed source). -/
def cfiAlign0 : X86Asm.Program where
  sections := [
    { name := .text, items := [.label ".Lg", .cfi .startproc, Item.align 0 .explicit, .cfi (.offset 6 (-16)),
        ret, .cfi .endproc] }]
  symbols := []

#guard cfiAlign0.check == []
#guard sectionData ((cfiAlign0.encodeObject).toOption.getD .empty) ".eh_frame" == some (unhex <|
  "1400000000000000017a5200017810011b0c070890018602140000001c0000000000000001000000000000000000" ++
  "0000")

/-! ## Paths and padding -/

-- `/root.c` has no directory entry (an empty one would end the table): as in `as`, the
-- directory table is empty and the file is `/root.c` in directory 0.
#guard ((debugLine debugRelocs ["/root.c"] []).data.toList.drop 27).take 12 ==
  [0] ++ "/root.c".toUTF8.toList ++ [0, 0, 0, 0]
-- Code padding is linear in its length (64 KiB here).
#guard (codePad 1 16).length == 65535 && (codePad 1 16).take 3 == [0x90, 0x66, 0x90]
-- The assembler's fill (GNU `as` 2.46, observed; `tests/elf/asfill.sh` checks every length
-- against `as`): its length, the 12-byte form (the 1-byte no-op, then the 11-byte one), the
-- leading `90` after data, and the jumps over more than 87 bytes.
#guard (List.range 700 ++ [4095, 40000, 65535]).all fun n =>
  (asCodeFill n false).length == n && (asCodeFill n true).length == n
#guard asCodeFill 12 false == [0x90, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0]
#guard asCodeFill 3 true == [0x90, 0x66, 0x90]
#guard (asCodeFill 87 false).take 2 == [0x66, 0x2e]
#guard (asCodeFill 88 false).take 2 == [0xeb, 86]
#guard (asCodeFill 89 true).take 3 == [0x90, 0xeb, 86]
#guard (asCodeFill 129 false).take 2 == [0xeb, 127]
#guard (asCodeFill 130 false).take 5 == [0xe9, 125, 0, 0, 0]
#guard (asCodeFill 65535 false).take 5 == [0xe9, 0xfa, 0xff, 0, 0]

/-! ## Run-time checks (`lake test`) -/

/-- A program with `n` sections besides `.text`, `.data` and `.bss`. -/
def manySections (n : Nat) : X86Asm.Program where
  sections := (List.range n).map fun k => { name := .custom s!".s{k}" {}, items := [Item.zero 1] }
  symbols := []

/-- Checks too slow for `#guard`: an object with 65279 section headers is written; one more
would reach `SHN_LORESERVE` (extended numbering, not written) and is refused. -/
def run : StateT (Array String) IO Unit := do
  -- `n` program sections give `n + 8` headers: null, `.text`, `.data`, `.bss`, the `n`,
  -- `.note.GNU-stack`, `.symtab`, `.strtab`, `.shstrtab`.
  match (manySections 65271).encodeObject with
  | .ok b => unless field b 60 2 == 65279 do modify (·.push "elf: 65279 sections: wrong e_shnum")
  | .error e => modify (·.push s!"elf: 65279 sections refused: {e}")
  match (manySections 65272).encodeObject with
  | .ok _ => modify (·.push "elf: 65280 sections accepted")
  | .error _ => pure ()

end ElfTests
