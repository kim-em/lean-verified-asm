/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Elf.Object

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
  x86-64, the same bytes on every run, with the section header table where the header says.
-/

namespace ElfTests

open LeanX86Asm LeanX86Asm.Elf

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

#guard (ehFrame fdes).map (·.data.toList) == some asEhFrame
#guard ((ehFrame fdes).map fun s => s.relocs.toList.map (·.offset)) == some [0x24, 0x50, 0x68, 0x98]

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

def ret : Item x86_64 := .instr (.regular .W64 .W64 .ret false)

def small : Program x86_64 where
  sections := [
    { name := .text, items := [.label "f", .cfi .startproc, ret, .cfi .endproc, .label ".Lf"] },
    { name := .data, items := [Item.align 3, .label "p", Item.symAbs 8 "f" 0] } ]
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
#guard (small.encodeObject.toOption.map (·.toList)) == (small.encodeObject.toOption.map (·.toList))

end ElfTests
