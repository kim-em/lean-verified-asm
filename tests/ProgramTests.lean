/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Program.X86
import LeanX86Asm.Program.Check

/-!
# Unit tests of the program layer

`#guard`s on the exact text the printer produces, on names and local labels, and on the
checker's errors. They run at build time (`lake build ProgramTests`). The data oracle
(`tests/data-oracle.sh`) checks the printed text against GNU `as`.
-/

open LeanX86Asm Names

/-! ## Names -/

#guard isPlain "main" && isPlain "_x.1" && isPlain ".L3_4" && isPlain ".L"
#guard !isPlain "" && !isPlain "9a" && !isPlain ".text" && !isPlain "." && !isPlain "a b" &&
  !isPlain "a$b" && !isPlain "x@y" && !isPlain "é"
#guard quote "main" == "main"
#guard quote "a b" == "\"a b\""
#guard quote "a\"b\\c" == "\"a\\\"b\\\\c\""
#guard quote "é€" == "\"é€\""
#guard quote "." == "\".\""
#guard validName "a b\"\\é" && !validName "" && !validName "a\nb" && !validName "a\x00" &&
  !validName "\x7f" && !validName "tab\t"
#guard quoteSection ".note.GNU-stack" == ".note.GNU-stack"
#guard quoteSection "my sec" == "\"my sec\""
#guard (LabelGen.forFunction 3).fresh.1 == ".L3_0"
#guard (LabelGen.forFunction 3).fresh.2.fresh.1 == ".L3_1"
#guard localLabel 12 3 != localLabel 1 23

/-! ## Data items -/

#guard Item.leBytes 4 (-2) == ⟨#[0xfe, 0xff, 0xff, 0xff]⟩
#guard intOk 1 255 && intOk 1 (-128) && !intOk 1 256 && !intOk 1 (-129) && !intOk 3 0
#guard intOk 8 (2 ^ 64 - 1) && intOk 8 (-(2 ^ 63)) && !intOk 8 (2 ^ 64)
#guard (Item.int? 2 70000 : Option (Item x86_64)).isNone

/-! ## Printer -/

def ret : Item x86_64 := .instr (.regular .W64 .W64 .ret false)

def printItems (s : SectionName) (items : List (Item x86_64)) : String :=
  String.join ((items.flatMap (Print.item s)).map (· ++ "\n"))

#guard Print.stringLit [0x61, 0x22, 0x5c, 0x0a, 0x00, 0x7f, 0x80, 0xff, 0x37] ==
  "\"a\\\"\\\\\\012\\000\\177\\200\\3777\""
#guard printItems .rodataStr [Item.cstring "hi\n"] == "\t.ascii \"hi\\012\\000\"\n"
#guard printItems .data [Item.int 4 0x01020304] == "\t.byte 0x04, 0x03, 0x02, 0x01\n"
#guard printItems .data [Item.bytes ⟨(List.replicate 70 0x41).toArray⟩] ==
  "\t.ascii \"" ++ String.ofList (List.replicate 64 'A') ++ "\"\n\t.ascii \"AAAAAA\"\n"
#guard printItems .data [Item.bytes ⟨(List.replicate 17 0).toArray⟩] ==
  "\t.byte 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, " ++
  "0x00, 0x00\n\t.byte 0x00\n"
#guard printItems .data [Item.bytes .empty, Item.zero 0, Item.zero 5] == "\t.zero 5\n"
#guard printItems .data [Item.align 3] == "\t.p2align 3,0\n"
#guard printItems .text [Item.align 4, ret] == "\t.p2align 4\n\tret\n"
#guard printItems .bss [Item.align 5] == "\t.p2align 5\n"
#guard printItems .tbss [Item.align 2] == "\t.p2align 2\n"
#guard printItems .data [Item.symAbs 8 "f" 0, Item.symAbs 4 "a b" (-8), Item.symPcRel32 "g" 4] ==
  "\t.quad f+0\n\t.long \"a b\"+(-8)\n\t.long g+4-.\n"
#guard printItems .data [Item.kraken (.word 2 (.sub (.label "a") (.sub (.label "b") (.int64 1))))] ==
  "\t.short a-(b-1)\n"
#guard printItems .data [Item.kraken (.word 8 (.add .after_current_instruction (.int64 Int64.minValue)))] ==
  "\t.quad (.+8)+(-9223372036854775807-1)\n"
#guard printItems .text [Item.label "f\"", Item.loc 1 7 2, Item.cfi .startproc, Item.cfi (.defCfa 7 8),
    Item.cfi (.defCfaOffset 16), Item.cfi (.offset 6 (-16)), Item.cfi (.defCfaRegister 6), Item.cfi (.restore 6),
    Item.cfi .rememberState, Item.cfi .restoreState, Item.cfi .endproc] ==
  "\"f\\\"\":\n\t.loc 1 7 2\n\t.cfi_startproc\n\t.cfi_def_cfa 7, 8\n\t.cfi_def_cfa_offset 16\n" ++
  "\t.cfi_offset 6, -16\n\t.cfi_def_cfa_register 6\n\t.cfi_restore 6\n\t.cfi_remember_state\n" ++
  "\t.cfi_restore_state\n\t.cfi_endproc\n"

-- Section directives for every standard section and a custom one.
#guard [SectionName.text, .data, .rodata, .rodataStr, .rodataCst8, .rodataCst16, .bss, .tdata,
    .tbss, .custom "my sec" { write := true, exec := true },
    .custom ".m" { alloc := false, merge := true, strings := true, entsize := 2 },
    .custom ".tb" { write := true, tls := true, nobits := true }].map Print.sectionDirective ==
  ["\t.section .text,\"ax\",@progbits", "\t.section .data,\"aw\",@progbits",
   "\t.section .rodata,\"a\",@progbits", "\t.section .rodata.str1.1,\"aMS\",@progbits,1",
   "\t.section .rodata.cst8,\"aM\",@progbits,8", "\t.section .rodata.cst16,\"aM\",@progbits,16",
   "\t.section .bss,\"aw\",@nobits", "\t.section .tdata,\"awT\",@progbits",
   "\t.section .tbss,\"awT\",@nobits", "\t.section \"my sec\",\"awx\",@progbits",
   "\t.section .m,\"MS\",@progbits,2", "\t.section .tb,\"awT\",@nobits"]

/-- A small program using every symbol form. -/
def sample : Program x86_64 where
  sections := [
    { name := .text, items := [Item.align 4, .label "main", ret, .label ".L0_0"] },
    { name := .data, items := [Item.align 3, .label "x y", Item.symAbs 8 "main" 0] },
    { name := .tbss, items := [Item.label "t", Item.zero 4] } ]
  symbols := [
    { name := "main", type := .function, definition := some (.atLabel (.untilLabel ".L0_0") 4) },
    { name := "x y", binding := .weak, visibility := .hidden, type := .object,
      definition := some (.atLabel (.bytes 8) 3) },
    { name := "t", binding := .«local», type := .tlsObject, definition := some (.atLabel (.bytes 4)) },
    { name := "c", binding := .«local», type := .object, definition := some (.common 8 8) },
    { name := "g", visibility := .protected, type := .object, definition := some (.common 4 4) },
    { name := "ext", type := .function },
    { name := "i", visibility := .internal } ]
  files := ["a\"b.c"]

#guard sample.check == []

#guard sample.print ==
  "\t.file 1 \"a\\\"b.c\"\n" ++
  "\t.globl main\n\t.type main, @function\n" ++
  "\t.weak \"x y\"\n\t.hidden \"x y\"\n\t.type \"x y\", @object\n" ++
  "\t.type t, @tls_object\n" ++
  "\t.local c\n\t.type c, @object\n" ++
  "\t.globl g\n\t.protected g\n\t.type g, @object\n" ++
  "\t.globl ext\n" ++
  "\t.globl i\n\t.internal i\n" ++
  "\t.section .text,\"ax\",@progbits\n\t.p2align 4\nmain:\n\tret\n.L0_0:\n" ++
  "\t.section .data,\"aw\",@progbits\n\t.p2align 3,0\n\"x y\":\n\t.quad main+0\n" ++
  "\t.section .tbss,\"awT\",@nobits\nt:\n\t.zero 4\n" ++
  "\t.size main, .L0_0-main\n\t.size \"x y\", 8\n\t.size t, 4\n\t.comm c, 8, 8\n\t.comm g, 4, 4\n" ++
  "\t.section .note.GNU-stack,\"\",@progbits\n"

#guard (sample.print { cet := true }).endsWith
  ("\t.section .note.GNU-stack,\"\",@progbits\n" ++
   "\t.section .note.gnu.property,\"a\",@note\n\t.p2align 3\n\t.long 4\n\t.long 16\n\t.long 5\n" ++
   "\t.ascii \"GNU\\000\"\n\t.long 0xc0000002\n\t.long 4\n\t.long 1\n\t.long 0\n")

/-! ## Checker -/

def kinds (secs : List (Section x86_64)) (syms : List Symbol) (files : List String := []) :
    List ErrorKind :=
  (Program.check { sections := secs, symbols := syms, files }).map (·.kind)

def jmpTo (l : String) : Item x86_64 :=
  .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction))) false)

#guard kinds [⟨.bss, [Item.int 1 1, Item.label ".L1", Item.zero 2, Item.align 2]⟩] [] ==
  [.itemInNobits]
#guard kinds [⟨.data, [ret, Item.loc 1 1 1, Item.cfi .startproc, Item.cfi .endproc]⟩] [] ["f"] ==
  [.instrOutsideCode, .locOutsideCode, .cfiOutsideCode, .cfiOutsideCode]
#guard kinds [⟨.text, [Item.cfi .endproc, Item.cfi .startproc, Item.cfi .startproc,
    Item.loc 2 1 1]⟩] [] ["f"] ==
  [.cfiUnbalanced, .cfiUnbalanced, .badLocFile 2, .cfiUnbalanced]
#guard kinds [⟨.data, [Item.kraken (.word 3 (.int64 0)), Item.kraken (.word 1 (.int64 256)),
    Item.kraken (.word 1 (.sub (.int64 0) (.int64 128))), Item.align 17]⟩] [] ==
  [.alignTooLarge 17, .form .wordShape, .wordOutOfRange 1 256]
#guard kinds [⟨.text, [Item.label ".La", Item.label ".La", Item.label "f", jmpTo "g h",
    jmpTo "nowhere"]⟩] [{ name := "g h" }] ==
  [.duplicateLabel ".La", .labelNotSymbol "f", .quotedNameInInstr "g h",
   .undefinedReference "nowhere"]
#guard kinds [⟨.data, [Item.symAbs 8 ".Lx" 0]⟩]
    [{ name := ".Lx" }, { name := ".data" }, { name := "" }, { name := "a\nb" },
     { name := "d" }, { name := "d" }, { name := "l", binding := .«local» },
     { name := "v", binding := .«local», visibility := .hidden, definition := some (.common 1 1),
       type := .object }] ==
  [.localLabelSymbol ".Lx", .symbolIsSectionName ".data", .invalidSymbolName "",
   .invalidSymbolName "a\nb", .duplicateSymbol "d", .localUndefined "l", .localVisibility "v"]
#guard kinds
    [⟨.text, [Item.label "f", ret, Item.label "o", Item.label "e", ret]⟩,
     ⟨.data, [Item.label "t", Item.align 2, Item.label "a", Item.zero 1, Item.label "c"]⟩]
    [{ name := "f", type := .function, definition := some (.atLabel (.untilLabel "e") 1) },
     { name := "o", type := .tlsObject, definition := some (.atLabel (.bytes 0)) },
     { name := "e", type := .function, definition := some (.atLabel (.untilLabel "f")) },
     { name := "t", type := .function, definition := some (.atLabel (.untilLabel "a")) },
     { name := "a", type := .object, definition := some (.atLabel (.bytes 1) 2) },
     { name := "m", definition := some (.atLabel (.bytes 1)) },
     { name := "c", binding := .weak, definition := some (.common 4 3) },
     { name := "u", type := .object, definition := some (.common 4 (2 ^ 17)) }] ==
  [.symbolMisaligned "f", .typeSectionMismatch "o", .badSizeLabel "e" "f",
   .typeSectionMismatch "t", .missingLabel "m", .commonHasLabel "c",
   .weakCommon "c", .commonNotObject "c", .badCommonAlign "c" 3, .badCommonAlign "u" (2 ^ 17),
   .labelNotSymbol "c"]
#guard kinds
    [⟨.custom ".text" {}, []⟩, ⟨.custom ".rela.x" {}, []⟩, ⟨.custom "a\nb" {}, []⟩,
     ⟨.custom ".m" { merge := true }, []⟩, ⟨.custom ".s" {}, []⟩,
     ⟨.custom ".s" { write := true }, []⟩, ⟨.custom ".n" { nobits := true, exec := true }, []⟩]
    [] ==
  [.reservedSectionName ".text", .sectionFamilyFlags ".text", .reservedSectionName ".rela.x",
   .invalidSectionName "a\nb",
   .invalidSectionFlags ".m", .inconsistentSectionFlags ".s", .invalidSectionFlags ".n"]
-- An alignment established through labels and `.loc`.
#guard kinds [⟨.text, [Item.align 4, Item.label ".Lx", Item.loc 1 1 1, Item.label "f", ret]⟩]
    [{ name := "f", type := .function, definition := some (.atLabel (.bytes 1) 4) }] ["a.c"] == []

/-! ## x86-64 instruction forms -/

def op (o : Operation .W64) : Instr := .regular .W64 .W64 o false
def after (e : ConstExpr) : ConstExpr := .sub e .after_current_instruction
def ripMem (d : ConstExpr) : RegOrMem .W64 := .mem { base := some .rip, idx := none, disp := d }
def issues (i : Instr) : List FormIssue := X86.instrIssues i

-- Branch targets must be anchored at the end of the instruction.
#guard issues (op (.jmp (.rel (.int64 0)))) == [.unanchoredBranch]
#guard issues (op (.jmp (.rel (after (.label "f"))))) == []
#guard issues (op (.call (.rel (after (.sym .plt "f"))))) == []
#guard issues (op (.call (.rel (after (.sym .tpoff "f"))))) == [.misplacedModifier "tpoff"]
-- `(%rip)` displacements: anchored symbolic targets or plain integers.
#guard issues (op (.mov (.reg .rax) (.regOrMem (ripMem (.label "x"))))) == [.unanchoredRipDisp]
#guard issues (op (.mov (.reg .rax) (.regOrMem (ripMem (after (.int64 8)))))) == [.unanchoredRipDisp]
#guard issues (op (.mov (.reg .rax) (.regOrMem (ripMem (.int64 8))))) == []
#guard issues (op (.mov (.reg .rax) (.regOrMem (ripMem (after (.sym .got "x")))))) == []
#guard issues (op (.mov (.reg .rax) (.regOrMem (ripMem (after (.add (.label "x") (.int64 4))))))) == []
-- Immediates: only shapes printed without grouping loss.
#guard issues (op (.mov (.reg .rax) (.imm (.sub (.int64 9) (.sub (.int64 4) (.int64 1)))))) ==
  [.operandShape]
#guard issues (op (.mov (.reg .rax) (.imm (.sub (.label "x") (.int64 (-1)))))) == [.operandShape]
#guard issues (op (.mov (.reg .rax) (.imm (.sub (.label "x") (.label "y"))))) == []
#guard issues (op (.mov (.reg .rax) (.imm (.sym .tpoff "t")))) == []
#guard issues (op (.mov (.reg .rax) (.imm (.sym .got "t")))) == [.misplacedModifier "GOTPCREL"]
#guard issues (op (.mov (.reg .rax) (.imm (.int64 Int64.minValue)))) == [.operandShape]
-- `nop N`: 1 ≤ N ≤ 9, printed as the SDM's sequences.
#guard issues (op (.nop 0)) == [.nopLength 0] && issues (op (.nop 10)) == [.nopLength 10]
#guard issues (.regular .W64 .W64 (.nop 1) true) == [.nopLength 1]
#guard (List.range 9).all fun n => issues (op (.nop (n + 1))) == []
#guard X86.printInstr (op (.nop 1)) == "nop"
#guard X86.printInstr (op (.nop 5)) == ".byte 0x0f, 0x1f, 0x44, 0x00, 0x00  # nop 5"
#guard (List.range 8).all fun n => (X86.nopBytes (n + 2)).length == n + 2
#guard X86.instrRefs (op (.call (.rel (after (.sym .plt "f"))))) == ["f"]
#guard X86.instrModRefs (op (.call (.rel (after (.sym .plt "f"))))) == ["f"]
#guard X86.instrRefs (op (.jcc .e "l")) == ["l"]

/-! ## Data words with modifiers -/

#guard printItems .data [Item.symModified 8 .tpoff "t" 4, Item.symModified 4 .dtpoff "t" 0,
    Item.symModified 4 .got "a b" 4, Item.symModified 4 .tlsgd "f" (-2)] ==
  "\t.quad t@tpoff+4\n\t.long t@dtpoff+0\n\t.long \"a b\"@GOTPCREL+4\n\t.long f@tlsgd+(-2)\n"
#guard X86.wordShape 4 (.sub (.add (.sym .plt "x") (.int64 0)) .before_current_instruction) == none
#guard X86.wordShape 4 (.add (.label "a") (.label "b")) == none
#guard X86.wordShape 8 (.sub (.add (.sym .got "x") (.int64 0)) .before_current_instruction) == none
#guard X86.wordShape 8 (.add (.sym .got "x") (.int64 0)) == none
#guard X86.wordShape 4 (.add .after_current_instruction (.int64 0)) == none
#guard X86.wordShape 3 (.int64 0) == none
#guard X86.wordShape 2 (.sub (.label "a") (.label "b")) == some (.diff "a" "b")
#guard X86.wordShape 4 (.sub (.add (.label "a") (.int64 3)) .before_current_instruction) ==
  some (.pcRel "a" 3)

/-! ## Further checker rules -/

#guard kinds [⟨.data, [Item.label "x", Item.kraken (.word 4 (.sub (.label "x") (.label "y")))]⟩,
    ⟨.rodata, [Item.label "y", Item.symModified 4 .got ".Lz" 0, Item.label ".Lz"]⟩]
    [{ name := "x", definition := some (.atLabel (.bytes 4)) },
     { name := "y", definition := some (.atLabel (.bytes 4)) }] ==
  [.diffSections "x" "y", .modifierNotSymbol ".Lz"]
#guard kinds [⟨.data, [Item.symModified 4 .got "a,b" 0]⟩] [{ name := "a,b" }] ==
  [.quotedNameUnderModifier "a,b"]
#guard kinds [⟨.rodataCst8, [Item.int 4 42]⟩, ⟨.rodataStr, [Item.bytes ⟨#[0x61]⟩]⟩,
    ⟨.rodataCst16, [Item.zero 8, Item.label ".La", Item.zero 8]⟩,
    ⟨.rodataCst8, [Item.align 4, Item.zero 8]⟩, ⟨.rodataCst8, [Item.symAbs 8 ".Lb" 0]⟩,
    ⟨.rodataStr, [Item.cstring "ok", Item.label ".Lb", Item.zero 0]⟩,
    ⟨.rodataCst16, [Item.align 4, Item.label ".Lc", Item.zero 16]⟩] [] ==
  [.mergeContents ".rodata.cst8", .mergeContents ".rodata.str1.1", .mergeContents ".rodata.cst16",
   .mergeContents ".rodata.cst8", .mergeContents ".rodata.cst8"]
#guard kinds [⟨.custom ".L0_0" {}, [Item.label ".L0_0", Item.label ".L\x00", Item.label ".data"]⟩] [] ==
  [.labelIsSectionName ".L0_0", .invalidLabelName ".L\x00", .labelIsSectionName ".data",
   .labelNotSymbol ".data"]
#guard kinds [⟨.text, [Item.cfi .startproc, Item.cfi .rememberState, Item.cfi .restoreState,
    Item.cfi .restoreState, Item.cfi (.offset 6 (-12)), Item.cfi (.offset 6 (-16)),
    Item.cfi .endproc]⟩] [] ==
  [.cfiRestoreWithoutRemember, .badCfiOffset (-12)]
#guard kinds [⟨.custom ".x" { alloc := false, exec := true }, [Item.loc 1 1 1, ret]⟩,
    ⟨.text, [Item.loc 1 (2 ^ 32) 0, Item.loc 1 1 (2 ^ 32), Item.loc 1 (2 ^ 32 - 1) (2 ^ 32 - 1)]⟩]
    [] ["a.c", "b\x00.c"] ==
  [.locOutsideCode, .badLocLine, .badLocLine, .badFileName "b\x00.c"]
#guard kinds [⟨.data, [Item.label "x"]⟩]
    [{ name := "x", definition := some (.atLabel (.bytes (2 ^ 64))) },
     { name := "c", type := .object, definition := some (.common (2 ^ 64) 8) },
     { name := "d", type := .object, definition := some (.common (2 ^ 64 - 1) 8) }] ==
  [.sizeTooLarge "x", .sizeTooLarge "c"]
#guard kinds [⟨.custom ".tdata.x" {}, []⟩, ⟨.custom ".text.hot" { exec := true }, []⟩,
    ⟨.custom ".text.y" { write := true, exec := true }, []⟩,
    ⟨.custom ".rodata.cst4" { merge := true, entsize := 4 }, []⟩,
    ⟨.custom ".init_array" {}, []⟩, ⟨.custom ".note.x" {}, []⟩, ⟨.custom ".datax" {}, []⟩] [] ==
  [.sectionFamilyFlags ".tdata.x", .sectionFamilyFlags ".text.y", .reservedSectionName ".init_array",
   .reservedSectionName ".note.x"]
#guard kinds [⟨.text, [Item.instr (op (.jmp (.rel (.int64 0)))), Item.instr (op (.nop 12))]⟩] [] ==
  [.form .unanchoredBranch, .form (.nopLength 12)]
#guard !validName "x@GOTPCREL" && !validName "f@@V1"
