/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Program.X86
import VerifiedAsm.Program.Check
import VerifiedAsm.Program.LandingPads

/-!
# Unit tests of the program layer

`#guard`s on the exact text the printer produces, on names and local labels, and on the
checker's errors. They run at build time (`lake build ProgramTests`). The data oracle
(`tests/data-oracle.sh`) checks the printed text against GNU `as`.
-/

open X86Asm VerifiedAsm Names

/-! ## The x86-64 program types are the core's over `x86_64` -/

example : X86Asm.Program = VerifiedAsm.Program x86_64 := rfl
example : X86Asm.Item = VerifiedAsm.Item x86_64 := rfl
example : X86Asm.Section = VerifiedAsm.Section x86_64 := rfl

/-! ## Names -/

#guard isPlain "main" && isPlain "_x.1" && isPlain ".L3_4" && isPlain ".L"
#guard !isPlain "" && !isPlain "9a" && !isPlain ".text" && !isPlain "." && !isPlain "a b" &&
  !isPlain "x@y" && !isPlain "é"
-- `$` after the first character is plain (`as` reads `foo$bar` as one name everywhere); a
-- leading `$` is quoted (`$foo(%rip)` is an immediate to `as`), and accepted under modifiers.
#guard ["a$b", "foo$bar", "a$1", "w$", "_$", ".L$x", "a$$"].all isPlain
#guard ["$foo", "$1", "$", "$a$b", "9$"].all (!isPlain ·)
#guard ["$foo", "$1", "$", "$a$b"].all isDollarPlain &&
  ["a$b", "$a b", "$é", "", "x"].all (!isDollarPlain ·)
#guard quote "foo$bar" == "foo$bar" && quote "$foo" == "\"$foo\""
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
#guard (Item.int? 2 70000 : Option Item).isNone

/-! ## Printer -/

def ret : Item := .instr (.regular .W64 .W64 .ret false)

def printItems (s : SectionName) (items : List Item) : String :=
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
#guard printItems .data [Item.align 3 .explicit] == "\t.p2align 3,0\n"
-- Code alignment: explicit no-op fill, never a jump.
#guard printItems .text [Item.align 4 .explicit, ret] ==
  "\t.p2align 1, 0x90\n\t.p2alignw 2, 0x9066\n\t.p2alignl 4, 0x00401f0f\n\tret\n"
#guard printItems .text [Item.align 0 .explicit, Item.align 1 .explicit, Item.align 2 .explicit] ==
  "\t.p2align 1, 0x90\n\t.p2align 1, 0x90\n\t.p2alignw 2, 0x9066\n"
#guard printItems .bss [Item.align 5 .explicit] == "\t.p2align 5\n"
#guard printItems .tbss [Item.align 2 .explicit] == "\t.p2align 2\n"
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
def sample : X86Asm.Program where
  sections := [
    { name := .text, items := [Item.align 4 .explicit, .label "main", ret, .label ".L0_0"] },
    { name := .data, items := [Item.align 3 .explicit, .label "x y", Item.symAbs 8 "main" 0] },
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
  "\t.section .text,\"ax\",@progbits\n\t.p2align 1, 0x90\n\t.p2alignw 2, 0x9066\n\t.p2alignl 4, 0x00401f0f\nmain:\n\tret\n.L0_0:\n" ++
  "\t.section .data,\"aw\",@progbits\n\t.p2align 3,0\n\"x y\":\n\t.quad main+0\n" ++
  "\t.section .tbss,\"awT\",@nobits\nt:\n\t.zero 4\n" ++
  "\t.size main, .L0_0-main\n\t.size \"x y\", 8\n\t.size t, 4\n\t.comm c, 8, 8\n\t.comm g, 4, 4\n" ++
  "\t.section .note.GNU-stack,\"\",@progbits\n"

#guard (sample.print { featureAnd := some (X86Asm.X86.cetMask false) }).endsWith
  ("\t.section .note.GNU-stack,\"\",@progbits\n" ++
   "\t.section .note.gnu.property,\"a\",@note\n\t.p2align 3\n\t.long 4\n\t.long 16\n\t.long 5\n" ++
   "\t.ascii \"GNU\\000\"\n\t.long 0xc0000002\n\t.long 4\n\t.long 1\n\t.long 0\n")

/-! ## Printing options -/

-- `declsAtUse`: each symbol's declarations at the first item mentioning it (before its label,
-- after an instruction or a data word referring to it), the others (`c`, `g`, `ext`, `i`: commons and imports nothing
-- mentions) after the sections; `.size` and `.comm` stay at the end.
#guard (sample.print { declsAtUse := true }) ==
  "\t.file 1 \"a\\\"b.c\"\n" ++
  "\t.section .text,\"ax\",@progbits\n\t.p2align 1, 0x90\n\t.p2alignw 2, 0x9066\n\t.p2alignl 4, 0x00401f0f\n" ++
  "\t.globl main\n\t.type main, @function\nmain:\n\tret\n.L0_0:\n" ++
  "\t.section .data,\"aw\",@progbits\n\t.p2align 3,0\n" ++
  "\t.weak \"x y\"\n\t.hidden \"x y\"\n\t.type \"x y\", @object\n\"x y\":\n\t.quad main+0\n" ++
  "\t.section .tbss,\"awT\",@nobits\n\t.type t, @tls_object\nt:\n\t.zero 4\n" ++
  "\t.local c\n\t.type c, @object\n" ++
  "\t.globl g\n\t.protected g\n\t.type g, @object\n" ++
  "\t.globl ext\n" ++
  "\t.globl i\n\t.internal i\n" ++
  "\t.size main, .L0_0-main\n\t.size \"x y\", 8\n\t.size t, 4\n\t.comm c, 8, 8\n\t.comm g, 4, 4\n" ++
  "\t.section .note.GNU-stack,\"\",@progbits\n"

-- A reference before the definition: the declarations follow the reference, once (`as` creates
-- `f` at the reference either way, and gives it the same attributes).
def callFirst : X86Asm.Program where
  sections := [{ name := .text, items := [Item.instr (.regular .W64 .W64
    (.call (.rel (.sub (.label "f") .after_current_instruction)) false) false),
    .label "f", ret, .label ".Le"] }]
  symbols := [{ name := "f", visibility := .hidden, type := .function,
                 definition := some (.atLabel (.untilLabel ".Le")) }]

#guard callFirst.check == []
#guard callFirst.print { declsAtUse := true } ==
  "\t.section .text,\"ax\",@progbits\n\tcall f\n\t.globl f\n\t.hidden f\n\t.type f, @function\n" ++
  "f:\n\tret\n.Le:\n\t.size f, .Le-f\n\t.section .note.GNU-stack,\"\",@progbits\n"

-- An import first mentioned through `@GOTPCREL`: its declaration follows the instruction, so
-- `as` creates `_GLOBAL_OFFSET_TABLE_` (at the instruction) before `ext`, as for a compiler's
-- output; the second mention adds nothing.
def movGot (s : String) : Item := .instr (.regular .W64 .W64 (.mov (.reg .rax) (.regOrMem
  (.mem { base := some .rip, idx := none, disp := .sub (.sym .got s) .after_current_instruction })))
  false)

def gotFirst : X86Asm.Program where
  sections := [{ name := .text, items := [.label "f", movGot "ext", movGot "ext", ret, .label ".Le"] }]
  symbols := [{ name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Le")) },
              { name := "ext", binding := .weak }]

#guard gotFirst.check == []
#guard gotFirst.print { declsAtUse := true } ==
  "\t.section .text,\"ax\",@progbits\n\t.globl f\n\t.type f, @function\nf:\n" ++
  "\tmovq ext@GOTPCREL(%rip), %rax\n\t.weak ext\n\tmovq ext@GOTPCREL(%rip), %rax\n\tret\n.Le:\n" ++
  "\t.size f, .Le-f\n\t.section .note.GNU-stack,\"\",@progbits\n"

-- A comment mentions no symbol: the declarations stay with the label after it.
def commentFirst : X86Asm.Program :=
  { callFirst with sections := [{ name := .text, items := [Item.comment "f follows",
      .label "f", ret, .label ".Le"] }] }

#guard commentFirst.check == []
#guard commentFirst.print { declsAtUse := true } ==
  "\t.section .text,\"ax\",@progbits\n\t# f follows\n\t.globl f\n\t.hidden f\n" ++
  "\t.type f, @function\nf:\n\tret\n.Le:\n\t.size f, .Le-f\n\t.section .note.GNU-stack,\"\",@progbits\n"

/-! ## `.comm` items -/

-- Common symbols placed by `Item.comm`: `l2` in `.text` (after `f`), `l1` and `g` in `.data`;
-- `u` is placed nowhere, so its `.comm` stays after the sections.
def commPlaced : X86Asm.Program where
  sections := [
    { name := .text, items := [.label "f", ret, .label ".Le", Item.comm "l2"] },
    { name := .data, items := [Item.align 3 .explicit, Item.comm "g", .label "d", Item.zero 8,
        Item.comm "l1"] },
    { name := .bss, items := [Item.comm "u2"] }]
  symbols := [
    { name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Le")) },
    { name := "d", type := .object, definition := some (.atLabel (.bytes 8) 3) },
    { name := "l1", binding := .local, type := .object, definition := some (.common 4 4) },
    { name := "u", type := .object, definition := some (.common 2 2) },
    { name := "l2", binding := .local, type := .object, definition := some (.common 8 8) },
    { name := "g", visibility := .hidden, type := .object, definition := some (.common 16 16) },
    { name := "u2", type := .object, definition := some (.common 1 1) }]

-- A `.comm` item between an alignment and the label it aligns, and in `.bss`, is accepted.
#guard commPlaced.check == []
#guard commPlaced.commOrder.map (·.name) == ["l2", "g", "l1", "u2", "u"]
#guard commPlaced.print ==
  "\t.globl f\n\t.type f, @function\n\t.globl d\n\t.type d, @object\n" ++
  "\t.local l1\n\t.type l1, @object\n\t.globl u\n\t.type u, @object\n" ++
  "\t.local l2\n\t.type l2, @object\n\t.globl g\n\t.hidden g\n\t.type g, @object\n" ++
  "\t.globl u2\n\t.type u2, @object\n" ++
  "\t.section .text,\"ax\",@progbits\nf:\n\tret\n.Le:\n\t.comm l2, 8, 8\n" ++
  "\t.section .data,\"aw\",@progbits\n\t.p2align 3,0\n\t.comm g, 16, 16\nd:\n\t.zero 8\n" ++
  "\t.comm l1, 4, 4\n\t.section .bss,\"aw\",@nobits\n\t.comm u2, 1, 1\n" ++
  "\t.size f, .Le-f\n\t.size d, 8\n\t.comm u, 2, 2\n\t.section .note.GNU-stack,\"\",@progbits\n"
-- With `declsAtUse`, a `.comm` item is a definition: the declarations just before it.
#guard commPlaced.print { declsAtUse := true } ==
  "\t.section .text,\"ax\",@progbits\n\t.globl f\n\t.type f, @function\nf:\n\tret\n.Le:\n" ++
  "\t.local l2\n\t.type l2, @object\n\t.comm l2, 8, 8\n" ++
  "\t.section .data,\"aw\",@progbits\n\t.p2align 3,0\n" ++
  "\t.globl g\n\t.hidden g\n\t.type g, @object\n\t.comm g, 16, 16\n" ++
  "\t.globl d\n\t.type d, @object\nd:\n\t.zero 8\n" ++
  "\t.local l1\n\t.type l1, @object\n\t.comm l1, 4, 4\n" ++
  "\t.section .bss,\"aw\",@nobits\n\t.globl u2\n\t.type u2, @object\n\t.comm u2, 1, 1\n" ++
  "\t.globl u\n\t.type u, @object\n" ++
  "\t.size f, .Le-f\n\t.size d, 8\n\t.comm u, 2, 2\n\t.section .note.GNU-stack,\"\",@progbits\n"
-- Without `.comm` items the order is the symbol table's.
#guard ({ commPlaced with sections := [] } : X86Asm.Program).commOrder.map (·.name) ==
  ["l1", "u", "l2", "g", "u2"]
-- In a mergeable section too.
def commMerge : X86Asm.Program where
  sections := [{ name := .rodataCst8, items := [Item.comm "u", Item.int 8 0] }]
  symbols := [{ name := "u", type := .object, definition := some (.common 2 2) }]

#guard commMerge.check == []
-- A name that is not a common symbol of the table, and a second item for one.
#guard (({ commPlaced with sections := commPlaced.sections ++
    [{ name := .text, items := [Item.comm "f", Item.comm "nope", Item.comm "l1"] }] } :
    X86Asm.Program).check).map (·.kind) == [.commNotCommon "f", .commNotCommon "nope", .duplicateComm "l1"]

def fills : X86Asm.Program where
  sections := [
    { name := .text, items := [Item.align 4 .assembler, Item.align 0 .assembler, Item.align 4 .explicit] },
    { name := .data, items := [Item.align 3 .assembler, Item.align 3 .explicit] },
    { name := .bss, items := [Item.align 5 .assembler, Item.align 5 .explicit] }]
  symbols := []

-- The assembler's fill: `.p2align k` with no fill, in code, data and `@nobits` sections alike
-- (`.p2align 0` too); the explicit fill is unchanged.
#guard fills.check == []
#guard fills.print ==
  "\t.section .text,\"ax\",@progbits\n\t.p2align 4\n\t.p2align 0\n" ++
  "\t.p2align 1, 0x90\n\t.p2alignw 2, 0x9066\n\t.p2alignl 4, 0x00401f0f\n" ++
  "\t.section .data,\"aw\",@progbits\n\t.p2align 3\n\t.p2align 3,0\n" ++
  "\t.section .bss,\"aw\",@nobits\n\t.p2align 5\n\t.p2align 5\n" ++
  "\t.section .note.GNU-stack,\"\",@progbits\n"

/-! ## Checker -/

def kinds (secs : List Section) (syms : List Symbol) (files : List String := []) :
    List ErrorKind :=
  (Program.check { sections := secs, symbols := syms, files }).map (·.kind)

def jmpTo (l : String) : Item :=
  .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction)) false) false)

#guard kinds [⟨.bss, [Item.int 1 1, Item.label ".L1", Item.zero 2, Item.align 2 .explicit]⟩] [] ==
  [.itemInNobits]
#guard kinds [⟨.data, [ret, Item.loc 1 1 1, Item.cfi .startproc, Item.cfi .endproc]⟩] [] ["f"] ==
  [.instrOutsideCode, .locOutsideCode, .cfiOutsideCode, .cfiOutsideCode, .locNotConsumed]
#guard kinds [⟨.text, [Item.cfi .endproc, Item.cfi .startproc, Item.cfi .startproc,
    Item.loc 2 1 1]⟩] [] ["f"] ==
  [.cfiUnbalanced, .cfiUnbalanced, .badLocFile 2, .cfiUnbalanced, .locNotConsumed]
#guard kinds [⟨.data, [Item.kraken (.word 3 (.int64 0)), Item.kraken (.word 1 (.int64 256)),
    Item.kraken (.word 1 (.sub (.int64 0) (.int64 128))), Item.align 17 .explicit]⟩] [] ==
  [.alignTooLarge 17, .form .wordShape, .wordOutOfRange 1 256]
#guard kinds [⟨.text, [Item.label ".La", Item.label ".La", Item.label "f", jmpTo "g h\\",
    jmpTo "nowhere"]⟩] [{ name := "g h\\" }] ==
  [.duplicateLabel ".La", .labelNotSymbol "f", .backslashNameInInstr "g h\\",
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
     ⟨.data, [Item.label "t", Item.align 2 .explicit, Item.label "a", Item.zero 1, Item.label "c"]⟩]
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
#guard kinds [⟨.text, [Item.align 4 .explicit, Item.label ".Lx", Item.loc 1 1 1, Item.label "f", ret]⟩]
    [{ name := "f", type := .function, definition := some (.atLabel (.bytes 1) 4) }] ["a.c"] == []

/-! ## x86-64 instruction forms -/

def op (o : Operation .W64) : Instr := .regular .W64 .W64 o false
def after (e : ConstExpr) : ConstExpr := .sub e .after_current_instruction
def ripMem (d : ConstExpr) : RegOrMem .W64 := .mem { base := some .rip, idx := none, disp := d }
def issues (i : Instr) : List FormIssue := X86.instrIssues i

-- Branch targets: anchored at the end of the instruction, or integers in the rel32 range.
#guard issues (op (.jmp (.rel (.label "f")) false)) == [.unanchoredBranch]
#guard issues (op (.jmp (.rel (after (.sub (.label "f") (.label "g")))) false)) == [.unanchoredBranch]
#guard issues (op (.jmp (.rel (.int64 0)) false)) == []
#guard issues (op (.call (.rel (.int64 (-2 ^ 31))) false)) == []
#guard issues (op (.jmp (.rel (.int64 (2 ^ 31))) false)) == [.unanchoredBranch]
#guard x86_64.printInstr (op (.jmp (.rel (.int64 3)) false)) == "jmp .+5"
#guard x86_64.printInstr (op (.call (.rel (.int64 3)) false)) == "call .+8"
#guard issues (op (.jmp (.rel (after (.label "f"))) false)) == []
#guard issues (op (.call (.rel (after (.sym .plt "f"))) false)) == []
#guard issues (op (.call (.rel (after (.sym .tpoff "f"))) false)) == [.misplacedModifier "tpoff"]
-- `(%rip)` displacements: anchored symbolic targets or plain integers.
#guard issues (op (.mov (.reg .rax) (.regOrMem (ripMem (.label "x"))))) == [.unanchoredRipDisp]
#guard issues (op (.mov (.reg .rax) (.regOrMem (ripMem (after (.int64 8)))))) == [.unanchoredRipDisp]
#guard issues (op (.mov (.reg .rax) (.regOrMem (ripMem (.int64 8))))) == []
#guard issues (op (.mov (.reg .rax) (.regOrMem (ripMem (after (.sym .got "x")))))) == []
#guard issues (op (.mov (.reg .rax) (.regOrMem (ripMem (after (.add (.label "x") (.int64 4))))))) == []
-- A difference is no target: `as` would read `.Lb-.La(%rip)` as a displacement.
#guard issues (op (.mov (.reg .rax) (.regOrMem (ripMem (after (.sub (.label "b") (.label "a"))))))) ==
  [.unanchoredRipDisp]
-- Address sizes: 32-bit absolute and `%eip` forms print faithfully (`addr32`, `%eip`); 16-bit
-- addressing and modifiers on 32-bit absolute addresses do not.
def mov32 (a : AddrExpr) : Instr := .regular .W32 .W64 (.mov (.reg .rax) (.regOrMem (.mem a))) false
#guard issues (mov32 { base := none, idx := none, disp := .int64 (-2 ^ 31) }) == []
#guard x86_64.printInstr (mov32 { base := none, idx := none, disp := .int64 16 }) ==
  "addr32 movq 16, %rax"
#guard x86_64.printInstr (mov32 { base := some .rip, idx := none, disp := after (.label "x") }) ==
  "movq x(%eip), %rax"
#guard issues (mov32 { base := none, idx := none, disp := .sym .tpoff "t" }) == [.modifierField "tpoff"]
#guard issues (.regular .W16 .W64 (.mov (.reg .rax) (.regOrMem (.mem
  { base := some (.reg .rbx), idx := none, disp := .int64 0 }))) false) == [.addressSize]
-- Instructions Kraken prints in spellings `as` rejects or misreads.
#guard issues (.regular .W64 .W16 .leave false) == [] &&
  x86_64.printInstr (.regular .W64 .W16 .leave false) == "leavew"
#guard issues (.regular .W64 .W32 .leave false) == [.leaveWidth]
#guard issues (.regular .W64 .W8 .cbw false) == [.signExtendWidth]
#guard issues (.regular .W64 .W16 .cbw false) == []
#guard issues (op (.jmp (.rel (after (.label "f"))) true)) == [.notrackDirect]
#guard issues (op (.jmp (.reg .rax) true)) == []
#guard issues (op (.nopalign 4 none)) == [.nopAlign]
#guard X86.instrDiffs (op (.mov (.reg .rax) (.imm (.sub (.label "x") (.label "y"))))) == [("x", "y")]
-- Immediates: only shapes printed without grouping loss.
#guard issues (op (.mov (.reg .rax) (.imm (.sub (.int64 9) (.sub (.int64 4) (.int64 1)))))) ==
  [.operandShape]
#guard issues (op (.mov (.reg .rax) (.imm (.sub (.label "x") (.int64 (-1)))))) == [.operandShape]
#guard issues (op (.mov (.reg .rax) (.imm (.sub (.label "x") (.label "y"))))) == []
#guard issues (op (.mov (.reg .rax) (.imm (.sym .tpoff "t")))) == []
#guard issues (op (.mov (.reg .rax) (.imm (.sym .got "t")))) == [.misplacedModifier "GOTPCREL"]
-- `Int64.minValue` and `Int64.maxValue` print as plain integers, which `as` reads exactly
-- (`movq $-9223372036854775808, %rax` is `movabs`, issue #39); as an addend, `x+-9223…` is
-- still refused.
#guard [Int64.minValue, Int64.maxValue, -2147483649, 2147483648].all fun v =>
  issues (op (.mov (.reg .rax) (.imm (.int64 v)))) == []
#guard x86_64.printInstr (op (.mov (.reg .rax) (.imm (.int64 Int64.minValue)))) ==
  "movq $-9223372036854775808, %rax"
#guard x86_64.printInstr (op (.mov (.reg .rax) (.imm (.int64 Int64.maxValue)))) ==
  "movq $9223372036854775807, %rax"
#guard issues (op (.mov (.reg .rax) (.imm (.add (.label "x") (.int64 Int64.minValue))))) ==
  [.operandShape]
-- `nop N`: 1 ≤ N ≤ 9, printed (by Kraken) as the SDM's recommended single instructions.
#guard issues (op (.nop 0)) == [.nopLength 0] && issues (op (.nop 10)) == [.nopLength 10]
#guard issues (.regular .W64 .W64 (.nop 1) true) == [.nopLength 1]
#guard (List.range 9).all fun n => issues (op (.nop (n + 1))) == []
#guard x86_64.printInstr (op (.nop 1)) == "nop"
#guard x86_64.printInstr (op (.nop 2)) == "data16 nop"
#guard x86_64.printInstr (op (.nop 9)) == "{disp32} nopw 0(%rax,%rax,1)"
#guard X86.instrRefs (op (.call (.rel (after (.sym .plt "f"))) false)) == ["f"]
#guard X86.instrModRefs (op (.call (.rel (after (.sym .plt "f"))) false)) == [("f", false)]
#guard X86.instrModRefs (op (.mov (.reg .rax) (.regOrMem (ripMem (after (.sym .gottpoff "t")))))) ==
  [("t", true)]
#guard X86.instrRefs (op (.jcc .e "l")) == ["l"]

-- `X86.InstrFormOk` is proved from its rules, field by field, without `instrIssues`.
open X86 in
example : InstrFormOk (op (.call (.rel (after (.sym .plt "f"))) false)) where
  special := trivial
  addressSize := .inl rfl
  shapes := by
    simp [op, after, instrConsts, operation, target, ConstFormOk, isTarget, constMods,
      BranchModifierOk]
  fields := by
    simp [op, after, instrConsts, operation, target, FieldOk, FieldModOk, constMods, Ctx.Signed32]
  tls := by simp [op, after, TlsFormsOk, instrConsts, operation, target]
open X86 in
example : InstrFormOk (op (.mov (.reg .rax) (.regOrMem (ripMem (after (.sym .gottpoff "t")))))) where
  special := trivial
  addressSize := .inl rfl
  shapes := by
    simp [op, after, instrConsts, operation, rm, operand, ripMem, addr, ConstFormOk, isTarget,
      constMods, ModifierPlaced, SymModifier.pcRelative]
  fields := by
    simp [op, after, instrConsts, operation, rm, operand, ripMem, addr, FieldOk, FieldModOk,
      constMods, SymModifier.pcRelative]
  tls := by
    simp [op, after, TlsFormsOk, TlsModOk, instrConsts, operation, rm, operand, ripMem, addr,
      constMods]
    decide
-- An 8-bit `cbw` fails the special-case rule.
example : ¬ X86.InstrFormOk (.regular .W64 .W8 .cbw false) := fun h => h.special rfl
-- The public predicate is decidable, as `X86.InstrFormOk` and through `x86_64`.
example : X86.InstrFormOk (op (.nop 1)) := by decide
example : x86_64.InstrFormOk (op (.call (.rel (after (.sym .plt "f"))) false)) := by decide
example : ¬ x86_64.InstrFormOk (.regular .W32 .W64 (.nop 1) false) := by decide
example : ¬ x86_64.InstrFormOk (.regular .W64 .W32 .leave false) := by decide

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
#guard kinds [⟨.data, [Item.symModified 4 .got "a;b" 0, Item.symModified 8 .dtpoff "t,u" 0]⟩]
    [{ name := "a;b" }, { name := "t,u", type := .tlsObject }] ==
  [.quotedNameUnderModifier "a;b", .quotedNameUnderModifier "t,u"]
-- `$` in names (issue #39): inside a name, plain everywhere; leading, quoted (`"$c"`), and
-- since issue #56 also in instructions, where `printInstr` quotes names.
#guard kinds [⟨.text, [jmpTo "a$b", jmpTo ".L$x", Item.label ".L$x"]⟩,
    ⟨.data, [Item.symModified 4 .got "a$b" 0, Item.symModified 4 .got "$c" 0,
      Item.symAbs 8 "$c" 0]⟩] [{ name := "a$b" }, { name := "$c" }] == []
#guard kinds [⟨.text, [jmpTo "$c"]⟩] [{ name := "$c" }] == []
#guard kinds [⟨.data, [Item.symModified 4 .got "$c d" 0]⟩] [{ name := "$c d" }] == []
#guard kinds [⟨.rodataCst8, [Item.int 4 42]⟩, ⟨.rodataStr, [Item.bytes ⟨#[0x61]⟩]⟩,
    ⟨.rodataCst16, [Item.zero 8, Item.label ".La", Item.zero 8]⟩,
    ⟨.rodataCst8, [Item.align 4 .explicit, Item.zero 8]⟩, ⟨.rodataCst8, [Item.symAbs 8 ".Lb" 0]⟩,
    ⟨.rodataStr, [Item.cstring "ok", Item.label ".Lb", Item.zero 0]⟩,
    ⟨.rodataCst16, [Item.align 4 .explicit, Item.label ".Lc", Item.zero 16]⟩] [] ==
  [.mergeContents ".rodata.cst8", .mergeContents ".rodata.str1.1", .mergeContents ".rodata.cst16",
   .mergeContents ".rodata.cst8", .mergeContents ".rodata.cst8"]
#guard kinds [⟨.custom ".L0_0" {}, [Item.label ".L0_0", Item.label ".L\x00", Item.label ".data"]⟩] [] ==
  [.labelIsSectionName ".L0_0", .invalidLabelName ".L\x00", .labelIsSectionName ".data",
   .labelNotSymbol ".data"]
#guard kinds [⟨.text, [Item.cfi .startproc, Item.cfi .rememberState, Item.cfi .restoreState,
    Item.cfi .restoreState, Item.cfi (.offset 6 (-12)), Item.cfi (.offset 6 (-16)),
    Item.cfi .endproc]⟩] [] ==
  [.cfiRestoreWithoutRemember, .badCfiOffset (-12)]
-- `.cfi_negate_ra_state` is AArch64's (x86-64 has no return-address signing state); column 34
-- is an ordinary register here.
#guard kinds [⟨.text, [Item.cfi .startproc, ret, Item.cfi .negateRaState,
    Item.cfi (.offset 34 (-16)), Item.cfi .endproc]⟩] [] == [.cfiNegateRaState]
-- The core's decimal printer is `toString`'s (the x86-64 note's mask is printed with it).
#guard (List.range 100000).all fun n => Print.decimal n == toString n
#guard [2 ^ 31, 2 ^ 32 - 1, 2 ^ 64, 10 ^ 20 - 1].all fun n => Print.decimal n == toString n
#guard (List.range 65536).all fun n =>
  Print.hexWord n == s!"0x{String.ofList ((Nat.toDigits 16 n).leftpad 8 '0')}"
#guard kinds [⟨.custom ".x" { alloc := false, exec := true }, [Item.loc 1 1 1, ret]⟩,
    ⟨.text, [Item.loc 1 (2 ^ 31) 0, Item.loc 1 1 (2 ^ 32), Item.loc 1 (2 ^ 31 - 1) (2 ^ 32 - 1)]⟩]
    [] ["a.c", "b\x00.c", ""] ==
  [.locOutsideCode, .badLocLine, .badLocLine, .badFileName "b\x00.c", .badFileName "",
   .locConsumedOutsideCode, .locNotConsumed, .locNotConsumed, .locNotConsumed]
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
#guard kinds [⟨.text, [Item.instr (op (.jmp (.rel (.int64 (2 ^ 31))) false)), Item.instr (op (.nop 12))]⟩] [] ==
  [.form .unanchoredBranch, .form (.nopLength 12)]
#guard !validName "x@GOTPCREL" && !validName "f@@V1"

-- TLS modifiers need `tlsObject` symbols, other modifiers others.
#guard kinds [⟨.data, [Item.symModified 4 .tlsgd "x" 0, Item.symModified 8 .tpoff "t" 0,
    Item.symModified 4 .got "t" 0, Item.symModified 4 .got "x" 0]⟩,
    ⟨.text, [Item.instr (op (.mov (.reg .rax) (.regOrMem (ripMem (after (.sym .gottpoff "x"))))))]⟩]
    [{ name := "x", type := .object }, { name := "t", type := .tlsObject }] ==
  [.modifierSymbolType "x" true, .modifierSymbolType "t" false, .modifierSymbolType "x" true]
-- `_GLOBAL_OFFSET_TABLE_` is reserved.
#guard kinds [⟨.data, [Item.label "_GLOBAL_OFFSET_TABLE_", Item.symAbs 8 "_GLOBAL_OFFSET_TABLE_" 0]⟩]
    [{ name := "_GLOBAL_OFFSET_TABLE_", definition := some (.atLabel (.bytes 0)) }] ==
  [.reservedName "_GLOBAL_OFFSET_TABLE_", .reservedName "_GLOBAL_OFFSET_TABLE_",
   .reservedName "_GLOBAL_OFFSET_TABLE_"]
-- Merge sections count alignment padding; zero runs are tracked by length only.
def m2 : SectionName := .custom ".rodata.m" { merge := true, entsize := 2 }
def s2 : SectionName := .custom ".rodata.s" { merge := true, strings := true, entsize := 2 }
#guard kinds [⟨m2, [Item.bytes ⟨#[65]⟩, Item.align 1 .explicit, Item.bytes ⟨#[66]⟩]⟩,
    ⟨m2, [Item.bytes ⟨#[65]⟩, Item.align 1 .explicit, Item.label ".La"]⟩,
    ⟨s2, [Item.bytes ⟨#[65]⟩, Item.align 1 .explicit]⟩, ⟨s2, [Item.bytes ⟨#[65, 66]⟩, Item.zero 1, Item.align 1 .explicit]⟩,
    ⟨.rodataCst8, [Item.zero (2 ^ 62)]⟩, ⟨s2, [Item.zero 1, Item.bytes ⟨#[0]⟩]⟩] [] ==
  [.mergeContents ".rodata.m", .mergeContents ".rodata.s"]
-- Words `as` resolves must fit; the section's size bound decides.
#guard kinds [⟨.data, [Item.label ".La", Item.zero 255, Item.label ".Lb",
    Item.kraken (.word 1 (.sub (.label ".Lb") (.label ".La")))]⟩] [] == [.wordMayOverflow 1]
#guard kinds [⟨.data, [Item.label ".La", Item.zero 100, Item.label ".Lb",
    Item.kraken (.word 1 (.sub (.label ".Lb") (.label ".La")))]⟩] [] == []
#guard kinds [⟨.data, [Item.label ".La", Item.zero (2 ^ 31), Item.symPcRel32 ".La" 0]⟩,
    ⟨.data, [Item.symPcRel32 "x" 0]⟩, ⟨.text, [Item.label "x", Item.instr (op (.nop 1))]⟩]
    [{ name := "x", type := .function, definition := some (.atLabel (.bytes 1)) }] ==
  [.wordMayOverflow 4]
-- Label differences in operands need one section.
#guard kinds [⟨.text, [Item.label ".La",
    Item.instr (op (.mov (.reg .rax) (.imm (.sub (.label ".La") (.label ".Lb")))))]⟩,
    ⟨.data, [Item.label ".Lb"]⟩] [] == [.diffSections ".La" ".Lb"]
-- CFI operands `as` would round or truncate.
#guard kinds [⟨.text, [Item.cfi .startproc, Item.cfi (.defCfaOffset (-9)), Item.cfi (.defCfaOffset 9),
    Item.cfi (.defCfa 7 (-12)), Item.cfi (.defCfa 7 16), Item.cfi (.offset 6 (-2 ^ 32)),
    Item.cfi (.defCfaRegister (2 ^ 16)), Item.cfi (.restore (2 ^ 16 - 1)), Item.cfi .endproc]⟩] [] ==
  [.badCfiOffset (-9), .badCfiOffset (-12), .badCfiOffset (-2 ^ 32), .badCfiRegister (2 ^ 16)]
-- The relative CFI directives: printed as written; checked in their absolute form, with the
-- CFA offset tracked from the CIE's 8 through `def_cfa`, `def_cfa_offset`, adjustments and
-- remember/restore, and reset at each `startproc`.
#guard printItems .text [Item.cfi (.adjustCfaOffset 8), Item.cfi (.adjustCfaOffset (-16)),
    Item.cfi (.relOffset 6 0), Item.cfi (.relOffset 3 (-8))] ==
  "\t.cfi_adjust_cfa_offset 8\n\t.cfi_adjust_cfa_offset -16\n\t.cfi_rel_offset 6, 0\n" ++
  "\t.cfi_rel_offset 3, -8\n"
#guard kinds [⟨.text, [Item.cfi .startproc, Item.cfi (.adjustCfaOffset 8), Item.cfi (.relOffset 6 0),
    Item.cfi .rememberState, Item.cfi (.adjustCfaOffset 32), Item.cfi .restoreState,
    Item.cfi (.relOffset 3 8), Item.cfi (.defCfa 6 16), Item.cfi (.relOffset 12 (-8)),
    Item.cfi (.adjustCfaOffset (-8)), Item.cfi .endproc]⟩] [] == []
-- Unaligned or out of range once resolved: `rel_offset 3, 3` at CFA offset 16 is `offset 3, -13`;
-- after `def_cfa 6, -16`, `adjust 4` gives the CFA offset -12; the operands themselves must be in
-- range too (`adjust 2^31`), and so must the result (`rel_offset 2^16, 0` at CFA offset
-- `2^31 - 12` is `offset .., 12 - 2^31`, unaligned; `adjust 8` from `2^31 - 8`). The tracked
-- offset restarts at 8 in the next procedure (`rel_offset 3, 0` is `offset 3, -8` there), and
-- at the CFA offset `2^31` (out of range itself), `rel_offset 3, 0` is `offset 3, -2^31`, in range.
#guard kinds [⟨.text, [Item.cfi .startproc, Item.cfi (.adjustCfaOffset 8), Item.cfi (.relOffset 3 3),
    Item.cfi (.defCfa 6 (-16)), Item.cfi (.adjustCfaOffset 4), Item.cfi (.relOffset 4 (-4)),
    Item.cfi (.adjustCfaOffset (2 ^ 31)), Item.cfi (.relOffset (2 ^ 16) 0), Item.cfi .endproc,
    Item.cfi .startproc, Item.cfi (.relOffset 3 0), Item.cfi (.defCfaOffset (2 ^ 31 - 8)),
    Item.cfi (.adjustCfaOffset 8), Item.cfi (.relOffset 3 0), Item.cfi .endproc,
    Item.cfi (.adjustCfaOffset 8)]⟩, ⟨.data, [Item.cfi (.relOffset 3 0)]⟩] [] ==
  [.badCfiOffset (-13), .badCfiOffset (-12), .badCfiOffset (2 ^ 31), .badCfiRegister (2 ^ 16),
   .badCfiOffset (12 - 2 ^ 31), .badCfiOffset (2 ^ 31), .cfiUnbalanced, .cfiOutsideCode,
   .cfiUnbalanced]
-- The resolution itself, and its inverse.
#guard Cfi.resolveAll 8 [.adjustCfaOffset 8, .relOffset 6 0, .rememberState, .adjustCfaOffset 32,
    .restoreState, .adjustCfaOffset (-8), .relOffset 3 0, .defCfaRegister 6, .relOffset 12 0] ==
  [.defCfaOffset 16, .offset 6 (-16), .rememberState, .defCfaOffset 48, .restoreState,
   .defCfaOffset 8, .offset 3 (-8), .defCfaRegister 6, .offset 12 (-8)]
#guard Cfi.relativeFrom { cfa := 8 } [.defCfaOffset 16, .offset 6 (-16), .defCfa 7 8, .offset 3 (-8)] ==
  [.adjustCfaOffset 8, .relOffset 6 0, .defCfa 7 8, .relOffset 3 0]

-- Comments: printed after a tab and `#`; one line of printable characters, anywhere (nobits
-- and mergeable sections included), transparent to alignment and size checks.
#guard printItems .text [Item.comment "hello; nop", Item.comment "", Item.comment "5 \"x.c\" */ é"] ==
  "\t# hello; nop\n\t#\n\t# 5 \"x.c\" */ é\n"
#guard kinds [⟨.text, [Item.align 4 .explicit, Item.comment "f", Item.label "f", Item.comment "body",
    Item.instr (op (.nop 1)), Item.label ".Lf_end"]⟩,
    ⟨.bss, [Item.comment "bss", Item.zero 8]⟩, ⟨.rodataCst8, [Item.comment "cst", Item.zero 8]⟩]
    [{ name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Lf_end") 4) }] == []
#guard kinds [⟨.text, [Item.comment "a\nnop", Item.comment "b\rnop", Item.comment "c\x00",
    Item.comment "d\x7f", Item.comment "e\tf", Item.comment "ok ~"]⟩,
    ⟨.data, [Item.comment "x\n\t.byte 1"]⟩] [] ==
  [.badComment "a\nnop", .badComment "b\rnop", .badComment "c\x00", .badComment "d\x7f",
   .badComment "e\tf", .badComment "x\n\t.byte 1"]
#guard commentOk "any text, even ; # /* */ // and ünïcödé" && !commentOk "two\nlines"
#guard (Item.comment "x" : Item).zeroSize

-- Sizes `as` reads as signed.
#guard kinds [⟨.bss, [Item.zero (2 ^ 63), Item.zero (2 ^ 63 - 1)]⟩, 
    ⟨.custom ".m" { merge := true, entsize := 2 ^ 31 }, []⟩, ⟨.custom ".n" { merge := true, entsize := 2 ^ 31 - 1 }, []⟩]
    [{ name := "c", binding := .«local», type := .object, definition := some (.common (2 ^ 63) 8) },
     { name := "d", type := .object, definition := some (.common (2 ^ 63) 8) }] ==
  [.invalidSectionFlags ".m", .zeroTooLarge (2 ^ 63), .sizeTooLarge "c"]
-- Direct branches take only `@PLT` (`as` rejects `jmp x@GOTPCREL`).
#guard issues (op (.jmp (.rel (after (.sym .got "x"))) false)) == [.misplacedModifier "GOTPCREL"]
#guard issues (op (.call (.rel (after (.sym .tlsgd "x"))) false)) == [.misplacedModifier "tlsgd"]
#guard issues (op (.mov (.reg .rax) (.regOrMem (ripMem (after (.sym .gottpoff "x")))))) == []
-- `notrack` with a segment override, and `addr32` on direct branches, do not assemble.
def fsRax : AddrExpr := { base := some (.reg .rax), idx := none, disp := .int64 0, seg := some .fs }
#guard issues (op (.jmp (.mem fsRax) true)) == [.notrackSegment]
#guard issues (op (.jmp (.mem fsRax) false)) == []
#guard issues (op (.jmp (.mem { base := some (.reg .rax), idx := none, disp := .int64 0 }) true)) == []
#guard issues (.regular .W32 .W64 (.jmp (.rel (.int64 0)) false) false) == [.addressSize]
#guard issues (.regular .W32 .W64 (.call (.rel (after (.label "f"))) false) false) == [.addressSize]
#guard issues (.regular .W32 .W64 (.jcc .e "f") false) == [.addressSize]
#guard issues (.regular .W32 .W64 (.jrcxz "f") false) == [] &&
  x86_64.printInstr (.regular .W32 .W64 (.jrcxz "f") false) == "jecxz f"
-- Names in instructions (issue #56): `printInstr` quotes the names that are not plain, which
-- GNU `as` 2.41 and 2.46 read in every operand position; plain names print as before.
def ripMov (d : ConstExpr) : Instr := op (.mov (.reg .rax) (.regOrMem (ripMem (after d))))
def jmpI (l : String) : Instr := op (.jmp (.rel (after (.label l))) false)
#guard x86_64.printInstr (ripMov (.label "$1")) == "movq \"$1\"(%rip), %rax"
#guard x86_64.printInstr (ripMov (.add (.label "$1") (.int64 8))) == "movq \"$1\"+8(%rip), %rax"
#guard x86_64.printInstr (ripMov (.sym .got "$1")) == "movq \"$1\"@GOTPCREL(%rip), %rax"
#guard x86_64.printInstr (ripMov (.label "a$b")) == "movq a$b(%rip), %rax"
#guard x86_64.printInstr (op (.mov (.reg .rax) (.imm (.label "$1")))) == "movq $\"$1\", %rax"
#guard x86_64.printInstr (op (.call (.rel (after (.sym .plt "$f"))) false)) == "call \"$f\"@PLT"
#guard x86_64.printInstr (jmpI "%rax") == "jmp \"%rax\""
#guard x86_64.printInstr (.regular .W64 .W64 (.jcc .e "9") false) == "je \"9\""
#guard x86_64.printInstr (.regular .W64 .W64 (.jrcxz ".dot") false) == "jrcxz \".dot\""
def rbxDiff : AddrExpr :=
  { base := some (.reg .rbx), idx := none, disp := .sub (.label "a b") (.label "q\"") }
def fsTpoff : AddrExpr :=
  { base := none, idx := none, disp := .sym .tpoff "b\\s", seg := some .fs }
#guard x86_64.printInstr (op (.mov (.reg .rax) (.regOrMem (.mem rbxDiff)))) ==
  "movq \"a b\"-\"q\\\"\"(%rbx), %rax"
#guard x86_64.printInstr (op (.mov (.reg .rax) (.regOrMem (.mem fsTpoff)))) ==
  "movq %fs:\"b\\\\s\"@tpoff, %rax"
#guard x86_64.printInstr (.avx .W64 .W256 (.vmovdqu (.avx (.ymm .mm0))
    (.mem { base := some .rip, idx := none, disp := after (.label "é") }))) ==
  "vmovdqu \"é\"(%rip), %ymm0"
-- Every valid name not ending in `\`, plain or under a modifier unless it has `,` or `;`.
def oddNames : List String :=
  ["$1", "$", "$$", "%rax", "9", "1b", "a b", " a", "a,b", "a;b", "q\"", "\"", "b\\s", "\\\"",
   ".dot", "..", ".", "é", "-x", "(p)", "a:b", "a#b", ".L x"]
#guard kinds [⟨.text, oddNames.flatMap fun n => [jmpTo n, .instr (ripMov (.label n)),
    .instr (op (.mov (.reg .rax) (.imm (.add (.label n) (.int64 4)))))]⟩,
    ⟨.data, [Item.label ".L x"]⟩]
    ((oddNames.filter (· != ".L x")).map ({ name := · })) == []
#guard kinds [⟨.text, (oddNames.filter fun n => !n.toList.any (fun c => c == ',' || c == ';') &&
      n != ".L x").map fun n => .instr (ripMov (.sym .got n))⟩]
    ((oddNames.filter (· != ".L x")).map ({ name := · })) == []
#guard kinds [⟨.text, [jmpTo "a\\", .instr (ripMov (.sym .got "a;b")),
    .instr (ripMov (.sym .got "$c d")), .instr (op (.mov (.reg .rax) (.imm (.label "\\"))))]⟩, ⟨.data, [Item.symAbs 8 "a\\" 0]⟩]
    [{ name := "a\\" }, { name := "a;b" }, { name := "$c d" }, { name := "\\" }] ==
  [.backslashNameInInstr "a\\", .quotedNameUnderModifier "a;b", .backslashNameInInstr "\\"]
-- An architecture whose printer does not quote (`quotesInstrNames := false`, the default, as
-- for AArch64) keeps the plain-only rule.
def plainX86 : Arch := { x86_64 with quotesInstrNames := false }
#guard Check.instrNameError plainX86 "$c" == some (.quotedNameInInstr "$c") &&
  Check.instrNameError plainX86 "a$b" == none && Check.instrNameError plainX86 "c\\" ==
  some (.quotedNameInInstr "c\\") && decide (ModifierNameOk plainX86 "$c") &&
  !decide (ModifierNameOk plainX86 "c d") && !decide (ModifierNameOk plainX86 "\"")
#guard Check.instrNameError x86_64 "$c" == none && Check.instrNameError x86_64 "c d" == none &&
  Check.instrNameError x86_64 "c\\" == some (.backslashNameInInstr "c\\") &&
  decide (ModifierNameOk x86_64 "c d") && decide (ModifierNameOk x86_64 "\"") &&
  !decide (ModifierNameOk x86_64 "c,d") && !decide (ModifierNameOk x86_64 "c;d")
-- Huge alignments are reported, not computed.
#guard kinds [⟨.rodataCst8, [Item.align 100000000 .explicit]⟩, ⟨.text, [Item.align 100000000 .explicit]⟩] [] ==
  [.mergeContents ".rodata.cst8", .alignTooLarge 100000000, .alignTooLarge 100000000]
-- The alignment before a label: carried across labels, `.loc`, CFI and alignments, reset by
-- anything else and at each fragment.
#guard kinds [⟨.data, [Item.align 3 .explicit, Item.label "a", Item.align 2 .explicit, Item.label "b", Item.int 1 0,
    Item.label "c"]⟩, ⟨.data, [Item.label "d"]⟩]
    [{ name := "a", type := .object, definition := some (.atLabel (.bytes 0) 3) },
     { name := "b", type := .object, definition := some (.atLabel (.bytes 1) 3) },
     { name := "c", type := .object, definition := some (.atLabel (.bytes 0) 1) },
     { name := "d", type := .object, definition := some (.atLabel (.bytes 0) 1) }] ==
  [.symbolMisaligned "c", .symbolMisaligned "d"]
-- `addr32` no-ops change length: rejected. Other register-only `addr32` forms print faithfully.
#guard issues (.regular .W32 .W64 (.nop 1) false) == [.addressSize]
#guard issues (.regular .W32 .W64 (.nop 5) false) == [.addressSize]
#guard issues (.regular .W32 .W64 .ret false) == [] &&
  x86_64.printInstr (.regular .W32 .W64 .ret false) == "addr32 ret"
-- `@tpoff`/`@dtpoff` only in signed 32-bit fields.
def immOp (w : Width) (o : Operation w) : Instr := .regular .W64 w o false
#guard issues (op (.mov (.reg .rax) (.imm (.sym .tpoff "t")))) == []
#guard issues (immOp .W32 (.mov (.reg .eax) (.imm (.sym .tpoff "t")))) == [.modifierField "tpoff"]
#guard issues (immOp .W16 (.add (.reg .ax) (.imm (.sym .dtpoff "t")))) == [.modifierField "dtpoff"]
#guard issues (op (.bt (.reg .rax) (.imm (.sym .tpoff "t")))) == [.modifierField "tpoff"]
#guard issues (op (.shl (.reg .rax) (.imm8 (.sym .tpoff "t")))) == [.modifierField "tpoff"]
#guard issues (op (.mov (.reg .rax) (.regOrMem (.mem
  { base := some (.reg .rbx), idx := none, disp := .sym .tpoff "t" })))) == []
#guard issues (mov32 { base := some (.reg .rbx), idx := none, disp := .sym .dtpoff "t" }) ==
  [.modifierField "dtpoff"]
-- `lea` ignores segments; `as` warns about the override.
#guard issues (op (.lea .rax fsRax)) == [.leaSegment]
#guard X86.instrPltRefs (op (.call (.rel (after (.sym .plt "f"))) false)) == [("f", false)]
#guard X86.instrPltRefs (op (.jmp (.rel (after (.sym .plt "f"))) false)) == [("f", true)]
def ripA (d : ConstExpr) : AddrExpr := { base := some .rip, idx := none, disp := after d }
#guard X86.instrPltRefs (op (.jmp (.mem (ripA (.sym .plt "f"))) false)) == [("f", false)]
-- `@PLT` needs a global or weak symbol; `as` 2.41 keeps `R_X86_64_PLT32` for every reference
-- form except a direct `jmp` to a global (non-weak) symbol of non-default visibility in the
-- jump's own section, which it resolves.
def callPlt (f : String) : Item := .instr (op (.call (.rel (after (.sym .plt f))) false))
def jmpPlt (f : String) : Item := .instr (op (.jmp (.rel (after (.sym .plt f))) false))
def leaPlt (f : String) : Item := .instr (op (.lea .rax (ripA (.sym .plt f))))
def fnAt (n : String) (b : Binding := .global) (v : Visibility := .default) : Symbol :=
  { name := n, binding := b, visibility := v, type := .function, definition := some (.atLabel (.bytes 0)) }
#guard kinds [⟨.text, [Item.label "l", Item.label "h", Item.label "p", Item.label "g", Item.label "w",
    callPlt "l", callPlt "h", callPlt "p", callPlt "g", callPlt "u", callPlt "uh", leaPlt "h",
    jmpPlt "g", jmpPlt "w", jmpPlt "u", jmpPlt "uh", jmpPlt "o"]⟩,
    ⟨.custom ".text.o" SectionName.text.flags, [Item.label "o"]⟩]
    [fnAt "l" .«local», fnAt "h" .global .hidden, fnAt "p" .global .«protected», fnAt "g",
     fnAt "w" .weak .hidden, fnAt "o" .global .internal,
     { name := "u" }, { name := "uh", visibility := .hidden }] ==
  [.pltTarget "l"]
-- The direct `jmp` forms `as` resolves: same section (any fragment), hidden/protected/internal.
#guard kinds [⟨.text, [Item.label "h", jmpPlt "h", jmpPlt "p", jmpPlt "i"]⟩, ⟨.data, []⟩,
    ⟨.text, [Item.label "p", Item.label "i"]⟩]
    [fnAt "h" .global .hidden, fnAt "p" .global .«protected», fnAt "i" .global .internal] ==
  [.pltTarget "h", .pltTarget "p", .pltTarget "i"]
#guard kinds [⟨.text, [Item.label "l", jmpPlt "l", leaPlt "l"]⟩] [fnAt "l" .«local»] ==
  [.pltTarget "l", .pltTarget "l"]
-- A label difference is bounded by the labels' section, wherever the word is.
#guard kinds [⟨.bss, [Item.label ".La", Item.zero 256, Item.label ".Lb"]⟩,
    ⟨.data, [Item.kraken (.word 1 (.sub (.label ".Lb") (.label ".La")))]⟩] [] == [.wordMayOverflow 1]
#guard kinds [⟨.bss, [Item.label ".La", Item.zero 100, Item.label ".Lb"]⟩,
    ⟨.data, [Item.zero 1000, Item.kraken (.word 1 (.sub (.label ".Lb") (.label ".La")))]⟩] [] == []
-- Section names `as` gives special attributes (probed with GNU as 2.41).
#guard kinds [⟨.custom ".persistent.settings" {}, []⟩, ⟨.custom ".ctf" {}, []⟩,
    ⟨.custom ".noinit" { write := true }, []⟩, ⟨.custom ".sframe" {}, []⟩] [] ==
  [.reservedSectionName ".persistent.settings", .reservedSectionName ".ctf",
   .reservedSectionName ".noinit", .reservedSectionName ".sframe"]
-- Directory-shaped file names leave an empty DWARF basename.
#guard kinds [] [] ["src/", "real.c", "a/b.c"] == [.badFileName "src/"]
-- A pending `.loc` is consumed by the next instruction, in whatever section.
#guard kinds [⟨.text, [ret, Item.loc 1 1 0]⟩, ⟨.custom ".x" { alloc := false, exec := true }, [ret]⟩,
    ⟨.text, [Item.loc 1 2 0]⟩, ⟨.data, [Item.int 1 0]⟩, ⟨.text, [ret]⟩] [] ["a.c"] ==
  [.locConsumedOutsideCode]
-- Imported TLS symbols declare their type.
#guard (({ sections := [], symbols := [{ name := "u", type := .tlsObject }, { name := "v", type := .function }] }
    : X86Asm.Program).print).startsWith "\t.globl u\n\t.type u, @tls_object\n\t.globl v\n\t.section"
-- Thread-local names only under TLS modifiers or in label differences.
#guard kinds [⟨.tdata, [Item.label "t", Item.int 4 0, Item.label ".Lt2", Item.int 4 0]⟩,
    ⟨.data, [Item.symAbs 8 "t" 0, Item.symPcRel32 "u" 0, Item.symModified 8 .tpoff "u" 0,
      Item.kraken (.word 4 (.sub (.label ".Lt2") (.label "t")))]⟩,
    ⟨.text, [Item.instr (op (.mov (.reg .rax) (.imm (.label "t")))),
      Item.instr (op (.mov (.reg .rax) (.imm (.sub (.label ".Lt2") (.label "t")))))]⟩]
    [{ name := "t", type := .tlsObject, definition := some (.atLabel (.bytes 4)) },
     { name := "u", type := .tlsObject }] ==
  [.plainTlsReference "t", .plainTlsReference "u", .plainTlsReference "t"]
-- Each operand is classified on its own: `t@tpoff` in the immediate does not exempt the plain
-- `t` in the displacement (`as` makes that an ordinary `R_X86_64_32S`).
def tlsSym : Symbol := { name := "t", type := .tlsObject, definition := some (.atLabel (.bytes 8)) }
def tdataT : Section := ⟨.tdata, [Item.label "t", Item.zero 8, Item.label ".Lt2"]⟩
def raxDisp (d : ConstExpr) : AddrExpr := { base := some (.reg .rax), idx := none, disp := d }
#guard kinds [tdataT, ⟨.text, [Item.instr (op (.mov (.mem (raxDisp (.label "t"))) (.imm (.sym .tpoff "t"))))]⟩]
    [tlsSym] == [.plainTlsReference "t"]
#guard kinds [tdataT, ⟨.text, [Item.instr (op (.mov (.mem (raxDisp (.sym .tpoff "t"))) (.imm (.sym .tpoff "t"))))]⟩]
    [tlsSym] == []
#guard kinds [tdataT, ⟨.text, [Item.instr (op (.mov (.mem (raxDisp (.label "t")))
      (.imm (.sub (.label ".Lt2") (.label "t")))))]⟩]
    [tlsSym] == [.plainTlsReference "t"]
#guard kinds [tdataT, ⟨.text, [Item.instr (op (.mov (.mem (raxDisp (.sym .dtpoff "t")))
      (.imm (.sub (.label ".Lt2") (.label "t")))))]⟩]
    [tlsSym] == []
-- `@tpoff`/`@dtpoff` in a `lea` into a 16- or 32-bit register: not a signed field.
#guard issues (.regular .W64 .W32 (.lea .eax (raxDisp (.sym .tpoff "t"))) false) == [.modifierField "tpoff"]
#guard issues (.regular .W64 .W16 (.lea .ax (raxDisp (.sym .dtpoff "t"))) false) == [.modifierField "dtpoff"]
#guard issues (.regular .W64 .W32 (.lea .eax { base := none, idx := none, disp := .sym .tpoff "t" }) false) ==
  [.modifierField "tpoff"]
#guard issues (op (.lea .rax (raxDisp (.sym .tpoff "t")))) == []
#guard issues (op (.lea .rax (raxDisp (.sym .dtpoff "t")))) == []
-- `@gottpoff` only in `movq`/`addq sym@gottpoff(%rip), %r64`, `@tlsgd`/`@tlsld` only in
-- `leaq sym@tlsgd(%rip), %rdi` (the psABI forms, the only ones `as` 2.46 accepts).
-- `@GOTPCREL` and `@PLT` are accepted everywhere.
def sseOp (o : AvxOperation .W128) : Instr := .avx .W64 .W128 o
#guard issues (op (.mov (.reg .rax) (.regOrMem (.mem (ripA (.sym .gottpoff "t")))))) == []
#guard issues (op (.mov (.reg .rsp) (.regOrMem (.mem (ripA (.add (.sym .gottpoff "t") (.int64 8))))))) == []
#guard issues (op (.add (.reg .r15) (.regOrMem (.mem (ripA (.sym .gottpoff "t")))))) == []
#guard issues (op (.lea .rdi (ripA (.sym .tlsgd "t")))) == []
#guard issues (op (.lea .rdi (ripA (.add (.sym .tlsld "t") (.int64 4))))) == []
#guard issues (.regular .W64 .W32 (.lea .eax (ripA (.sym .gottpoff "t"))) false) == [.modifierInstr "gottpoff"]
#guard issues (.regular .W64 .W32 (.mov (.reg .eax) (.regOrMem (.mem (ripA (.sym .gottpoff "t"))))) false) ==
  [.modifierInstr "gottpoff"]
#guard issues (.regular .W32 .W64 (.mov (.reg .rax) (.regOrMem (.mem (ripA (.sym .gottpoff "t"))))) false) ==
  [.modifierInstr "gottpoff"]
#guard issues (op (.mov (.mem (ripA (.sym .gottpoff "t"))) (.regOrMem (.reg .rax)))) == [.modifierInstr "gottpoff"]
#guard issues (op (.sub (.reg .rax) (.regOrMem (.mem (ripA (.sym .gottpoff "t")))))) == [.modifierInstr "gottpoff"]
#guard issues (op (.adcx .rax (.mem (ripA (.sym .gottpoff "t"))))) == [.modifierInstr "gottpoff"]
#guard issues (op (.lea .rax (ripA (.sym .tlsld "t")))) == [.modifierInstr "tlsld"]
#guard issues (op (.lea .rax (ripA (.sym .tlsgd "t")))) == [.modifierInstr "tlsgd"]
#guard issues (.regular .W32 .W64 (.lea .rdi (ripA (.sym .tlsgd "t"))) false) == [.modifierInstr "tlsgd"]
#guard issues (op (.mov (.reg .rdi) (.regOrMem (.mem (ripA (.sym .tlsgd "t")))))) == [.modifierInstr "tlsgd"]
#guard issues (sseOp (.movdqu (.avx (.xmm .mm1)) (.mem (ripA (.sym .gottpoff "t"))))) ==
  [.modifierInstr "gottpoff"]
#guard issues (sseOp (.movIn .W64 (.xmm .mm1) (.mem (ripA (.sym .tlsld "t"))))) ==
  [.modifierInstr "tlsld"]
#guard issues (sseOp (.vpaddd (.avx (.xmm .mm1)) (.avx (.xmm .mm2)) (.mem (ripA (.sym .gottpoff "t"))))) ==
  [.modifierInstr "gottpoff"]
#guard issues (op (.rorx .rax (.mem (ripA (.sym .gottpoff "t"))) (.int64 1))) == [.modifierInstr "gottpoff"]
#guard issues (op (.mulx .rax .rbx (.mem (ripA (.sym .tlsld "t"))))) == [.modifierInstr "tlsld"]
#guard issues (op (.shlx .rax (.mem (ripA (.sym .gottpoff "t"))) .rbx)) == [.modifierInstr "gottpoff"]
#guard issues (sseOp (.movdqu (.avx (.xmm .mm1)) (.mem (ripA (.sym .tlsgd "t"))))) == [.modifierInstr "tlsgd"]
#guard issues (op (.rorx .rax (.mem (ripA (.sym .tlsgd "t"))) (.int64 1))) == [.modifierInstr "tlsgd"]
#guard issues (sseOp (.movdqu (.avx (.xmm .mm1)) (.mem (ripA (.sym .got "g"))))) == []
#guard issues (op (.rorx .rax (.mem (ripA (.sym .got "g"))) (.int64 1))) == []
#guard issues (op (.adcx .rax (.mem (ripA (.sym .got "g"))))) == []
-- Every `.loc` is consumed by an instruction: not superseded by another `.loc` (whose address,
-- after padding or a section switch, would carry the row), and not after the last instruction.
#guard kinds [⟨.text, [Item.loc 1 1 0, ret, Item.loc 1 2 0, ret]⟩] [] ["a.c"] == []
#guard kinds [⟨.text, [ret, Item.loc 1 1 0, Item.align 4 .explicit, Item.loc 1 2 0, ret]⟩] [] ["a.c"] ==
  [.locNotConsumed]
#guard kinds [⟨.text, [Item.loc 1 1 0]⟩, ⟨.custom ".text.b" SectionName.text.flags,
    [ret, Item.loc 1 2 0, ret]⟩] [] ["a.c"] == []
#guard kinds [⟨.text, [ret, Item.loc 1 1 0]⟩, ⟨.custom ".text.b" SectionName.text.flags,
    [ret, Item.loc 1 2 0, ret]⟩] [] ["a.c"] == []
#guard kinds [⟨.text, [Item.loc 1 1 0]⟩, ⟨.custom ".text.b" SectionName.text.flags,
    [Item.loc 1 2 0, ret]⟩] [] ["a.c"] == [.locNotConsumed]
#guard kinds [⟨.text, [ret, Item.loc 1 1 0]⟩] [] ["a.c"] == [.locNotConsumed]
-- Line 0 emits no row (`as` drops `.loc 1 0 9` even before an instruction in `.text`).
#guard kinds [⟨.text, [Item.loc 1 1 0, ret, Item.loc 1 0 9, ret, Item.loc 1 2 0, ret]⟩] [] ["a.c"] ==
  [.badLocLine]
