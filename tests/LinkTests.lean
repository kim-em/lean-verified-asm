/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import LinkSample
import VerifiedAsm.Program.Check
import X86Asm.Encode.Lower
import X86Asm.Link.Relocs
import X86Asm.Interface

/-!
# Unit tests of the code-model layer

`#guard`s on access selection, the emitted text, the code-model checker, and the agreement of
the checker's relocation kinds (`Ref.kind?`) with the encoder's fixups. They run at build time
(`lake build LinkTests`). This module must not import `X86Asm.Link.Lowering`, whose proofs
pin the emitted sequences: `tests/link-mutations.py` mutates the emitters and needs `LinkTests`
to compile and fail a `#guard`. The proof-level chaining tests are in `tests/ChainTests.lean`.
The link oracle (`tests/link-oracle.sh`) assembles, links and runs the samples.
-/

open X86Asm VerifiedAsm LinkSample

/-! ## Access and TLS model selection -/

#guard CodeModel.access CodeModel.nonPic false .dataAddr == .abs
#guard CodeModel.access CodeModel.pie false .dataLoad == .pcrel
#guard CodeModel.access CodeModel.pic false .funcAddr == .pcrel
#guard [CodeModel.nonPic, .pie, .pic].all fun cm =>
  CodeModel.access cm true .dataAddr == .got && CodeModel.access cm true .call == .got &&
    CodeModel.access cm false .call == .pcrel
#guard CodeModel.tlsModel CodeModel.pie false == .localExec &&
  CodeModel.tlsModel CodeModel.pie true == .initialExec
#guard CodeModel.tlsModel CodeModel.pic false == .localDynamic &&
  CodeModel.tlsModel CodeModel.pic true == .generalDynamic
#guard CodeModel.tlsModel CodeModel.pic true (iePic := true) == .initialExec

-- Preemptibility and indirection, from the sample's symbol table: the hidden undefined weak
-- symbol is not preemptible, but may be 0, so it is indirect.
#guard let syms := symbols .pic
  ["lx_ext_data", "lx_glob_data", "lx_hid_data", "lx_loc_data", "lx_weak_hid", ".Lx"].map
    (CodeModel.preemptibleName CodeModel.pic syms) == [true, true, false, false, false, false]
#guard let syms := symbols .pie
  ["lx_ext_data", "lx_glob_data", "lx_hid_data", "lx_loc_data", "lx_weak_hid"].map
    (CodeModel.indirectName CodeModel.pie syms) == [true, false, false, false, true]

/-! ## Emitted text -/

def printCode (c : Code) : List String := c.filterMap fun
  | .instr i => some (x86_64.printInstr i)
  | _ => none

#guard printCode (CodeModel.dataAddr CodeModel.nonPic false "x" .rcx) == ["movq $x, %rcx"]
#guard printCode (CodeModel.dataAddr CodeModel.pie false "x" .rcx) == ["lea x(%rip), %rcx"]
#guard printCode (CodeModel.dataLoad CodeModel.pie true "x" .rcx) ==
  ["movq x@GOTPCREL(%rip), %rcx", "movq (%rcx), %rcx"]
#guard printCode (CodeModel.call CodeModel.pic true "f") == ["call *f@GOTPCREL(%rip)"]
#guard printCode (CodeModel.tlsAddr CodeModel.pie false "t" .rdx) ==
  ["movq %fs:0, %rdx", "lea t@tpoff(%rdx), %rdx"]
#guard printCode (CodeModel.tlsAddr CodeModel.nonPic true "t" .rdx) ==
  ["movq t@gottpoff(%rip), %rdx", "addq %fs:0, %rdx"]
#guard printCode (CodeModel.tlsAddr CodeModel.pic true "t" .rdx) ==
  ["lea t@tlsgd(%rip), %rdi", "call __tls_get_addr@PLT"]
#guard printCode (CodeModel.tlsAddr CodeModel.pic false "t" .rdx) ==
  ["lea t@tlsld(%rip), %rdi", "call __tls_get_addr@PLT", "lea t@dtpoff(%rax), %rax"]

/-! ## The checker -/

-- The samples are well formed and satisfy their code model, also by their emitted relocations.
#guard [(CodeModel.nonPic, false), (.pie, false), (.pic, false), (.pic, true)].all fun (cm, ie) =>
  (sample cm ie).check.isEmpty && (sample cm ie).codeModelOk cm ie &&
    (sample cm ie).relocErrors cm == [] && (sample cm ie).checkLink cm ie == []
-- The `iePic` sample uses initial-exec in the library, which needs the opt-in.
#guard !(sample .pic true).codeModelOk .pic && (sample .pic).codeModelOk .pic true

-- The `nonPic` sample uses absolute references, which `pie` and `pic` reject; the `pie` sample
-- reaches its own global symbols directly and uses local-exec TLS, which `pic` rejects.
#guard !(sample .nonPic).codeModelOk .pie && !(sample .pie).codeModelOk .pic &&
  !(sample .nonPic).codeModelOk .pic

-- Each negative sample is well formed (but for the one `as` rejects: `wellFormedNegative`) and
-- has exactly its error.
#guard [CodeModel.pie, .pic].all fun cm => (negatives cm).all fun (n, k, p) =>
  wellFormedNegative n p && (p.checkCodeModel cm).map (·.kind) == [k] &&
    (p.checkLink cm).map (·.kind) == [k]

def kindsCM (cm : CodeModel) (secs : List Section) (syms : List Symbol)
    (iePic := false) (copy := false) (plt := false) : List ErrorKind :=
  (Program.checkCodeModel (Program.mk secs syms []) cm iePic copy plt).map (·.kind)

def kindsRel (cm : CodeModel) (secs : List Section) (syms : List Symbol) (copy := false)
    (plt := false) : List ErrorKind :=
  (Program.relocErrors (Program.mk secs syms []) cm copy plt).map (·.kind)

def ext : Symbol := { name := "e", type := .object }
def loc : Symbol :=
  { name := "d", binding := .«local», type := .object, definition := some (.atLabel (.bytes 8)) }
def tlsE : Symbol := { name := "t", type := .tlsObject }
def tlsL : Symbol :=
  { name := "u", binding := .«local», type := .tlsObject, definition := some (.atLabel (.bytes 8)) }
def word (n : Nat) (e : ConstExpr) : Item := .kraken (.word n e)

-- Preemptible symbols: no direct references, not even same-section `sym - .`, but 64-bit
-- absolute words in writable data (and, under `nonPic`, direct references to copyable data:
-- see "Copy relocations" below).
#guard kindsCM .pie [⟨.text, [leaRip "e"]⟩] [ext] == [.preemptibleDirect "e"]
#guard kindsCM .pic [⟨.data, [Item.symAbs 8 "e" 0, Item.symPcRel32 "e" 0]⟩,
    ⟨.rodata, [Item.symAbs 8 "e" 0]⟩] [ext] ==
  [.preemptibleDirect "e", .preemptibleDirect "e"]
#guard kindsCM .pic [⟨.data, [Item.label "g", Item.symPcRel32 "g" 0]⟩]
    [{ name := "g", type := .object, definition := some (.atLabel (.bytes 0)) }] ==
  [.preemptibleDirect "g"]
-- Narrow references, unless `as` resolves them.
#guard kindsCM .nonPic [⟨.data, [Item.label "d", word 2 (.label "d"),
    word 2 (.sub (.label "d") .before_current_instruction)]⟩, ⟨.rodata, [word 1 (.sub (.label "d")
    .before_current_instruction)]⟩] [loc] ==
  [.narrowReference "d", .narrowReference "d"]
-- Absolute references in `pie`: only 64-bit words in writable, non-TLS data.
#guard kindsCM .pie [⟨.text, [movAbs "d"]⟩, ⟨.data, [Item.label "d", Item.symAbs 8 "d" 0,
    Item.symAbs 4 "d" 0]⟩, ⟨.tdata, [Item.symAbs 8 "d" 0]⟩] [loc] ==
  [.absoluteInPic "d", .absoluteInPic "d", .absoluteInPic "d"]
#guard kindsCM .nonPic [⟨.text, [movAbs "d"]⟩, ⟨.data, [Item.label "d", Item.symAbs 4 "d" 0]⟩,
    ⟨.rodata, [Item.symAbs 8 "d" 0]⟩] [loc] == []
-- TLS models.
def tpoffLea (l : String) : Item :=
  ins (.lea (.low .rax .W64) (Emit.regAt .rax (.sym .tpoff l)))
def ieAdd (l : String) : Item :=
  ins (.add (.reg (.low .rax .W64)) (.regOrMem (.mem (Emit.ripRel (.sym .gottpoff l)))))
def ieMov (l : String) : Item :=
  ins (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (Emit.ripRel (.sym .gottpoff l)))))
#guard kindsCM .pie [⟨.text, [tpoffLea "t", tpoffLea "u", ieMov "t"]⟩, ⟨.tdata, [Item.label "u"]⟩]
    [tlsE, tlsL] == [.tlsModel "t" "tpoff"]
#guard kindsCM .pic [⟨.text, [tpoffLea "u", ieMov "t"]⟩, ⟨.tdata, [Item.label "u"]⟩] [tlsE, tlsL] ==
  [.tlsModel "u" "tpoff", .tlsModel "t" "gottpoff"]
#guard kindsCM .pic [⟨.text, [ieMov "t"]⟩] [tlsE] (iePic := true) == []
-- The dynamic sequences, exactly.
def tlsGetAddr : Symbol := { name := "__tls_get_addr", type := .function }
#guard kindsCM .pic [⟨.text, Emit.items (CodeModel.tlsAddr CodeModel.pic true "t" .rax) ++
    Emit.items (CodeModel.tlsAddr CodeModel.pic false "u" .rax)⟩, ⟨.tdata, [Item.label "u"]⟩]
    [tlsE, tlsL, tlsGetAddr] == []
#guard kindsCM .pic [⟨.text, (Emit.items (CodeModel.tlsAddr CodeModel.pic true "t" .rax)).drop 1 ++
    [Item.kraken (Emit.tlsArg .tlsld "u")]⟩, ⟨.tdata, [Item.label "u"]⟩]
    [tlsE, tlsL, tlsGetAddr] == [.tlsSequence "t", .tlsSequence "u"]
#guard kindsCM .pic [⟨.data, [Item.symModified 4 .tlsgd "t" 0]⟩] [tlsE] == [.tlsSequence "t"]

-- `@tlsld`/`@dtpoff` only for non-preemptible symbols: local-dynamic finds this module's copy.
#guard kindsCM .pic [⟨.text, Emit.items (CodeModel.tlsAddr CodeModel.pic false "t" .rax)⟩]
    [tlsE, tlsGetAddr] == [.tlsModel "t" "tlsld", .tlsModel "t" "dtpoff"]
-- `@gottpoff` only in the relaxable `movq` form: `ld` may turn `addq` into a `lea`, which does
-- not set the flags.
#guard kindsCM .pie [⟨.text, [gottpoffLea "t", ieAdd "t",
    ins (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (Emit.ripRel (.sym .gottpoff "t")))))]⟩]
    [tlsE] == [.gottpoffForm "t", .gottpoffForm "t"]
-- `@PLT` only on direct `call`/`jmp`.
def fnE : Symbol := { name := "f", type := .function }
#guard kindsCM .pie [⟨.text, [ins (.lea (.low .rax .W64) (Emit.ripRel (.sym .plt "f"))),
    Item.kraken (Emit.callq (.sym .plt "f")),
    ins (.jmp (.rel (.sub (.sym .plt "f") .after_current_instruction)) false)]⟩] [fnE] ==
  [.pltOutsideBranch "f"]
-- Undefined weak symbols may be 0: only through the GOT (or an absolute word in writable data).
def weakH : Symbol := { name := "w", binding := .weak, visibility := .hidden, type := .object }
#guard kindsCM .pie [⟨.text, [leaRip "w", movAbs "w"] ++ Emit.items (CodeModel.dataAddr CodeModel.pie true "w" .rax)⟩,
    ⟨.data, [Item.symAbs 8 "w" 0]⟩] [weakH] == [.nullableDirect "w", .nullableDirect "w"]
#guard kindsCM .nonPic [⟨.text, [movAbs "w"]⟩] [weakH] == [.nullableDirect "w"]
-- A label difference whose minuend is preemptible, even when the subtrahend labels the word
-- itself (which `as` turns into a PC-relative reference resolved locally).
def globD : Symbol := { name := "g", type := .object, definition := some (.atLabel (.bytes 8)) }
#guard kindsCM .pic [⟨.data, [Item.label "g", Item.int 8 0, Item.label ".Lt",
    word 4 (.sub (.label "g") (.label ".Lt"))]⟩] [globD] == [.preemptibleDirect "g"]
#guard kindsCM .pie [⟨.data, [Item.label "g", Item.int 8 0, Item.label ".Lt",
    word 4 (.sub (.label "g") (.label ".Lt"))]⟩] [globD] == []
-- `as` resolves a narrow branch to a local label of its section, but not to a global symbol.
def fnG : Symbol := fnSym "g"
#guard kindsCM .pie [⟨.text, fn "g" [jrcxz "g", jrcxz ".Lend_g", ret]⟩] [fnG] ==
  [.narrowReference "g"]
-- The emitted relocations: the encoder's `R_X86_64_PC8` for the `jrcxz`, and the 32-bit absolute
-- kinds only in `nonPic`.
#guard kindsRel .pie [⟨.text, fn "g" [jrcxz "g", jrcxz ".Lend_g", ret]⟩] [fnG] ==
  [.relocKind "g" Encode.RelocKind.pc8.elfName]
#guard kindsRel .pie [⟨.text, [movAbs "d"]⟩, ⟨.data, [Item.label "d", Item.int 8 0]⟩] [loc] ==
  [.relocKind "d" Encode.RelocKind.abs32s.elfName]
#guard kindsRel .nonPic [⟨.text, [movAbs "d"]⟩, ⟨.data, [Item.label "d", Item.int 8 0]⟩] [loc] == []
#guard kindsRel .pic [⟨.text, [leaRip "e", Item.kraken (Emit.callq (.sym .plt "f"))]⟩] [ext, fnE] ==
  [.relocKind "e" Encode.RelocKind.pc32.elfName]

-- `(%eip)` truncates the address to 32 bits: only under `nonPic`.
def eipLoad (l : String) : Item :=
  .instr (.regular .W32 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (Emit.ripRel (.label l)))))
    false)
#guard kindsCM .pie [⟨.text, [eipLoad "d"]⟩, ⟨.data, [Item.label "d", Item.int 8 0]⟩] [loc] ==
  [.eipReference "d"]
#guard kindsCM .nonPic [⟨.text, [eipLoad "d"]⟩, ⟨.data, [Item.label "d", Item.int 8 0]⟩] [loc] == []
-- Initial-exec needs a static TLS allocation: not for an undefined weak TLS symbol.
def tlsW : Symbol := { name := "tw", binding := .weak, visibility := .hidden, type := .tlsObject }
#guard kindsCM .pic [⟨.text, [ieMov "tw"]⟩] [tlsW] (iePic := true) == [.tlsModel "tw" "gottpoff"]
#guard kindsCM .pie [⟨.text, [ieMov "tw"]⟩] [tlsW] == [.tlsModel "tw" "gottpoff"]
-- A weak definition may be replaced at static link time: no folded `w - .` or `w - .Lx`.
def weakD : Symbol :=
  { name := "w", binding := .weak, visibility := .hidden, type := .object,
    definition := some (.atLabel (.bytes 8)) }
#guard kindsCM .pie [⟨.data, [Item.label "w", Item.int 8 0, Item.label ".Lt",
    Item.symPcRel32 "w" 0, word 4 (.sub (.label "w") (.label ".Lt"))]⟩] [weakD] ==
  [.replaceableFolded "w", .replaceableFolded "w"]
#guard kindsCM .pie [⟨.data, [Item.label "w", Item.label ".Lw", Item.int 8 0,
    Item.symPcRel32 ".Lw" 0]⟩, ⟨.text, [leaRip "w"]⟩] [weakD] == []
-- `@dtpoff` in executable code: `ld` rewrites it to the offset from the thread pointer.
def dtpoffImm (l : String) : Item := ins (.mov (.reg (.low .rax .W64)) (.imm (.sym .dtpoff l)))
#guard kindsCM .pie [⟨.text, [dtpoffImm "u"]⟩, ⟨.tdata, [Item.label "u"]⟩] [tlsL] ==
  [.tlsModel "u" "dtpoff"]
#guard kindsCM .pic [⟨.text, [dtpoffImm "u"]⟩, ⟨.tdata, [Item.label "u"]⟩] [tlsL] == []
-- `@PLT` branches without addend: `f@PLT+1` would jump into the stub.
#guard kindsCM .pic [⟨.text, [ins (.jmp (.rel (.sub (.add (.sym .plt "f") (.int64 1))
    .after_current_instruction)) false)]⟩] [fnE] == [.pltAddend "f"]
-- An instruction with a symbolic operand the encoder does not encode: its relocations are unknown.
def vload : Instr := .avx .W64 .W256 (.vmovups (.avx (.ymm .mm0)) (.mem (Emit.ripRel (.label "d"))))
#guard kindsRel .pie [⟨.text, [.instr vload]⟩, ⟨.data, [Item.label "d", Item.int 8 0]⟩] [loc] ==
  [.unencodedReference "d"]

/-! ## Relocation kinds agree with the encoder -/

/-- The kinds of `i`'s fixups, and the kinds `Ref.kind?` predicts for its references (references
`as` would resolve itself are not in these samples). -/
def agree (i : Instr) : Bool :=
  match Encode.encode i with
  | .ok f =>
    let predicted := (X86.instrRefList i).filterMap Ref.kind?
    predicted.length == f.fixups.length &&
      (predicted.zip f.fixups).all fun (k, x) => RelocKind.sameRange k x.kind
  | .error _ => false

def r64 (r : Reg64) : Reg .W64 := .low r .W64
def mem (a : AddrExpr) : Operand .W64 := .regOrMem (.mem a)

def agreeSamples : List Instr :=
  let i (op : Operation .W64) : Instr := .regular .W64 .W64 op false
  [i (.mov (.reg (r64 .rax)) (.imm (.label "d"))),
   i (.mov (.reg (r64 .rax)) (mem (Emit.absAt (.label "d")))),
   i (.mov (.reg (r64 .rax)) (mem (Emit.regAt .rbx (.label "d")))),
   .regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.imm (.label "d"))) false,
   .regular .W32 .W64 (.mov (.reg (r64 .rax)) (mem (Emit.regAt .rbx (.label "d")))) false,
   i (.lea (r64 .rax) (Emit.ripRel (.label "d"))),
   i (.mov (.reg (r64 .rax)) (mem (Emit.ripRel (.sym .got "e")))),
   i (.call (.rel (.sub (.sym .plt "f") .after_current_instruction)) false),
   i (.call (.mem (Emit.ripRel (.sym .got "f"))) false),
   i (.call (.rel (.sub (.label "f") .after_current_instruction)) false),
   i (.jmp (.rel (.sub (.sym .plt "f") .after_current_instruction)) false),
   i (.lea (r64 .rax) (Emit.regAt .rax (.sym .tpoff "t"))),
   i (.add (.reg (r64 .rax)) (mem (Emit.ripRel (.sym .gottpoff "t")))),
   i (.lea (r64 .rdi) (Emit.ripRel (.sym .tlsgd "t"))),
   i (.lea (r64 .rdi) (Emit.ripRel (.sym .tlsld "t"))),
   i (.lea (r64 .rax) (Emit.regAt .rax (.sym .dtpoff "t"))),
   i (.mov (.reg (r64 .rax)) (.imm (.sym .tpoff "t"))),
   -- A `lea` into a 16- or 32-bit register: `as` emits `R_X86_64_32`, not `_32S`.
   .regular .W64 .W32 (.lea (.low .rax .W32) (Emit.absAt (.label "d"))) false,
   .regular .W64 .W16 (.lea (.low .rax .W16) (Emit.regAt .rbx (.label "d"))) false]

#guard agreeSamples.all agree

/-! ## Review round 3: rules found by black-box probes of GNU `as` and `ld` -/

-- A default-visible common symbol may be bound to a shared library's definition (by a copy
-- relocation, which fails for a protected one): indirect under every code model. A hidden or
-- local common one is not.
def comm (n : String) (v : Visibility := .default) (b : Binding := .global) : Symbol :=
  { name := n, binding := b, visibility := v, type := .object, definition := some (.common 8 8) }
#guard [CodeModel.nonPic, .pie, .pic].all fun cm =>
  [comm "c", comm "h" .hidden, comm "l" .default .«local»].map
    (fun s => CodeModel.indirectName cm [s] s.name) == [true, false, false]
#guard kindsCM .pie [⟨.text, [leaRip "c"]⟩] [comm "c"] == [.preemptibleDirect "c"]
-- Under `nonPic` a direct reference to it is a copy relocation (or the executable's own
-- allocation), which the checker relies on only with `assumeCopy`.
#guard kindsCM .nonPic [⟨.text, [movAbs "c"]⟩] [comm "c"] (copy := true) == []
#guard kindsCM .nonPic [⟨.text, [movAbs "c"]⟩] [comm "c"] == [.preemptibleDirect "c"]
#guard kindsCM .pie [⟨.text, Emit.items (CodeModel.dataAddr CodeModel.pie true "c" .rax)⟩] [comm "c"] == []

-- Local-dynamic only in shared libraries: in an executable `ld` relaxes the `@tlsld` call but
-- leaves `@dtpoff` data words module-relative.
def ldPair (l : String) : List Item :=
  [Item.kraken (Emit.tlsArg .tlsld l), Item.kraken Emit.tlsCall]
#guard [CodeModel.nonPic, .pie].all fun cm =>
  kindsCM cm [⟨.text, ldPair "u"⟩, ⟨.rodata, [Item.symModified 4 .dtpoff "u" 0]⟩,
    ⟨.tdata, [Item.label "u"]⟩] [tlsL, tlsGetAddr] == [.tlsModel "u" "tlsld"]
#guard kindsCM .pic [⟨.text, ldPair "u"⟩, ⟨.rodata, [Item.symModified 4 .dtpoff "u" 0]⟩,
    ⟨.tdata, [Item.label "u"]⟩] [tlsL, tlsGetAddr] == []

-- `@dtpoff` data words only in non-executable sections (`ld` rewrites them in code).
#guard [CodeModel.nonPic, .pie, .pic].all fun cm =>
  kindsCM cm [⟨.text, [Item.symModified 4 .dtpoff "u" 0, Item.symModified 8 .dtpoff "u" 0]⟩,
    ⟨.data, [Item.symModified 4 .dtpoff "u" 0, Item.symModified 8 .dtpoff "u" 0]⟩,
    ⟨.tdata, [Item.label "u"]⟩] [tlsL] == [.tlsModel "u" "dtpoff", .tlsModel "u" "dtpoff"]

-- General-dynamic needs a TLS module and offset: not for an undefined weak symbol, hidden or
-- not (so the emitted sequence for one is rejected).
def tlsWD : Symbol := { name := "tw", binding := .weak, type := .tlsObject }
#guard [tlsW, tlsWD].all fun w =>
  kindsCM .pic [⟨.text, Emit.items (CodeModel.tlsAddr CodeModel.pic true "tw" .rax)⟩] [w, tlsGetAddr] ==
    [.tlsModel "tw" "tlsgd"]

-- Initial-exec is emitted as `movq s@gottpoff(%rip), %r; addq %fs:0, %r`, which the checker
-- accepts; `addq s@gottpoff(%rip), %r` is rejected above.
#guard [CodeModel.nonPic, .pie].all fun cm =>
  kindsCM cm [⟨.text, Emit.items (CodeModel.tlsAddr cm true "t" .rcx)⟩] [tlsE] == []

-- Dynamic relocations only in allocated sections.
def noAlloc : SectionName := .custom ".lx_noalloc" { alloc := false, write := true }
#guard kindsCM .pic [⟨noAlloc, [Item.symAbs 8 "e" 0]⟩] [ext] == [.preemptibleDirect "e"]
#guard kindsCM .pie [⟨noAlloc, [Item.symAbs 8 "d" 0]⟩, ⟨.data, [Item.label "d"]⟩] [loc] ==
  [.absoluteInPic "d"]
#guard kindsCM .pic [⟨.data, [Item.symAbs 8 "e" 0]⟩] [ext] == []

-- Folded label differences: both operands. `.Lobj - w` for a weak `w` is folded against `w`'s
-- input definition, and `.Lt - g` for a preemptible `g` against the local one.
#guard kindsCM .pie [⟨.data, [Item.label ".Lobj", Item.int 8 0, Item.label "w", Item.int 8 0,
    word 8 (.sub (.label ".Lobj") (.label "w"))]⟩] [weakD] == [.replaceableFolded "w"]
#guard kindsCM .pic [⟨.data, [Item.label "g", Item.int 8 0, Item.label ".Lt",
    word 4 (.sub (.label ".Lt") (.label "g"))]⟩] [globD] == [.preemptibleDirect "g"]
-- A local alias names the original storage.
#guard kindsCM .pie [⟨.data, [Item.label ".Lobj", Item.int 8 0, Item.label "w", Item.label ".Lw",
    Item.int 8 0, word 8 (.sub (.label ".Lobj") (.label ".Lw"))]⟩] [weakD] == []

-- Folded references into mergeable sections: `ld` may merge entries (suffix-merging "bc" into
-- "abc"), so a difference folded by `as` need not hold.
def strs : Section :=
  ⟨.rodataStr, [Item.label ".La", Item.bytes ⟨#[0x61, 0x62, 0x63, 0]⟩, Item.label ".Lb",
    Item.bytes ⟨#[0x62, 0x63, 0]⟩]⟩
#guard kindsCM .pie [strs, ⟨.data, [word 8 (.sub (.label ".La") (.label ".Lb"))]⟩] [] ==
  [.mergeFolded ".La"]
#guard kindsCM .pie [strs, ⟨.text, [ins (.mov (.reg (.low .rax .W64))
    (.imm (.sub (.label ".Lb") (.label ".La"))))]⟩] [] == [.mergeFolded ".Lb"]
-- Relocated references into them are fine.
#guard kindsCM .pie [strs, ⟨.text, [leaRip ".Lb"]⟩] [] == []

-- A narrow branch `as` resolves must be in range: `as` accepts `jrcxz` over 127 bytes, not 128.
def fill (n : Nat) : Item := nops n
#guard kindsCM .pie [⟨.text, [jrcxz ".Lf", fill 127, Item.label ".Lf", ret]⟩] [] == []
#guard kindsCM .pie [⟨.text, [jrcxz ".Lf", fill 128, Item.label ".Lf", ret]⟩] [] ==
  [.narrowReference ".Lf"]
#guard kindsCM .pie [⟨.text, [jrcxz ".Lf", Item.zero 100, Item.align 5 .explicit, Item.label ".Lf", ret]⟩] [] ==
  [.narrowReference ".Lf"]
-- Backward: the bound counts the `jrcxz` itself at its own length (`E3 rel8`, 2 bytes; `jecxz`
-- `67 E3 rel8`, 3), so a `jrcxz` 126 bytes after its label (displacement -128) passes and one
-- 127 bytes after does not; other instructions in between count `maxInstrSize` (15).
#guard kindsCM .pie [⟨.text, [Item.label ".Lb", fill 126, jrcxz ".Lb"]⟩] [] == []
#guard kindsCM .pie [⟨.text, [Item.label ".Lb", fill 127, jrcxz ".Lb"]⟩] [] == [.narrowReference ".Lb"]
-- `jecxz` (32-bit address size) is 3 bytes: 125 bytes back is -128, 126 is out of range.
def jecxz (l : String) : Item := .instr (.regular .W32 .W64 (.jrcxz l) false)
#guard kindsCM .pie [⟨.text, [Item.label ".Lb", fill 125, jecxz ".Lb"]⟩] [] == []
#guard kindsCM .pie [⟨.text, [Item.label ".Lb", fill 126, jecxz ".Lb"]⟩] [] == [.narrowReference ".Lb"]
-- A `jrcxz`/`jecxz` in between counts its own length too: over 124 bytes and a `jecxz` is 127.
#guard kindsCM .pie [⟨.text, [jrcxz ".Lt", Item.zero 124, jecxz ".Lt", Item.label ".Lt", ret]⟩] [] ==
  []
-- The label in another fragment of the section: the distance is unknown.
#guard kindsCM .pie [⟨.text, [jrcxz ".Lf"]⟩, ⟨.data, []⟩, ⟨.text, [Item.label ".Lf", ret]⟩] [] ==
  [.narrowReference ".Lf"]

-- No `@PLT` to an undefined weak function: `ld` resolves `call w@PLT` to the image base for a
-- hidden one. Calls to indirect names go through the GOT, which holds 0 for an absent one.
def weakF (v : Visibility) : Symbol := { name := "wf", binding := .weak, visibility := v, type := .function }
#guard [Visibility.hidden, .default].all fun v =>
  kindsCM .pie [⟨.text, [Item.kraken (Emit.callq (.sym .plt "wf"))]⟩] [weakF v] ==
    [.nullableDirect "wf"] &&
  kindsCM .pie [⟨.text, Emit.items (CodeModel.call CodeModel.pie true "wf")⟩] [weakF v] == []
-- A PC-relative word `as` folds within a mergeable section.
#guard kindsCM .pie [⟨.rodataCst8, [Item.label ".Lc", Item.int 8 0, Item.symPcRel32 ".Lc" 0]⟩] [] ==
  [.mergeFolded ".Lc"]

/-! ## Review round 4 -/

-- The short-branch check is linear: 16000 adjacent branch/label pairs (the link oracle also
-- times the compiled checker).
#guard ((branchPairs 16000).checkCodeModel .pie).isEmpty

-- An alignment beyond `maxLog2Align` is an unbounded span: the branch over it is rejected (and
-- `2 ^ k` is never computed).
#guard kindsCM .pie [⟨.text, [jrcxz ".Lf", Item.align 1000000000000 .explicit, Item.label ".Lf", ret]⟩] [] ==
  [.narrowReference ".Lf"]
#guard kindsCM .pie [⟨.text, [Item.align 1000000000000 .explicit, jrcxz ".Lf", Item.label ".Lf", ret]⟩] [] ==
  [.narrowReference ".Lf"]

-- A folded label difference in an instruction field must fit it: `as` accepts
-- `shlq $.Lb-.La, %rax` with the labels 255 bytes apart and rejects it at 256, with the labels
-- before or after the instruction. In the 8-bit immediates of shifts and `bt` (`Ctx.imm8`) it
-- also rejects a negative difference it knows while parsing (labels before the instruction:
-- "operand type mismatch"), so the checker requires a provably non-negative one there, in
-- either order (an over-rejection when the labels follow).
def shlDiff (a b : String) : Item :=
  ins (.shl (.reg (.low .rax .W64)) (.imm8 (.sub (.label a) (.label b))))
def apart (n : Nat) : Section := ⟨.data, [Item.label ".La", Item.zero n, Item.label ".Lb"]⟩
def shlProg (a b : String) (n : Nat) (labelsFirst : Bool) : List Section :=
  if labelsFirst then [apart n, ⟨.text, [shlDiff a b]⟩] else [⟨.text, [shlDiff a b]⟩, apart n]
#guard [true, false].all fun first =>
  kindsCM .pie (shlProg ".Lb" ".La" 255 first) [] == [] &&
  kindsCM .pie (shlProg ".Lb" ".La" 256 first) [] == [.foldedOutOfRange ".Lb" ".La"] &&
  kindsCM .pie (shlProg ".La" ".Lb" 1 first) [] == [.foldedOutOfRange ".La" ".Lb"] &&
  kindsCM .pie (shlProg ".La" ".Lb" 128 first) [] == [.foldedOutOfRange ".La" ".Lb"] &&
  -- Adjacent labels: the difference is provably zero in either order (`as` emits `$0`).
  kindsCM .pie (shlProg ".La" ".Lb" 0 first) [] == [] &&
  kindsCM .pie (shlProg ".Lb" ".La" 0 first) [] == []
-- In other narrow immediates a negative difference is fine (`movb $.La-.Lb, %al` assembles in
-- both orders), within the signed range.
def movbDiff (a b : String) : Item :=
  .instr (.regular .W64 .W8 (.mov (.reg (.low .rax .W8)) (.imm (.sub (.label a) (.label b)))) false)
#guard kindsCM .pie [apart 128, ⟨.text, [movbDiff ".La" ".Lb"]⟩] [] == []
#guard kindsCM .pie [apart 129, ⟨.text, [movbDiff ".La" ".Lb"]⟩] [] ==
  [.foldedOutOfRange ".La" ".Lb"]
-- Labels in different fragments of a section: bounded by the section's size, with unknown sign
-- (so rejected in an `imm8`).
#guard kindsCM .pie [⟨.text, [movbDiff ".Lb" ".La"]⟩, ⟨.data, [Item.label ".La", Item.zero 60]⟩,
    ⟨.text, []⟩, ⟨.data, [Item.label ".Lb"]⟩] [] == []
#guard kindsCM .pie [⟨.text, [movbDiff ".Lb" ".La"]⟩, ⟨.data, [Item.label ".La", Item.zero 100]⟩,
    ⟨.text, []⟩, ⟨.data, [Item.label ".Lb", Item.zero 100]⟩] [] == [.foldedOutOfRange ".Lb" ".La"]
#guard kindsCM .pie [⟨.text, [shlDiff ".Lb" ".La"]⟩, ⟨.data, [Item.label ".La", Item.zero 60]⟩,
    ⟨.text, []⟩, ⟨.data, [Item.label ".Lb"]⟩] [] == [.foldedOutOfRange ".Lb" ".La"]
-- 32-bit fields hold any small-model difference.
#guard kindsCM .pie [⟨.text, [ins (.mov (.reg (.low .rax .W64)) (.imm (.sub (.label ".Lb")
    (.label ".La"))))]⟩, apart 100000] [] == []
-- Adjacent labels in different fragments of a section: over-rejected in an `imm8` (the zero span
-- is only established within a fragment).
#guard kindsCM .pie [⟨.data, [Item.label ".La"]⟩, ⟨.data, [Item.label ".Lb"]⟩,
    ⟨.text, [shlDiff ".La" ".Lb"]⟩] [] == [.foldedOutOfRange ".La" ".Lb"]

/-! ## Copy relocations (issue #39)

Without `assumeCopy` (the default, `Target.assumeCopyRelocs`), every direct reference to a
preemptible symbol is refused, as before issue #39 (`noCopy` below). With it, under `nonPic`,
direct references to copyable symbols (`Symbol.copyable`: preemptible data
objects, undefined or common, not weak) resolve to the executable's copy when the program also
refers to the symbol from a read-only section and never through a branch or `@PLT`, so both
checkers accept them; under `pie` and `pic`, and for functions, untyped, weak and thread-local
symbols, they are still `preemptibleDirect` (or `nullableDirect`). The link oracle checks the
same cases against GNU `ld` (`LinkSample.copyCases`). -/

def kindsCC (secs : List Section) (syms : List Symbol) : List ErrorKind :=
  kindsCM .nonPic secs syms (copy := true)
def kindsRC (secs : List Section) (syms : List Symbol) : List ErrorKind :=
  kindsRel .nonPic secs syms (copy := true)
def extFn : Symbol := { name := "f", type := .function }
def extNo : Symbol := { name := "n" }
def extW : Symbol := { name := "w", binding := .weak, type := .object }
def extH : Symbol := { name := "h", visibility := .hidden, type := .object }
def ripAt (l : String) : AddrExpr := Emit.ripRel (.label l)
def absAt (l : String) : AddrExpr := Emit.absAt (.label l)
def movLoad (a : AddrExpr) : Item := ins (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem a)))
def movStore (a : AddrExpr) : Item := ins (.mov (.mem a) (.reg (.low .rax .W64)))
def movl32 (l : String) : Item :=
  .instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.imm (.label l))) false)

def pc64 (l : String) : Item := word 8 (.sub (.label l) .before_current_instruction)

/-- Every direct form of a reference to `l` the copy rule accepts: `leaq l(%rip)`, `movq $l`,
`movl $l`, loads and stores `l(%rip)` and `l`, with an addend; data words `.quad l`, `.long l`,
`.long l - .` in read-only data, `.quad l`, `.long l - .`, `.quad l - .` in writable data, and
`.quad l`, `.long l` in a non-allocated section. -/
def directForms (l : String) : List Section :=
  [⟨.text, [leaRip l, movAbs l, movl32 l, movLoad (ripAt l), movLoad (absAt l),
     movStore (ripAt l), movStore (absAt l),
     ins (.lea (.low .rax .W64) (Emit.ripRel (.add (.label l) (.int64 8))))]⟩,
   ⟨.data, [Item.symAbs 8 l 0, Item.symPcRel32 l 0, pc64 l]⟩,
   ⟨.rodata, [Item.symAbs 8 l 0, Item.symAbs 4 l 8, Item.symPcRel32 l 4]⟩,
   ⟨noAlloc, [Item.symAbs 8 l 0, Item.symAbs 4 l 0]⟩]

#guard [ext, comm "c", extFn, extNo, extW, extH, tlsE, loc, comm "h" .hidden].map
    (Symbol.copyable .nonPic) == [true, true, false, false, false, false, false, false, false]
#guard [CodeModel.pie, .pic].all fun cm => [ext, comm "c"].all fun s => !s.copyable cm
#guard CodeModel.copyName .nonPic [ext, extFn] "e" && !CodeModel.copyName .nonPic [ext, extFn] "f" &&
  !CodeModel.copyName .nonPic [ext] ".Lx"
-- `nonPic`: every direct form, through the reference rules and the emitted relocations.
#guard [ext, comm "c"].all fun s =>
  kindsCC (directForms s.name) [s] == [] && kindsRC (directForms s.name) [s] == []
-- `pie` and `pic`: the same references are rejected, but for the `.quad` in writable data (a
-- symbolic dynamic relocation).
#guard [CodeModel.pie, .pic].all fun cm => [ext, comm "c"].all fun s =>
  let k := kindsCM cm (directForms s.name) [s]
  k.length == 15 && k.all (· == .preemptibleDirect s.name)
#guard (kindsRel .pie (directForms "e") [ext]).length == 13
-- Not copyable under `nonPic`: functions (they would need a canonical PLT entry), untyped and
-- thread-local symbols, and undefined weak ones (which may be absent).
#guard kindsCC [⟨.text, [leaRip "f", movAbs "f"]⟩] [extFn] ==
  [.preemptibleDirect "f", .preemptibleDirect "f"]
#guard kindsCC [⟨.text, [leaRip "n"]⟩, ⟨.data, [Item.symPcRel32 "n" 0]⟩] [extNo] ==
  [.preemptibleDirect "n", .preemptibleDirect "n"]
#guard kindsCC [⟨.text, [leaRip "w", movAbs "w"]⟩] [extW] ==
  [.nullableDirect "w", .nullableDirect "w"]
#guard kindsCC [⟨.text, [leaRip "t"]⟩] [tlsE] == [.preemptibleDirect "t"]
#guard kindsRC [⟨.text, [leaRip "f"]⟩] [extFn] == [.relocKind "f" "R_X86_64_PC32"]
-- The other rules still apply to copyable symbols: no narrow fields, and no label differences.
#guard kindsCC [⟨.text, [leaRip "e"]⟩, ⟨.data, [word 2 (.label "e")]⟩] [ext] ==
  [.narrowReference "e"]
#guard kindsCC [⟨.data, [Item.label ".Lt", word 4 (.sub (.label "e") (.label ".Lt"))]⟩]
    [ext] == [.preemptibleDirect "e"]
-- The GOT and dynamic-relocation forms stay allowed.
#guard kindsCC [⟨.text, Emit.items (CodeModel.dataLoad .nonPic true "e" .rax)⟩,
    ⟨.data, [Item.symAbs 8 "e" 0]⟩] [ext] == []

-- What forces the copy (`Check.forcesCopy`): a reference from a read-only section. From
-- writable data alone `ld` keeps dynamic relocations (only the `.quad` is then accepted, as a
-- dynamic relocation); a non-allocated section alone does not link.
def dataOnly (sec : SectionName) (it : Item) : List ErrorKind := kindsCC [⟨sec, [it]⟩] [ext]
#guard dataOnly .data (Item.symAbs 4 "e" 0) == [.preemptibleDirect "e"]
#guard dataOnly .data (Item.symPcRel32 "e" 0) == [.preemptibleDirect "e"]
#guard dataOnly .data (pc64 "e") == [.preemptibleDirect "e"]
#guard dataOnly .data (Item.symAbs 8 "e" 0) == []
#guard dataOnly noAlloc (Item.symAbs 8 "e" 0) == [.preemptibleDirect "e"]
#guard dataOnly noAlloc (Item.symAbs 4 "e" 0) == [.preemptibleDirect "e"]
#guard dataOnly (.custom ".lx_noalloc_ro" { alloc := false }) (Item.symAbs 8 "e" 0) ==
  [.preemptibleDirect "e"]
#guard [Item.symAbs 4 "e" 0, Item.symPcRel32 "e" 0, Item.symAbs 8 "e" 0, pc64 "e"].all fun it =>
  dataOnly .rodata it == [] && dataOnly .text it == []
-- With the copy forced, a `.long` (`R_X86_64_32`) in writable data is still refused (`ld`:
-- "can not be used when making a PDE object"), and TLS sections are excluded.
#guard kindsCC [⟨.text, [leaRip "e"]⟩, ⟨.data, [Item.symAbs 4 "e" 0]⟩] [ext] ==
  [.preemptibleDirect "e"]
#guard kindsCC [⟨.text, [leaRip "e"]⟩, ⟨.tdata, [Item.symAbs 8 "e" 0]⟩] [ext] ==
  [.preemptibleDirect "e"]
-- Branches: `call e` is a PLT reference (`as` emits `R_X86_64_PLT32`), and with any branch or
-- `@PLT` reference to `e` `ld` makes a canonical PLT entry instead of a copy, which the direct
-- references would reach: they are refused.
def callTo (t : ConstExpr) : Item := ins (.call (.rel (.sub t .after_current_instruction)) false)
#guard kindsCC [⟨.text, [callTo (.label "e")]⟩] [ext] == [.preemptibleDirect "e"]
#guard kindsCC [⟨.text, [leaRip "e", callTo (.sym .plt "e")]⟩] [ext] ==
  [.preemptibleDirect "e"]
#guard kindsCC [⟨.text, [callTo (.sym .plt "e")]⟩] [ext] == []
-- A GOT reference does not prevent the copy.
#guard kindsCC [⟨.text, leaRip "e" :: Emit.items (CodeModel.dataAddr .nonPic true "e" .rcx)⟩]
    [ext] == []
-- Without `assumeCopy`: every direct form is refused, by both checkers, as before issue #39
-- (all but the dynamic `.quad` in writable data, as under `pie`).
#guard [ext, comm "c"].all fun s =>
  let k := kindsCM .nonPic (directForms s.name) [s]
  k.length == 15 && k.all (· == .preemptibleDirect s.name)
#guard (kindsRel .nonPic (directForms "e") [ext]).length == 13
#guard kindsCM .nonPic [⟨.text, [leaRip "e"]⟩, ⟨.rodata, [Item.symAbs 8 "e" 0]⟩] [ext] ==
  [.preemptibleDirect "e", .preemptibleDirect "e"]
-- Comments carry no references: they neither force nor cancel a copy.
#guard kindsCC [⟨.text, [Item.comment "c", leaRip "e", Item.comment "d"]⟩,
    ⟨.data, [Item.comment "x", Item.symPcRel32 "e" 0]⟩] [ext] == []
#guard kindsCC [⟨.text, [Item.comment "c"]⟩, ⟨.data, [Item.symPcRel32 "e" 0]⟩] [ext] ==
  [.preemptibleDirect "e"]

/-! ## Canonical PLT entries (issue #56)

Without `assumePlt` (the default, `Target.assumeCanonicalPlt`), every direct reference to an
extern function is refused, as before (`preemptibleDirect`). With it, under `nonPic`, direct
references to functions that may have a canonical PLT entry (`Symbol.canonicalPlt`: preemptible
functions, not weak), branches included, reach that entry when the program also refers to the
function absolutely from a read-only section (`Check.forcesCanonicalPlt`), so both checkers
accept them; a PC-relative `leaq f(%rip)` alone, which leaves `ld` a non-canonical PLT entry,
is still refused. Under `pie` and `pic`, and for data, untyped, weak and thread-local symbols,
the flag changes nothing. The link oracle checks the same cases against GNU `ld`
(`LinkSample.pltCases`). -/

def kindsCP (secs : List Section) (syms : List Symbol) : List ErrorKind :=
  kindsCM .nonPic secs syms (plt := true)
def kindsRP (secs : List Section) (syms : List Symbol) : List ErrorKind :=
  kindsRel .nonPic secs syms (plt := true)
def extFnW : Symbol := { name := "v", binding := .weak, type := .function }
def extFnH : Symbol := { name := "g", visibility := .hidden, type := .function }

/-- `directForms` (which includes the forcing `movq $l`) and a direct call `call l`. -/
def fnForms (l : String) : List Section :=
  match directForms l with
  | ⟨n, items⟩ :: rest => ⟨n, items ++ [callTo (.label l)]⟩ :: rest
  | [] => []

#guard [extFn, ext, extNo, extFnW, extFnH, tlsE, comm "c", loc, fnSym "k"].map
    (Symbol.canonicalPlt .nonPic) == [true, false, false, false, false, false, false, false, false]
#guard [CodeModel.pie, .pic].all fun cm => !extFn.canonicalPlt cm
#guard CodeModel.canonicalPltName .nonPic [ext, extFn] "f" &&
  !CodeModel.canonicalPltName .nonPic [ext, extFn] "e" &&
  !CodeModel.canonicalPltName .nonPic [extFn] ".Lx"
-- `nonPic`: every direct form and a direct call, through the reference rules and the emitted
-- relocations.
#guard kindsCP (fnForms "f") [extFn] == [] && kindsRP (fnForms "f") [extFn] == []
-- `pie` and `pic`: refused as without the flag, but for the `.quad` in writable data.
#guard [CodeModel.pie, .pic].all fun cm =>
  let k := kindsCM cm (fnForms "f") [extFn] (plt := true)
  k.length == 16 && k.all (· == .preemptibleDirect "f")
#guard (kindsRel .pie (fnForms "f") [extFn] (plt := true)).length == 14
-- Without the flag, and with `assumeCopy` alone, every direct form is refused, by both checkers.
#guard [false, true].all fun copy =>
  let k := kindsCM .nonPic (fnForms "f") [extFn] (copy := copy)
  k.length == 16 && k.all (· == .preemptibleDirect "f")
#guard (kindsRel .nonPic (fnForms "f") [extFn]).length == 14
-- What gives the canonical entry (`Check.forcesCanonicalPlt`): an absolute reference without
-- modifier from code or read-only data. Alone, each of these is accepted.
#guard [[⟨.text, [movAbs "f"]⟩], [⟨.text, [movl32 "f"]⟩], [⟨.text, [movLoad (absAt "f")]⟩],
    [⟨.rodata, [Item.symAbs 8 "f" 0]⟩], [⟨.rodata, [Item.symAbs 4 "f" 0]⟩]].all fun secs =>
  kindsCP secs [extFn] == [] && kindsRP secs [extFn] == []
-- PC-relative references do not, in code or data, nor branches, `@PLT` or GOT references:
-- `ld` resolves `leaq f(%rip)` to a PLT entry the shared libraries do not see. The relocation
-- rule alone (`relocErrors`) does not see what forces the entry; the code-model rule refuses it.
#guard kindsCP [⟨.text, [leaRip "f"]⟩] [extFn] == [.preemptibleDirect "f"]
#guard kindsRP [⟨.text, [leaRip "f"]⟩] [extFn] == []
#guard kindsCP [⟨.text, [movLoad (ripAt "f")]⟩] [extFn] == [.preemptibleDirect "f"]
#guard kindsCP [⟨.text, [callTo (.label "f")]⟩] [extFn] == [.preemptibleDirect "f"]
#guard kindsCP [⟨.text, [callTo (.sym .plt "f"), leaRip "f"]⟩] [extFn] == [.preemptibleDirect "f"]
#guard kindsCP [⟨.text, leaRip "f" :: Emit.items (CodeModel.funcAddr .nonPic true "f" .rcx)⟩]
    [extFn] == [.preemptibleDirect "f"]
#guard [Item.symPcRel32 "f" 0, pc64 "f"].all fun it =>
  kindsCP [⟨.rodata, [it]⟩] [extFn] == [.preemptibleDirect "f"] &&
    kindsCP [⟨.data, [it]⟩] [extFn] == [.preemptibleDirect "f"]
-- Writable data alone: only the dynamic `.quad`, as without the flag; a non-allocated section
-- alone does not link.
#guard kindsCP [⟨.data, [Item.symAbs 8 "f" 0]⟩] [extFn] == []
#guard kindsCP [⟨.data, [Item.symAbs 4 "f" 0]⟩] [extFn] == [.preemptibleDirect "f"]
#guard kindsCP [⟨noAlloc, [Item.symAbs 8 "f" 0]⟩] [extFn] == [.preemptibleDirect "f"]
-- With the entry forced: branches and `@PLT` are fine (they reach the entry too), a `.long`
-- (`R_X86_64_32`) in writable data and TLS sections are still refused, and so are narrow fields
-- and label differences.
#guard kindsCP [⟨.text, [movAbs "f", callTo (.label "f"), callTo (.sym .plt "f"), leaRip "f"]⟩]
    [extFn] == []
#guard kindsCP [⟨.text, [movAbs "f"]⟩, ⟨.data, [Item.symAbs 4 "f" 0]⟩] [extFn] ==
  [.preemptibleDirect "f"]
#guard kindsCP [⟨.text, [movAbs "f"]⟩, ⟨.tdata, [Item.symAbs 8 "f" 0]⟩] [extFn] ==
  [.preemptibleDirect "f"]
#guard kindsCP [⟨.text, [movAbs "f"]⟩, ⟨.data, [word 2 (.label "f")]⟩] [extFn] ==
  [.narrowReference "f"]
#guard kindsCP [⟨.text, [movAbs "f"]⟩,
    ⟨.data, [Item.label ".Lt", word 4 (.sub (.label "f") (.label ".Lt"))]⟩] [extFn] ==
  [.preemptibleDirect "f"]
-- Addends: on addresses they are accepted (offsets from the entry, `leaq f+8(%rip)`,
-- `movq $f+8`, which forces the entry too, `.quad f+8`); on a branch to the entry they are not:
-- `call f+1` would reach `f@plt+1` (`pltAddend`, as for `@PLT`).
#guard kindsCP [⟨.text, [ins (.mov (.reg (.low .rax .W64)) (.imm (.add (.label "f") (.int64 8)))),
    ins (.lea (.low .rax .W64) (Emit.ripRel (.add (.label "f") (.int64 8))))]⟩,
    ⟨.data, [Item.symAbs 8 "f" 8]⟩, ⟨.rodata, [Item.symAbs 8 "f" 8]⟩] [extFn] == []
#guard kindsCP [⟨.text, [movAbs "f", callTo (.add (.label "f") (.int64 1))]⟩] [extFn] ==
  [.pltAddend "f"]
#guard kindsCP [⟨.text, [movAbs "f", ins (.jmp (.rel (.sub (.add (.label "f") (.int64 4)) .after_current_instruction)) false)]⟩] [extFn] ==
  [.pltAddend "f"]
-- Without the flag a branch with an addend to an extern function stays `preemptibleDirect`.
#guard kindsCM .nonPic [⟨.text, [callTo (.add (.label "f") (.int64 1))]⟩] [extFn] ==
  [.preemptibleDirect "f"]
-- The printer declares undefined functions' type with `typedImports` (set by `X86Asm.print` for
-- `assumeCanonicalPlt`), so that `as` writes the import `STT_FUNC`, and not otherwise.
def typedProbe : X86Asm.Program := Program.mk [⟨.text, [movAbs "f"]⟩] [extFn] []
#guard ((typedProbe.print { typedImports := true }).splitOn "\t.type f, @function").length == 2
#guard ((typedProbe.print).splitOn ".type f").length == 1
#guard ((typedProbe.print { typedImports := true, declsAtUse := true }).splitOn
    "\t.type f, @function").length == 2
-- Not functions with a canonical entry: data (copied instead, under `assumeCopy`), untyped and
-- thread-local symbols, and undefined weak functions (which may be absent).
#guard kindsCP [⟨.text, [movAbs "e"]⟩] [ext] == [.preemptibleDirect "e"]
#guard kindsCP [⟨.text, [movAbs "n"]⟩] [extNo] == [.preemptibleDirect "n"]
#guard kindsCP [⟨.text, [movAbs "t"]⟩] [tlsE] == [.preemptibleDirect "t"]
#guard kindsCP [⟨.text, [movAbs "v", leaRip "v"]⟩] [extFnW] ==
  [.nullableDirect "v", .nullableDirect "v"]
#guard kindsRP [⟨.text, [movAbs "e"]⟩] [ext] == [.relocKind "e" "R_X86_64_32S"]
-- Both flags: each applies to its own kind of symbol, and a branch to the function does not
-- cancel the copy of the object.
#guard kindsCM .nonPic [⟨.text, [movAbs "f", leaRip "e", callTo (.label "f")]⟩] [ext, extFn]
    (copy := true) (plt := true) == []
#guard kindsCM .nonPic [⟨.text, [movAbs "f", leaRip "e"]⟩] [ext, extFn] (copy := true) ==
  [.preemptibleDirect "f"]

-- The per-reference rule relies only on evidence (`copyForced`, `cpltForced`, which only
-- `Program.checkCodeModel` sets: opted in, and forced), never on eligibility: through
-- `Program.symInfo` (eligibility alone) a lone direct reference stays refused.
def leaRef (l : String) : Ref := { sym := l, mod := none, field := .pcrel 4, inCode := true }
#guard let p : X86Asm.Program := Program.mk [⟨.text, [leaRip "f", leaRip "e"]⟩] [extFn, ext] []
  (p.symInfo .nonPic .text "f").cplt && (p.symInfo .nonPic .text "e").copy &&
    Check.refError? .nonPic false .text (p.symInfo .nonPic .text "f") (leaRef "f") ==
      some (.preemptibleDirect "f") &&
    Check.refError? .nonPic false .text (p.symInfo .nonPic .text "e") (leaRef "e") ==
      some (.preemptibleDirect "e")
-- Addends (issue #79): every relocation in a field of at most 32 bits has its addend (the
-- fixup's) in its kind's range for the range theorem's layout bounds (`Check.layout`: the
-- `nonPic` image `[l, 2 ^ 31 - h)`, `l = 2 ^ 22`, `h = 2 ^ 24`; the `pie`/`pic` distance limit
-- `2 ^ 31 - 2 ^ 24 - 1`; the static TLS size `ld` subtracts
-- (`align_up(p_vaddr + p_memsz, p_align) - p_vaddr`) and the TLS segment's `p_memsz` at most
-- `2 ^ 31 - 2 ^ 22` bytes;
-- `RelocKind.addendRange`, checked by `Program.relocErrors`, so by `checkLink`: `addendRange`),
-- whatever its symbol: `[-l, 2 ^ 31 + h]` for `R_X86_64_32` (`movl $s+A`, `.long s+A`),
-- `[-2 ^ 31 - l, h]` for `R_X86_64_32S` (`movq $s+A`), for the PC-relative kinds
-- `[-(l + h) - 1, l + h]` under `nonPic` (`.long s+A - .`; for `leaq s+A(%rip)` the fixup's
-- addend is `A - 4`) and `[-2 ^ 24 - 1, 2 ^ 24]` on the written addend under `pie` and `pic`,
-- `[-2 ^ 22, 2 ^ 31 - 1]` for `R_X86_64_TPOFF32` and `[-2 ^ 31, 2 ^ 22 - 1]` for `_DTPOFF32`.
-- Each bound, and one past it. A bound on `A` alone does not do: `ld` cannot fit
-- `movq $f+2147483647` (`S + A`). 64-bit fields take any.
def kindsL (cm : CodeModel) (secs : List Section) (syms : List Symbol) (copy := false)
    (plt := false) : List ErrorKind :=
  (Program.checkLink (Program.mk secs syms []) cm false copy plt).map (·.kind)
def movAbsPlus (l : String) (k : Int64) : Item :=
  ins (.mov (.reg (.low .rax .W64)) (.imm (.add (.label l) (.int64 k))))
def movAbs32Plus (l : String) (k : Int64) : Item :=
  .instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.imm (.add (.label l) (.int64 k)))) false)
def leaRipPlus (l : String) (k : Int64) : Item :=
  ins (.lea (.low .rax .W64) (Emit.ripRel (.add (.label l) (.int64 k))))
def tpoffLeaPlus (l : String) (k : Int64) : Item :=
  ins (.lea (.low .rax .W64) (Emit.regAt .rax (.add (.sym .tpoff l) (.int64 k))))
def locData (its : List Item) : Section := ⟨.data, Item.label "d" :: Item.int 8 0 :: its⟩
#guard Check.layout == ⟨4194304, 16777216, 16777216, 4194304, 4194304⟩
#guard Check.layout = ⟨2 ^ 22, 2 ^ 24, 2 ^ 24, 2 ^ 22, 2 ^ 22⟩
/-- `movq $1, l+k(%rip)`: an immediate after the field, so the instruction ends 8 bytes past it
(`itemGap`). -/
def storeRipPlus (l : String) (k : Int64) : Item :=
  ins (.mov (.mem (Emit.ripRel (.add (.label l) (.int64 k)))) (.imm (.int64 1)))
-- The issue's example, a label of the program: `checkCodeModel` alone has no addend rule.
#guard kindsCM .nonPic [⟨.text, [movAbsPlus "d" 2147483648]⟩, locData []] [loc] == []
#guard kindsL .nonPic [⟨.text, [movAbsPlus "d" 2147483648]⟩, locData []] [loc] ==
  [.addendRange "d"]
-- `R_X86_64_32S`.
#guard kindsL .nonPic [⟨.text, [movAbsPlus "d" 16777216, movAbsPlus "d" (-2151677952)]⟩,
    locData []] [loc] == []
#guard kindsL .nonPic [⟨.text, [movAbsPlus "d" 16777217, movAbsPlus "d" (-2151677953)]⟩,
    locData []] [loc] == [.addendRange "d", .addendRange "d"]
-- `R_X86_64_32`: a wider positive range, no negative one beyond `-l`.
#guard kindsL .nonPic [⟨.text, [movAbs32Plus "d" 2164260864, movAbs32Plus "d" (-4194304)]⟩,
    locData [Item.symAbs 4 "d" 2164260864, Item.symAbs 4 "d" (-4194304)]] [loc] == []
#guard kindsL .nonPic [⟨.text, [movAbs32Plus "d" 2164260865, movAbs32Plus "d" (-4194305)]⟩,
    locData [Item.symAbs 4 "d" 2164260865, Item.symAbs 4 "d" (-4194305)]] [loc] ==
  [.addendRange "d", .addendRange "d", .addendRange "d", .addendRange "d"]
-- `R_X86_64_PC32`, in code (`A - 4`, or `A - 8` with an immediate after the field) and data.
-- Under `nonPic` on the fixup's addend; under `pie` and `pic` on the addend as written (the
-- fixup's plus `itemGap`, the instruction's end; 0 for a data word). Same-section words are
-- folded by `as` (no relocation, no bound).
#guard (itemFixups (leaRipPlus "d" 8)).map (fun f => (f.addend, itemGap (leaRipPlus "d" 8) f)) ==
    [(4, 4)] &&
  (itemFixups (storeRipPlus "d" 8)).map (fun f => (f.addend, itemGap (storeRipPlus "d" 8) f)) ==
    [(0, 8)]
#guard kindsL .nonPic [⟨.text, [leaRipPlus "d" 20971524, leaRipPlus "d" (-20971517),
      storeRipPlus "d" 20971528, storeRipPlus "d" (-20971513)]⟩, locData [],
    ⟨.rodata, [Item.symPcRel32 "d" 20971520, Item.symPcRel32 "d" (-20971521)]⟩] [loc] == []
#guard kindsL .nonPic [⟨.text, [leaRipPlus "d" 20971525, leaRipPlus "d" (-20971518),
      storeRipPlus "d" 20971529, storeRipPlus "d" (-20971514)]⟩, locData [],
    ⟨.rodata, [Item.symPcRel32 "d" 20971521, Item.symPcRel32 "d" (-20971522)]⟩] [loc] ==
  List.replicate 6 (.addendRange "d")
#guard [CodeModel.pie, .pic].all fun cm =>
  kindsL cm [⟨.text, [leaRipPlus "d" 16777216, leaRipPlus "d" (-16777217),
      storeRipPlus "d" 16777216, storeRipPlus "d" (-16777217)]⟩, locData [],
    ⟨.rodata, [Item.symPcRel32 "d" 16777216, Item.symPcRel32 "d" (-16777217)]⟩] [loc] == [] &&
  kindsL cm [⟨.text, [leaRipPlus "d" 16777217, leaRipPlus "d" (-16777218),
      storeRipPlus "d" 16777217, storeRipPlus "d" (-16777218), leaRipPlus "d" 20971524]⟩,
    locData [], ⟨.rodata, [Item.symPcRel32 "d" 16777217, Item.symPcRel32 "d" (-16777218)]⟩]
    [loc] == List.replicate 7 (.addendRange "d")
#guard kindsL .nonPic [locData [Item.symPcRel32 "d" 2147483647]] [loc] == []
-- A `jmp`/`jcc` to a label of its own section that is not weak, a global one included, is
-- relaxed and resolved by `as` (`Item.relaxesTo`): no relocation, no bound. A `call` or a
-- `leaq` to the same global keeps its relocation, and so does a `jmp` to a weak one, or to a
-- label of another section.
def jmpPlus (l : String) (k : Int64) : Item :=
  ins (.jmp (.rel (.sub (.add (.label l) (.int64 k)) .after_current_instruction)) false)
def callPlus (l : String) (k : Int64) : Item :=
  ins (.call (.rel (.sub (.add (.label l) (.int64 k)) .after_current_instruction)) false)
#guard kindsL .nonPic [⟨.text, Item.label "g" :: Item.label ".Lh" ::
    [jmpPlus "g" 20971525, jmpPlus ".Lh" 20971525]⟩] [fnSym "g"] == []
#guard kindsL .nonPic [⟨.text, Item.label "g" :: [callPlus "g" 20971525, leaRipPlus "g" 20971525]⟩]
    [fnSym "g"] == [.addendRange "g", .addendRange "g"]
#guard kindsL .nonPic [⟨.text, Item.label "w" :: [jmpPlus "w" 20971525]⟩] [fnSym "w" .weak] ==
  [.addendRange "w"]
#guard kindsL .nonPic [⟨.text, [jmpPlus "g" 20971525]⟩, ⟨.custom ".text.x" { exec := true },
    [Item.label "g"]⟩] [fnSym "g"] == [.addendRange "g"]
#guard (Item.relaxesTo (jmpPlus "g" 8) "g") && !(Item.relaxesTo (callPlus "g" 8) "g") &&
  !(Item.relaxesTo (leaRipPlus "g" 8) "g")
-- `R_X86_64_TPOFF32` (a static TLS offset is at most 0) and `R_X86_64_DTPOFF32` (a module
-- offset is at least 0), whatever the code model.
#guard [CodeModel.nonPic, .pie].all fun cm =>
  kindsL cm [⟨.text, [tpoffLeaPlus "u" 2147483647, tpoffLeaPlus "u" (-4194304)]⟩,
    ⟨.tdata, [Item.label "u", Item.int 8 0]⟩] [tlsL] == [] &&
  kindsL cm [⟨.text, [tpoffLeaPlus "u" 2147483648, tpoffLeaPlus "u" (-4194305)]⟩,
    ⟨.tdata, [Item.label "u", Item.int 8 0]⟩] [tlsL] == [.addendRange "u", .addendRange "u"]
#guard [CodeModel.nonPic, .pic].all fun cm =>
  kindsL cm [⟨.data, [Item.symModified 4 .dtpoff "u" 4194303,
    Item.symModified 4 .dtpoff "u" (-2147483648)]⟩, ⟨.tdata, [Item.label "u", Item.int 8 0]⟩]
    [tlsL] == [] &&
  kindsL cm [⟨.data, [Item.symModified 4 .dtpoff "u" 4194304,
    Item.symModified 4 .dtpoff "u" (-2147483649)]⟩, ⟨.tdata, [Item.label "u", Item.int 8 0]⟩]
    [tlsL] == [.addendRange "u", .addendRange "u"]
-- 64-bit fields: any addend.
#guard kindsL .nonPic [locData [Item.symAbs 8 "d" 0x10000000000, Item.symAbs 8 "d" (-0x10000000000)],
    ⟨.rodata, [.kraken (.word 8 (.sub (.add (.label "d") (.int64 0x10000000000))
      .before_current_instruction))]⟩] [loc] == []
-- The same rule for the references that rely on a canonical entry or a copy.
#guard kindsL .nonPic [⟨.text, [movAbsPlus "f" 2147483647]⟩] [extFn] (plt := true) ==
  [.addendRange "f"]
#guard kindsL .nonPic [⟨.text, [movAbsPlus "f" 16777217]⟩] [extFn] (plt := true) ==
  [.addendRange "f"]
#guard kindsL .nonPic [⟨.text, [movAbsPlus "f" 16777216, movAbsPlus "f" (-2151677952)]⟩] [extFn]
  (plt := true) == []
#guard kindsL .nonPic [⟨.text, [movAbs32Plus "f" (-4194304), movAbs32Plus "f" 2164260864]⟩] [extFn]
  (plt := true) == []
#guard kindsL .nonPic [⟨.text, [movAbs32Plus "f" (-4194305)]⟩] [extFn] (plt := true) ==
  [.addendRange "f"]
#guard kindsL .nonPic [⟨.text, [movAbs "f", leaRipPlus "f" 20971524, leaRipPlus "f" (-20971517)]⟩]
  [extFn] (plt := true) == []
#guard kindsL .nonPic [⟨.text, [movAbs "f", leaRipPlus "f" 20971525, leaRipPlus "f" (-20971518)]⟩]
  [extFn] (plt := true) == [.addendRange "f", .addendRange "f"]
#guard kindsL .nonPic [⟨.text, [movAbs "f"]⟩, ⟨.rodata, [Item.symAbs 4 "f" 2164260864,
    Item.symPcRel32 "f" (-20971521), Item.symAbs 8 "f" 0x10000000000]⟩] [extFn] (plt := true) == []
#guard kindsL .nonPic [⟨.text, [movAbs "f"]⟩, ⟨.rodata, [Item.symAbs 4 "f" 2164260865,
    Item.symPcRel32 "f" (-20971522), Item.symAbs 8 "f" 0x10000000000]⟩] [extFn] (plt := true) ==
  [.addendRange "f", .addendRange "f"]
#guard kindsL .nonPic [⟨.text, [leaRip "e"]⟩, ⟨.rodata, [Item.symPcRel32 "e" 20971521]⟩] [ext]
  (copy := true) == [.addendRange "e"]
#guard kindsL .nonPic [⟨.text, [leaRipPlus "e" 20971525]⟩] [ext] (copy := true) ==
  [.addendRange "e"]
#guard kindsL .nonPic [⟨.text, [leaRipPlus "e" 20971524]⟩, ⟨.data, [pc64 "e"]⟩,
    ⟨.rodata, [Item.symAbs 8 "e" 0x10000000000, Item.symPcRel32 "e" 20971520]⟩] [ext]
  (copy := true) == []
-- `X86Asm.print` and `encodeObject` write the imports `STT_FUNC` exactly under
-- `Target.typedImports` (`nonPic` with `assumeCanonicalPlt`).
#guard [({ codeModel := .nonPic, assumeCanonicalPlt := true } : Target), { codeModel := .nonPic },
    { codeModel := .pie, assumeCanonicalPlt := true }, { codeModel := .nonPic, assumeCopyRelocs := true }].map
    Target.typedImports == [true, false, false, false]
#guard match X86Asm.check { codeModel := .nonPic, assumeCanonicalPlt := true } typedProbe with
  | .ok c => ((X86Asm.print c).splitOn "\t.type f, @function").length == 2 &&
      (X86Asm.objOptions c).typedImports
  | .error _ => false

/-! ## No GOT, PLT or TLS reference from a non-allocated section (issue #154)

GNU `ld` refuses GOT, PLT and TLS relocations from a non-allocated section
(`SectionName.makesEntries`): 2.46-3ubuntu2.2 with `in non-alloc section` for each, upstream 2.46
with an internal error where it would need a GOT slot or TLS entry, which it creates only for
allocated sections' relocations. `X86Asm.check` refuses each (`nonAllocEntry`,
`Check.entryError?`, `Ref.gotPltTls`), after the code model's own rules; direct references stay
accepted. The link oracle links each case (`LinkSample.nonAllocCases`, `tests/link-oracle.sh`). -/

def nxSec (items : List Item) (alloc : Bool := false) (exec : Bool := true) : Section :=
  ⟨.custom (if alloc then ".text.nx" else ".lx_nx") { alloc, exec }, items⟩
def nxProg (items : List Item) (alloc : Bool := false) (exec : Bool := true) : X86Asm.Program :=
  { sections := [⟨.tdata, [Item.label "u", Item.int 8 0]⟩,
      ⟨.data, [Item.align 3 .explicit, Item.label "d", Item.int 8 0]⟩, nxSec items alloc exec],
    symbols := [ext, loc, tlsE, tlsL, tlsGetAddr] }
def nxErrs (t : Target) (p : X86Asm.Program) : List String :=
  match X86Asm.check t p with
  | .ok _ => []
  | .error es => es.toList.map toString
def nxErr (k : Nat) (l m : String) : String := s!"sections[2].items[{k}]: nonAllocEntry \"{l}\" \"{m}\""
def allCm : List CodeModel := [.nonPic, .pie, .pic]

-- A GOT load (the emitters' `@GOTPCREL` access to a preemptible name), under every code model;
-- a `@GOTPCREL` data word too.
#guard allCm.all fun cm =>
  nxErrs { codeModel := cm } (nxProg (Emit.items (CodeModel.dataLoad cm true "e" .rax))) ==
    [nxErr 0 "e" "GOTPCREL"] &&
  nxErrs { codeModel := cm } (nxProg [Item.symModified 4 .got "e" 0] (exec := false)) ==
    [nxErr 0 "e" "GOTPCREL"]
-- Initial-exec (the emitters' sequence for a preemptible name in an executable, and under `pic`
-- with `iePic`).
#guard [CodeModel.nonPic, .pie].all fun cm =>
  nxErrs { codeModel := cm } (nxProg (Emit.items (CodeModel.tlsAddr cm true "t" .rax))) ==
    [nxErr 0 "t" "gottpoff"]
#guard nxErrs { codeModel := .pic, iePic := true }
    (nxProg (Emit.items (CodeModel.tlsAddr .pic true "t" .rax (iePic := true)))) ==
  [nxErr 0 "t" "gottpoff"]
-- General-dynamic, under every code model (the emitters use it under `pic` only, but the
-- checker accepts the sequence in an allocated section under each), and local-dynamic under
-- `pic` (outside `pic` the code model refuses it already: `tlsModel`), each with its
-- `__tls_get_addr@PLT` call and the local-dynamic `@dtpoff`.
#guard allCm.all fun cm =>
  nxErrs { codeModel := cm } (nxProg (Emit.items (CodeModel.tlsAddr .pic true "t" .rax))) ==
    [nxErr 1 "t" "tlsgd", nxErr 3 "__tls_get_addr" "PLT"]
#guard nxErrs { codeModel := .pic } (nxProg (Emit.items (CodeModel.tlsAddr .pic false "u" .rax))) ==
  [nxErr 0 "u" "tlsld", nxErr 1 "__tls_get_addr" "PLT", nxErr 2 "u" "dtpoff"]
#guard nxErrs { codeModel := .pie } (nxProg (Emit.items (CodeModel.tlsAddr .pic false "u" .rax))) ==
  ["sections[2].items[0]: tlsModel \"u\" \"tlsld\"", nxErr 1 "__tls_get_addr" "PLT",
   "sections[2].items[2]: tlsModel \"u\" \"dtpoff\""]
-- The code model's rules come first: initial-exec under `pic` without `iePic` is `tlsModel`.
#guard nxErrs { codeModel := .pic } (nxProg (Emit.items (CodeModel.tlsAddr .pie true "t" .rax))) ==
  ["sections[2].items[0]: tlsModel \"t\" \"gottpoff\""]
-- The same accesses from an allocated code section are accepted.
#guard allCm.all fun cm =>
  nxErrs { codeModel := cm } (nxProg (Emit.items (CodeModel.dataLoad cm true "e" .rax)) true) == [] &&
  nxErrs { codeModel := cm } (nxProg (Emit.items (CodeModel.tlsAddr .pic true "t" .rax)) true) == []
#guard [CodeModel.nonPic, .pie].all fun cm =>
  nxErrs { codeModel := cm } (nxProg (Emit.items (CodeModel.tlsAddr cm true "t" .rax)) true) == []
#guard nxErrs { codeModel := .pic, iePic := true }
    (nxProg (Emit.items (CodeModel.tlsAddr .pic true "t" .rax (iePic := true))) true) == [] &&
  nxErrs { codeModel := .pic } (nxProg (Emit.items (CodeModel.tlsAddr .pic false "u" .rax)) true) == []
-- Local-exec in executables, `@dtpoff` words (in a non-executable section, as `@dtpoff` data
-- must be), and initial-exec and general-dynamic to a symbol of local binding (`u`), which
-- upstream 2.46 links in an executable (it rewrites them to local-exec) and 2.46-3ubuntu2.2
-- refuses, are refused under every code model the code model allows them in.
#guard [CodeModel.nonPic, .pie].all fun cm =>
  nxErrs { codeModel := cm } (nxProg (Emit.items (CodeModel.tlsAddr cm false "u" .rax))) ==
    [nxErr 1 "u" "tpoff"] &&
  nxErrs { codeModel := cm } (nxProg (Emit.items (CodeModel.tlsAddr .pie true "u" .rax))) ==
    [nxErr 0 "u" "gottpoff"] &&
  nxErrs { codeModel := cm } (nxProg (Emit.items (CodeModel.tlsAddr .pic true "u" .rax))) ==
    [nxErr 1 "u" "tlsgd", nxErr 3 "__tls_get_addr" "PLT"]
#guard allCm.all fun cm =>
  nxErrs { codeModel := cm } (nxProg [Item.symModified 4 .dtpoff "u" 0, Item.symModified 8 .dtpoff "u" 0]
    (exec := false)) == [nxErr 0 "u" "dtpoff", nxErr 1 "u" "dtpoff"]
-- A call to a global function, with `@PLT` or (to a hidden one, so that the call may be direct)
-- without (`as` makes both `R_X86_64_PLT32`), is refused; one to a local function is not. A `jmp`
-- or `jcc` to the hidden global of its own section is accepted: `as` relaxes it and resolves it
-- itself (Codex's round 4); to a weak one, or to one of another section, it is refused.
#guard allCm.all fun cm =>
  let fns : List Symbol := [LinkSample.fnSym "lx_g" .global .hidden, LinkSample.fnSym "lx_l" .«local»,
    LinkSample.fnSym "lx_w" .weak .hidden]
  let q (items : List Item) : X86Asm.Program :=
    { nxProg (items ++ [Item.label "lx_g", Item.label ".Lend_lx_g", Item.label "lx_l",
        Item.label ".Lend_lx_l", Item.label "lx_w", Item.label ".Lend_lx_w"]) with
      symbols := [ext, loc, tlsE, tlsL, tlsGetAddr, extFn] ++ fns }
  let jmp (l : String) : Item := ins (.jmp (.rel (.sub (.label l) .after_current_instruction)) false)
  let je (l : String) : Item := ins (.jcc .e l)
  nxErrs { codeModel := cm } (q [callTo (.sym .plt "f")]) == [nxErr 0 "f" "PLT"] &&
  nxErrs { codeModel := cm } (q [callTo (.label "lx_g")]) == [nxErr 0 "lx_g" "PLT"] &&
  nxErrs { codeModel := cm } (q [callTo (.label "lx_l")]) == [] &&
  nxErrs { codeModel := cm } (q [jmp "lx_g", je "lx_g"]) == [] &&
  nxErrs { codeModel := cm } (q [jmp "lx_w", je "lx_w"]) == [nxErr 0 "lx_w" "PLT", nxErr 1 "lx_w" "PLT"] &&
  nxErrs { codeModel := cm } { nxProg [jmp "lx_g"] with
      sections := (nxProg [jmp "lx_g"]).sections ++ [⟨.text, [Item.label "lx_g", Item.label ".Lend_lx_g"]⟩],
      symbols := [ext, loc, tlsE, tlsL, tlsGetAddr, LinkSample.fnSym "lx_g" .global .hidden] } ==
    [nxErr 0 "lx_g" "PLT"]
-- Controls from the non-allocated section: direct references to a local object, `leaq`, a
-- PC-relative word, and under `nonPic` absolute ones.
#guard allCm.all fun cm =>
  nxErrs { codeModel := cm } (nxProg [leaRip "d"]) == [] &&
  nxErrs { codeModel := cm } (nxProg [Item.symPcRel32 "d" 0] (exec := false)) == []
#guard nxErrs { codeModel := .nonPic } (nxProg [movAbs "d"]) == [] &&
  nxErrs { codeModel := .nonPic } (nxProg [Item.symAbs 8 "d" 0] (exec := false)) == []
-- `Ref.gotPltTls`: every modifier, and a branch to a global symbol, but for a relaxable one to a
-- label here that is not weak.
#guard
  let si (global here weak : Bool) : SymInfo := { pre := false, nullable := false, here, global, weak }
  [false, true].map (fun g => [none, some SymModifier.got, some .plt, some .tpoff, some .gottpoff,
      some .tlsgd, some .tlsld, some .dtpoff].map fun m =>
        ({ sym := "s", mod := m, field := .pcrel 4, inCode := true } : Ref).gotPltTls (si g true false)) ==
    [[false, true, true, true, true, true, true, true], [false, true, true, true, true, true, true, true]] &&
  [(false, false, false, false), (true, false, false, false), (true, true, true, false),
   (true, true, false, true), (true, false, true, false), (true, true, false, false)].map
    (fun (g, rx, here, w) =>
      ({ sym := "s", mod := none, field := .pcrel 4, inCode := true, branch := true, relaxable := rx } :
        Ref).gotPltTls (si g here w)) ==
    [false, true, false, true, true, true]
-- `X86.instrRefList` marks a `jmp` and a `jcc` relaxable, not a `call` or a `jrcxz`.
#guard [ins (.jmp (.rel (.sub (.label "l") .after_current_instruction)) false), ins (.jcc .e "l"),
    callTo (.label "l"), ins (.jrcxz "l")].map (fun it => (itemRefs it).map (·.relaxable)) ==
  [[true], [true], [false], [false]]
