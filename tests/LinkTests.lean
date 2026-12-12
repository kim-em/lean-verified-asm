/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LinkSample
import LeanX86Asm.Program.Check
import LeanX86Asm.Encode.Lower
import LeanX86Asm.Link.Range

/-!
# Unit tests of the code-model layer

`#guard`s on access selection, the emitted text, the code-model checker, and the agreement of
the checker's relocation kinds (`Ref.kind?`) with the encoder's fixups. They run at build time
(`lake build LinkTests`). The link oracle (`tests/link-oracle.sh`) assembles, links and runs the
samples.
-/

open LeanX86Asm LinkSample

/-! ## Access and TLS model selection -/

#guard CodeModel.nonPic.access false .dataAddr == .abs
#guard CodeModel.pie.access false .dataLoad == .pcrel
#guard CodeModel.pic.access false .funcAddr == .pcrel
#guard [CodeModel.nonPic, .pie, .pic].all fun cm =>
  cm.access true .dataAddr == .got && cm.access true .call == .plt && cm.access false .call == .pcrel
#guard CodeModel.pie.tlsModel false == .localExec && CodeModel.pie.tlsModel true == .initialExec
#guard CodeModel.pic.tlsModel false == .localDynamic && CodeModel.pic.tlsModel true == .generalDynamic
#guard CodeModel.pic.tlsModel true (iePic := true) == .initialExec

-- Preemptibility, from the sample's symbol table.
#guard let syms := symbols .pic
  ["lx_ext_data", "lx_glob_data", "lx_hid_data", "lx_loc_data", ".Lx"].map
    (CodeModel.pic.preemptibleName syms) == [true, true, false, false, false]
#guard let syms := symbols .pie
  ["lx_ext_data", "lx_glob_data", "lx_hid_data", "lx_loc_data"].map
    (CodeModel.pie.preemptibleName syms) == [true, false, false, false]

/-! ## Emitted text -/

def printCode (c : Code) : List String := c.filterMap fun
  | .instr i => some (x86_64.printInstr i)
  | _ => none

#guard printCode (CodeModel.nonPic.dataAddr false "x" .rcx) == ["movq $x, %rcx"]
#guard printCode (CodeModel.pie.dataAddr false "x" .rcx) == ["lea x(%rip), %rcx"]
#guard printCode (CodeModel.pie.dataLoad true "x" .rcx) ==
  ["movq x@GOTPCREL(%rip), %rcx", "movq (%rcx), %rcx"]
#guard printCode (CodeModel.pic.call true "f") == ["call f@PLT"]
#guard printCode (CodeModel.pie.tlsAddr false "t" .rdx) == ["movq %fs:0, %rdx", "lea t@tpoff(%rdx), %rdx"]
#guard printCode (CodeModel.nonPic.tlsAddr true "t" .rdx) ==
  ["movq %fs:0, %rdx", "addq t@gottpoff(%rip), %rdx"]
#guard printCode (CodeModel.pic.tlsAddr true "t" .rdx) ==
  ["lea t@tlsgd(%rip), %rdi", "call __tls_get_addr@PLT"]
#guard printCode (CodeModel.pic.tlsAddr false "t" .rdx) ==
  ["lea t@tlsld(%rip), %rdi", "call __tls_get_addr@PLT", "lea t@dtpoff(%rax), %rax"]

/-! ## The checker -/

-- The samples are well formed and satisfy their code model.
#guard [CodeModel.nonPic, .pie, .pic].all fun cm =>
  (sample cm).check.isEmpty && (sample cm).codeModelOk cm

-- The `nonPic` sample uses absolute references, which `pie` and `pic` reject; the `pie` sample
-- reaches its own global symbols directly and uses local-exec TLS, which `pic` rejects.
#guard !(sample .nonPic).codeModelOk .pie && !(sample .pie).codeModelOk .pic &&
  !(sample .nonPic).codeModelOk .pic

-- Each negative sample is well formed and has exactly its error.
#guard [CodeModel.pie, .pic].all fun cm => (negatives cm).all fun (_, k, p) =>
  p.check.isEmpty && (p.checkCodeModel cm).map (·.kind) == [k]

def kindsCM (cm : CodeModel) (secs : List (Section x86_64)) (syms : List Symbol)
    (iePic := false) : List ErrorKind :=
  ((Program.mk secs syms []).checkCodeModel cm iePic).map (·.kind)

def ext : Symbol := { name := "e", type := .object }
def loc : Symbol :=
  { name := "d", binding := .«local», type := .object, definition := some (.atLabel (.bytes 8)) }
def tlsE : Symbol := { name := "t", type := .tlsObject }
def tlsL : Symbol :=
  { name := "u", binding := .«local», type := .tlsObject, definition := some (.atLabel (.bytes 8)) }
def word (n : Nat) (e : ConstExpr) : Item x86_64 := .kraken (.word n e)

-- Preemptible symbols: no direct references, not even same-section `sym - .`, but 64-bit
-- absolute words in writable data.
#guard kindsCM .nonPic [⟨.text, [leaRip "e", movAbs "e"]⟩] [ext] ==
  [.preemptibleDirect "e", .preemptibleDirect "e"]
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
def tpoffLea (l : String) : Item x86_64 :=
  ins (.lea (.low .rax .W64) (Emit.regAt .rax (.sym .tpoff l)))
def ieAdd (l : String) : Item x86_64 :=
  ins (.add (.reg (.low .rax .W64)) (.regOrMem (.mem (Emit.ripRel (.sym .gottpoff l)))))
#guard kindsCM .pie [⟨.text, [tpoffLea "t", tpoffLea "u", ieAdd "t"]⟩, ⟨.tdata, [Item.label "u"]⟩]
    [tlsE, tlsL] == [.tlsModel "t" "tpoff"]
#guard kindsCM .pic [⟨.text, [tpoffLea "u", ieAdd "t"]⟩, ⟨.tdata, [Item.label "u"]⟩] [tlsE, tlsL] ==
  [.tlsModel "u" "tpoff", .tlsModel "t" "gottpoff"]
#guard kindsCM .pic [⟨.text, [ieAdd "t"]⟩] [tlsE] (iePic := true) == []
-- The dynamic sequences, exactly.
def tlsGetAddr : Symbol := { name := "__tls_get_addr", type := .function }
#guard kindsCM .pic [⟨.text, Emit.items (CodeModel.pic.tlsAddr true "t" .rax) ++
    Emit.items (CodeModel.pic.tlsAddr false "u" .rax)⟩, ⟨.tdata, [Item.label "u"]⟩]
    [tlsE, tlsL, tlsGetAddr] == []
#guard kindsCM .pic [⟨.text, (Emit.items (CodeModel.pic.tlsAddr true "t" .rax)).drop 1 ++
    [Item.kraken (Emit.tlsArg .tlsld "u")]⟩, ⟨.tdata, [Item.label "u"]⟩]
    [tlsE, tlsL, tlsGetAddr] == [.tlsSequence "t", .tlsSequence "u"]
#guard kindsCM .pic [⟨.data, [Item.symModified 4 .tlsgd "t" 0]⟩] [tlsE] == [.tlsSequence "t"]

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
   i (.call (.rel (.sub (.label "f") .after_current_instruction)) false),
   i (.jmp (.rel (.sub (.sym .plt "f") .after_current_instruction)) false),
   i (.lea (r64 .rax) (Emit.regAt .rax (.sym .tpoff "t"))),
   i (.add (.reg (r64 .rax)) (mem (Emit.ripRel (.sym .gottpoff "t")))),
   i (.lea (r64 .rdi) (Emit.ripRel (.sym .tlsgd "t"))),
   i (.lea (r64 .rdi) (Emit.ripRel (.sym .tlsld "t"))),
   i (.lea (r64 .rax) (Emit.regAt .rax (.sym .dtpoff "t"))),
   i (.mov (.reg (r64 .rax)) (.imm (.sym .tpoff "t")))]

#guard agreeSamples.all agree
