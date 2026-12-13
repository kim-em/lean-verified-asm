/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import LinkSample
import LeanX86Asm.Program.Check
import LeanX86Asm.Encode.Lower
import LeanX86Asm.Link.Relocs
import LeanX86Asm.Link.Chain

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
  cm.access true .dataAddr == .got && cm.access true .call == .got && cm.access false .call == .pcrel
#guard CodeModel.pie.tlsModel false == .localExec && CodeModel.pie.tlsModel true == .initialExec
#guard CodeModel.pic.tlsModel false == .localDynamic && CodeModel.pic.tlsModel true == .generalDynamic
#guard CodeModel.pic.tlsModel true (iePic := true) == .initialExec

-- Preemptibility and indirection, from the sample's symbol table: the hidden undefined weak
-- symbol is not preemptible, but may be 0, so it is indirect.
#guard let syms := symbols .pic
  ["lx_ext_data", "lx_glob_data", "lx_hid_data", "lx_loc_data", "lx_weak_hid", ".Lx"].map
    (CodeModel.pic.preemptibleName syms) == [true, true, false, false, false, false]
#guard let syms := symbols .pie
  ["lx_ext_data", "lx_glob_data", "lx_hid_data", "lx_loc_data", "lx_weak_hid"].map
    (CodeModel.pie.indirectName syms) == [true, false, false, false, true]

/-! ## Emitted text -/

def printCode (c : Code) : List String := c.filterMap fun
  | .instr i => some (x86_64.printInstr i)
  | _ => none

#guard printCode (CodeModel.nonPic.dataAddr false "x" .rcx) == ["movq $x, %rcx"]
#guard printCode (CodeModel.pie.dataAddr false "x" .rcx) == ["lea x(%rip), %rcx"]
#guard printCode (CodeModel.pie.dataLoad true "x" .rcx) ==
  ["movq x@GOTPCREL(%rip), %rcx", "movq (%rcx), %rcx"]
#guard printCode (CodeModel.pic.call true "f") == ["call *f@GOTPCREL(%rip)"]
#guard printCode (CodeModel.pie.tlsAddr false "t" .rdx) == ["movq %fs:0, %rdx", "lea t@tpoff(%rdx), %rdx"]
#guard printCode (CodeModel.nonPic.tlsAddr true "t" .rdx) ==
  ["movq t@gottpoff(%rip), %rdx", "addq %fs:0, %rdx"]
#guard printCode (CodeModel.pic.tlsAddr true "t" .rdx) ==
  ["lea t@tlsgd(%rip), %rdi", "call __tls_get_addr@PLT"]
#guard printCode (CodeModel.pic.tlsAddr false "t" .rdx) ==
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

-- Each negative sample is well formed and has exactly its error.
#guard [CodeModel.pie, .pic].all fun cm => (negatives cm).all fun (_, k, p) =>
  p.check.isEmpty && (p.checkCodeModel cm).map (·.kind) == [k] &&
    (p.checkLink cm).map (·.kind) == [k]

def kindsCM (cm : CodeModel) (secs : List (Section x86_64)) (syms : List Symbol)
    (iePic := false) : List ErrorKind :=
  ((Program.mk secs syms []).checkCodeModel cm iePic).map (·.kind)

def kindsRel (cm : CodeModel) (secs : List (Section x86_64)) (syms : List Symbol) :
    List ErrorKind :=
  ((Program.mk secs syms []).relocErrors cm).map (·.kind)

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
def ieMov (l : String) : Item x86_64 :=
  ins (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (Emit.ripRel (.sym .gottpoff l)))))
#guard kindsCM .pie [⟨.text, [tpoffLea "t", tpoffLea "u", ieMov "t"]⟩, ⟨.tdata, [Item.label "u"]⟩]
    [tlsE, tlsL] == [.tlsModel "t" "tpoff"]
#guard kindsCM .pic [⟨.text, [tpoffLea "u", ieMov "t"]⟩, ⟨.tdata, [Item.label "u"]⟩] [tlsE, tlsL] ==
  [.tlsModel "u" "tpoff", .tlsModel "t" "gottpoff"]
#guard kindsCM .pic [⟨.text, [ieMov "t"]⟩] [tlsE] (iePic := true) == []
-- The dynamic sequences, exactly.
def tlsGetAddr : Symbol := { name := "__tls_get_addr", type := .function }
#guard kindsCM .pic [⟨.text, Emit.items (CodeModel.pic.tlsAddr true "t" .rax) ++
    Emit.items (CodeModel.pic.tlsAddr false "u" .rax)⟩, ⟨.tdata, [Item.label "u"]⟩]
    [tlsE, tlsL, tlsGetAddr] == []
#guard kindsCM .pic [⟨.text, (Emit.items (CodeModel.pic.tlsAddr true "t" .rax)).drop 1 ++
    [Item.kraken (Emit.tlsArg .tlsld "u")]⟩, ⟨.tdata, [Item.label "u"]⟩]
    [tlsE, tlsL, tlsGetAddr] == [.tlsSequence "t", .tlsSequence "u"]
#guard kindsCM .pic [⟨.data, [Item.symModified 4 .tlsgd "t" 0]⟩] [tlsE] == [.tlsSequence "t"]

-- `@tlsld`/`@dtpoff` only for non-preemptible symbols: local-dynamic finds this module's copy.
#guard kindsCM .pic [⟨.text, Emit.items (CodeModel.pic.tlsAddr false "t" .rax)⟩]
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
#guard kindsCM .pie [⟨.text, [leaRip "w", movAbs "w"] ++ Emit.items (CodeModel.pie.dataAddr true "w" .rax)⟩,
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
def eipLoad (l : String) : Item x86_64 :=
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
def dtpoffImm (l : String) : Item x86_64 := ins (.mov (.reg (.low .rax .W64)) (.imm (.sym .dtpoff l)))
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

/-! ## A GOT load, then a pool load, on a concrete layout

`Link.gotLoad_then_loadFloat` at `0x10000` with instruction sizes 7, 3 and 8: the first `movq`
ends at `0x10007` (`addrOf 1`), the second at `0x1000a` (`addrOf 2`), the pool load at `0x10012`
(`addrOf 3`). A filler instruction of `2 ^ 31 - 1` bytes follows, so the pool label is at
`0x80010011`, exactly `2 ^ 31 - 1` past the end of the pool load: it fits from `addrOf 3` but
not from `addrOf 2`, so the pool premise must be measured from the end of the load. The theorem
is invoked at both ends of the GOT slot's range from the end of the first `movq`:
`0x10007 + (2 ^ 31 - 1)` (out of range from its start, `addrOf 0`) and `0x10007 - 2 ^ 31` (out
of range from `addrOf 2`), so the GOT premise must be measured from `addrOf 1`; one byte beyond
either end is out of range. `chain_runs` also takes both fits as explicitly typed hypotheses.
The run falls through to `0x10012` with `v` in `%rax`, `1.0` in the low lane of `%xmm0`, bits
127:64 clear, bits 511:128 as they began and memory unchanged. -/

section Chain

open LeanX86Asm.Link LeanX86Asm.Link.LinkModel
open Kraken (WellFormedLayout)
set_option warn.classDefReducibility false

/-- `1.0` as a `double`. -/
abbrev one : Const.FloatConst := .f64 0x3ff0000000000000

abbrev chainP : _root_.Program :=
  Seq.gotLoad "sym" .rax ++ ((Const.loadFloatAt "l" one ⟨.mm0, rfl⟩).prog ++
    [.instr (Instr.regular .W64 .W64 .endbr64 false), .label "l"])

def chainLay : WellFormedLayout chainP where
  start := 0x10000
  instrSize i := [7, 3, 8, 0x7fffffff].getD i 1
  instrSize_pos i := by
    simp only [List.getD_eq_getElem?_getD]
    rcases i with _ | _ | _ | _ | i <;> simp
  no_overflow := by decide
  unique_labels := by decide

theorem chain_addrs : addrIn chainP chainLay 1 = 0x10007 ∧ addrIn chainP chainLay 2 = 0x1000a ∧
    addrIn chainP chainLay 3 = 0x10012 ∧ addrIn chainP chainLay 4 = 0x80010011 := by decide

theorem chain_l : @Kraken.Labels.label?
    (@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).labels "l" = some 0x80010011 := by
  rw [@Kraken.label?_eq_some_addrOf _ _ _ chainLay.toLayout "l" 4 (by decide)]
  decide

/-- What the chained run ends with, from `s`. -/
def ChainEnd (v : UInt64) (s : MachineData) (st : MachineState) : Prop :=
  st.pc = 0x10012 ∧ regVal st.data.regs .rax = v ∧
    (st.data.zmms.get512 .mm0).extractLsb' 0 64 = 0x3ff0000000000000 ∧
    (st.data.zmms.get512 .mm0).extractLsb' 64 64 = 0 ∧
    (st.data.zmms.get512 .mm0).extractLsb' 128 384 = (s.zmms.get512 .mm0).extractLsb' 128 384 ∧
    st.data.dmem = s.dmem

/-- The pool image at the pool label. -/
abbrev chainPool : Kraken.Label → Int64 := fun _ => 0x80010011

/-- The theorem at a GOT slot `slot` whose fit from the end of the first `movq` is `hgot`, with
the pool fit from the end of the pool load `hpool`. -/
theorem chain_runs (R : SymbolResolver) (v : UInt64) (slot : Int64)
    (hslot : R.symbol? .got "sym" = some slot)
    (hgot : RipFits slot
      ((@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).addrOf 1))
    (hpool : RipFits (chainPool "l")
      ((@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).addrOf 3))
    (a : Int64) (Rest : DataMem → Prop) (s : MachineData)
    (hmem : s.dmem =⋆ GotFilled slot a ⋆ Eq (v.At a.toBitVec) ⋆
      (DataImage chainPool [one.dir] 0x80010011 ⋆ Rest)) :
    Eventually (step1 ((@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).withResolver R))
      (ChainEnd v s) ⟨s, (@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).startAddr⟩ :=
  eventually_weaken _ _ _ _
    (fun _ ⟨hpc, hv, hld, hm⟩ =>
      ⟨hpc.trans chain_addrs.2.2.1, hv, hld.1, hld.2.1, hld.2.2, hm⟩)
    (@gotLoad_then_loadFloat R "sym" _ .rax "l" one ⟨.mm0, rfl⟩ chainLay slot a hslot
      hgot v chainPool chain_l hpool Rest s hmem)

/-- The pool fit premise holds at the positive limit (from the end of the load). -/
theorem chain_pool_fits : RipFits (chainPool "l")
    ((@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).addrOf 3) := by
  unfold RipFits Fits32; decide

/-- The upper end: the slot `2 ^ 31 - 1` past the end of the first `movq`. -/
example (R : SymbolResolver) (v : UInt64)
    (hslot : R.symbol? .got "sym" = some (0x80010006 : Int64)) (a : Int64)
    (Rest : DataMem → Prop) (s : MachineData)
    (hmem : s.dmem =⋆ GotFilled (0x80010006 : Int64) a ⋆ Eq (v.At a.toBitVec) ⋆
      (DataImage chainPool [one.dir] 0x80010011 ⋆ Rest)) :
    Eventually (step1 ((@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).withResolver R))
      (ChainEnd v s) ⟨s, (@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).startAddr⟩ :=
  @gotLoad_then_loadFloat R "sym" _ .rax "l" one ⟨.mm0, rfl⟩ chainLay _ a hslot
    (by unfold RipFits Fits32; decide) v chainPool chain_l
    (by unfold RipFits Fits32; decide) Rest s hmem |>
  eventually_weaken _ _ _ _
    (fun _ ⟨hpc, hv, hld, hm⟩ =>
      ⟨hpc.trans chain_addrs.2.2.1, hv, hld.1, hld.2.1, hld.2.2, hm⟩)

/-- The lower end: the slot `2 ^ 31` before the end of the first `movq` (`0x10007 - 2 ^ 31`). -/
example (R : SymbolResolver) (v : UInt64)
    (hslot : R.symbol? .got "sym" = some (0x10007 - 0x80000000 : Int64)) (a : Int64)
    (Rest : DataMem → Prop) (s : MachineData)
    (hmem : s.dmem =⋆ GotFilled (0x10007 - 0x80000000 : Int64) a ⋆ Eq (v.At a.toBitVec) ⋆
      (DataImage chainPool [one.dir] 0x80010011 ⋆ Rest)) :
    Eventually (step1 ((@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).withResolver R))
      (ChainEnd v s) ⟨s, (@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).startAddr⟩ :=
  chain_runs R v _ hslot (by unfold RipFits Fits32; decide) chain_pool_fits a Rest s hmem

/-- The fixture's own pool load (directive 2 of `chainP`), encoded and resolved at its address
in `chainLay` with the pool label at its `chainLay` address plus `bump`; `none` if it is not an
instruction, does not encode, or its encoding is not the layout's size. -/
def chainPoolLoad (bump : Int) : Option (Except Encode.ResolveError (List UInt8)) := do
  let .instr i ← chainP[2]? | none
  let f ← (Encode.encode i).toOption
  let pool ← (@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).labels.label? "l"
  if f.bytes.length != chainLay.instrSize 2 then none
  some (f.resolve (fun l => if l == "l" then some (pool.toInt + bump) else none)
    (addrIn chainP chainLay 2).toInt)

-- With the label where the layout puts it, `0x7fffffff` past the end of the load, the fixup
-- resolves to displacement bytes `ff ff ff 7f`; one byte further it is rejected, the signed
-- 32-bit limit of `Encode.RelocKind.range`.
#guard (match chainPoolLoad 0 with
  | some (.ok bs) => bs == [0xf2, 0x0f, 0x10, 0x05, 0xff, 0xff, 0xff, 0x7f]
  | _ => false)
#guard (match chainPoolLoad 1 with
  | some (.error (.overflow ..)) => true
  | _ => false)

/-- One byte beyond either end of the GOT range is out of range, and the pool label is out of
range from the start of the pool load: the premises cannot be met from the wrong anchors. -/
example : ¬ RipFits (0x80010007 : Int64) (addrIn chainP chainLay 1) ∧
    ¬ RipFits (0x10007 - 0x80000001 : Int64) (addrIn chainP chainLay 1) ∧
    ¬ RipFits (0x80010011 : Int64) (addrIn chainP chainLay 2) := by
  unfold RipFits Fits32; decide

end Chain

/-! ## Review round 3: rules found by black-box probes of GNU `as` and `ld` -/

-- A default-visible common symbol may be bound to a shared library's definition (by a copy
-- relocation, which fails for a protected one): indirect under every code model. A hidden or
-- local common one is not.
def comm (n : String) (v : Visibility := .default) (b : Binding := .global) : Symbol :=
  { name := n, binding := b, visibility := v, type := .object, definition := some (.common 8 8) }
#guard [CodeModel.nonPic, .pie, .pic].all fun cm =>
  [comm "c", comm "h" .hidden, comm "l" .default .«local»].map
    (fun s => cm.indirectName [s] s.name) == [true, false, false]
#guard kindsCM .pie [⟨.text, [leaRip "c"]⟩] [comm "c"] == [.preemptibleDirect "c"]
#guard kindsCM .nonPic [⟨.text, [movAbs "c"]⟩] [comm "c"] == [.preemptibleDirect "c"]
#guard kindsCM .pie [⟨.text, Emit.items (CodeModel.pie.dataAddr true "c" .rax)⟩] [comm "c"] == []

-- Local-dynamic only in shared libraries: in an executable `ld` relaxes the `@tlsld` call but
-- leaves `@dtpoff` data words module-relative.
def ldPair (l : String) : List (Item x86_64) :=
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
  kindsCM .pic [⟨.text, Emit.items (CodeModel.pic.tlsAddr true "tw" .rax)⟩] [w, tlsGetAddr] ==
    [.tlsModel "tw" "tlsgd"]

-- Initial-exec is emitted as `movq s@gottpoff(%rip), %r; addq %fs:0, %r`, which the checker
-- accepts; `addq s@gottpoff(%rip), %r` is rejected above.
#guard [CodeModel.nonPic, .pie].all fun cm =>
  kindsCM cm [⟨.text, Emit.items (cm.tlsAddr true "t" .rcx)⟩] [tlsE] == []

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
def strs : Section x86_64 :=
  ⟨.rodataStr, [Item.label ".La", Item.bytes ⟨#[0x61, 0x62, 0x63, 0]⟩, Item.label ".Lb",
    Item.bytes ⟨#[0x62, 0x63, 0]⟩]⟩
#guard kindsCM .pie [strs, ⟨.data, [word 8 (.sub (.label ".La") (.label ".Lb"))]⟩] [] ==
  [.mergeFolded ".La"]
#guard kindsCM .pie [strs, ⟨.text, [ins (.mov (.reg (.low .rax .W64))
    (.imm (.sub (.label ".Lb") (.label ".La"))))]⟩] [] == [.mergeFolded ".Lb"]
-- Relocated references into them are fine.
#guard kindsCM .pie [strs, ⟨.text, [leaRip ".Lb"]⟩] [] == []

-- A narrow branch `as` resolves must be in range: `as` accepts `jrcxz` over 127 bytes, not 128.
def fill (n : Nat) : Item x86_64 := nops n
#guard kindsCM .pie [⟨.text, [jrcxz ".Lf", fill 127, Item.label ".Lf", ret]⟩] [] == []
#guard kindsCM .pie [⟨.text, [jrcxz ".Lf", fill 128, Item.label ".Lf", ret]⟩] [] ==
  [.narrowReference ".Lf"]
#guard kindsCM .pie [⟨.text, [jrcxz ".Lf", Item.zero 100, Item.align 5, Item.label ".Lf", ret]⟩] [] ==
  [.narrowReference ".Lf"]
-- Backward: the bound counts the `jrcxz` itself at its own length (`E3 rel8`, 2 bytes; `jecxz`
-- `67 E3 rel8`, 3), so a `jrcxz` 126 bytes after its label (displacement -128) passes and one
-- 127 bytes after does not; other instructions in between count `maxInstrSize` (15).
#guard kindsCM .pie [⟨.text, [Item.label ".Lb", fill 126, jrcxz ".Lb"]⟩] [] == []
#guard kindsCM .pie [⟨.text, [Item.label ".Lb", fill 127, jrcxz ".Lb"]⟩] [] == [.narrowReference ".Lb"]
-- `jecxz` (32-bit address size) is 3 bytes: 125 bytes back is -128, 126 is out of range.
def jecxz (l : String) : Item x86_64 := .instr (.regular .W32 .W64 (.jrcxz l) false)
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
  kindsCM .pie [⟨.text, Emit.items (CodeModel.pie.call true "wf")⟩] [weakF v] == []
-- A PC-relative word `as` folds within a mergeable section.
#guard kindsCM .pie [⟨.rodataCst8, [Item.label ".Lc", Item.int 8 0, Item.symPcRel32 ".Lc" 0]⟩] [] ==
  [.mergeFolded ".Lc"]

/-! ## Review round 4 -/

-- The short-branch check is linear: 16000 adjacent branch/label pairs (the link oracle also
-- times the compiled checker).
#guard ((branchPairs 16000).checkCodeModel .pie).isEmpty

-- An alignment beyond `maxLog2Align` is an unbounded span: the branch over it is rejected (and
-- `2 ^ k` is never computed).
#guard kindsCM .pie [⟨.text, [jrcxz ".Lf", Item.align 1000000000000, Item.label ".Lf", ret]⟩] [] ==
  [.narrowReference ".Lf"]
#guard kindsCM .pie [⟨.text, [Item.align 1000000000000, jrcxz ".Lf", Item.label ".Lf", ret]⟩] [] ==
  [.narrowReference ".Lf"]

-- A folded label difference in an instruction field must fit it: `as` accepts
-- `shlq $.Lb-.La, %rax` with the labels 255 bytes apart and rejects it at 256, with the labels
-- before or after the instruction. In the 8-bit immediates of shifts and `bt` (`Ctx.imm8`) it
-- also rejects a negative difference it knows while parsing (labels before the instruction:
-- "operand type mismatch"), so the checker requires a provably non-negative one there, in
-- either order (an over-rejection when the labels follow).
def shlDiff (a b : String) : Item x86_64 :=
  ins (.shl (.reg (.low .rax .W64)) (.imm8 (.sub (.label a) (.label b))))
def apart (n : Nat) : Section x86_64 := ⟨.data, [Item.label ".La", Item.zero n, Item.label ".Lb"]⟩
def shlProg (a b : String) (n : Nat) (labelsFirst : Bool) : List (Section x86_64) :=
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
def movbDiff (a b : String) : Item x86_64 :=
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
