/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Json.Basic
public import X86Asm.Kraken

/-!
# JSON encoding of Kraken's x86-64 instructions

`encInstr`/`decInstr` and their parts encode Kraken's `Instr` and everything in it: registers by
name (`"rax"`, `"r8d"`, `"ah"`, `"xmm3"`), constant expressions (`encConst`), memory addresses
(`encAddr`), operands, and every operation of `Operation`/`AvxOperation` under its Kraken
constructor name with named fields. `docs/ASM.md` ("JSON") describes the format and
`schema/program.schema.json` is its JSON Schema. `decInstr (encInstr i) = .ok i` is proved in
`X86Asm.Json.RoundTripX86`.

Decoding checks only what the types need (register names of the right width, integers in
range, known names, no unknown fields); whether an instruction is legal is the checker's job.
-/

@[expose] public section

open Lean
open VerifiedAsm VerifiedAsm.JsonFmt

namespace X86Asm.JsonFmt.X64

/-! ## Register names -/

def reg64Name : Reg64 → String
  | .rax => "rax"
  | .rbx => "rbx"
  | .rcx => "rcx"
  | .rdx => "rdx"
  | .rsi => "rsi"
  | .rdi => "rdi"
  | .rsp => "rsp"
  | .rbp => "rbp"
  | .r8 => "r8"
  | .r9 => "r9"
  | .r10 => "r10"
  | .r11 => "r11"
  | .r12 => "r12"
  | .r13 => "r13"
  | .r14 => "r14"
  | .r15 => "r15"


def lowNameW64 : Reg64 → String
  | .rax => "rax"
  | .rbx => "rbx"
  | .rcx => "rcx"
  | .rdx => "rdx"
  | .rsi => "rsi"
  | .rdi => "rdi"
  | .rsp => "rsp"
  | .rbp => "rbp"
  | .r8 => "r8"
  | .r9 => "r9"
  | .r10 => "r10"
  | .r11 => "r11"
  | .r12 => "r12"
  | .r13 => "r13"
  | .r14 => "r14"
  | .r15 => "r15"


def lowNameW32 : Reg64 → String
  | .rax => "eax"
  | .rbx => "ebx"
  | .rcx => "ecx"
  | .rdx => "edx"
  | .rsi => "esi"
  | .rdi => "edi"
  | .rsp => "esp"
  | .rbp => "ebp"
  | .r8 => "r8d"
  | .r9 => "r9d"
  | .r10 => "r10d"
  | .r11 => "r11d"
  | .r12 => "r12d"
  | .r13 => "r13d"
  | .r14 => "r14d"
  | .r15 => "r15d"


def lowNameW16 : Reg64 → String
  | .rax => "ax"
  | .rbx => "bx"
  | .rcx => "cx"
  | .rdx => "dx"
  | .rsi => "si"
  | .rdi => "di"
  | .rsp => "sp"
  | .rbp => "bp"
  | .r8 => "r8w"
  | .r9 => "r9w"
  | .r10 => "r10w"
  | .r11 => "r11w"
  | .r12 => "r12w"
  | .r13 => "r13w"
  | .r14 => "r14w"
  | .r15 => "r15w"


def lowNameW8 : Reg64 → String
  | .rax => "al"
  | .rbx => "bl"
  | .rcx => "cl"
  | .rdx => "dl"
  | .rsi => "sil"
  | .rdi => "dil"
  | .rsp => "spl"
  | .rbp => "bpl"
  | .r8 => "r8b"
  | .r9 => "r9b"
  | .r10 => "r10b"
  | .r11 => "r11b"
  | .r12 => "r12b"
  | .r13 => "r13b"
  | .r14 => "r14b"
  | .r15 => "r15b"


def lowOfW64 : String → Option Reg64
  | "rax" => some .rax
  | "rbx" => some .rbx
  | "rcx" => some .rcx
  | "rdx" => some .rdx
  | "rsi" => some .rsi
  | "rdi" => some .rdi
  | "rsp" => some .rsp
  | "rbp" => some .rbp
  | "r8" => some .r8
  | "r9" => some .r9
  | "r10" => some .r10
  | "r11" => some .r11
  | "r12" => some .r12
  | "r13" => some .r13
  | "r14" => some .r14
  | "r15" => some .r15
  | _ => none


def lowOfW32 : String → Option Reg64
  | "eax" => some .rax
  | "ebx" => some .rbx
  | "ecx" => some .rcx
  | "edx" => some .rdx
  | "esi" => some .rsi
  | "edi" => some .rdi
  | "esp" => some .rsp
  | "ebp" => some .rbp
  | "r8d" => some .r8
  | "r9d" => some .r9
  | "r10d" => some .r10
  | "r11d" => some .r11
  | "r12d" => some .r12
  | "r13d" => some .r13
  | "r14d" => some .r14
  | "r15d" => some .r15
  | _ => none


def lowOfW16 : String → Option Reg64
  | "ax" => some .rax
  | "bx" => some .rbx
  | "cx" => some .rcx
  | "dx" => some .rdx
  | "si" => some .rsi
  | "di" => some .rdi
  | "sp" => some .rsp
  | "bp" => some .rbp
  | "r8w" => some .r8
  | "r9w" => some .r9
  | "r10w" => some .r10
  | "r11w" => some .r11
  | "r12w" => some .r12
  | "r13w" => some .r13
  | "r14w" => some .r14
  | "r15w" => some .r15
  | _ => none


def lowOfW8 : String → Option Reg64
  | "al" => some .rax
  | "bl" => some .rbx
  | "cl" => some .rcx
  | "dl" => some .rdx
  | "sil" => some .rsi
  | "dil" => some .rdi
  | "spl" => some .rsp
  | "bpl" => some .rbp
  | "r8b" => some .r8
  | "r9b" => some .r9
  | "r10b" => some .r10
  | "r11b" => some .r11
  | "r12b" => some .r12
  | "r13b" => some .r13
  | "r14b" => some .r14
  | "r15b" => some .r15
  | _ => none


def mmName : RegMm → String
  | .mm0 => "0"
  | .mm1 => "1"
  | .mm2 => "2"
  | .mm3 => "3"
  | .mm4 => "4"
  | .mm5 => "5"
  | .mm6 => "6"
  | .mm7 => "7"
  | .mm8 => "8"
  | .mm9 => "9"
  | .mm10 => "10"
  | .mm11 => "11"
  | .mm12 => "12"
  | .mm13 => "13"
  | .mm14 => "14"
  | .mm15 => "15"
  | .mm16 => "16"
  | .mm17 => "17"
  | .mm18 => "18"
  | .mm19 => "19"
  | .mm20 => "20"
  | .mm21 => "21"
  | .mm22 => "22"
  | .mm23 => "23"
  | .mm24 => "24"
  | .mm25 => "25"
  | .mm26 => "26"
  | .mm27 => "27"
  | .mm28 => "28"
  | .mm29 => "29"
  | .mm30 => "30"
  | .mm31 => "31"


def xmmOf : String → Option RegMm
  | "xmm0" => some .mm0
  | "xmm1" => some .mm1
  | "xmm2" => some .mm2
  | "xmm3" => some .mm3
  | "xmm4" => some .mm4
  | "xmm5" => some .mm5
  | "xmm6" => some .mm6
  | "xmm7" => some .mm7
  | "xmm8" => some .mm8
  | "xmm9" => some .mm9
  | "xmm10" => some .mm10
  | "xmm11" => some .mm11
  | "xmm12" => some .mm12
  | "xmm13" => some .mm13
  | "xmm14" => some .mm14
  | "xmm15" => some .mm15
  | "xmm16" => some .mm16
  | "xmm17" => some .mm17
  | "xmm18" => some .mm18
  | "xmm19" => some .mm19
  | "xmm20" => some .mm20
  | "xmm21" => some .mm21
  | "xmm22" => some .mm22
  | "xmm23" => some .mm23
  | "xmm24" => some .mm24
  | "xmm25" => some .mm25
  | "xmm26" => some .mm26
  | "xmm27" => some .mm27
  | "xmm28" => some .mm28
  | "xmm29" => some .mm29
  | "xmm30" => some .mm30
  | "xmm31" => some .mm31
  | _ => none


def ymmOf : String → Option RegMm
  | "ymm0" => some .mm0
  | "ymm1" => some .mm1
  | "ymm2" => some .mm2
  | "ymm3" => some .mm3
  | "ymm4" => some .mm4
  | "ymm5" => some .mm5
  | "ymm6" => some .mm6
  | "ymm7" => some .mm7
  | "ymm8" => some .mm8
  | "ymm9" => some .mm9
  | "ymm10" => some .mm10
  | "ymm11" => some .mm11
  | "ymm12" => some .mm12
  | "ymm13" => some .mm13
  | "ymm14" => some .mm14
  | "ymm15" => some .mm15
  | "ymm16" => some .mm16
  | "ymm17" => some .mm17
  | "ymm18" => some .mm18
  | "ymm19" => some .mm19
  | "ymm20" => some .mm20
  | "ymm21" => some .mm21
  | "ymm22" => some .mm22
  | "ymm23" => some .mm23
  | "ymm24" => some .mm24
  | "ymm25" => some .mm25
  | "ymm26" => some .mm26
  | "ymm27" => some .mm27
  | "ymm28" => some .mm28
  | "ymm29" => some .mm29
  | "ymm30" => some .mm30
  | "ymm31" => some .mm31
  | _ => none


def zmmOf : String → Option RegMm
  | "zmm0" => some .mm0
  | "zmm1" => some .mm1
  | "zmm2" => some .mm2
  | "zmm3" => some .mm3
  | "zmm4" => some .mm4
  | "zmm5" => some .mm5
  | "zmm6" => some .mm6
  | "zmm7" => some .mm7
  | "zmm8" => some .mm8
  | "zmm9" => some .mm9
  | "zmm10" => some .mm10
  | "zmm11" => some .mm11
  | "zmm12" => some .mm12
  | "zmm13" => some .mm13
  | "zmm14" => some .mm14
  | "zmm15" => some .mm15
  | "zmm16" => some .mm16
  | "zmm17" => some .mm17
  | "zmm18" => some .mm18
  | "zmm19" => some .mm19
  | "zmm20" => some .mm20
  | "zmm21" => some .mm21
  | "zmm22" => some .mm22
  | "zmm23" => some .mm23
  | "zmm24" => some .mm24
  | "zmm25" => some .mm25
  | "zmm26" => some .mm26
  | "zmm27" => some .mm27
  | "zmm28" => some .mm28
  | "zmm29" => some .mm29
  | "zmm30" => some .mm30
  | "zmm31" => some .mm31
  | _ => none

/-- A general-purpose register's name, without `%` (`rax`, `eax`, `ax`, `al`, `ah`, `r8d`, …). -/
def regName {w : Width} : Reg w → String
  | .low r .W64 => lowNameW64 r
  | .low r .W32 => lowNameW32 r
  | .low r .W16 => lowNameW16 r
  | .low r .W8 => lowNameW8 r
  | .ah => "ah" | .bh => "bh" | .ch => "ch" | .dh => "dh"

/-- The register of width `w` with the given name. -/
def regOf : (w : Width) → String → Option (Reg w)
  | .W64, s => (lowOfW64 s).map (.low · .W64)
  | .W32, s => (lowOfW32 s).map (.low · .W32)
  | .W16, s => (lowOfW16 s).map (.low · .W16)
  | .W8, s => match s with
    | "ah" => some .ah | "bh" => some .bh | "ch" => some .ch | "dh" => some .dh
    | s => (lowOfW8 s).map (.low · .W8)

/-- A vector register's name (`xmm3`, `ymm3`, `zmm3`). -/
def avxRegName {w : AvxWidth} : AvxReg w → String
  | .xmm r => "xmm" ++ mmName r
  | .ymm r => "ymm" ++ mmName r
  | .zmm r => "zmm" ++ mmName r

/-- The vector register of width `w` with the given name. -/
def avxRegOf : (w : AvxWidth) → String → Option (AvxReg w)
  | .W128, s => (xmmOf s).map .xmm
  | .W256, s => (ymmOf s).map .ymm
  | .W512, s => (zmmOf s).map .zmm

/-! ## Enumerations -/

def widthTable : List (Nat × Width) := [(8, .W8), (16, .W16), (32, .W32), (64, .W64)]

def avxWidthTable : List (Nat × AvxWidth) := [(128, .W128), (256, .W256), (512, .W512)]

def condTable : List (String × CondCode) :=
  [("o", .o), ("no", .no), ("c", .c), ("nc", .nc), ("z", .z), ("nz", .nz), ("be", .be), ("a", .a),
   ("s", .s), ("ns", .ns), ("p", .p), ("np", .np), ("l", .l), ("ge", .ge), ("le", .le), ("g", .g)]

def condName : CondCode → String
  | .o => "o" | .no => "no" | .c => "c" | .nc => "nc" | .z => "z" | .nz => "nz" | .be => "be"
  | .a => "a" | .s => "s" | .ns => "ns" | .p => "p" | .np => "np" | .l => "l" | .ge => "ge"
  | .le => "le" | .g => "g"

/-- Relocation modifiers, spelt as in GNU `as` (`sym@GOTPCREL`, …). -/
def modTable : List (String × SymModifier) :=
  [("GOTPCREL", .got), ("PLT", .plt), ("tpoff", .tpoff), ("gottpoff", .gottpoff),
   ("tlsgd", .tlsgd), ("tlsld", .tlsld), ("dtpoff", .dtpoff)]

def segTable : List (String × Segment) := [("fs", .fs), ("gs", .gs)]

def segName : Segment → String | .fs => "fs" | .gs => "gs"

def hintTable : List (String × PrefetchLevel) :=
  [("t0", .t0), ("t1", .t1), ("t2", .t2), ("nta", .nta)]

def hintName : PrefetchLevel → String
  | .t0 => "t0" | .t1 => "t1" | .t2 => "t2" | .nta => "nta"

/-! ## Encoding -/

def encWidth (w : Width) : Json := nat w.bits

def encAvxWidth (w : AvxWidth) : Json := nat w.bits

/-- A constant expression:
* an integer: a JSON number;
* a label: `{"label": "l"}`;
* a modified symbol `l@m`: `{"sym": "l", "modifier": "GOTPCREL"}`;
* `before_current_instruction` / `after_current_instruction`: those strings;
* `a + b` / `a - b`: `["add", a, b]` / `["sub", a, b]`. -/
def encConst : ConstExpr → Json
  | .label l => obj [("label", .str l)]
  | .sym m l => obj [("sym", .str l), ("modifier", .str (toString m))]
  | .int64 i => int i.toInt
  | .before_current_instruction => .str "before_current_instruction"
  | .after_current_instruction => .str "after_current_instruction"
  | .add a b => .arr ⟨[.str "add", encConst a, encConst b]⟩
  | .sub a b => .arr ⟨[.str "sub", encConst a, encConst b]⟩

/-- A base register: its name, or `"rip"`. -/
def encBase : RegOrRip → Json
  | .reg r => .str (reg64Name r)
  | .rip => .str "rip"

/-- An index register and its scale: `{"reg": "rcx", "scale": 1 | 2 | 4 | 8}`. -/
def encIndex (i : AddrIndex) : Json :=
  obj [("reg", .str (reg64Name i.reg)), ("scale", nat i.scale.bytes)]

/-- A memory address: `{"base": "rbp" | "rip" | null, "index": {"reg": "rcx", "scale": 8} |
null, "disp": const, "seg": "fs" | "gs" | null}`. -/
def encAddr (a : AddrExpr) : Json :=
  obj [("base", opt encBase a.base),
       ("index", opt encIndex a.idx),
       ("disp", encConst a.disp),
       ("seg", opt (fun s => .str (segName s)) a.seg)]

def encReg {w} (r : Reg w) : Json := .str (regName r)

def encAvxReg {w} (r : AvxReg w) : Json := .str (avxRegName r)

/-- A register or memory operand: `"eax"` or `{"mem": address}`. -/
def encRm {w} : RegOrMem w → Json
  | .reg r => encReg r
  | .mem a => obj [("mem", encAddr a)]

/-- A vector register or memory operand: `"xmm1"` or `{"mem": address}`. -/
def encAvxRm {w} : AvxRegOrMem w → Json
  | .avx r => encAvxReg r
  | .mem a => obj [("mem", encAddr a)]

/-- A source operand: a register, `{"mem": address}` or `{"imm": const}`. -/
def encOperand {w} : Operand w → Json
  | .regOrMem x => encRm x
  | .imm c => obj [("imm", encConst c)]

/-- A shift count: `"cl"` or `{"imm": const}`. -/
def encCount : ShiftCountExpr → Json
  | .cl => .str "cl"
  | .imm8 c => obj [("imm", encConst c)]

/-- A branch target: `{"rel": const}`, a register or `{"mem": address}`. -/
def encTarget : RelRegOrMem → Json
  | .rel c => obj [("rel", encConst c)]
  | .reg r => encReg r
  | .mem a => obj [("mem", encAddr a)]

/-- The mnemonic (Kraken's constructor name) and fields of an operation. -/
def encOperation {w} : Operation w → String × List (String × Json)
  | .mov d s => ("mov", [("dst", encRm d), ("src", encOperand s)])
  | .movsx (w' := w') d s => ("movsx", [("dst", encRm d), ("srcSize", encWidth w'), ("src", encRm s)])
  | .movzx (w' := w') d s => ("movzx", [("dst", encRm d), ("srcSize", encWidth w'), ("src", encRm s)])
  | .push s => ("push", [("src", encOperand s)])
  | .pop d => ("pop", [("dst", encRm d)])
  | .leave => ("leave", [])
  | .setcc cc d => ("setcc", [("cc", .str (condName cc)), ("dst", encRm d)])
  | .cmovcc cc d s => ("cmovcc", [("cc", .str (condName cc)), ("dst", encReg d), ("src", encRm s)])
  | .cbw => ("cbw", [])
  | .cwd => ("cwd", [])
  | .movs rep => ("movs", [("rep", .bool rep)])
  | .stos rep => ("stos", [("rep", .bool rep)])
  | .lea d a => ("lea", [("dst", encReg d), ("addr", encAddr a)])
  | .add d s => ("add", [("dst", encRm d), ("src", encOperand s)])
  | .adc d s => ("adc", [("dst", encRm d), ("src", encOperand s)])
  | .adcx d s => ("adcx", [("dst", encReg d), ("src", encRm s)])
  | .adox d s => ("adox", [("dst", encReg d), ("src", encRm s)])
  | .inc d => ("inc", [("dst", encRm d)])
  | .dec d => ("dec", [("dst", encRm d)])
  | .neg d => ("neg", [("dst", encRm d)])
  | .sub d s => ("sub", [("dst", encRm d), ("src", encOperand s)])
  | .sbb d s => ("sbb", [("dst", encRm d), ("src", encOperand s)])
  | .cmp a b => ("cmp", [("a", encRm a), ("b", encOperand b)])
  | .mul s => ("mul", [("src", encRm s)])
  | .mulx hi lo s => ("mulx", [("hi", encReg hi), ("lo", encReg lo), ("src", encRm s)])
  | .imul1 s => ("imul1", [("src", encRm s)])
  | .imul d s1 s2 => ("imul", [("dst", opt encRm d), ("src1", encRm s1), ("src2", encOperand s2)])
  | .div s => ("div", [("src", encRm s)])
  | .idiv s => ("idiv", [("src", encRm s)])
  | .test a b => ("test", [("a", encRm a), ("b", encOperand b)])
  | .and d s => ("and", [("dst", encRm d), ("src", encOperand s)])
  | .not d => ("not", [("dst", encRm d)])
  | .or d s => ("or", [("dst", encRm d), ("src", encOperand s)])
  | .xor d s => ("xor", [("dst", encRm d), ("src", encOperand s)])
  | .shl d c => ("shl", [("dst", encRm d), ("count", encCount c)])
  | .shr d c => ("shr", [("dst", encRm d), ("count", encCount c)])
  | .sar d c => ("sar", [("dst", encRm d), ("count", encCount c)])
  | .shld d s c => ("shld", [("dst", encRm d), ("src", encReg s), ("count", encCount c)])
  | .shrd d s c => ("shrd", [("dst", encRm d), ("src", encReg s), ("count", encCount c)])
  | .rol d c => ("rol", [("dst", encRm d), ("count", encCount c)])
  | .ror d c => ("ror", [("dst", encRm d), ("count", encCount c)])
  | .rcl d c => ("rcl", [("dst", encRm d), ("count", encCount c)])
  | .rcr d c => ("rcr", [("dst", encRm d), ("count", encCount c)])
  | .bswap d => ("bswap", [("dst", encReg d)])
  | .tzcnt d s => ("tzcnt", [("dst", encReg d), ("src", encRm s)])
  | .lzcnt d s => ("lzcnt", [("dst", encReg d), ("src", encRm s)])
  | .bsf d s => ("bsf", [("dst", encReg d), ("src", encRm s)])
  | .bsr d s => ("bsr", [("dst", encReg d), ("src", encRm s)])
  | .popcnt d s => ("popcnt", [("dst", encReg d), ("src", encRm s)])
  | .bt a b => ("bt", [("a", encRm a), ("b", encOperand b)])
  | .bts d s => ("bts", [("dst", encRm d), ("src", encOperand s)])
  | .btr d s => ("btr", [("dst", encRm d), ("src", encOperand s)])
  | .btc d s => ("btc", [("dst", encRm d), ("src", encOperand s)])
  | .xchg d s => ("xchg", [("dst", encRm d), ("src", encReg s)])
  | .xadd d s => ("xadd", [("dst", encRm d), ("src", encReg s)])
  | .cmpxchg d s => ("cmpxchg", [("dst", encRm d), ("src", encReg s)])
  | .cmpxchg16b a => ("cmpxchg16b", [("addr", encAddr a)])
  | .rorx d s i => ("rorx", [("dst", encReg d), ("src", encRm s), ("imm", encConst i)])
  | .shlx d s c => ("shlx", [("dst", encReg d), ("src", encRm s), ("count", encReg c)])
  | .shrx d s c => ("shrx", [("dst", encReg d), ("src", encRm s), ("count", encReg c)])
  | .sarx d s c => ("sarx", [("dst", encReg d), ("src", encRm s), ("count", encReg c)])
  | .cld => ("cld", [])
  | .std => ("std", [])
  | .jcc cc l => ("jcc", [("cc", .str (condName cc)), ("target", .str l)])
  | .jrcxz l => ("jrcxz", [("target", .str l)])
  | .jmp t nt => ("jmp", [("target", encTarget t), ("notrack", .bool nt)])
  | .call t nt => ("call", [("target", encTarget t), ("notrack", .bool nt)])
  | .ret => ("ret", [])
  | .ud2 => ("ud2", [])
  | .hlt => ("hlt", [])
  | .endbr64 => ("endbr64", [])
  | .nop n => ("nop", [("length", nat n)])
  | .nopalign a p => ("nopalign", [("alignment", nat a), ("pad", opt nat p)])
  | .prefetch h a => ("prefetch", [("hint", .str (hintName h)), ("addr", encAddr a)])
  | .mfence => ("mfence", [])

/-- The mnemonic (Kraken's constructor name) and fields of a vector operation. -/
def encAvxOperation {w} : AvxOperation w → String × List (String × Json)
  | .movups d s => ("movups", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .vmovups d s => ("vmovups", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .movaps d s => ("movaps", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .vmovaps d s => ("vmovaps", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .movapd d s => ("movapd", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .vmovdqa d s => ("vmovdqa", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .subps d s => ("subps", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .addps d s => ("addps", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .andps d s => ("andps", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .andpd d s => ("andpd", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .andnps d s => ("andnps", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .andnpd d s => ("andnpd", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .orps d s => ("orps", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .orpd d s => ("orpd", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .xorps d s => ("xorps", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .xorpd d s => ("xorpd", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .movdqu d s => ("movdqu", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .movdqa d s => ("movdqa", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .paddd d s => ("paddd", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .pand d s => ("pand", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .pandn d s => ("pandn", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .por d s => ("por", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .pxor d s => ("pxor", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .pshufb d s => ("pshufb", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .pshufd d s i => ("pshufd", [("dst", encAvxRm d), ("src", encAvxRm s), ("imm", encConst i)])
  | .palignr d s i => ("palignr", [("dst", encAvxRm d), ("src", encAvxRm s), ("imm", encConst i)])
  | .pblendw d s i => ("pblendw", [("dst", encAvxRm d), ("src", encAvxRm s), ("imm", encConst i)])
  | .movIn n d s => ("movIn", [("srcSize", encWidth n), ("dst", encAvxReg d), ("src", encRm s)])
  | .movOut n d s => ("movOut", [("dstSize", encWidth n), ("dst", encRm d), ("src", encAvxReg s)])
  | .movq d s => ("movq", [("dst", encAvxReg d), ("src", encAvxReg s)])
  | .movss d s => ("movss", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .movsd d s => ("movsd", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .addss d s => ("addss", [("dst", encAvxReg d), ("src", encAvxRm s)])
  | .addsd d s => ("addsd", [("dst", encAvxReg d), ("src", encAvxRm s)])
  | .subss d s => ("subss", [("dst", encAvxReg d), ("src", encAvxRm s)])
  | .subsd d s => ("subsd", [("dst", encAvxReg d), ("src", encAvxRm s)])
  | .mulss d s => ("mulss", [("dst", encAvxReg d), ("src", encAvxRm s)])
  | .mulsd d s => ("mulsd", [("dst", encAvxReg d), ("src", encAvxRm s)])
  | .divss d s => ("divss", [("dst", encAvxReg d), ("src", encAvxRm s)])
  | .divsd d s => ("divsd", [("dst", encAvxReg d), ("src", encAvxRm s)])
  | .sqrtss d s => ("sqrtss", [("dst", encAvxReg d), ("src", encAvxRm s)])
  | .sqrtsd d s => ("sqrtsd", [("dst", encAvxReg d), ("src", encAvxRm s)])
  | .minss d s => ("minss", [("dst", encAvxReg d), ("src", encAvxRm s)])
  | .minsd d s => ("minsd", [("dst", encAvxReg d), ("src", encAvxRm s)])
  | .maxss d s => ("maxss", [("dst", encAvxReg d), ("src", encAvxRm s)])
  | .maxsd d s => ("maxsd", [("dst", encAvxReg d), ("src", encAvxRm s)])
  | .cvtss2sd d s => ("cvtss2sd", [("dst", encAvxReg d), ("src", encAvxRm s)])
  | .cvtsd2ss d s => ("cvtsd2ss", [("dst", encAvxReg d), ("src", encAvxRm s)])
  | .ucomiss a b => ("ucomiss", [("a", encAvxReg a), ("b", encAvxRm b)])
  | .ucomisd a b => ("ucomisd", [("a", encAvxReg a), ("b", encAvxRm b)])
  | .comiss a b => ("comiss", [("a", encAvxReg a), ("b", encAvxRm b)])
  | .comisd a b => ("comisd", [("a", encAvxReg a), ("b", encAvxRm b)])
  | .cvtsi2ss n d s => ("cvtsi2ss", [("srcSize", encWidth n), ("dst", encAvxReg d), ("src", encRm s)])
  | .cvtsi2sd n d s => ("cvtsi2sd", [("srcSize", encWidth n), ("dst", encAvxReg d), ("src", encRm s)])
  | .cvttss2si n d s => ("cvttss2si", [("dstSize", encWidth n), ("dst", encReg d), ("src", encAvxRm s)])
  | .cvttsd2si n d s => ("cvttsd2si", [("dstSize", encWidth n), ("dst", encReg d), ("src", encAvxRm s)])
  | .vfmadd132ss d s2 s3 => ("vfmadd132ss", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfmadd132sd d s2 s3 => ("vfmadd132sd", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfmadd213ss d s2 s3 => ("vfmadd213ss", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfmadd213sd d s2 s3 => ("vfmadd213sd", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfmadd231ss d s2 s3 => ("vfmadd231ss", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfmadd231sd d s2 s3 => ("vfmadd231sd", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfmsub132ss d s2 s3 => ("vfmsub132ss", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfmsub132sd d s2 s3 => ("vfmsub132sd", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfmsub213ss d s2 s3 => ("vfmsub213ss", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfmsub213sd d s2 s3 => ("vfmsub213sd", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfmsub231ss d s2 s3 => ("vfmsub231ss", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfmsub231sd d s2 s3 => ("vfmsub231sd", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfnmadd132ss d s2 s3 => ("vfnmadd132ss", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfnmadd132sd d s2 s3 => ("vfnmadd132sd", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfnmadd213ss d s2 s3 => ("vfnmadd213ss", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfnmadd213sd d s2 s3 => ("vfnmadd213sd", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfnmadd231ss d s2 s3 => ("vfnmadd231ss", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfnmadd231sd d s2 s3 => ("vfnmadd231sd", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfnmsub132ss d s2 s3 => ("vfnmsub132ss", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfnmsub132sd d s2 s3 => ("vfnmsub132sd", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfnmsub213ss d s2 s3 => ("vfnmsub213ss", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfnmsub213sd d s2 s3 => ("vfnmsub213sd", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfnmsub231ss d s2 s3 => ("vfnmsub231ss", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vfnmsub231sd d s2 s3 => ("vfnmsub231sd", [("dst", encAvxReg d), ("src2", encAvxReg s2), ("src3", encAvxRm s3)])
  | .vmovdqu d s => ("vmovdqu", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .vmovIn n d s => ("vmovIn", [("srcSize", encWidth n), ("dst", encAvxReg d), ("src", encRm s)])
  | .vmovOut n d s => ("vmovOut", [("dstSize", encWidth n), ("dst", encRm d), ("src", encAvxReg s)])
  | .vmovq d s => ("vmovq", [("dst", encAvxReg d), ("src", encAvxReg s)])
  | .vzeroupper => ("vzeroupper", [])
  | .sha256rnds2 d s => ("sha256rnds2", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .sha256msg1 d s => ("sha256msg1", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .sha256msg2 d s => ("sha256msg2", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .vmovdqu32 d s => ("vmovdqu32", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .vmovdqa32 d s => ("vmovdqa32", [("dst", encAvxRm d), ("src", encAvxRm s)])
  | .vpaddd d s1 s2 => ("vpaddd", [("dst", encAvxRm d), ("src1", encAvxRm s1), ("src2", encAvxRm s2)])
  | .vprord d s i => ("vprord", [("dst", encAvxRm d), ("src", encAvxRm s), ("imm", encConst i)])
  | .vpsrld d s i => ("vpsrld", [("dst", encAvxRm d), ("src", encAvxRm s), ("imm", encConst i)])
  | .vpternlogd d s2 s3 i =>
    ("vpternlogd", [("dst", encAvxRm d), ("src2", encAvxRm s2), ("src3", encAvxRm s3), ("imm", encConst i)])
  | .vpshufb d s1 s2 => ("vpshufb", [("dst", encAvxRm d), ("src1", encAvxRm s1), ("src2", encAvxRm s2)])
  | .vshufps d s1 s2 i =>
    ("vshufps", [("dst", encAvxRm d), ("src1", encAvxRm s1), ("src2", encAvxRm s2), ("imm", encConst i)])
  | .vpermi2q d s1 s2 => ("vpermi2q", [("dst", encAvxRm d), ("src1", encAvxRm s1), ("src2", encAvxRm s2)])
  | .vpermi2d d s1 s2 => ("vpermi2d", [("dst", encAvxRm d), ("src1", encAvxRm s1), ("src2", encAvxRm s2)])
  | .vinserti64x4 d s1 s2 i =>
    ("vinserti64x4", [("dst", encAvxRm d), ("src1", encAvxRm s1), ("src2", encAvxRm s2), ("imm", encConst i)])

/-- An instruction: `{"op": mnemonic, "size": operation size, "addrSize": address size,
"lock": bool, ...operands}` for a regular instruction, and `{"op": mnemonic, "vsize": 128 | 256 |
512, "addrSize": address size, ...operands}` for a vector one. -/
def encInstr : Instr → Json
  | .regular aw w op lock =>
    let (m, fs) := encOperation op
    obj ([("op", .str m), ("size", encWidth w), ("addrSize", encWidth aw), ("lock", .bool lock)] ++ fs)
  | .avx aw w op =>
    let (m, fs) := encAvxOperation op
    obj ([("op", .str m), ("vsize", encAvxWidth w), ("addrSize", encWidth aw)] ++ fs)

/-! ## Decoding -/

def decWidth (j : Json) : Except String Width := do
  let n ← getNat j
  match widthTable.lookup n with
  | some w => .ok w
  | none => .error s!"invalid width {n} (expected 8, 16, 32 or 64)"

def decAvxWidth (j : Json) : Except String AvxWidth := do
  let n ← getNat j
  match avxWidthTable.lookup n with
  | some w => .ok w
  | none => .error s!"invalid vector width {n} (expected 128, 256 or 512)"

def decReg (w : Width) (j : Json) : Except String (Reg w) := do
  let s ← getStr j
  match regOf w s with
  | some r => .ok r
  | none => .error s!"{quoteUser s} is not a {w.bits}-bit general-purpose register"

def decReg64 (j : Json) : Except String Reg64 := do
  let s ← getStr j
  match lowOfW64 s with
  | some r => .ok r
  | none => .error s!"{quoteUser s} is not a 64-bit general-purpose register"

def decAvxReg (w : AvxWidth) (j : Json) : Except String (AvxReg w) := do
  let s ← getStr j
  match avxRegOf w s with
  | some r => .ok r
  | none => .error s!"{quoteUser s} is not a {w.bits}-bit vector register"

/-- A base register: a 64-bit register or `"rip"`. -/
def decBase (j : Json) : Except String RegOrRip := do
  let s ← getStr j
  if s == "rip" then return .rip
  match lowOfW64 s with
  | some r => .ok (.reg r)
  | none => .error s!"{quoteUser s} is not a base register (a 64-bit register or \"rip\")"

def decInt64 (j : Json) : Except String Int64 := do
  let i ← getIntIn (-2 ^ 63) (2 ^ 63) j
  return Int64.ofInt i

mutual
def decConst : Json → Except String ConstExpr
  | .arr ⟨[.str op, a, b]⟩ => do
    let a' ← withCtx "[1]" (decConst a)
    let b' ← withCtx "[2]" (decConst b)
    match op with
    | "add" => return .add a' b'
    | "sub" => return .sub a' b'
    | _ => .error s!"unknown constant operator {quoteUser op} (expected \"add\" or \"sub\")"
  | .str s => match s with
    | "before_current_instruction" => .ok .before_current_instruction
    | "after_current_instruction" => .ok .after_current_instruction
    | _ => .error s!"unknown constant {quoteUser s}"
  | .num n => do return .int64 (← decInt64 (.num n))
  | .obj kvs => decConstObj (.obj kvs)
  | _ => .error "expected a constant: an integer, {\"label\": …}, {\"sym\": …, \"modifier\": …}, \
      a position string or [\"add\"|\"sub\", a, b]"

def decConstObj (j : Json) : Except String ConstExpr :=
  match lookup? j "label" with
  | some l => do
    checkKeys j ["label"]
    return .label (← withCtx "label" (getStr l))
  | none => do
    checkKeys j ["sym", "modifier"]
    let s ← fieldAs j "sym" getStr
    let m ← fieldAs j "modifier" (getEnum modTable "relocation modifier")
    return .sym m s
end

def decScale (j : Json) : Except String Width := do
  match (← getNat j) with
  | 1 => return .W8 | 2 => return .W16 | 4 => return .W32 | 8 => return .W64
  | n => throw s!"invalid scale {n} (expected 1, 2, 4 or 8)"

def decIndex (j : Json) : Except String AddrIndex := do
  checkKeys j ["reg", "scale"]
  return { reg := ← fieldAs j "reg" decReg64, scale := ← fieldAs j "scale" decScale }

def decAddr (j : Json) : Except String AddrExpr := do
  checkKeys j ["base", "index", "disp", "seg"]
  let base ← fieldOpt j "base" decBase
  let idx ← fieldOpt j "index" decIndex
  let disp ← fieldD j "disp" (.int64 0) decConst
  let seg ← fieldOpt j "seg" (getEnum segTable "segment")
  return { base, idx, disp, seg }

/-- `{"mem": address}`. -/
def decMem (j : Json) : Except String AddrExpr := do
  checkKeys j ["mem"]
  fieldAs j "mem" decAddr

def decRm (w : Width) (j : Json) : Except String (RegOrMem w) :=
  if isStr j then return .reg (← decReg w j) else return .mem (← decMem j)

def decAvxRm (w : AvxWidth) (j : Json) : Except String (AvxRegOrMem w) :=
  if isStr j then return .avx (← decAvxReg w j) else return .mem (← decMem j)

/-- `{"imm": const}`. -/
def decImm (j : Json) : Except String ConstExpr := do
  checkKeys j ["imm"]
  fieldAs j "imm" decConst

def decOperand (w : Width) (j : Json) : Except String (Operand w) :=
  if isStr j then return .regOrMem (.reg (← decReg w j))
  else match lookup? j "imm" with
    | some _ => return .imm (← decImm j)
    | none => return .regOrMem (.mem (← decMem j))

def decCount (j : Json) : Except String ShiftCountExpr :=
  if isStr j then do
    let s ← getStr j
    if s == "cl" then return .cl
    else throw s!"invalid shift count {quoteUser s} (expected \"cl\" or an immediate)"
  else return .imm8 (← decImm j)

def decTarget (j : Json) : Except String RelRegOrMem :=
  if isStr j then return .reg (← decReg .W64 j)
  else match lookup? j "rel" with
    | some _ => do
      checkKeys j ["rel"]
      return .rel (← fieldAs j "rel" decConst)
    | none => return .mem (← decMem j)

/-- The keys every regular instruction may have. -/
def instrKeys : List String := ["op", "size", "addrSize", "lock"]

/-- The keys every vector instruction may have. -/
def avxInstrKeys : List String := ["op", "vsize", "addrSize"]

section
variable (j : Json)

/-- Decode a regular operation of width `w` named `m` from the instruction object `j`. -/
def decOperation (w : Width) (m : String) : Except String (Operation w) :=
  let keys (ks : List String) := checkKeys j (instrKeys ++ ks)
  let dst := fieldAs j "dst" (decRm w)
  let dstR := fieldAs j "dst" (decReg w)
  let src := fieldAs j "src" (decOperand w)
  let srcRm := fieldAs j "src" (decRm w)
  let srcR := fieldAs j "src" (decReg w)
  let count := fieldAs j "count" decCount
  let cc := fieldAs j "cc" (getEnum condTable "condition code")
  let binop (f : Dst w → Operand w → Operation w) : Except String (Operation w) := do
    keys ["dst", "src"]; return f (← dst) (← src)
  let regRm (f : Reg w → RegOrMem w → Operation w) : Except String (Operation w) := do
    keys ["dst", "src"]; return f (← dstR) (← srcRm)
  let unary (f : Dst w → Operation w) : Except String (Operation w) := do
    keys ["dst"]; return f (← dst)
  let unarySrc (f : RegOrMem w → Operation w) : Except String (Operation w) := do
    keys ["src"]; return f (← srcRm)
  let shift (f : Dst w → ShiftCountExpr → Operation w) : Except String (Operation w) := do
    keys ["dst", "count"]; return f (← dst) (← count)
  let shiftD (f : Dst w → Reg w → ShiftCountExpr → Operation w) : Except String (Operation w) := do
    keys ["dst", "src", "count"]; return f (← dst) (← srcR) (← count)
  let rmReg (f : Dst w → Reg w → Operation w) : Except String (Operation w) := do
    keys ["dst", "src"]; return f (← dst) (← srcR)
  let cmpLike (f : RegOrMem w → Operand w → Operation w) : Except String (Operation w) := do
    keys ["a", "b"]; return f (← fieldAs j "a" (decRm w)) (← fieldAs j "b" (decOperand w))
  let bmi (f : Reg w → RegOrMem w → Reg w → Operation w) : Except String (Operation w) := do
    keys ["dst", "src", "count"]; return f (← dstR) (← srcRm) (← fieldAs j "count" (decReg w))
  let nullary (op : Operation w) : Except String (Operation w) := do keys []; return op
  let ext (f : ∀ {w'}, Dst w → RegOrMem w' → Operation w) : Except String (Operation w) := do
    keys ["dst", "srcSize", "src"]
    let w' ← fieldAs j "srcSize" decWidth
    return f (← dst) (← fieldAs j "src" (decRm w'))
  let branch (f : RelRegOrMem → Bool → Operation w) : Except String (Operation w) := do
    keys ["target", "notrack"]
    return f (← fieldAs j "target" decTarget) (← fieldD j "notrack" false getBool)
  match m with
  | "mov" => binop .mov
  | "movsx" => ext .movsx
  | "movzx" => ext .movzx
  | "push" => do keys ["src"]; return .push (← src)
  | "pop" => unary .pop
  | "leave" => nullary .leave
  | "setcc" => do keys ["cc", "dst"]; return .setcc (← cc) (← dst)
  | "cmovcc" => do keys ["cc", "dst", "src"]; return .cmovcc (← cc) (← dstR) (← srcRm)
  | "cbw" => nullary .cbw
  | "cwd" => nullary .cwd
  | "movs" => do keys ["rep"]; return .movs (← fieldAs j "rep" getBool)
  | "stos" => do keys ["rep"]; return .stos (← fieldAs j "rep" getBool)
  | "lea" => do keys ["dst", "addr"]; return .lea (← dstR) (← fieldAs j "addr" decAddr)
  | "add" => binop .add
  | "adc" => binop .adc
  | "adcx" => regRm .adcx
  | "adox" => regRm .adox
  | "inc" => unary .inc
  | "dec" => unary .dec
  | "neg" => unary .neg
  | "sub" => binop .sub
  | "sbb" => binop .sbb
  | "cmp" => cmpLike .cmp
  | "mul" => unarySrc .mul
  | "mulx" => do
    keys ["hi", "lo", "src"]
    return .mulx (← fieldAs j "hi" (decReg w)) (← fieldAs j "lo" (decReg w)) (← srcRm)
  | "imul1" => unarySrc .imul1
  | "imul" => do
    keys ["dst", "src1", "src2"]
    return .imul (← fieldOpt j "dst" (decRm w)) (← fieldAs j "src1" (decRm w))
      (← fieldAs j "src2" (decOperand w))
  | "div" => unarySrc .div
  | "idiv" => unarySrc .idiv
  | "test" => cmpLike .test
  | "and" => binop .and
  | "not" => unary .not
  | "or" => binop .or
  | "xor" => binop .xor
  | "shl" => shift .shl
  | "shr" => shift .shr
  | "sar" => shift .sar
  | "shld" => shiftD .shld
  | "shrd" => shiftD .shrd
  | "rol" => shift .rol
  | "ror" => shift .ror
  | "rcl" => shift .rcl
  | "rcr" => shift .rcr
  | "bswap" => do keys ["dst"]; return .bswap (← dstR)
  | "tzcnt" => regRm .tzcnt
  | "lzcnt" => regRm .lzcnt
  | "bsf" => regRm .bsf
  | "bsr" => regRm .bsr
  | "popcnt" => regRm .popcnt
  | "bt" => cmpLike .bt
  | "bts" => binop .bts
  | "btr" => binop .btr
  | "btc" => binop .btc
  | "xchg" => rmReg .xchg
  | "xadd" => rmReg .xadd
  | "cmpxchg" => rmReg .cmpxchg
  | "cmpxchg16b" => do keys ["addr"]; return .cmpxchg16b (← fieldAs j "addr" decAddr)
  | "rorx" => do keys ["dst", "src", "imm"]; return .rorx (← dstR) (← srcRm) (← fieldAs j "imm" decConst)
  | "shlx" => bmi .shlx
  | "shrx" => bmi .shrx
  | "sarx" => bmi .sarx
  | "cld" => nullary .cld
  | "std" => nullary .std
  | "jcc" => do keys ["cc", "target"]; return .jcc (← cc) (← fieldAs j "target" getStr)
  | "jrcxz" => do keys ["target"]; return .jrcxz (← fieldAs j "target" getStr)
  | "jmp" => branch .jmp
  | "call" => branch .call
  | "ret" => nullary .ret
  | "ud2" => nullary .ud2
  | "hlt" => nullary .hlt
  | "endbr64" => nullary .endbr64
  | "nop" => do keys ["length"]; return .nop (← fieldAs j "length" getNat)
  | "nopalign" => do
    keys ["alignment", "pad"]
    return .nopalign (← fieldAs j "alignment" getNat) (← fieldOpt j "pad" getNat)
  | "prefetch" => do
    keys ["hint", "addr"]
    return .prefetch (← fieldAs j "hint" (getEnum hintTable "prefetch hint")) (← fieldAs j "addr" decAddr)
  | "mfence" => nullary .mfence
  | _ => .error s!"unknown instruction {quoteUser m}"

/-- Decode a vector operation of width `w` named `m` from the instruction object `j`. -/
def decAvxOperation (w : AvxWidth) (m : String) : Except String (AvxOperation w) :=
  let keys (ks : List String) := checkKeys j (avxInstrKeys ++ ks)
  let two {v} (f : AvxDst v → AvxRegOrMem v → AvxOperation w) : Except String (AvxOperation w) := do
    keys ["dst", "src"]
    return f (← fieldAs j "dst" (decAvxRm v)) (← fieldAs j "src" (decAvxRm v))
  let twoImm (f : AvxDst w → AvxRegOrMem w → ConstExpr → AvxOperation w) :
      Except String (AvxOperation w) := do
    keys ["dst", "src", "imm"]
    return f (← fieldAs j "dst" (decAvxRm w)) (← fieldAs j "src" (decAvxRm w))
      (← fieldAs j "imm" decConst)
  let three (f : AvxDst w → AvxRegOrMem w → AvxRegOrMem w → AvxOperation w) :
      Except String (AvxOperation w) := do
    keys ["dst", "src1", "src2"]
    return f (← fieldAs j "dst" (decAvxRm w)) (← fieldAs j "src1" (decAvxRm w))
      (← fieldAs j "src2" (decAvxRm w))
  let moveIn (f : (n : Width) → AvxReg w → RegOrMem n → AvxOperation w) :
      Except String (AvxOperation w) := do
    keys ["srcSize", "dst", "src"]
    let n ← fieldAs j "srcSize" decWidth
    return f n (← fieldAs j "dst" (decAvxReg w)) (← fieldAs j "src" (decRm n))
  let moveOut (f : (n : Width) → Dst n → AvxReg w → AvxOperation w) :
      Except String (AvxOperation w) := do
    keys ["dstSize", "dst", "src"]
    let n ← fieldAs j "dstSize" decWidth
    return f n (← fieldAs j "dst" (decRm n)) (← fieldAs j "src" (decAvxReg w))
  let regReg (f : AvxReg w → AvxReg w → AvxOperation w) : Except String (AvxOperation w) := do
    keys ["dst", "src"]
    return f (← fieldAs j "dst" (decAvxReg w)) (← fieldAs j "src" (decAvxReg w))
  -- The scalar SSE operations and conversions: 128-bit registers whatever `w`.
  let scalar (f : AvxReg .W128 → AvxRegOrMem .W128 → AvxOperation w) :
      Except String (AvxOperation w) := do
    keys ["dst", "src"]
    return f (← fieldAs j "dst" (decAvxReg .W128)) (← fieldAs j "src" (decAvxRm .W128))
  -- The FMA3 scalar fused multiply-adds: 128-bit registers whatever `w`.
  let fma (f : AvxReg .W128 → AvxReg .W128 → AvxRegOrMem .W128 → AvxOperation w) :
      Except String (AvxOperation w) := do
    keys ["dst", "src2", "src3"]
    return f (← fieldAs j "dst" (decAvxReg .W128)) (← fieldAs j "src2" (decAvxReg .W128))
      (← fieldAs j "src3" (decAvxRm .W128))
  let compare (f : AvxReg .W128 → AvxRegOrMem .W128 → AvxOperation w) :
      Except String (AvxOperation w) := do
    keys ["a", "b"]
    return f (← fieldAs j "a" (decAvxReg .W128)) (← fieldAs j "b" (decAvxRm .W128))
  let cvtIn (f : (n : Width) → AvxReg .W128 → RegOrMem n → AvxOperation w) :
      Except String (AvxOperation w) := do
    keys ["srcSize", "dst", "src"]
    let n ← fieldAs j "srcSize" decWidth
    return f n (← fieldAs j "dst" (decAvxReg .W128)) (← fieldAs j "src" (decRm n))
  let cvtOut (f : (n : Width) → Reg n → AvxRegOrMem .W128 → AvxOperation w) :
      Except String (AvxOperation w) := do
    keys ["dstSize", "dst", "src"]
    let n ← fieldAs j "dstSize" decWidth
    return f n (← fieldAs j "dst" (decReg n)) (← fieldAs j "src" (decAvxRm .W128))
  match m with
  | "movups" => two .movups
  | "vmovups" => two .vmovups
  | "movaps" => two .movaps
  | "vmovaps" => two .vmovaps
  | "movapd" => two .movapd
  | "vmovdqa" => two .vmovdqa
  | "subps" => two .subps
  | "addps" => two .addps
  | "andps" => two .andps
  | "andpd" => two .andpd
  | "andnps" => two .andnps
  | "andnpd" => two .andnpd
  | "orps" => two .orps
  | "orpd" => two .orpd
  | "xorps" => two .xorps
  | "xorpd" => two .xorpd
  | "movdqu" => two .movdqu
  | "movdqa" => two .movdqa
  | "paddd" => two .paddd
  | "pand" => two .pand
  | "pandn" => two .pandn
  | "por" => two .por
  | "pxor" => two .pxor
  | "pshufb" => two .pshufb
  | "pshufd" => twoImm .pshufd
  | "palignr" => twoImm .palignr
  | "pblendw" => twoImm .pblendw
  | "movIn" => moveIn .movIn
  | "movOut" => moveOut .movOut
  | "movq" => regReg .movq
  | "movss" => two .movss
  | "movsd" => two .movsd
  | "addss" => scalar .addss
  | "addsd" => scalar .addsd
  | "subss" => scalar .subss
  | "subsd" => scalar .subsd
  | "mulss" => scalar .mulss
  | "mulsd" => scalar .mulsd
  | "divss" => scalar .divss
  | "divsd" => scalar .divsd
  | "sqrtss" => scalar .sqrtss
  | "sqrtsd" => scalar .sqrtsd
  | "minss" => scalar .minss
  | "minsd" => scalar .minsd
  | "maxss" => scalar .maxss
  | "maxsd" => scalar .maxsd
  | "cvtss2sd" => scalar .cvtss2sd
  | "cvtsd2ss" => scalar .cvtsd2ss
  | "ucomiss" => compare .ucomiss
  | "ucomisd" => compare .ucomisd
  | "comiss" => compare .comiss
  | "comisd" => compare .comisd
  | "cvtsi2ss" => cvtIn .cvtsi2ss
  | "cvtsi2sd" => cvtIn .cvtsi2sd
  | "cvttss2si" => cvtOut .cvttss2si
  | "cvttsd2si" => cvtOut .cvttsd2si
  | "vfmadd132ss" => fma .vfmadd132ss
  | "vfmadd132sd" => fma .vfmadd132sd
  | "vfmadd213ss" => fma .vfmadd213ss
  | "vfmadd213sd" => fma .vfmadd213sd
  | "vfmadd231ss" => fma .vfmadd231ss
  | "vfmadd231sd" => fma .vfmadd231sd
  | "vfmsub132ss" => fma .vfmsub132ss
  | "vfmsub132sd" => fma .vfmsub132sd
  | "vfmsub213ss" => fma .vfmsub213ss
  | "vfmsub213sd" => fma .vfmsub213sd
  | "vfmsub231ss" => fma .vfmsub231ss
  | "vfmsub231sd" => fma .vfmsub231sd
  | "vfnmadd132ss" => fma .vfnmadd132ss
  | "vfnmadd132sd" => fma .vfnmadd132sd
  | "vfnmadd213ss" => fma .vfnmadd213ss
  | "vfnmadd213sd" => fma .vfnmadd213sd
  | "vfnmadd231ss" => fma .vfnmadd231ss
  | "vfnmadd231sd" => fma .vfnmadd231sd
  | "vfnmsub132ss" => fma .vfnmsub132ss
  | "vfnmsub132sd" => fma .vfnmsub132sd
  | "vfnmsub213ss" => fma .vfnmsub213ss
  | "vfnmsub213sd" => fma .vfnmsub213sd
  | "vfnmsub231ss" => fma .vfnmsub231ss
  | "vfnmsub231sd" => fma .vfnmsub231sd
  | "vmovdqu" => two .vmovdqu
  | "vmovIn" => moveIn .vmovIn
  | "vmovOut" => moveOut .vmovOut
  | "vmovq" => regReg .vmovq
  | "vzeroupper" => do keys []; return .vzeroupper
  | "sha256rnds2" => two .sha256rnds2
  | "sha256msg1" => two .sha256msg1
  | "sha256msg2" => two .sha256msg2
  | "vmovdqu32" => two .vmovdqu32
  | "vmovdqa32" => two .vmovdqa32
  | "vpaddd" => three .vpaddd
  | "vprord" => twoImm .vprord
  | "vpsrld" => twoImm .vpsrld
  | "vpternlogd" => do
    keys ["dst", "src2", "src3", "imm"]
    return .vpternlogd (← fieldAs j "dst" (decAvxRm w)) (← fieldAs j "src2" (decAvxRm w))
      (← fieldAs j "src3" (decAvxRm w)) (← fieldAs j "imm" decConst)
  | "vpshufb" => three .vpshufb
  | "vshufps" => do
    keys ["dst", "src1", "src2", "imm"]
    return .vshufps (← fieldAs j "dst" (decAvxRm w)) (← fieldAs j "src1" (decAvxRm w))
      (← fieldAs j "src2" (decAvxRm w)) (← fieldAs j "imm" decConst)
  | "vpermi2q" => three .vpermi2q
  | "vpermi2d" => three .vpermi2d
  | "vinserti64x4" => do
    keys ["dst", "src1", "src2", "imm"]
    return .vinserti64x4 (← fieldAs j "dst" (decAvxRm w)) (← fieldAs j "src1" (decAvxRm w))
      (← fieldAs j "src2" (decAvxRm .W256)) (← fieldAs j "imm" decConst)
  | _ => .error s!"unknown vector instruction {quoteUser m}"

end

/-- Decode an instruction (see `encInstr`). A `vsize` field makes it a vector instruction. -/
def decInstr (j : Json) : Except String Instr := do
  let m ← fieldAs j "op" getStr
  withCtx s!"({m.replace pathSep "\\u0001"})" do
  let aw ← fieldD j "addrSize" .W64 decWidth
  match lookup? j "vsize" with
  | some _ =>
    let w ← fieldAs j "vsize" decAvxWidth
    return .avx aw w (← decAvxOperation j w m)
  | none =>
    let w ← fieldAs j "size" decWidth
    let lock ← fieldD j "lock" false getBool
    return .regular aw w (← decOperation j w m) lock

end X86Asm.JsonFmt.X64
