/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Json.Basic
public import Kraken.AArch64.Syntax

/-!
# JSON encoding of Kraken's AArch64 instructions

`encInstr`/`decInstr` and their parts encode Kraken's AArch64 `Instr` and everything in it:
registers by name (`"x3"`, `"w3"`, `"sp"`, `"wsp"`, `"xzr"`, `"wzr"`), constant expressions
(`encConst`), shifted and extended register operands, arithmetic immediates, memory addresses,
literals, and every operation of `Operation` under its Kraken constructor name (`"ADD_e"`,
`"LDR"`, `"B_cond"`, …) with its fields under Kraken's parameter names. An operation whose
constructor takes the width `{w}` carries it as `"size": 32 | 64`; the others (`LDRB`, `SMULH`,
`ADRP`, `B`, …) have a fixed width and no `"size"`. `docs/ASM-aarch64.md` ("JSON on AArch64")
describes the format and the `aarch64` branch of `schema/program.schema.json` is its JSON Schema.
`decInstr (encInstr i) = .ok i` for every instruction is proved in
`AArch64Asm.Json.RoundTripAArch64`.

The codec covers the whole AST, including the forms the checker refuses (literal loads, and the
relocation operators out of their places): those are valid JSON that the checker refuses. (The
TLS-descriptor call marker, `.tlsdesccall s`, is an item, `{"tlsdesccall": "s"}`, of the
target-independent format, not an instruction.) A base-register
address (`[Xn|SP]`) is `{"base": …}`. The one field not under Kraken's parameter name is the
operation of `ATOMIC`/`ATOMICB`/`ATOMICH`, `"operation"` (Kraken's `op`, which the mnemonic's
key `"op"` takes).

Decoding checks only what the types need: register names of the width `"size"` gives (or that the
position fixes), the stack pointer only where the position allows it and the zero register only
where that allows it, integers in range, known names, no unknown fields. Whether an instruction is
encodable (immediate ranges, logical-immediate patterns, index widths) is the checker's job.
-/

@[expose] public section

open Lean
open VerifiedAsm VerifiedAsm.JsonFmt
open Kraken.AArch64

namespace AArch64Asm.JsonFmt.A64

/-! ## Register names -/

/-- The 64-bit name of a general-purpose register (`x0` … `x30`). -/
def xName : XReg → String
  | .X0 => "x0"
  | .X1 => "x1"
  | .X2 => "x2"
  | .X3 => "x3"
  | .X4 => "x4"
  | .X5 => "x5"
  | .X6 => "x6"
  | .X7 => "x7"
  | .X8 => "x8"
  | .X9 => "x9"
  | .X10 => "x10"
  | .X11 => "x11"
  | .X12 => "x12"
  | .X13 => "x13"
  | .X14 => "x14"
  | .X15 => "x15"
  | .X16 => "x16"
  | .X17 => "x17"
  | .X18 => "x18"
  | .X19 => "x19"
  | .X20 => "x20"
  | .X21 => "x21"
  | .X22 => "x22"
  | .X23 => "x23"
  | .X24 => "x24"
  | .X25 => "x25"
  | .X26 => "x26"
  | .X27 => "x27"
  | .X28 => "x28"
  | .X29 => "x29"
  | .X30 => "x30"

/-- The 32-bit name of a general-purpose register (`w0` … `w30`). -/
def wName : XReg → String
  | .X0 => "w0"
  | .X1 => "w1"
  | .X2 => "w2"
  | .X3 => "w3"
  | .X4 => "w4"
  | .X5 => "w5"
  | .X6 => "w6"
  | .X7 => "w7"
  | .X8 => "w8"
  | .X9 => "w9"
  | .X10 => "w10"
  | .X11 => "w11"
  | .X12 => "w12"
  | .X13 => "w13"
  | .X14 => "w14"
  | .X15 => "w15"
  | .X16 => "w16"
  | .X17 => "w17"
  | .X18 => "w18"
  | .X19 => "w19"
  | .X20 => "w20"
  | .X21 => "w21"
  | .X22 => "w22"
  | .X23 => "w23"
  | .X24 => "w24"
  | .X25 => "w25"
  | .X26 => "w26"
  | .X27 => "w27"
  | .X28 => "w28"
  | .X29 => "w29"
  | .X30 => "w30"

/-- The register with the given 64-bit name. -/
def xOf : String → Option XReg
  | "x0" => some .X0
  | "x1" => some .X1
  | "x2" => some .X2
  | "x3" => some .X3
  | "x4" => some .X4
  | "x5" => some .X5
  | "x6" => some .X6
  | "x7" => some .X7
  | "x8" => some .X8
  | "x9" => some .X9
  | "x10" => some .X10
  | "x11" => some .X11
  | "x12" => some .X12
  | "x13" => some .X13
  | "x14" => some .X14
  | "x15" => some .X15
  | "x16" => some .X16
  | "x17" => some .X17
  | "x18" => some .X18
  | "x19" => some .X19
  | "x20" => some .X20
  | "x21" => some .X21
  | "x22" => some .X22
  | "x23" => some .X23
  | "x24" => some .X24
  | "x25" => some .X25
  | "x26" => some .X26
  | "x27" => some .X27
  | "x28" => some .X28
  | "x29" => some .X29
  | "x30" => some .X30
  | _ => none

/-- The register with the given 32-bit name. -/
def wOf : String → Option XReg
  | "w0" => some .X0
  | "w1" => some .X1
  | "w2" => some .X2
  | "w3" => some .X3
  | "w4" => some .X4
  | "w5" => some .X5
  | "w6" => some .X6
  | "w7" => some .X7
  | "w8" => some .X8
  | "w9" => some .X9
  | "w10" => some .X10
  | "w11" => some .X11
  | "w12" => some .X12
  | "w13" => some .X13
  | "w14" => some .X14
  | "w15" => some .X15
  | "w16" => some .X16
  | "w17" => some .X17
  | "w18" => some .X18
  | "w19" => some .X19
  | "w20" => some .X20
  | "w21" => some .X21
  | "w22" => some .X22
  | "w23" => some .X23
  | "w24" => some .X24
  | "w25" => some .X25
  | "w26" => some .X26
  | "w27" => some .X27
  | "w28" => some .X28
  | "w29" => some .X29
  | "w30" => some .X30
  | _ => none

/-- A register's name in a position where register 31 is the stack pointer: `x0` … `x30` and
`sp` at 64 bits, `w0` … `w30` and `wsp` at 32 bits. -/
def spName {w : RegWidth} : RegOrSp w → String
  | .low (.reg r) .W64 => xName r
  | .low .SP .W64 => "sp"
  | .low (.reg r) .W32 => wName r
  | .low .SP .W32 => "wsp"

/-- A register's name in a position where register 31 is the zero register: `x0` … `x30` and
`xzr` at 64 bits, `w0` … `w30` and `wzr` at 32 bits. -/
def zrName {w : RegWidth} : RegOrZr w → String
  | .low (.reg r) .W64 => xName r
  | .low .XZR .W64 => "xzr"
  | .low (.reg r) .W32 => wName r
  | .low .XZR .W32 => "wzr"

/-- The register of width `w` with the given name, where register 31 is the stack pointer. -/
def spOf : (w : RegWidth) → String → Option (RegOrSp w)
  | .W64, s => match xOf s with
    | some r => some (.low (.reg r) .W64)
    | none => if s == "sp" then some (.low .SP .W64) else none
  | .W32, s => match wOf s with
    | some r => some (.low (.reg r) .W32)
    | none => if s == "wsp" then some (.low .SP .W32) else none

/-- The register of width `w` with the given name, where register 31 is the zero register. -/
def zrOf : (w : RegWidth) → String → Option (RegOrZr w)
  | .W64, s => match xOf s with
    | some r => some (.low (.reg r) .W64)
    | none => if s == "xzr" then some (.low .XZR .W64) else none
  | .W32, s => match wOf s with
    | some r => some (.low (.reg r) .W32)
    | none => if s == "wzr" then some (.low .XZR .W32) else none

/-- A register of either width (an extended or index register), where register 31 is the zero
register: its name gives the width. -/
def zrwOf (s : String) : Option RegOrZrW :=
  match zrOf .W64 s with
  | some r => some ⟨.W64, r⟩
  | none => (zrOf .W32 s).map (⟨.W32, ·⟩)

/-! ## Enumerations -/

def widthBits : RegWidth → Nat
  | .W32 => 32
  | .W64 => 64

def condTable : List (String × CondCode) :=
  [("eq", .EQ), ("ne", .NE), ("cs", .CS), ("cc", .CC), ("mi", .MI), ("pl", .PL), ("vs", .VS),
   ("vc", .VC), ("hi", .HI), ("ls", .LS), ("ge", .GE), ("lt", .LT), ("gt", .GT), ("le", .LE),
   ("al", .AL), ("nv", .NV)]

def condName : CondCode → String
  | .EQ => "eq" | .NE => "ne" | .CS => "cs" | .CC => "cc" | .MI => "mi" | .PL => "pl"
  | .VS => "vs" | .VC => "vc" | .HI => "hi" | .LS => "ls" | .GE => "ge" | .LT => "lt"
  | .GT => "gt" | .LE => "le" | .AL => "al" | .NV => "nv"

/-- GOT entries (`GotEntry`), by their Kraken names. -/
def entryTable : List (String × GotEntry) :=
  [("got", .got), ("gottprel", .gottprel), ("tlsdesc", .tlsdesc)]

def entryName : GotEntry → String
  | .got => "got" | .gottprel => "gottprel" | .tlsdesc => "tlsdesc"

def shiftTable : List (String × ShiftType) :=
  [("lsl", .LSL), ("lsr", .LSR), ("asr", .ASR), ("ror", .ROR)]

def shiftName : ShiftType → String
  | .LSL => "lsl" | .LSR => "lsr" | .ASR => "asr" | .ROR => "ror"

def extendTable : List (String × ExtendType) :=
  [("uxtb", .UXTB), ("sxtb", .SXTB), ("uxth", .UXTH), ("sxth", .SXTH), ("uxtw", .UXTW),
   ("sxtw", .SXTW), ("uxtx", .UXTX), ("sxtx", .SXTX)]

def extendName : ExtendType → String
  | .UXTB => "uxtb" | .SXTB => "sxtb" | .UXTH => "uxth" | .SXTH => "sxth"
  | .UXTW => "uxtw" | .SXTW => "sxtw" | .UXTX => "uxtx" | .SXTX => "sxtx"

def memExtendTable : List (String × MemExtendType) :=
  [("uxtw", .UXTW), ("sxtw", .SXTW), ("uxtx", .UXTX), ("sxtx", .SXTX)]

def memExtendName : MemExtendType → String
  | .UXTW => "uxtw" | .SXTW => "sxtw" | .UXTX => "uxtx" | .SXTX => "sxtx"

def indexTable : List (String × Index) := [("pre", .Pre), ("post", .Post)]

def indexName : Index → String
  | .Pre => "pre" | .Post => "post"

def prefetchTable : List (String × PrefetchOp) :=
  [("pldl1keep", .pldl1keep), ("pldl1strm", .pldl1strm), ("pldl2keep", .pldl2keep),
   ("pldl2strm", .pldl2strm), ("pldl3keep", .pldl3keep), ("pldl3strm", .pldl3strm),
   ("plil1keep", .plil1keep), ("plil1strm", .plil1strm), ("plil2keep", .plil2keep),
   ("plil2strm", .plil2strm), ("plil3keep", .plil3keep), ("plil3strm", .plil3strm),
   ("pstl1keep", .pstl1keep), ("pstl1strm", .pstl1strm), ("pstl2keep", .pstl2keep),
   ("pstl2strm", .pstl2strm), ("pstl3keep", .pstl3keep), ("pstl3strm", .pstl3strm)]

def prefetchName : PrefetchOp → String
  | .pldl1keep => "pldl1keep" | .pldl1strm => "pldl1strm" | .pldl2keep => "pldl2keep"
  | .pldl2strm => "pldl2strm" | .pldl3keep => "pldl3keep" | .pldl3strm => "pldl3strm"
  | .plil1keep => "plil1keep" | .plil1strm => "plil1strm" | .plil2keep => "plil2keep"
  | .plil2strm => "plil2strm" | .plil3keep => "plil3keep" | .plil3strm => "plil3strm"
  | .pstl1keep => "pstl1keep" | .pstl1strm => "pstl1strm" | .pstl2keep => "pstl2keep"
  | .pstl2strm => "pstl2strm" | .pstl3keep => "pstl3keep" | .pstl3strm => "pstl3strm"

def btiTable : List (String × BTITargets) := [("c", .C), ("j", .J), ("jc", .JC)]

def btiName : BTITargets → String
  | .C => "c" | .J => "j" | .JC => "jc"

def keyTable : List (String × PACKey) := [("a", .A), ("b", .B)]

def keyName : PACKey → String
  | .A => "a" | .B => "b"

def sysRegTable : List (String × SysReg) := [("tpidr_el0", .TPIDR_EL0)]

def sysRegName : SysReg → String
  | .TPIDR_EL0 => "tpidr_el0"

def barrierTable : List (String × BarrierOp) :=
  [("oshld", .OSHLD), ("oshst", .OSHST), ("osh", .OSH), ("nshld", .NSHLD), ("nshst", .NSHST),
    ("nsh", .NSH), ("ishld", .ISHLD), ("ishst", .ISHST), ("ish", .ISH), ("ld", .LD), ("st", .ST),
    ("sy", .SY)]

def barrierName : BarrierOp → String
  | .OSHLD => "oshld" | .OSHST => "oshst" | .OSH => "osh" | .NSHLD => "nshld" | .NSHST => "nshst"
  | .NSH => "nsh" | .ISHLD => "ishld" | .ISHST => "ishst" | .ISH => "ish" | .LD => "ld"
  | .ST => "st" | .SY => "sy"

/-- An atomic memory operation (`ldadd`, `ldclr`, `ldeor`, `ldset`, `swp`). -/
def atomicOpTable : List (String × AtomicOp) :=
  [("add", .ADD), ("clr", .CLR), ("eor", .EOR), ("set", .SET), ("swp", .SWP)]

def atomicOpName : AtomicOp → String
  | .ADD => "add" | .CLR => "clr" | .EOR => "eor" | .SET => "set" | .SWP => "swp"

/-- The ordering of an atomic memory operation or compare and swap (no suffix, `a`, `l`, `al`). -/
def atomicOrderTable : List (String × AtomicOrder) :=
  [("plain", .plain), ("acquire", .acquire), ("release", .release),
    ("acquire_release", .acquireRelease)]

def atomicOrderName : AtomicOrder → String
  | .plain => "plain" | .acquire => "acquire" | .release => "release"
  | .acquireRelease => "acquire_release"

/-- The amount of an arithmetic extend, `#0` … `#4`. -/
def extendAmountTable : List (Nat × ExtendAmount) :=
  [(0, .E0), (1, .E1), (2, .E2), (3, .E3), (4, .E4)]

def extendAmountNat : ExtendAmount → Nat
  | .E0 => 0 | .E1 => 1 | .E2 => 2 | .E3 => 3 | .E4 => 4

/-- The amount of an index register's shift, `#0` … `#3`. -/
def memExtendAmountTable : List (Nat × MemExtendAmount) :=
  [(0, .E0), (1, .E1), (2, .E2), (3, .E3)]

def memExtendAmountNat : MemExtendAmount → Nat
  | .E0 => 0 | .E1 => 1 | .E2 => 2 | .E3 => 3

/-- An arithmetic immediate's shift, `lsl #0` or `lsl #12`. -/
def immShiftTable : List (Nat × ImmShift) := [(0, .S0), (12, .S12)]

def immShiftNat : ImmShift → Nat
  | .S0 => 0 | .S12 => 12

/-! ## Encoding -/

/-- An operation width, `32` or `64`. -/
def encWidth (w : RegWidth) : Json := nat (widthBits w)

def encSp {w : RegWidth} (r : RegOrSp w) : Json := .str (spName r)

def encZr {w : RegWidth} (r : RegOrZr w) : Json := .str (zrName r)

/-- A register of either width (an extended or index register): its name. -/
def encZrW (r : RegOrZrW) : Json := encZr r.reg

/-- A constant expression:
* an integer: a JSON number;
* a label: `{"label": "l"}`;
* the relocation operators: the address of a GOT entry, `{"got_entry": "l", "entry": "got" |
  "gottprel" | "tlsdesc"}`, and its low 12 bits, `{"got_entry_lo12": "l", "entry": …}`; bits
  [23:12] and [11:0] of a local-exec offset, `{"tprel_hi12": "l", "addend": n}` and
  `{"tprel_lo12_nc": "l", "addend": n}` (`"addend"` optional, 0 by default);
* `before_current_instruction` / `after_current_instruction`: those strings;
* `a + b` / `a - b`: `["add", a, b]` / `["sub", a, b]`;
* the page and the low 12 bits of a value: `["pg_hi21", e]` and `["lo12", e]`. -/
def encConst : ConstExpr → Json
  | .label l => obj [("label", .str l)]
  | .got_entry e l => obj [("got_entry", .str l), ("entry", .str (entryName e))]
  | .got_entry_lo12 e l => obj [("got_entry_lo12", .str l), ("entry", .str (entryName e))]
  | .tprel_hi12 l a => obj [("tprel_hi12", .str l), ("addend", int a.toInt)]
  | .tprel_lo12_nc l a => obj [("tprel_lo12_nc", .str l), ("addend", int a.toInt)]
  | .int64 i => int i.toInt
  | .before_current_instruction => .str "before_current_instruction"
  | .after_current_instruction => .str "after_current_instruction"
  | .add a b => .arr ⟨[.str "add", encConst a, encConst b]⟩
  | .sub a b => .arr ⟨[.str "sub", encConst a, encConst b]⟩
  | .pg_hi21 e => .arr ⟨[.str "pg_hi21", encConst e]⟩
  | .lo12 e => .arr ⟨[.str "lo12", encConst e]⟩

/-- A shifted register: `{"reg": "x2", "shift": "lsl" | "lsr" | "asr" | "ror", "amount": n}`. -/
def encShiftReg {w : RegWidth} (s : ShiftRegExpr w) : Json :=
  obj [("reg", encZr s.reg), ("shift", .str (shiftName s.shift)), ("amount", int s.amount.toInt)]

/-- An extended register, `{"reg": "w2", "extend": "uxtb" | … | "sxtx", "amount": 0 … 4}`, or an
arithmetic immediate, `{"imm": const, "shift": 0 | 12}`. -/
def encExtOrImm : ExtOrImmReg → Json
  | .ext e => obj [("reg", encZrW e.reg), ("extend", .str (extendName e.ext.type)),
      ("amount", nat (extendAmountNat e.ext.amount))]
  | .imm i => obj [("imm", encConst i.imm), ("shift", nat (immShiftNat i.shift))]

/-- A memory address: an immediate offset, `{"base": "x1" | "sp", "imm": const, "index": null |
"pre" | "post"}`, or a register offset, `{"base": …, "reg": "x2" | "w2", "extend": "uxtw" |
"sxtw" | "uxtx" | "sxtx", "amount": 0 … 3}`. -/
def encAddr (a : AddrExpr) : Json :=
  match a.off with
  | .imm i => obj [("base", encSp a.base), ("imm", encConst i.imm),
      ("index", opt (fun x => .str (indexName x)) i.index)]
  | .reg r => obj [("base", encSp a.base), ("reg", encZrW r.reg),
      ("extend", .str (memExtendName r.ext.type)), ("amount", nat (memExtendAmountNat r.ext.amount))]

/-- An unscaled address (`ldur`, `stur`, …): `{"base": "x1" | "sp", "imm": const}`. -/
def encUnscaled (a : UnscaledAddrExpr) : Json :=
  obj [("base", encSp a.base), ("imm", encConst a.imm)]

/-- A base-register address (`[Xn|SP]`, of the atomic forms): `{"base": "x1" | "sp"}`. -/
def encBase (a : BaseAddrExpr) : Json := obj [("base", encSp a.base)]

/-- An address or a literal: an address (`encAddr`), a PC-relative literal at a label,
`{"literal": "l"}`, a literal-pool value, `{"pool": const}`, or a GOT entry,
`{"got_entry": "l", "entry": "got" | "gottprel" | "tlsdesc"}`. -/
def encAddrOrLit : AddrOrLit → Json
  | .addr a => encAddr a
  | .lit (.addr l) => obj [("literal", .str l.label)]
  | .lit (.pool p) => obj [("pool", encConst p.expr)]
  | .lit (.got_entry e l) => obj [("got_entry", .str l), ("entry", .str (entryName e))]

/-- A move-wide shift: `0`, `16`, `32` or `48`. -/
def encMovShift {w : RegWidth} (s : MovShift w) : Json := nat s.toNat

/-- The mnemonic (Kraken's constructor name) and fields of an operation; `"size"` first for the
constructors that take the width. -/
def encOperation {w : RegWidth} : Operation w → String × List (String × Json)
  | .LDR d s => ("LDR", [("size", encWidth w), ("dst", encZr d), ("src", encAddrOrLit s)])
  | .STR s d => ("STR", [("size", encWidth w), ("src", encZr s), ("dst", encAddr d)])
  | .LDUR d s => ("LDUR", [("size", encWidth w), ("dst", encZr d), ("src", encUnscaled s)])
  | .STUR s d => ("STUR", [("size", encWidth w), ("src", encZr s), ("dst", encUnscaled d)])
  | .LDP d1 d2 s =>
    ("LDP", [("size", encWidth w), ("dst1", encZr d1), ("dst2", encZr d2), ("src", encAddr s)])
  | .STP s1 s2 d =>
    ("STP", [("size", encWidth w), ("src1", encZr s1), ("src2", encZr s2), ("dst", encAddr d)])
  | .LDRB d s => ("LDRB", [("dst", encZr d), ("src", encAddr s)])
  | .LDURB d s => ("LDURB", [("dst", encZr d), ("src", encUnscaled s)])
  | .STRB s d => ("STRB", [("src", encZr s), ("dst", encAddr d)])
  | .STURB s d => ("STURB", [("src", encZr s), ("dst", encUnscaled d)])
  | .LDRSB d s => ("LDRSB", [("size", encWidth w), ("dst", encZr d), ("src", encAddr s)])
  | .LDURSB d s => ("LDURSB", [("size", encWidth w), ("dst", encZr d), ("src", encUnscaled s)])
  | .LDRH d s => ("LDRH", [("dst", encZr d), ("src", encAddr s)])
  | .LDURH d s => ("LDURH", [("dst", encZr d), ("src", encUnscaled s)])
  | .STRH s d => ("STRH", [("src", encZr s), ("dst", encAddr d)])
  | .STURH s d => ("STURH", [("src", encZr s), ("dst", encUnscaled d)])
  | .LDRSH d s => ("LDRSH", [("size", encWidth w), ("dst", encZr d), ("src", encAddr s)])
  | .LDURSH d s => ("LDURSH", [("size", encWidth w), ("dst", encZr d), ("src", encUnscaled s)])
  | .LDRSW d s => ("LDRSW", [("dst", encZr d), ("src", encAddrOrLit s)])
  | .LDURSW d s => ("LDURSW", [("dst", encZr d), ("src", encUnscaled s)])
  | .LDPSW d1 d2 s => ("LDPSW", [("dst1", encZr d1), ("dst2", encZr d2), ("src", encAddr s)])
  | .ADD_e d a b =>
    ("ADD_e", [("size", encWidth w), ("dst", encSp d), ("src1", encSp a), ("src2", encExtOrImm b)])
  | .ADD_s d a b =>
    ("ADD_s", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encShiftReg b)])
  | .ADDS_e d a b =>
    ("ADDS_e", [("size", encWidth w), ("dst", encZr d), ("src1", encSp a), ("src2", encExtOrImm b)])
  | .ADDS_s d a b =>
    ("ADDS_s", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encShiftReg b)])
  | .SUB_e d a b =>
    ("SUB_e", [("size", encWidth w), ("dst", encSp d), ("src1", encSp a), ("src2", encExtOrImm b)])
  | .SUB_s d a b =>
    ("SUB_s", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encShiftReg b)])
  | .SUBS_e d a b =>
    ("SUBS_e", [("size", encWidth w), ("dst", encZr d), ("src1", encSp a), ("src2", encExtOrImm b)])
  | .SUBS_s d a b =>
    ("SUBS_s", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encShiftReg b)])
  | .ADC d a b => ("ADC", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encZr b)])
  | .ADCS d a b => ("ADCS", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encZr b)])
  | .SBC d a b => ("SBC", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encZr b)])
  | .SBCS d a b => ("SBCS", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encZr b)])
  | .SDIV d a b => ("SDIV", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encZr b)])
  | .UDIV d a b => ("UDIV", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encZr b)])
  | .MADD d a b c => ("MADD", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a),
      ("src2", encZr b), ("src3", encZr c)])
  | .MSUB d a b c => ("MSUB", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a),
      ("src2", encZr b), ("src3", encZr c)])
  | .SMULH d a b => ("SMULH", [("dst", encZr d), ("src1", encZr a), ("src2", encZr b)])
  | .UMULH d a b => ("UMULH", [("dst", encZr d), ("src1", encZr a), ("src2", encZr b)])
  | .SMADDL d a b c =>
    ("SMADDL", [("dst", encZr d), ("src1", encZr a), ("src2", encZr b), ("src3", encZr c)])
  | .UMADDL d a b c =>
    ("UMADDL", [("dst", encZr d), ("src1", encZr a), ("src2", encZr b), ("src3", encZr c)])
  | .SMSUBL d a b c =>
    ("SMSUBL", [("dst", encZr d), ("src1", encZr a), ("src2", encZr b), ("src3", encZr c)])
  | .UMSUBL d a b c =>
    ("UMSUBL", [("dst", encZr d), ("src1", encZr a), ("src2", encZr b), ("src3", encZr c)])
  | .AND_i d a i => ("AND_i", [("size", encWidth w), ("dst", encSp d), ("src1", encZr a), ("imm", encConst i)])
  | .AND_s d a b =>
    ("AND_s", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encShiftReg b)])
  | .ANDS_i d a i => ("ANDS_i", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("imm", encConst i)])
  | .ANDS_s d a b =>
    ("ANDS_s", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encShiftReg b)])
  | .ORR_i d a i => ("ORR_i", [("size", encWidth w), ("dst", encSp d), ("src1", encZr a), ("imm", encConst i)])
  | .ORR_s d a b =>
    ("ORR_s", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encShiftReg b)])
  | .ORN_s d a b =>
    ("ORN_s", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encShiftReg b)])
  | .EOR_i d a i => ("EOR_i", [("size", encWidth w), ("dst", encSp d), ("src1", encZr a), ("imm", encConst i)])
  | .EOR_s d a b =>
    ("EOR_s", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encShiftReg b)])
  | .EON_s d a b =>
    ("EON_s", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encShiftReg b)])
  | .BIC_s d a b =>
    ("BIC_s", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encShiftReg b)])
  | .BICS_s d a b =>
    ("BICS_s", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encShiftReg b)])
  | .BFM d s r k => ("BFM", [("size", encWidth w), ("dst", encZr d), ("src", encZr s),
      ("immr", nat r), ("imms", nat k)])
  | .SBFM d s r k => ("SBFM", [("size", encWidth w), ("dst", encZr d), ("src", encZr s),
      ("immr", nat r), ("imms", nat k)])
  | .UBFM d s r k => ("UBFM", [("size", encWidth w), ("dst", encZr d), ("src", encZr s),
      ("immr", nat r), ("imms", nat k)])
  | .CLZ d s => ("CLZ", [("size", encWidth w), ("dst", encZr d), ("src", encZr s)])
  | .CLS d s => ("CLS", [("size", encWidth w), ("dst", encZr d), ("src", encZr s)])
  | .RBIT d s => ("RBIT", [("size", encWidth w), ("dst", encZr d), ("src", encZr s)])
  | .REV d s => ("REV", [("size", encWidth w), ("dst", encZr d), ("src", encZr s)])
  | .REV16 d s => ("REV16", [("size", encWidth w), ("dst", encZr d), ("src", encZr s)])
  | .REV32 d s => ("REV32", [("dst", encZr d), ("src", encZr s)])
  | .EXTR d a b l => ("EXTR", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a),
      ("src2", encZr b), ("lsb", nat l)])
  | .MOVZ d i s => ("MOVZ", [("size", encWidth w), ("dst", encZr d), ("imm", encConst i),
      ("shift", encMovShift s)])
  | .MOVK d i s => ("MOVK", [("size", encWidth w), ("dst", encZr d), ("imm", encConst i),
      ("shift", encMovShift s)])
  | .MOVN d i s => ("MOVN", [("size", encWidth w), ("dst", encZr d), ("imm", encConst i),
      ("shift", encMovShift s)])
  | .LSLV d a b => ("LSLV", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encZr b)])
  | .LSRV d a b => ("LSRV", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encZr b)])
  | .ASRV d a b => ("ASRV", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encZr b)])
  | .RORV d a b => ("RORV", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a), ("src2", encZr b)])
  | .CSEL d a b c => ("CSEL", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a),
      ("src2", encZr b), ("cond", .str (condName c))])
  | .CSINC d a b c => ("CSINC", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a),
      ("src2", encZr b), ("cond", .str (condName c))])
  | .CSINV d a b c => ("CSINV", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a),
      ("src2", encZr b), ("cond", .str (condName c))])
  | .CSNEG d a b c => ("CSNEG", [("size", encWidth w), ("dst", encZr d), ("src1", encZr a),
      ("src2", encZr b), ("cond", .str (condName c))])
  | .CCMP_reg a b f c => ("CCMP_reg", [("size", encWidth w), ("src1", encZr a), ("src2", encZr b),
      ("nzcv", nat f), ("cond", .str (condName c))])
  | .CCMP_imm a i f c => ("CCMP_imm", [("size", encWidth w), ("src1", encZr a), ("imm", nat i),
      ("nzcv", nat f), ("cond", .str (condName c))])
  | .CCMN_reg a b f c => ("CCMN_reg", [("size", encWidth w), ("src1", encZr a), ("src2", encZr b),
      ("nzcv", nat f), ("cond", .str (condName c))])
  | .CCMN_imm a i f c => ("CCMN_imm", [("size", encWidth w), ("src1", encZr a), ("imm", nat i),
      ("nzcv", nat f), ("cond", .str (condName c))])
  | .ADR d t => ("ADR", [("dst", encZr d), ("target", encConst t)])
  | .ADRP d t => ("ADRP", [("dst", encZr d), ("target", encConst t)])
  | .B t => ("B", [("target", encConst t)])
  | .B_cond c t => ("B_cond", [("cond", .str (condName c)), ("target", encConst t)])
  | .BL t => ("BL", [("target", encConst t)])
  | .BLR t => ("BLR", [("target", encZr t)])
  | .BR t => ("BR", [("target", encZr t)])
  | .RET t => ("RET", [("target", encZr t)])
  | .RETA k => ("RETA", [("key", .str (keyName k))])
  | .CBZ r t => ("CBZ", [("size", encWidth w), ("reg", encZr r), ("target", encConst t)])
  | .CBNZ r t => ("CBNZ", [("size", encWidth w), ("reg", encZr r), ("target", encConst t)])
  | .TBZ r b t => ("TBZ", [("size", encWidth w), ("reg", encZr r), ("bit", nat b), ("target", encConst t)])
  | .TBNZ r b t => ("TBNZ", [("size", encWidth w), ("reg", encZr r), ("bit", nat b), ("target", encConst t)])
  | .NOP => ("NOP", [("size", encWidth w)])
  | .PRFM p a => ("PRFM", [("prfop", .str (prefetchName p)), ("addr", encAddr a)])
  | .BTI t => ("BTI", [("targets", opt (fun x => .str (btiName x)) t)])
  | .PACISP k => ("PACISP", [("key", .str (keyName k))])
  | .AUTISP k => ("AUTISP", [("key", .str (keyName k))])
  | .MRS d s => ("MRS", [("dst", encZr d), ("sysreg", .str (sysRegName s))])
  | .BRK i => ("BRK", [("imm", nat i.toNat)])
  | .UDF i => ("UDF", [("imm", nat i.toNat)])
  | .DMB o => ("DMB", [("opt", .str (barrierName o))])
  | .CLREX => ("CLREX", [])
  | .LDAR d s => ("LDAR", [("size", encWidth w), ("dst", encZr d), ("src", encBase s)])
  | .LDARB d s => ("LDARB", [("dst", encZr d), ("src", encBase s)])
  | .LDARH d s => ("LDARH", [("dst", encZr d), ("src", encBase s)])
  | .LDAPR d s => ("LDAPR", [("size", encWidth w), ("dst", encZr d), ("src", encBase s)])
  | .LDAPRB d s => ("LDAPRB", [("dst", encZr d), ("src", encBase s)])
  | .LDAPRH d s => ("LDAPRH", [("dst", encZr d), ("src", encBase s)])
  | .STLR s d => ("STLR", [("size", encWidth w), ("src", encZr s), ("dst", encBase d)])
  | .STLRB s d => ("STLRB", [("src", encZr s), ("dst", encBase d)])
  | .STLRH s d => ("STLRH", [("src", encZr s), ("dst", encBase d)])
  | .LDXR d s => ("LDXR", [("size", encWidth w), ("dst", encZr d), ("src", encBase s)])
  | .LDXRB d s => ("LDXRB", [("dst", encZr d), ("src", encBase s)])
  | .LDXRH d s => ("LDXRH", [("dst", encZr d), ("src", encBase s)])
  | .LDAXR d s => ("LDAXR", [("size", encWidth w), ("dst", encZr d), ("src", encBase s)])
  | .LDAXRB d s => ("LDAXRB", [("dst", encZr d), ("src", encBase s)])
  | .LDAXRH d s => ("LDAXRH", [("dst", encZr d), ("src", encBase s)])
  | .LDXP d1 d2 s =>
    ("LDXP", [("size", encWidth w), ("dst1", encZr d1), ("dst2", encZr d2), ("src", encBase s)])
  | .LDAXP d1 d2 s =>
    ("LDAXP", [("size", encWidth w), ("dst1", encZr d1), ("dst2", encZr d2), ("src", encBase s)])
  | .STXR st s d =>
    ("STXR", [("size", encWidth w), ("status", encZr st), ("src", encZr s), ("dst", encBase d)])
  | .STXRB st s d => ("STXRB", [("status", encZr st), ("src", encZr s), ("dst", encBase d)])
  | .STXRH st s d => ("STXRH", [("status", encZr st), ("src", encZr s), ("dst", encBase d)])
  | .STLXR st s d =>
    ("STLXR", [("size", encWidth w), ("status", encZr st), ("src", encZr s), ("dst", encBase d)])
  | .STLXRB st s d => ("STLXRB", [("status", encZr st), ("src", encZr s), ("dst", encBase d)])
  | .STLXRH st s d => ("STLXRH", [("status", encZr st), ("src", encZr s), ("dst", encBase d)])
  | .STXP st s1 s2 d => ("STXP", [("size", encWidth w), ("status", encZr st), ("src1", encZr s1),
      ("src2", encZr s2), ("dst", encBase d)])
  | .STLXP st s1 s2 d => ("STLXP", [("size", encWidth w), ("status", encZr st), ("src1", encZr s1),
      ("src2", encZr s2), ("dst", encBase d)])
  | .ATOMIC o r s d a => ("ATOMIC", [("size", encWidth w), ("operation", .str (atomicOpName o)),
      ("order", .str (atomicOrderName r)), ("src", encZr s), ("dst", encZr d), ("addr", encBase a)])
  | .ATOMICB o r s d a => ("ATOMICB", [("operation", .str (atomicOpName o)),
      ("order", .str (atomicOrderName r)), ("src", encZr s), ("dst", encZr d), ("addr", encBase a)])
  | .ATOMICH o r s d a => ("ATOMICH", [("operation", .str (atomicOpName o)),
      ("order", .str (atomicOrderName r)), ("src", encZr s), ("dst", encZr d), ("addr", encBase a)])
  | .CAS r c n a => ("CAS", [("size", encWidth w), ("order", .str (atomicOrderName r)),
      ("cmp", encZr c), ("new", encZr n), ("addr", encBase a)])
  | .CASB r c n a => ("CASB", [("order", .str (atomicOrderName r)), ("cmp", encZr c),
      ("new", encZr n), ("addr", encBase a)])
  | .CASH r c n a => ("CASH", [("order", .str (atomicOrderName r)), ("cmp", encZr c),
      ("new", encZr n), ("addr", encBase a)])
  | .CASP r c1 c2 n1 n2 a => ("CASP", [("size", encWidth w), ("order", .str (atomicOrderName r)),
      ("cmp1", encZr c1), ("cmp2", encZr c2), ("new1", encZr n1), ("new2", encZr n2),
      ("addr", encBase a)])

/-- An instruction: `{"op": mnemonic, "size": 32 | 64, ...fields}`, with `"size"` only for the
constructors that take the width (`encOperation`). -/
def encInstr (i : Instr) : Json :=
  let (m, fs) := encOperation i.operation
  obj (("op", .str m) :: fs)

/-! ## Decoding -/

def decWidth (j : Json) : Except String RegWidth := do
  match (← getNat j) with
  | 32 => return .W32
  | 64 => return .W64
  | n => throw s!"invalid size {n} (expected 32 or 64)"

def decSp (w : RegWidth) (j : Json) : Except String (RegOrSp w) := do
  let s ← getStr j
  match spOf w s with
  | some r => .ok r
  | none => .error s!"{quoteUser s} is not a {widthBits w}-bit general-purpose register or \
      {match w with | .W32 => "wsp" | .W64 => "sp"}"

def decZr (w : RegWidth) (j : Json) : Except String (RegOrZr w) := do
  let s ← getStr j
  match zrOf w s with
  | some r => .ok r
  | none => .error s!"{quoteUser s} is not a {widthBits w}-bit general-purpose register or \
      {match w with | .W32 => "wzr" | .W64 => "xzr"}"

/-- A register of either width, where register 31 is the zero register. -/
def decZrW (j : Json) : Except String RegOrZrW := do
  let s ← getStr j
  match zrwOf s with
  | some r => .ok r
  | none => .error s!"{quoteUser s} is not a general-purpose register or the zero register \
      (x0-x30, xzr, w0-w30, wzr)"

def decInt64 (j : Json) : Except String Int64 := do
  let i ← getIntIn (-2 ^ 63) (2 ^ 63) j
  return Int64.ofInt i

/-- A 16-bit immediate (`brk`, `udf`): an integer in `[0, 2 ^ 16)`. -/
def decImm16 (j : Json) : Except String (BitVec 16) := do
  let n ← getNat j
  if h : n < 2 ^ 16 then return ⟨⟨n, h⟩⟩ else throw s!"integer {n} out of range [0, 65536)"

/-- One of a fixed list of integer values. -/
def getNatEnum {α} (table : List (Nat × α)) (what : String) (j : Json) : Except String α := do
  let n ← getNat j
  match table.lookup n with
  | some a => .ok a
  | none => .error s!"invalid {what} {n} (expected one of {table.map (·.1)})"

/-- A GOT entry operator's object, `{k: "l", "entry": …}`: the entry and the symbol. -/
def decEntry (j : Json) (k : String) : Except String (GotEntry × Kraken.Label) := do
  checkKeys j [k, "entry"]
  return (← fieldAs j "entry" (getEnum entryTable "GOT entry"), ← fieldAs j k getStr)

/-- A local-exec operator's object, `{k: "l", "addend": n}`: the symbol and the addend. -/
def decTprel (j : Json) (k : String) : Except String (Kraken.Label × Int64) := do
  checkKeys j [k, "addend"]
  return (← fieldAs j k getStr, ← fieldD j "addend" 0 decInt64)

def decConstObj (j : Json) : Except String ConstExpr :=
  if (lookup? j "label").isSome then do
    checkKeys j ["label"]
    return .label (← fieldAs j "label" getStr)
  else if (lookup? j "got_entry").isSome then do
    let (e, l) ← decEntry j "got_entry"
    return .got_entry e l
  else if (lookup? j "got_entry_lo12").isSome then do
    let (e, l) ← decEntry j "got_entry_lo12"
    return .got_entry_lo12 e l
  else if (lookup? j "tprel_hi12").isSome then do
    let (l, a) ← decTprel j "tprel_hi12"
    return .tprel_hi12 l a
  else if (lookup? j "tprel_lo12_nc").isSome then do
    let (l, a) ← decTprel j "tprel_lo12_nc"
    return .tprel_lo12_nc l a
  else .error "expected a constant object with one of the fields \"label\", \"got_entry\", \
    \"got_entry_lo12\", \"tprel_hi12\" and \"tprel_lo12_nc\""

def decConst : Json → Except String ConstExpr
  | .arr ⟨[.str op, a, b]⟩ => do
    let a' ← withCtx "[1]" (decConst a)
    let b' ← withCtx "[2]" (decConst b)
    match op with
    | "add" => return .add a' b'
    | "sub" => return .sub a' b'
    | _ => .error s!"unknown constant operator {quoteUser op} with two operands (expected \"add\" \
        or \"sub\")"
  | .arr ⟨[.str op, a]⟩ => do
    let a' ← withCtx "[1]" (decConst a)
    match op with
    | "pg_hi21" => return .pg_hi21 a'
    | "lo12" => return .lo12 a'
    | _ => .error s!"unknown constant operator {quoteUser op} with one operand (expected \
        \"pg_hi21\" or \"lo12\")"
  | .str s => match s with
    | "before_current_instruction" => .ok .before_current_instruction
    | "after_current_instruction" => .ok .after_current_instruction
    | _ => .error s!"unknown constant {quoteUser s}"
  | .num n => do return .int64 (← decInt64 (.num n))
  | .obj kvs => decConstObj (.obj kvs)
  | _ => .error "expected a constant: an integer, {\"label\": …}, a relocation operator \
      ({\"got_entry\": …}, {\"got_entry_lo12\": …}, {\"tprel_hi12\": …} or \
      {\"tprel_lo12_nc\": …}), a position string, [\"add\"|\"sub\", a, b] or \
      [\"pg_hi21\"|\"lo12\", a]"

/-- A shifted register (`encShiftReg`), or a register name alone for `lsl #0`. -/
def decShiftReg (w : RegWidth) (j : Json) : Except String (ShiftRegExpr w) :=
  if isStr j then return { reg := ← decZr w j, amount := 0, shift := .LSL }
  else do
    checkKeys j ["reg", "shift", "amount"]
    let reg ← fieldAs j "reg" (decZr w)
    let shift ← fieldD j "shift" .LSL (getEnum shiftTable "shift")
    let amount ← fieldD j "amount" 0 decInt64
    return { reg, amount, shift }

/-- An extended register or an arithmetic immediate (`encExtOrImm`): an object with `"imm"` is
an immediate. -/
def decExtOrImm (j : Json) : Except String ExtOrImmReg :=
  match lookup? j "imm" with
  | some _ => do
    checkKeys j ["imm", "shift"]
    let imm ← fieldAs j "imm" decConst
    let shift ← fieldD j "shift" .S0 (getNatEnum immShiftTable "immediate shift")
    return .imm { imm, shift }
  | none => do
    checkKeys j ["reg", "extend", "amount"]
    let reg ← fieldAs j "reg" decZrW
    let type ← fieldAs j "extend" (getEnum extendTable "extend")
    let amount ← fieldD j "amount" .E0 (getNatEnum extendAmountTable "extend amount")
    return .ext { reg, ext := { type, amount } }

/-- A memory address (`encAddr`): an object with `"reg"` has a register offset. -/
def decAddr (j : Json) : Except String AddrExpr :=
  match lookup? j "reg" with
  | some _ => do
    checkKeys j ["base", "reg", "extend", "amount"]
    let base ← fieldAs j "base" (decSp .W64)
    let reg ← fieldAs j "reg" decZrW
    let type ← fieldD j "extend" .UXTX (getEnum memExtendTable "index extend")
    let amount ← fieldD j "amount" .E0 (getNatEnum memExtendAmountTable "index shift")
    return { base, off := .reg { reg, ext := { type, amount } } }
  | none => do
    checkKeys j ["base", "imm", "index"]
    let base ← fieldAs j "base" (decSp .W64)
    let imm ← fieldD j "imm" (.int64 0) decConst
    let index ← fieldOpt j "index" (getEnum indexTable "index mode")
    return { base, off := .imm { imm, index } }

/-- A base-register address (`encBase`). -/
def decBase (j : Json) : Except String BaseAddrExpr := do
  checkKeys j ["base"]
  return { base := ← fieldAs j "base" (decSp .W64) }

def decUnscaled (j : Json) : Except String UnscaledAddrExpr := do
  checkKeys j ["base", "imm"]
  let base ← fieldAs j "base" (decSp .W64)
  let imm ← fieldD j "imm" (.int64 0) decConst
  return { base, imm }

/-- An address or a literal (`encAddrOrLit`). -/
def decAddrOrLit (j : Json) : Except String AddrOrLit :=
  match lookup? j "literal" with
  | some _ => do
    checkKeys j ["literal"]
    return .lit (.addr { label := ← fieldAs j "literal" getStr })
  | none => match lookup? j "pool" with
    | some _ => do
      checkKeys j ["pool"]
      return .lit (.pool { expr := ← fieldAs j "pool" decConst })
    | none => match lookup? j "got_entry" with
      | some _ => do
        let (e, l) ← decEntry j "got_entry"
        return .lit (.got_entry e l)
      | none => return .addr (← decAddr j)

/-- The move-wide shift of width `w` by `n` bits. -/
def movShiftOf : (w : RegWidth) → Nat → Except String (MovShift w)
  | _, 0 => .ok .LSL0
  | _, 16 => .ok .LSL16
  | .W64, 32 => .ok .LSL32
  | .W64, 48 => .ok .LSL48
  | .W32, n => .error s!"invalid shift {n} for size 32 (expected 0 or 16)"
  | .W64, n => .error s!"invalid shift {n} (expected 0, 16, 32 or 48)"

def decMovShift (w : RegWidth) (j : Json) : Except String (MovShift w) := do
  movShiftOf w (← getNat j)

section
variable (j : Json)

/-- Decode the operation named `m` from the instruction object `j`, with its width: `"size"` for
the constructors that take it, the constructor's own otherwise. -/
def decOperation (m : String) : Except String Instr :=
  let keys (ks : List String) := checkKeys j ("op" :: ks)
  let sized (ks : List String) (f : (w : RegWidth) → Except String (Operation w)) :
      Except String Instr := do
    keys ("size" :: ks)
    let w ← fieldAs j "size" decWidth
    return ⟨w, ← f w⟩
  let fixed (w : RegWidth) (ks : List String) (x : Except String (Operation w)) :
      Except String Instr := do
    keys ks
    return ⟨w, ← x⟩
  let zr (k : String) (w : RegWidth) := fieldAs j k (decZr w)
  let sp (k : String) (w : RegWidth) := fieldAs j k (decSp w)
  let cst (k : String) := fieldAs j k decConst
  let num (k : String) := fieldAs j k getNat
  let cond := fieldAs j "cond" (getEnum condTable "condition code")
  let key := fieldAs j "key" (getEnum keyTable "key")
  let addr (k : String) := fieldAs j k decAddr
  let uaddr (k : String) := fieldAs j k decUnscaled
  let load (f : (w : RegWidth) → RegOrZr w → AddrExpr → Operation w) :=
    sized ["dst", "src"] fun w => do return f w (← zr "dst" w) (← addr "src")
  let loadU (f : (w : RegWidth) → RegOrZr w → UnscaledAddrExpr → Operation w) :=
    sized ["dst", "src"] fun w => do return f w (← zr "dst" w) (← uaddr "src")
  let store (f : (w : RegWidth) → RegOrZr w → AddrExpr → Operation w) :=
    sized ["src", "dst"] fun w => do return f w (← zr "src" w) (← addr "dst")
  let storeU (f : (w : RegWidth) → RegOrZr w → UnscaledAddrExpr → Operation w) :=
    sized ["src", "dst"] fun w => do return f w (← zr "src" w) (← uaddr "dst")
  let load32 (f : RegOrZr .W32 → AddrExpr → Operation .W32) :=
    fixed .W32 ["dst", "src"] do return f (← zr "dst" .W32) (← addr "src")
  let loadU32 (f : RegOrZr .W32 → UnscaledAddrExpr → Operation .W32) :=
    fixed .W32 ["dst", "src"] do return f (← zr "dst" .W32) (← uaddr "src")
  let store32 (f : RegOrZr .W32 → AddrExpr → Operation .W32) :=
    fixed .W32 ["src", "dst"] do return f (← zr "src" .W32) (← addr "dst")
  let storeU32 (f : RegOrZr .W32 → UnscaledAddrExpr → Operation .W32) :=
    fixed .W32 ["src", "dst"] do return f (← zr "src" .W32) (← uaddr "dst")
  let arithE (f : (w : RegWidth) → RegOrSp w → RegOrSp w → ExtOrImmReg → Operation w) :=
    sized ["dst", "src1", "src2"] fun w => do
      return f w (← sp "dst" w) (← sp "src1" w) (← fieldAs j "src2" decExtOrImm)
  let arithES (f : (w : RegWidth) → RegOrZr w → RegOrSp w → ExtOrImmReg → Operation w) :=
    sized ["dst", "src1", "src2"] fun w => do
      return f w (← zr "dst" w) (← sp "src1" w) (← fieldAs j "src2" decExtOrImm)
  let shifted (f : (w : RegWidth) → RegOrZr w → RegOrZr w → ShiftRegExpr w → Operation w) :=
    sized ["dst", "src1", "src2"] fun w => do
      return f w (← zr "dst" w) (← zr "src1" w) (← fieldAs j "src2" (decShiftReg w))
  let logicI (f : (w : RegWidth) → RegOrSp w → RegOrZr w → ConstExpr → Operation w) :=
    sized ["dst", "src1", "imm"] fun w => do return f w (← sp "dst" w) (← zr "src1" w) (← cst "imm")
  let rrr (f : (w : RegWidth) → RegOrZr w → RegOrZr w → RegOrZr w → Operation w) :=
    sized ["dst", "src1", "src2"] fun w => do
      return f w (← zr "dst" w) (← zr "src1" w) (← zr "src2" w)
  let rrrr (f : (w : RegWidth) → RegOrZr w → RegOrZr w → RegOrZr w → RegOrZr w → Operation w) :=
    sized ["dst", "src1", "src2", "src3"] fun w => do
      return f w (← zr "dst" w) (← zr "src1" w) (← zr "src2" w) (← zr "src3" w)
  let rr (f : (w : RegWidth) → RegOrZr w → RegOrZr w → Operation w) :=
    sized ["dst", "src"] fun w => do return f w (← zr "dst" w) (← zr "src" w)
  let mulHigh (f : RegOrZr .W64 → RegOrZr .W64 → RegOrZr .W64 → Operation .W64) :=
    fixed .W64 ["dst", "src1", "src2"] do
      return f (← zr "dst" .W64) (← zr "src1" .W64) (← zr "src2" .W64)
  let mulLong
      (f : RegOrZr .W64 → RegOrZr .W32 → RegOrZr .W32 → RegOrZr .W64 → Operation .W64) :=
    fixed .W64 ["dst", "src1", "src2", "src3"] do
      return f (← zr "dst" .W64) (← zr "src1" .W32) (← zr "src2" .W32) (← zr "src3" .W64)
  let bitfield (f : (w : RegWidth) → RegOrZr w → RegOrZr w → Nat → Nat → Operation w) :=
    sized ["dst", "src", "immr", "imms"] fun w => do
      return f w (← zr "dst" w) (← zr "src" w) (← num "immr") (← num "imms")
  let movWide (f : (w : RegWidth) → RegOrZr w → ConstExpr → MovShift w → Operation w) :=
    sized ["dst", "imm", "shift"] fun w => do
      return f w (← zr "dst" w) (← cst "imm") (← fieldD j "shift" .LSL0 (decMovShift w))
  let csel (f : (w : RegWidth) → RegOrZr w → RegOrZr w → RegOrZr w → CondCode → Operation w) :=
    sized ["dst", "src1", "src2", "cond"] fun w => do
      return f w (← zr "dst" w) (← zr "src1" w) (← zr "src2" w) (← cond)
  let ccmpReg (f : (w : RegWidth) → RegOrZr w → RegOrZr w → Nat → CondCode → Operation w) :=
    sized ["src1", "src2", "nzcv", "cond"] fun w => do
      return f w (← zr "src1" w) (← zr "src2" w) (← num "nzcv") (← cond)
  let ccmpImm (f : (w : RegWidth) → RegOrZr w → Nat → Nat → CondCode → Operation w) :=
    sized ["src1", "imm", "nzcv", "cond"] fun w => do
      return f w (← zr "src1" w) (← num "imm") (← num "nzcv") (← cond)
  let adr (f : RegOrZr .W64 → ConstExpr → Operation .W64) :=
    fixed .W64 ["dst", "target"] do return f (← zr "dst" .W64) (← cst "target")
  let branch (f : ConstExpr → Operation .W64) :=
    fixed .W64 ["target"] do return f (← cst "target")
  let branchReg (f : RegOrZr .W64 → Operation .W64) :=
    fixed .W64 ["target"] do return f (← zr "target" .W64)
  let cb (f : (w : RegWidth) → RegOrZr w → ConstExpr → Operation w) :=
    sized ["reg", "target"] fun w => do return f w (← zr "reg" w) (← cst "target")
  let tb (f : (w : RegWidth) → RegOrZr w → Nat → ConstExpr → Operation w) :=
    sized ["reg", "bit", "target"] fun w => do
      return f w (← zr "reg" w) (← num "bit") (← cst "target")
  let keyed (f : PACKey → Operation .W64) := fixed .W64 ["key"] do return f (← key)
  let imm16 (f : BitVec 16 → Operation .W64) := fixed .W64 ["imm"] do
    return f (← fieldAs j "imm" decImm16)
  let base (k : String) := fieldAs j k decBase
  let order := fieldAs j "order" (getEnum atomicOrderTable "ordering")
  let atomicOp := fieldAs j "operation" (getEnum atomicOpTable "atomic operation")
  let loadB (f : (w : RegWidth) → RegOrZr w → BaseAddrExpr → Operation w) :=
    sized ["dst", "src"] fun w => do return f w (← zr "dst" w) (← base "src")
  let loadB32 (f : RegOrZr .W32 → BaseAddrExpr → Operation .W32) :=
    fixed .W32 ["dst", "src"] do return f (← zr "dst" .W32) (← base "src")
  let storeB (f : (w : RegWidth) → RegOrZr w → BaseAddrExpr → Operation w) :=
    sized ["src", "dst"] fun w => do return f w (← zr "src" w) (← base "dst")
  let storeB32 (f : RegOrZr .W32 → BaseAddrExpr → Operation .W32) :=
    fixed .W32 ["src", "dst"] do return f (← zr "src" .W32) (← base "dst")
  let loadPair (f : (w : RegWidth) → RegOrZr w → RegOrZr w → BaseAddrExpr → Operation w) :=
    sized ["dst1", "dst2", "src"] fun w => do
      return f w (← zr "dst1" w) (← zr "dst2" w) (← base "src")
  let storeEx (f : (w : RegWidth) → RegOrZr .W32 → RegOrZr w → BaseAddrExpr → Operation w) :=
    sized ["status", "src", "dst"] fun w => do
      return f w (← zr "status" .W32) (← zr "src" w) (← base "dst")
  let storeEx32 (f : RegOrZr .W32 → RegOrZr .W32 → BaseAddrExpr → Operation .W32) :=
    fixed .W32 ["status", "src", "dst"] do
      return f (← zr "status" .W32) (← zr "src" .W32) (← base "dst")
  let storeExPair
      (f : (w : RegWidth) → RegOrZr .W32 → RegOrZr w → RegOrZr w → BaseAddrExpr → Operation w) :=
    sized ["status", "src1", "src2", "dst"] fun w => do
      return f w (← zr "status" .W32) (← zr "src1" w) (← zr "src2" w) (← base "dst")
  let atomic32 (f : AtomicOp → AtomicOrder → RegOrZr .W32 → RegOrZr .W32 → BaseAddrExpr →
      Operation .W32) :=
    fixed .W32 ["operation", "order", "src", "dst", "addr"] do
      return f (← atomicOp) (← order) (← zr "src" .W32) (← zr "dst" .W32) (← base "addr")
  let cas32 (f : AtomicOrder → RegOrZr .W32 → RegOrZr .W32 → BaseAddrExpr → Operation .W32) :=
    fixed .W32 ["order", "cmp", "new", "addr"] do
      return f (← order) (← zr "cmp" .W32) (← zr "new" .W32) (← base "addr")
  match m with
  | "LDR" => sized ["dst", "src"] fun w => do
      return .LDR (← zr "dst" w) (← fieldAs j "src" decAddrOrLit)
  | "STR" => store @Operation.STR
  | "LDUR" => loadU @Operation.LDUR
  | "STUR" => storeU @Operation.STUR
  | "LDP" => sized ["dst1", "dst2", "src"] fun w => do
      return .LDP (← zr "dst1" w) (← zr "dst2" w) (← addr "src")
  | "STP" => sized ["src1", "src2", "dst"] fun w => do
      return .STP (← zr "src1" w) (← zr "src2" w) (← addr "dst")
  | "LDRB" => load32 .LDRB
  | "LDURB" => loadU32 .LDURB
  | "STRB" => store32 .STRB
  | "STURB" => storeU32 .STURB
  | "LDRSB" => load @Operation.LDRSB
  | "LDURSB" => loadU @Operation.LDURSB
  | "LDRH" => load32 .LDRH
  | "LDURH" => loadU32 .LDURH
  | "STRH" => store32 .STRH
  | "STURH" => storeU32 .STURH
  | "LDRSH" => load @Operation.LDRSH
  | "LDURSH" => loadU @Operation.LDURSH
  | "LDRSW" => fixed .W64 ["dst", "src"] do
      return .LDRSW (← zr "dst" .W64) (← fieldAs j "src" decAddrOrLit)
  | "LDURSW" => fixed .W64 ["dst", "src"] do return .LDURSW (← zr "dst" .W64) (← uaddr "src")
  | "LDPSW" => fixed .W64 ["dst1", "dst2", "src"] do
      return .LDPSW (← zr "dst1" .W64) (← zr "dst2" .W64) (← addr "src")
  | "ADD_e" => arithE @Operation.ADD_e
  | "ADD_s" => shifted @Operation.ADD_s
  | "ADDS_e" => arithES @Operation.ADDS_e
  | "ADDS_s" => shifted @Operation.ADDS_s
  | "SUB_e" => arithE @Operation.SUB_e
  | "SUB_s" => shifted @Operation.SUB_s
  | "SUBS_e" => arithES @Operation.SUBS_e
  | "SUBS_s" => shifted @Operation.SUBS_s
  | "ADC" => rrr @Operation.ADC
  | "ADCS" => rrr @Operation.ADCS
  | "SBC" => rrr @Operation.SBC
  | "SBCS" => rrr @Operation.SBCS
  | "SDIV" => rrr @Operation.SDIV
  | "UDIV" => rrr @Operation.UDIV
  | "MADD" => rrrr @Operation.MADD
  | "MSUB" => rrrr @Operation.MSUB
  | "SMULH" => mulHigh .SMULH
  | "UMULH" => mulHigh .UMULH
  | "SMADDL" => mulLong .SMADDL
  | "UMADDL" => mulLong .UMADDL
  | "SMSUBL" => mulLong .SMSUBL
  | "UMSUBL" => mulLong .UMSUBL
  | "AND_i" => logicI @Operation.AND_i
  | "AND_s" => shifted @Operation.AND_s
  | "ANDS_i" => sized ["dst", "src1", "imm"] fun w => do
      return .ANDS_i (← zr "dst" w) (← zr "src1" w) (← cst "imm")
  | "ANDS_s" => shifted @Operation.ANDS_s
  | "ORR_i" => logicI @Operation.ORR_i
  | "ORR_s" => shifted @Operation.ORR_s
  | "ORN_s" => shifted @Operation.ORN_s
  | "EOR_i" => logicI @Operation.EOR_i
  | "EOR_s" => shifted @Operation.EOR_s
  | "EON_s" => shifted @Operation.EON_s
  | "BIC_s" => shifted @Operation.BIC_s
  | "BICS_s" => shifted @Operation.BICS_s
  | "BFM" => bitfield @Operation.BFM
  | "SBFM" => bitfield @Operation.SBFM
  | "UBFM" => bitfield @Operation.UBFM
  | "CLZ" => rr @Operation.CLZ
  | "CLS" => rr @Operation.CLS
  | "RBIT" => rr @Operation.RBIT
  | "REV" => rr @Operation.REV
  | "REV16" => rr @Operation.REV16
  | "REV32" => fixed .W64 ["dst", "src"] do return .REV32 (← zr "dst" .W64) (← zr "src" .W64)
  | "EXTR" => sized ["dst", "src1", "src2", "lsb"] fun w => do
      return .EXTR (← zr "dst" w) (← zr "src1" w) (← zr "src2" w) (← num "lsb")
  | "MOVZ" => movWide @Operation.MOVZ
  | "MOVK" => movWide @Operation.MOVK
  | "MOVN" => movWide @Operation.MOVN
  | "LSLV" => rrr @Operation.LSLV
  | "LSRV" => rrr @Operation.LSRV
  | "ASRV" => rrr @Operation.ASRV
  | "RORV" => rrr @Operation.RORV
  | "CSEL" => csel @Operation.CSEL
  | "CSINC" => csel @Operation.CSINC
  | "CSINV" => csel @Operation.CSINV
  | "CSNEG" => csel @Operation.CSNEG
  | "CCMP_reg" => ccmpReg @Operation.CCMP_reg
  | "CCMP_imm" => ccmpImm @Operation.CCMP_imm
  | "CCMN_reg" => ccmpReg @Operation.CCMN_reg
  | "CCMN_imm" => ccmpImm @Operation.CCMN_imm
  | "ADR" => adr .ADR
  | "ADRP" => adr .ADRP
  | "B" => branch .B
  | "B_cond" => fixed .W64 ["cond", "target"] do return .B_cond (← cond) (← cst "target")
  | "BL" => branch .BL
  | "BLR" => branchReg .BLR
  | "BR" => branchReg .BR
  | "RET" => branchReg .RET
  | "RETA" => keyed .RETA
  | "CBZ" => cb @Operation.CBZ
  | "CBNZ" => cb @Operation.CBNZ
  | "TBZ" => tb @Operation.TBZ
  | "TBNZ" => tb @Operation.TBNZ
  | "NOP" => sized [] fun _ => return .NOP
  | "PRFM" => fixed .W64 ["prfop", "addr"] do
      return .PRFM (← fieldAs j "prfop" (getEnum prefetchTable "prefetch operation")) (← addr "addr")
  | "BTI" => fixed .W64 ["targets"] do
      return .BTI (← fieldOpt j "targets" (getEnum btiTable "BTI target"))
  | "PACISP" => keyed .PACISP
  | "AUTISP" => keyed .AUTISP
  | "MRS" => fixed .W64 ["dst", "sysreg"] do
      return .MRS (← zr "dst" .W64) (← fieldAs j "sysreg" (getEnum sysRegTable "system register"))
  | "BRK" => imm16 .BRK
  | "UDF" => imm16 .UDF
  | "DMB" => fixed .W64 ["opt"] do
      return .DMB (← fieldAs j "opt" (getEnum barrierTable "barrier option"))
  | "CLREX" => fixed .W64 [] (return .CLREX)
  | "LDAR" => loadB @Operation.LDAR
  | "LDARB" => loadB32 .LDARB
  | "LDARH" => loadB32 .LDARH
  | "LDAPR" => loadB @Operation.LDAPR
  | "LDAPRB" => loadB32 .LDAPRB
  | "LDAPRH" => loadB32 .LDAPRH
  | "STLR" => storeB @Operation.STLR
  | "STLRB" => storeB32 .STLRB
  | "STLRH" => storeB32 .STLRH
  | "LDXR" => loadB @Operation.LDXR
  | "LDXRB" => loadB32 .LDXRB
  | "LDXRH" => loadB32 .LDXRH
  | "LDAXR" => loadB @Operation.LDAXR
  | "LDAXRB" => loadB32 .LDAXRB
  | "LDAXRH" => loadB32 .LDAXRH
  | "LDXP" => loadPair @Operation.LDXP
  | "LDAXP" => loadPair @Operation.LDAXP
  | "STXR" => storeEx @Operation.STXR
  | "STXRB" => storeEx32 .STXRB
  | "STXRH" => storeEx32 .STXRH
  | "STLXR" => storeEx @Operation.STLXR
  | "STLXRB" => storeEx32 .STLXRB
  | "STLXRH" => storeEx32 .STLXRH
  | "STXP" => storeExPair @Operation.STXP
  | "STLXP" => storeExPair @Operation.STLXP
  | "ATOMIC" => sized ["operation", "order", "src", "dst", "addr"] fun w => do
      return .ATOMIC (← atomicOp) (← order) (← zr "src" w) (← zr "dst" w) (← base "addr")
  | "ATOMICB" => atomic32 .ATOMICB
  | "ATOMICH" => atomic32 .ATOMICH
  | "CAS" => sized ["order", "cmp", "new", "addr"] fun w => do
      return .CAS (← order) (← zr "cmp" w) (← zr "new" w) (← base "addr")
  | "CASB" => cas32 .CASB
  | "CASH" => cas32 .CASH
  | "CASP" => sized ["order", "cmp1", "cmp2", "new1", "new2", "addr"] fun w => do
      return .CASP (← order) (← zr "cmp1" w) (← zr "cmp2" w) (← zr "new1" w) (← zr "new2" w)
        (← base "addr")
  | _ => .error s!"unknown instruction {quoteUser m}"

end

/-- The mnemonic as a path segment of an error: `(ADD_e)` for a name of letters, digits and
underscores (every constructor name), and otherwise the name as a JSON string literal,
`("MO\nV")`, so control characters and the path separator (`pathSep`) are escaped. -/
def opCtx (m : String) : String :=
  if m.all (fun c => c.isAlphanum || c == '_') then s!"({m})" else s!"({quoteUser m})"

/-- Decode an instruction (`encInstr`). Errors are prefixed with the mnemonic (`opCtx`), as in
`instr(ADD_e).dst: "x31" is not a 64-bit general-purpose register or sp`. -/
def decInstr (j : Json) : Except String Instr := do
  let m ← fieldAs j "op" getStr
  withCtx (opCtx m) (decOperation j m)

end AArch64Asm.JsonFmt.A64
