/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Json.Program

/-!
# AArch64 JSON codec tests

The AArch64 instruction codec (`AArch64Asm.Json.AArch64`) at the library level; the command-line
tool does not run AArch64 programs yet (it exits 2 for `--target=aarch64`, which
`tests/json/run.py` checks on every AArch64 fixture).

* `allInstrs`: every constructor of Kraken's AArch64 `Operation` (checked against the inductive
  type's constructor list), at both widths where it takes one, and every operand form, register
  class, enumeration value and constant-expression constructor in some position. `json-gen`
  writes it as `a64-all-instrs.json`, which `tests/json/run.py` validates against the
  schema's `aarch64` branch.
* `registerProbes`: those instructions (and their shifted registers `lsl #0` as bare names, and
  fields the decoder defaults left out: `seeds`) with one register name or the `size` changed, each with whether it decodes.
  `missingForms` checks that the seeds have every operand form the decoder accepts in every
  field of every operation, at each width, so the probes reach every register position. `json-gen`
  writes them as `a64-register-probes.json`, and `tests/json/run.py` checks that the schema
  accepts exactly the ones that decode.
* `failures`: the text round trip of every instruction and of the whole program (the `Json`-level
  round trip is the theorem `AArch64Asm.JsonFmt.decodeJson_encodeJson`), and the fixtures of
  `tests/json/aarch64/` as `tests/json/aarch64/cases.json` lists them: a valid fixture decodes and
  its re-encoding decodes to the same program; an invalid one fails with the listed message.

The programs are over `testArch`, a stand-in architecture with Kraken's AArch64 instructions and
constants (only those two fields matter to the codec), until the AArch64 instance has its own
`Arch`.
-/

open Lean VerifiedAsm Kraken.AArch64
open AArch64Asm.JsonFmt

namespace A64JsonTests

/-- An architecture with Kraken's AArch64 instructions and constants; the codec reads nothing
else. -/
def testArch : Arch where
  Instr := Instr
  Const := ConstExpr
  label := .label
  instrRefs _ := []
  instrModRefs _ := []
  instrPltRefs _ := []
  instrPlainRefs _ := []
  instrDiffs _ := []
  maxInstrSize := 4
  instrIssues _ := []
  wordShape _ _ := none
  printInstr _ := ""
  printWord n _ := s!".{n}byte"
  printCodeAlign _ := []
  cfiOffsetAlign := 8
  cfiInitialCfaOffset := 0
  commentPrefix := "//"

instance codec : JsonFmt.Codec testArch := codecOf testArch rfl rfl

instance lawful : JsonFmt.LawfulCodec testArch := lawfulCodecOf testArch rfl rfl

example (p : Program testArch) : Program.decodeJson testArch p.encodeJson = .ok p :=
  VerifiedAsm.Program.decodeJson_encodeJson p

/-! ## Every instruction constructor -/

def r (w : RegWidth) (x : XReg) : RegOrZr w := .low (.reg x) w
def zr (w : RegWidth) : RegOrZr w := .low .XZR w
def rs (w : RegWidth) (x : XReg) : RegOrSp w := .low (.reg x) w
def sp (w : RegWidth) : RegOrSp w := .low .SP w

/-- Every constructor of `ConstExpr`, every modifier among them. -/
def consts : List ConstExpr :=
  [.int64 0, .int64 (-9223372036854775808), .int64 9223372036854775807, .label "l",
   .sym .got "g", .sym .gottprel "t", .sym .tlsdesc "t", .sym .tprel "t",
   .before_current_instruction, .after_current_instruction,
   .add (.label "l") (.int64 4), .sub (.label "a") (.label "b"),
   .pg_hi21 (.add (.label "g") (.int64 8)), .lo12 (.sym .got "g"), .hi12 (.sym .tprel "t")]

def aImm : AddrExpr := { base := .X1, off := .imm { imm := .int64 8, index := none } }
def aPre : AddrExpr := { base := .SP, off := .imm { imm := .int64 (-16), index := some .Pre } }
def aPost : AddrExpr := { base := .X2, off := .imm { imm := .int64 16, index := some .Post } }
def aReg : AddrExpr :=
  { base := .X4, off := .reg { reg := ⟨.W64, .X5⟩, ext := { type := .UXTX, amount := .E3 } } }

def addrs : List AddrExpr :=
  [aImm, aPre, aPost,
   { base := .X3, off := .imm { imm := .lo12 (.add (.label "g") (.int64 8)), index := none } },
   aReg,
   { base := .X4, off := .reg { reg := ⟨.W64, .XZR⟩, ext := { type := .SXTX, amount := .E0 } } },
   { base := .X4, off := .reg { reg := ⟨.W32, .W6⟩, ext := { type := .UXTW, amount := .E2 } } },
   { base := .SP, off := .reg { reg := ⟨.W32, .WZR⟩, ext := { type := .SXTW, amount := .E1 } } }]

def u0 : UnscaledAddrExpr := { base := .X1, imm := .int64 (-256) }
def u1 : UnscaledAddrExpr := { base := .SP, imm := .int64 255 }

def unscaled : List UnscaledAddrExpr := [u0, u1]

def addrOrLits : List AddrOrLit :=
  addrs.map .addr ++ [.lit (.addr { label := "lit" }), .lit (.pool { expr := .label "g" })]

def bSp : BaseAddrExpr := { base := sp .W64 }
def bX1 : BaseAddrExpr := { base := rs .W64 .X1 }

def barriers : List BarrierOp :=
  [.OSHLD, .OSHST, .OSH, .NSHLD, .NSHST, .NSH, .ISHLD, .ISHST, .ISH, .LD, .ST, .SY]

def atomicOps : List AtomicOp := [.ADD, .CLR, .EOR, .SET, .SWP]

def orders : List AtomicOrder := [.plain, .acquire, .release, .acquireRelease]

def shifts (w : RegWidth) : List (ShiftRegExpr w) :=
  [{ reg := r w .X2, amount := 0, shift := .LSL }, { reg := zr w, amount := 31, shift := .LSR },
   { reg := r w .X30, amount := 3, shift := .ASR }, { reg := r w .X7, amount := 1, shift := .ROR }]

def extOrImms : List ExtOrImmReg :=
  [.imm { imm := .int64 4095, shift := .S0 }, .imm { imm := .lo12 (.label "g"), shift := .S12 },
   .ext { reg := ⟨.W32, .W3⟩, ext := { type := .UXTB, amount := .E0 } },
   .ext { reg := ⟨.W32, .W3⟩, ext := { type := .SXTB, amount := .E1 } },
   .ext { reg := ⟨.W32, .W3⟩, ext := { type := .UXTH, amount := .E2 } },
   .ext { reg := ⟨.W32, .WZR⟩, ext := { type := .SXTH, amount := .E3 } },
   .ext { reg := ⟨.W32, .W3⟩, ext := { type := .UXTW, amount := .E4 } },
   .ext { reg := ⟨.W32, .W3⟩, ext := { type := .SXTW, amount := .E0 } },
   .ext { reg := ⟨.W64, .X3⟩, ext := { type := .UXTX, amount := .E0 } },
   .ext { reg := ⟨.W64, .XZR⟩, ext := { type := .SXTX, amount := .E2 } }]

def conds : List CondCode :=
  [.EQ, .NE, .CS, .CC, .MI, .PL, .VS, .VC, .HI, .LS, .GE, .LT, .GT, .LE, .AL, .NV]

def prefetchOps : List PrefetchOp :=
  [.pldl1keep, .pldl1strm, .pldl2keep, .pldl2strm, .pldl3keep, .pldl3strm,
   .plil1keep, .plil1strm, .plil2keep, .plil2strm, .plil3keep, .plil3strm,
   .pstl1keep, .pstl1strm, .pstl2keep, .pstl2strm, .pstl3keep, .pstl3strm]

section
variable (w : RegWidth)

def sizedMem : List (Operation w) :=
  let a := r w .X0
  let b := r w .X1
  let c := r w .X2
  List.flatten
    [addrOrLits.map (.LDR a), addrs.map (.STR (zr w)), unscaled.map (.LDUR a), unscaled.map (.STUR b),
     addrs.map (.LDP a b), addrs.map (.STP (zr w) c), addrs.map (.LDRSB a), addrs.map (.LDRSH a),
     [.LDURSB a u0, .LDURSH a u1]]

def sizedArith : List (Operation w) :=
  let a := r w .X0
  List.flatten
    [extOrImms.map (.ADD_e (sp w) (rs w .X1)), extOrImms.map (.SUB_e (rs w .X3) (sp w)),
     extOrImms.map (.ADDS_e (zr w) (sp w)), extOrImms.map (.SUBS_e a (rs w .X30))]

def sizedShifted (s : ShiftRegExpr w) : List (Operation w) :=
  let a := r w .X0
  let b := r w .X1
  [.ADD_s a b s, .ADDS_s a b s, .SUB_s a (zr w) s, .SUBS_s (zr w) b s, .AND_s a b s, .ANDS_s a b s,
   .ORR_s a b s, .ORN_s a b s, .EOR_s a b s, .EON_s a b s, .BIC_s a b s, .BICS_s a b s]

def sizedRegs : List (Operation w) :=
  let a := r w .X0
  let b := r w .X1
  let c := r w .X2
  [.ADC a b c, .ADCS a b c, .SBC a b c, .SBCS a b c, .SDIV a b c, .UDIV a b c,
   .MADD a b c (zr w), .MSUB a b c a,
   .AND_i (sp w) b (.int64 0xff), .ANDS_i a b (.int64 (-2)), .ORR_i (rs w .X4) (zr w) (.int64 1),
   .EOR_i (rs w .X5) b (.label "mask"),
   .BFM a b 1 2, .SBFM a b 0 7, .UBFM a b 31 30,
   .CLZ a b, .CLS a b, .RBIT a b, .REV a b, .REV16 a b, .EXTR a b c 5,
   .MOVZ a (.int64 65535) .LSL0, .MOVK a (.lo12 (.label "g")) .LSL16, .MOVN a (.int64 0) .LSL0,
   .LSLV a b c, .LSRV a b c, .ASRV a b c, .RORV a b c,
   .CBZ a (.label "l"), .CBNZ (zr w) (.int64 8), .TBZ a 3 (.label "l"), .TBNZ b 0 (.int64 (-4)),
   .NOP]

def sizedCond (cc : CondCode) : List (Operation w) :=
  let a := r w .X0
  let b := r w .X1
  let c := r w .X2
  [.CSEL a b c cc, .CSINC a b c cc, .CSINV a b c cc, .CSNEG a b c cc,
   .CCMP_reg a b 15 cc, .CCMP_imm a 31 0 cc, .CCMN_reg a b 4 cc, .CCMN_imm a 0 8 cc]

/-- The ordered, exclusive and atomic accesses that take the width. -/
def sizedAtomic : List (Operation w) :=
  let a := r w .X0
  let b := r w .X1
  List.flatten
    [[.LDAR a bSp, .LDAPR (zr w) bX1, .STLR b bSp, .LDXR a bX1, .LDAXR a bSp,
      .LDXP a b bSp, .LDAXP (zr w) a bX1, .STXR (r .W32 .X2) a bSp, .STLXR (zr .W32) b bX1,
      .STXP (r .W32 .X2) a b bX1, .STLXP (r .W32 .X3) (zr w) a bSp],
     atomicOps.flatMap fun op => orders.map fun o => .ATOMIC op o a (zr w) bX1,
     orders.map fun o => .CAS o a b bSp,
     orders.map fun o => .CASP o (r w .X2) (r w .X3) (r w .X4) (r w .X5) bX1]

/-- The constructors that take the width, at that width. -/
def sized : List (Operation w) :=
  List.flatten [sizedMem w, sizedArith w, (shifts w).flatMap (sizedShifted w), sizedRegs w,
    conds.flatMap (sizedCond w), sizedAtomic w]

end

/-- The constructors of a fixed width. -/
def fixed32 : List (Operation .W32) :=
  List.flatten
    [addrs.flatMap (fun a => [.LDRB .W0 a, .STRB .WZR a, .LDRH .W30 a, .STRH .W1 a]),
     unscaled.flatMap (fun u => [.LDURB .W0 u, .STURB .W1 u, .LDURH .WZR u, .STURH .W2 u]),
     [.LDARB (r .W32 .X0) bSp, .LDARH (r .W32 .X1) bX1, .LDAPRB (zr .W32) bSp,
      .LDAPRH (r .W32 .X2) bX1, .STLRB (r .W32 .X3) bSp, .STLRH (zr .W32) bX1,
      .LDXRB (r .W32 .X4) bSp, .LDXRH (r .W32 .X5) bX1, .LDAXRB (r .W32 .X6) bX1,
      .LDAXRH (zr .W32) bSp, .STXRB (r .W32 .X7) (r .W32 .X8) bSp,
      .STXRH (zr .W32) (r .W32 .X9) bX1, .STLXRB (r .W32 .X10) (zr .W32) bX1,
      .STLXRH (r .W32 .X11) (r .W32 .X12) bSp],
     atomicOps.flatMap fun op => orders.flatMap fun o =>
       [.ATOMICB op o (r .W32 .X0) (r .W32 .X1) bSp, .ATOMICH op o (zr .W32) (r .W32 .X2) bX1],
     orders.flatMap fun o =>
       [.CASB o (r .W32 .X0) (r .W32 .X1) bX1, .CASH o (zr .W32) (r .W32 .X3) bSp]]

def fixed64 : List (Operation .W64) :=
  List.flatten
    [addrOrLits.map (.LDRSW .X0),
     addrs.map (.LDPSW .X2 .X3),
     [.LDURSW .X1 u0,
      .SMULH .X0 .X1 .X2, .UMULH .XZR .X1 .X2, .SMADDL .X0 .W1 .W2 .X3, .UMADDL .X0 .WZR .W2 .XZR,
      .SMSUBL .X0 .W1 .W2 .X3, .UMSUBL .X0 .W1 .W2 .X3, .REV32 .X0 .X1,
      .MOVZ .X0 (.int64 1) .LSL32, .MOVK .X0 (.int64 2) .LSL48,
      .ADR .X0 (.label "l"), .ADRP .X1 (.pg_hi21 (.label "g")),
      .B (.label "l"), .BL (.label "f"), .BLR .X16, .BLR_tlsdesc "t" .X1, .BR .X17, .RET .X30,
      .RET .XZR, .RETA .A, .RETA .B, .BTI .C, .BTI .J, .BTI .JC, .PACISP .A, .PACISP .B,
      .AUTISP .A, .AUTISP .B, .MRS .X0 .TPIDR_EL0, .BRK 0, .BRK 65535, .UDF 1,
      .PRFM .pldl1keep aReg, .CLREX],
     barriers.map .DMB,
     conds.map (.B_cond · (.label "l")), consts.map .B, prefetchOps.map (.PRFM · aImm)]

def allInstrs : List Instr :=
  (sized .W32).map (⟨.W32, ·⟩) ++ (sized .W64).map (⟨.W64, ·⟩) ++ fixed32.map (⟨.W32, ·⟩) ++
    fixed64.map (⟨.W64, ·⟩)

/-- The mnemonics `allInstrs` covers. -/
def covered : List String := (allInstrs.map fun i => (A64.encOperation i.operation).1).eraseDups

/- `allInstrs` covers every constructor of `Operation`: the constructor names of the inductive
type are exactly the mnemonics it covers. -/
open Elab Command in
#eval show CommandElabM Unit from do
  let some (.inductInfo info) := (← getEnv).find? ``Kraken.AArch64.Operation
    | throwError "Kraken.AArch64.Operation is not an inductive type"
  let names := info.ctors.map fun n => n.componentsRev.head!.toString
  let missing := names.filter (!covered.contains ·)
  let extra := covered.filter (!names.contains ·)
  unless missing.isEmpty && extra.isEmpty && names.length == 136 do
    throwError "allInstrs: missing {missing}, unknown {extra}, {names.length} constructors"

/-- A program with every instruction in `.text`, and every constant in a data word. -/
def allProgram : Program testArch :=
  { symbols := [{ name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Lend")) }],
    sections := [{ name := .text, items := [.label "f"] ++ allInstrs.map (.kraken ∘ .instr) ++
                    [.label ".Lend"] },
                 { name := .data, items := consts.map (.kraken ∘ .word 8) }] }

/-! ## Register probes

The schema's `aarch64` branch must refuse exactly the register names the decoder refuses, in
every register position: a width-dependent register at each `size`, a fixed-width one, a memory
base, an extended or index register. `registerProbes` is every instruction of `allInstrs`, and
every one with a shifted register `lsl #0` spelled as its bare name (`bareShifts`), and each of
those with fields the decoder defaults left out (`omissions`: forms `encInstr` never writes),
with one register name changed (at any depth) to one of `probeNames`,
or with its `size` changed to the other width, each with whether `decInstr` decodes it.
`json-gen` writes them as `a64-register-probes.json`, and `tests/json/run.py` checks that the
schema accepts exactly the probes that decode. -/

/-- Whether `s` names a general-purpose register in some position: `x0` … `x30`, `w0` … `w30`,
`sp`, `wsp`, `xzr` or `wzr`. -/
def isRegName (s : String) : Bool :=
  (A64.zrwOf s).isSome || (A64.spOf .W64 s).isSome || (A64.spOf .W32 s).isSome

/-- A register name's class: `sp`, `wsp`, `xzr` and `wzr` alone, and the others by width
(`x` or `w`). -/
def regClass (s : String) : String :=
  if ["sp", "wsp", "xzr", "wzr"].contains s then s else (s.take 1).toString

/-- The names a probe writes into a register position: each width's first and last register,
register 31 as the stack pointer and as the zero register at each width, and `x31`, which is no
register. -/
def probeNames : List String := ["x0", "x30", "w0", "w30", "sp", "wsp", "xzr", "wzr", "x31"]

/-- Every change of one register name in `j`, at any depth but the mnemonic, to another of
`probeNames`. -/
partial def regMutants : Json → List Json
  | .str s => if isRegName s then (probeNames.filter (· != s)).map .str else []
  | .arr a => (List.range a.size).flatMap fun i => (regMutants a[i]!).map (.arr <| a.set! i ·)
  | j@(.obj kvs) => kvs.toList.flatMap fun (k, v) =>
      if k == "op" then [] else (regMutants v).map (j.setObjVal! k ·)
  | _ => []

/-- `j` with its `size` changed to the other width, if it has one. -/
def sizeFlips (j : Json) : List Json :=
  match j.getObjValAs? Nat "size" with
  | .ok 32 => [j.setObjVal! "size" (64 : Nat)]
  | .ok 64 => [j.setObjVal! "size" (32 : Nat)]
  | _ => []

/-- `j` with one of its fields that is a shifted register `lsl #0`, `{"reg": r, "shift": "lsl",
"amount": 0}` as `encShiftReg` writes it, replaced by the bare name `r`, which `decShiftReg`
also reads. -/
def bareShifts (j : Json) : List Json :=
  match j with
  | .obj kvs => kvs.toList.filterMap fun (k, v) =>
      match v.getObjValAs? String "reg", v.getObjValAs? String "shift", v.getObjValAs? Int "amount",
        v.getObj? with
      | .ok r, .ok "lsl", .ok 0, .ok o =>
        if o.toList.length == 3 then some (j.setObjVal! k (.str r)) else none
      | _, _, _, _ => none
  | _ => []

/-- `j` with every value but its mnemonic, `size` and register names erased: two instructions
with the same skeleton have the same register positions, with the same names. -/
partial def skeleton : Json → Json
  | .str s => if isRegName s then .str s else .null
  | .arr a => .arr (a.map skeleton)
  | .obj kvs => .obj (kvs.map fun k v => if k == "op" || k == "size" then v else skeleton v)
  | _ => .null

/-- The form of an operand of the instruction `m`, as the register probes see it: where its
register positions are, each a register name the decoder needs (`m` with it replaced by a name
of no register does not decode: so not a symbol named `w0`). A register position becomes
`mark` of its name (`"reg"` for the probes, which try every class of name in each), and every
part without one is dropped (an object's field) or `null`. `rebuild` puts a value back in `m` at
the operand's place. -/
partial def form (m : Json) (rebuild : Json → Json) (mark : String → String) :
    Json → Json
  | .str s =>
    if isRegName s && !(A64.decInstr (rebuild (.str "q"))).toBool then .str (mark s) else .null
  | .arr a =>
    let fs := (List.range a.size).map fun i =>
      form m (fun x => rebuild (.arr (a.set! i x))) mark a[i]!
    if fs.all (· == .null) then .null else .arr fs.toArray
  | j@(.obj kvs) =>
    let fs := kvs.toList.filterMap fun (k, v) =>
      match form m (fun x => rebuild (j.setObjVal! k x)) mark v with
      | .null => none
      | f => some (k, f)
    if fs.isEmpty then .null else Json.mkObj fs
  | _ => .null

/-- The fields of an instruction's encoding but `op` and `size`. -/
def operands (j : Json) : List (String × Json) :=
  match j with
  | .obj kvs => kvs.toList.filter fun (k, _) => k != "op" && k != "size"
  | _ => []

/-- The subsets of `l`. -/
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: l => let s := subsets l; s ++ s.map (x :: ·)

/-- `j` with some of its operand keys, or some keys of one of its fields that is an object,
left out, each way that `decInstr` still decodes: the decoder's defaults (a move-wide's
`shift`, an index register's omitted `extend` and `amount`, an immediate's `shift`, an
address's `imm` and `index`, …), which `encInstr` never leaves out. -/
def omissions (j : Json) : List Json :=
  let drop (o : List (String × Json)) (ks : List String) :=
    Json.mkObj (o.filter fun (k', _) => !ks.contains k')
  let decodes (m : Json) := (A64.decInstr m).toBool
  match j with
  | .obj kvs =>
    let top := (subsets ((operands j).map (·.1))).filterMap fun ks =>
      let m := drop kvs.toList ks
      if !ks.isEmpty && decodes m then some m else none
    top ++ kvs.toList.flatMap fun (k, v) =>
      match v with
      | .obj o =>
        (subsets (o.toList.map (·.1))).filterMap fun ks =>
          let m := j.setObjVal! k (drop o.toList ks)
          if !ks.isEmpty && decodes m then some m else none
      | _ => []
  | _ => []

/-- The instructions the register probes start from: `allInstrs`, each with a shifted register
`lsl #0` as its bare name (`bareShifts`), and each of those with keys the decoder defaults left
out (`omissions`), each once. -/
def seeds : List Json := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  for i in allInstrs do
    let base := A64.encInstr i :: bareShifts (A64.encInstr i)
    for j in base ++ base.flatMap omissions do
      unless seen.contains j.compress do
        seen := seen.insert j.compress
        out := out.push j
  return out.toList

/-- The operand forms the decoder accepts that `seeds` lack: for each seed, each operand field
(of any seed) and each form of operand (of any seed's field), the seed with that field set to
an operand of that form, if `decInstr` decodes it and no seed of the same `op` and `size` has
an operand of that form in that field. The decoder decides which forms each field takes, so
the list needs no table of forms. For `A64JsonTests.seeds` it is empty (`missingForms`, which
`failures` checks): `allInstrs` has every operand form of every operation, at each width, so
the register probes reach every register position the decoder reads. The operands tried are
one per form with each register position's class of name (`regClass`), not one per form: a
form's first operand may name a register of the width a seed lacks (a `w` register for a
64-bit `ADD`), so the other width's operand is kept until the decoder has judged both. -/
def missingFormsOf (seeds : List Json) : List Json := Id.run do
  -- An instruction's operation and width, a field, and the form of `m`'s operand there.
  let key (m : Json) (k : String) : String :=
    let f := form m (m.setObjVal! k ·) (fun _ => "reg") (m.getObjValD k)
    s!"{(m.getObjValD "op").compress}/{(m.getObjValD "size").compress}/{k}/{f.compress}"
  let mut present : Std.HashSet String := {}
  let mut forms : Std.HashSet String := {}
  let mut pool : Array Json := #[]
  let mut fields : Array String := #[]
  for j in seeds do
    for (k, v) in operands j do
      present := present.insert (key j k)
      unless fields.contains k do fields := fields.push k
      let f := (form j (j.setObjVal! k ·) regClass v).compress
      unless forms.contains f do
        forms := forms.insert f
        pool := pool.push v
  let mut out := #[]
  for j in seeds do
    for k in fields do
      for v in pool do
        let m := j.setObjVal! k v
        if (A64.decInstr m).toBool then
          unless present.contains (key m k) do
            present := present.insert (key m k)
            out := out.push m
  return out.toList

/-- `missingFormsOf seeds`. -/
def missingForms : List Json := missingFormsOf seeds

/-- The register probes (`regMutants` and `sizeFlips` of `seeds`, one per `skeleton`, each probe
once), with whether each decodes. -/
def registerProbes : List (Json × Bool) := Id.run do
  let mut skeletons : Std.HashSet String := {}
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  for j in seeds do
    let sk := (skeleton j).compress
    if skeletons.contains sk then continue
    skeletons := skeletons.insert sk
    for m in sizeFlips j ++ regMutants j do
      let key := m.compress
      unless seen.contains key do
        seen := seen.insert key
        out := out.push (m, (A64.decInstr m).toBool)
  return out.toList

/-- The probes as `json-gen` writes them: `[{"instr": …, "decodes": …}, …]`. -/
def registerProbesJson : Json :=
  .arr (registerProbes.map fun (m, ok) => Json.mkObj [("instr", m), ("decodes", ok)]).toArray

/-! ## Tests -/

/-- An instruction's encoding, printed and parsed back, decodes to the instruction. -/
def instrRoundTrips (i : Instr) : Bool :=
  match Json.parse (A64.encInstr i).compress with
  | .ok j => match A64.decInstr j with
    | .ok i' => i' == i
    | .error _ => false
  | .error _ => false

/-- The text round trip of a program: decoding its printed JSON gives a program with the same
encoding (hence, by the round trip theorem, the same program). -/
def roundTrips (p : Program testArch) : Bool :=
  match p.encodeJsonString with
  | .error _ => false
  | .ok text => match Program.decodeJsonString testArch text with
    | .ok q => q.encodeJson.compress == p.encodeJson.compress &&
        q.encodeJsonString.toOption == some text
    | .error _ => false

def pureFailures : List String := Id.run do
  let mut out := []
  for i in allInstrs do
    unless instrRoundTrips i do out := out ++ [s!"instruction text round trip: {(A64.encInstr i).compress}"]
  for c in consts do
    let ok := match Json.parse (A64.encConst c).compress with
      | .ok j => match A64.decConst j with
        | .ok c' => c' == c
        | .error _ => false
      | .error _ => false
    unless ok do
      out := out ++ [s!"constant text round trip: {(A64.encConst c).compress}"]
  unless roundTrips allProgram do out := out ++ ["program text round trip"]
  for m in missingForms do
    out := out ++ [s!"allInstrs has no operand of the form of {m.compress}, which decodes"]
  return out

/-- The fixtures of `tests/json/aarch64`, as `cases.json` lists them: `"decode": true` must decode
(and its re-encoding decode to the same encoding); otherwise `"error"` is the decoder's message,
exactly. Every fixture file must be listed. -/
def fixtureFailures : IO (List String) := do
  let dir : System.FilePath := "tests" / "json" / "aarch64"
  let .ok cases := Json.parse (← IO.FS.readFile (dir / "cases.json"))
    | return ["aarch64 fixtures: cases.json is not JSON"]
  let .ok cases := cases.getArr? | return ["aarch64 fixtures: cases.json is not an array"]
  let mut out := []
  let mut listed := []
  for c in cases do
    let .ok file := c.getObjValAs? String "file" | out := out ++ [s!"bad case {c.compress}"]; continue
    listed := listed ++ [file]
    let text ← IO.FS.readFile (dir / file)
    let decoded := Program.decodeJsonString testArch text
    match c.getObjValAs? Bool "decode", c.getObjValAs? String "error" with
    | .ok true, _ => match decoded with
      | .ok p => unless roundTrips p do out := out ++ [s!"{file}: no text round trip"]
      | .error e => out := out ++ [s!"{file}: {e}"]
    | _, .ok want => match decoded with
      | .ok _ => out := out ++ [s!"{file}: decoded, expected the error {want}"]
      | .error e => unless e == want do out := out ++ [s!"{file}: error {e}, expected {want}"]
    | _, _ => out := out ++ [s!"{file}: the case has neither \"decode\": true nor \"error\""]
  for sub in ["valid", "invalid"] do
    for e in ← (dir / sub).readDir do
      if e.fileName.endsWith ".json" && !listed.contains s!"{sub}/{e.fileName}" then
        out := out ++ [s!"{sub}/{e.fileName} has no case in tests/json/aarch64/cases.json"]
  return out

def failures : IO (List String) := do
  return pureFailures ++ (← fixtureFailures)

end A64JsonTests
