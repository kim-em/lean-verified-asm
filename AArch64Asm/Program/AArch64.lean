/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.AArch64.Print
public import AArch64Asm.Encode.Atomic
public import VerifiedAsm.Program.Print
public import VerifiedAsm.Program.Check

/-!
# The AArch64 architecture

`aarch64 : Arch` over Kraken's AArch64 AST (`Kraken.AArch64.Instr` and `ConstExpr`, unchanged).
Instructions are printed by Kraken's printer (`Kraken.AArch64.Print.instr`), but for one form
GNU `as` refuses under `--fatal-warnings`, which is printed as its word (`printInstr`); data
words, with their own shapes, and code alignment are printed here.

**What the instruction printer renders faithfully.** Kraken's printer writes labels without
quotes and compound constants in parentheses (`(l + 4)`), which GNU `as` reads as written, but
it also prints forms that `as` reads differently or rejects. `instrIssues` reports every
instruction outside these shapes (each issue names its reason; `FormIssue.arch` where no
generic constructor fits):

* a branch target (`b`, `bl`, `b.cond`, `cbz`/`cbnz`, `tbz`/`tbnz`) or `adr` target is a label
  `l`, `l + k` or `l - k`, or a plain integer `.int64 k`, which Kraken and `as` both read as
  relative to the instruction (`b #8` is `pc + 8`); any other expression is `unanchoredBranch`
  (Kraken reads a compound integer expression as absolute);
* an `adrp` target is `l`, `l ± k` or `pg_hi21` of one (`:pg_hi21:l`); `as` rejects an
  integer `adrp` target;
* `lo12` of `l` or `l ± k` (`:lo12:l`) appears only as the immediate of `add #imm` without
  `lsl #12`, and as the unsigned offset (no writeback) of a single load or store (`ldr`, `str`
  and their byte, halfword and signed forms, `ldrsw`) and of `prfm` (`LDST64_ABS_LO12_NC`),
  not in pairs or `ldur`/`stur`;
* the relocation operators (milestones 16 and 20; `relocOpIssues`) are each a whole operand, in
  exactly the places GNU `as` gives their relocations: `adrp Xd, :got:s`, `adrp Xd, :gottprel:s`
  and `adrp Xd, :tlsdesc:s` (`got_entry`); the unsigned offset, without writeback, of a 64-bit
  `ldr Xt, [Xn, :got_lo12:s]`, `:gottprel_lo12:s` or `:tlsdesc_lo12:s` (`got_entry_lo12`); the
  immediate of `add` without `lsl #12` as `:tlsdesc_lo12:s` or `:tprel_lo12_nc:s+a`, and with it
  as `:tprel_hi12:s+a`. Not in `str`, narrower or signed loads, `prfm`, pairs, other immediates,
  branches or inside an expression (`refusedParts`). Only the local-exec operators take an
  addend (`TPREL(S + A)`); AAELF64's `G(GDAT(S))`, `G(GTPREL(S))` and `G(GTLSDESC(S))` are the
  entries of `S` itself, and Kraken's operators have none. Which TLS accesses a program may
  make, in which sequences, and where the TLS-descriptor call marker (`.tlsdesccall s`,
  `Item.tlsdescCall`) may be, is the code-model checker's (`AArch64Asm.Program.CodeModel`,
  `AArch64Asm.Interface.checkCodeModel`);
* every other constant field (arithmetic and logical immediates, `movz`/`movk`/`movn`, load
  and store offsets) is a plain integer: `as` reads Kraken's `#l` as an immediate, and other
  expressions are outside the shapes above;
* nowhere the current instruction's address (`before_current_instruction`,
  `after_current_instruction`, which Kraken prints as `.`);
* no literal load (`ldr`/`ldrsw` from a label, a GOT entry or `=` pool, `AddrOrLit.lit`; `as`
  makes a hidden pool for `=`);
* no addressing mode the instruction does not have: no register offset in a pair (`ldp`, `stp`,
  `ldpsw`) and no pre- or post-indexed `prfm`;
* in each shape, an addend `k` is not `Int64.minValue` (whose magnitude is not a 64-bit
  integer literal).

Whether the values fit their fields (immediate ranges, scaling, bitmask immediates, register
classes) is encodability, checked by the encoder. Names needing quotes are rejected by the
generic checker (`quotedNameInInstr`), since Kraken's printer does not quote.
-/

@[expose] public section
open VerifiedAsm

namespace AArch64Asm.AArch64

open Kraken.AArch64

/-! ## Constant expressions -/

/-- The value of a label-free integer expression (`+`, `-`), in 64-bit arithmetic. -/
def constValue : ConstExpr → Option Int64
  | .int64 i => some i
  | .add a b => do return (← constValue a) + (← constValue b)
  | .sub a b => do return (← constValue a) - (← constValue b)
  | _ => none

/-- `l + a` for a label `l` (`l`, `l + k`, `l - k`), with `k` not `Int64.minValue`. -/
def labelAddend : ConstExpr → Option (Kraken.Label × Int)
  | .label l => some (l, 0)
  | .add (.label l) (.int64 k) => if k == Int64.minValue then none else some (l, k.toInt)
  | .sub (.label l) (.int64 k) => if k == Int64.minValue then none else some (l, -k.toInt)
  | _ => none

/-- A label plus an optional addend (`labelAddend`). -/
def isLabelAddend (e : ConstExpr) : Bool := (labelAddend e).isSome

/-- A relocation operator: `:got:l`, `:gottprel:l`, `:tlsdesc:l` (`got_entry`), their `_lo12`
forms (`got_entry_lo12`), `:tprel_hi12:l+a` and `:tprel_lo12_nc:l+a`. Each is a whole operand
(`relocOpIssues`), never part of an expression (`refusedParts`). -/
def isRelocOp : ConstExpr → Bool
  | .got_entry .. | .got_entry_lo12 .. | .tprel_hi12 .. | .tprel_lo12_nc .. => true
  | _ => false

/-- Every name in a constant, plain or under a relocation operator. -/
def constRefs : ConstExpr → List Kraken.Label
  | .label l | .got_entry _ l | .got_entry_lo12 _ l | .tprel_hi12 l _ | .tprel_lo12_nc l _ => [l]
  | .add a b | .sub a b => constRefs a ++ constRefs b
  | .pg_hi21 e | .lo12 e => constRefs e
  | .int64 _ | .before_current_instruction | .after_current_instruction => []

/-- The names in a constant outside a relocation operator (`l`, `:lo12:l`, `:pg_hi21:l`; not
`:got:l`). -/
def constLabels : ConstExpr → List Kraken.Label
  | .label l => [l]
  | .add a b | .sub a b => constLabels a ++ constLabels b
  | .pg_hi21 e | .lo12 e => constLabels e
  | .got_entry .. | .got_entry_lo12 .. | .tprel_hi12 .. | .tprel_lo12_nc .. | .int64 _
  | .before_current_instruction | .after_current_instruction => []

/-! ## Data words -/

/-- The shape of a data word of `n` bytes (see `WordShape`):
* a label-free integer expression (`constValue`), any width;
* `l₁ - l₂`, any width;
* `l + a` (absolute) and `l + a - .` (relative to the word), in 4 or 8 bytes
  (`R_AARCH64_ABS32`/`ABS64`, `PREL32`/`PREL64`).

No relocation modifier is supported in data (the data-word GOT and PLT kinds, `GOTPCREL32` and
`PLT32`, are not in milestone 16's scope). -/
def wordShape (n : Nat) (e : ConstExpr) : Option WordShape :=
  if !validWidth n then none else
  match constValue e with
  | some v => some (.constant v.toInt)
  | none =>
    match e with
    | .sub (.label a) (.label b) => some (.diff a b)
    | .sub x .before_current_instruction =>
      if n == 4 || n == 8 then (labelAddend x).map fun (l, a) => .pcRel l a else none
    | _ => if n == 4 || n == 8 then (labelAddend e).map fun (l, a) => .abs l a else none

/-- The data directive of a word of `n` bytes: GNU `as`'s unaligned `.byte`, `.2byte`,
`.4byte`, `.8byte` (the words' alignment is the program's). -/
def wordDirective : Nat → String
  | 1 => ".byte"
  | n => s!".{n}byte"

/-- `+a`, `-a`, or nothing for `0`. -/
def addendText (a : Int) : String :=
  if a == 0 then "" else if a > 0 then s!"+{a}" else s!"{a}"

/-- The operand of a data word of each shape: the value (`VerifiedAsm.Print.int64Lit`), `l+a`,
`l+a-.` and `a-b`, with names quoted when needed. `modified` does not occur (`wordShape`). -/
def shapeOperand : WordShape → String
  | .constant v => VerifiedAsm.Print.int64Lit (Int64.ofInt v)
  | .abs l a => VerifiedAsm.Names.quote l ++ addendText a
  | .pcRel l a => VerifiedAsm.Names.quote l ++ addendText a ++ "-."
  | .diff a b => VerifiedAsm.Names.quote a ++ "-" ++ VerifiedAsm.Names.quote b
  | .modified m _ l a => s!"{VerifiedAsm.Names.quote l}@{m}{addendText a}"

/-- A data word: its directive and operand (`shapeOperand`). A word outside `wordShape`, which
the checker refuses, is printed with Kraken's constant printer. -/
def printWord (n : Nat) (e : ConstExpr) : String :=
  let operand := match wordShape n e with
    | some s => shapeOperand s
    | none => Kraken.AArch64.Print.constRaw e
  s!"{wordDirective n} {operand}"

/-! ## Instruction operands -/

/-- Where a constant appears in an instruction. -/
inductive Ctx where
  /-- A branch or `adr` target. -/
  | branch
  /-- An `adrp` target. -/
  | adrp
  /-- The immediate of `add #imm` without `lsl #12`: a plain integer, `:lo12:`, or the TLS
  `:tlsdesc_lo12:` and `:tprel_lo12_nc:`. -/
  | addLo12
  /-- The immediate of `add #imm, lsl #12`: a plain integer, or the TLS `:tprel_hi12:`. -/
  | addHi12
  /-- The unsigned offset of a single load or store other than a 64-bit `ldr`, or of a `prfm`: a
  plain integer or `:lo12:`. -/
  | lo12Imm
  /-- The unsigned offset of a 64-bit `ldr`: a plain integer, `:lo12:`, `:got_lo12:`, or the TLS
  `:gottprel_lo12:` and `:tlsdesc_lo12:`. -/
  | ldr64
  /-- Any other immediate or offset: a plain integer. -/
  | imm
  deriving DecidableEq, Repr

/-- The immediate of an arithmetic instruction; `add` when it is that of `add` (the only one in
which `:lo12:` and the TLS operators may appear). -/
def extOrImm (add : Bool) : ExtOrImmReg → List (Ctx × ConstExpr)
  | .ext _ => []
  | .imm { imm, shift := .S0 } => [(if add then .addLo12 else .imm, imm)]
  | .imm { imm, shift := .S12 } => [(if add then .addHi12 else .imm, imm)]

/-- The offset of an address, its unsigned offset in the context `c` (`.lo12Imm` for a single
load or store or a `prfm`, `.ldr64` for a 64-bit `ldr`, `.imm` for a pair). -/
def addr (c : Ctx) (a : AddrExpr) : List (Ctx × ConstExpr) :=
  match a.off with
  | .imm { imm, index := none } => [(c, imm)]
  | .imm { imm, index := some _ } => [(.imm, imm)]
  | .reg _ => []

/-- A load's address or literal (literal loads are refused: `specialIssues`), its unsigned
offset in the context `c`. -/
def addrOrLit (c : Ctx) : AddrOrLit → List (Ctx × ConstExpr)
  | .addr a => addr c a
  | .lit (.addr _) | .lit (.got_entry ..) => []
  | .lit (.pool { expr }) => [(.imm, expr)]

def unscaled (a : UnscaledAddrExpr) : List (Ctx × ConstExpr) := [(.imm, a.imm)]

/-- The constants of an operation, with where they appear. -/
def operation {w} : Operation w → List (Ctx × ConstExpr)
  | .LDR _ s => addrOrLit (if w = .W64 then .ldr64 else .lo12Imm) s
  | .LDRSW _ s => addrOrLit .lo12Imm s
  | .STR _ a | .LDRB _ a | .STRB _ a | .LDRSB _ a | .LDRH _ a | .STRH _ a | .LDRSH _ a =>
    addr .lo12Imm a
  | .LDP _ _ a | .STP _ _ a | .LDPSW _ _ a => addr .imm a
  -- `prfm …, [x, :lo12:sym]` is `LDST64_ABS_LO12_NC`, in GNU `as` as in the encoder.
  | .PRFM _ a => addr .lo12Imm a
  | .LDUR _ a | .STUR _ a | .LDURB _ a | .STURB _ a | .LDURSB _ a | .LDURH _ a | .STURH _ a
  | .LDURSH _ a | .LDURSW _ a => unscaled a
  | .ADD_e _ _ s => extOrImm true s
  | .ADDS_e _ _ s | .SUB_e _ _ s | .SUBS_e _ _ s => extOrImm false s
  | .AND_i _ _ c | .ANDS_i _ _ c | .ORR_i _ _ c | .EOR_i _ _ c => [(.imm, c)]
  | .MOVZ _ c _ | .MOVK _ c _ | .MOVN _ c _ => [(.imm, c)]
  | .ADR _ t | .B t | .B_cond _ t | .BL t | .CBZ _ t | .CBNZ _ t | .TBZ _ _ t | .TBNZ _ _ t =>
    [(.branch, t)]
  | .ADRP _ t => [(.adrp, t)]
  | .ADD_s .. | .ADDS_s .. | .SUB_s .. | .SUBS_s .. | .ADC .. | .ADCS .. | .SBC .. | .SBCS ..
  | .SDIV .. | .UDIV .. | .MADD .. | .MSUB .. | .SMULH .. | .UMULH .. | .SMADDL .. | .UMADDL ..
  | .SMSUBL .. | .UMSUBL .. | .AND_s .. | .ANDS_s .. | .ORR_s .. | .ORN_s .. | .EOR_s .. | .EON_s ..
  | .BIC_s .. | .BICS_s .. | .BFM .. | .SBFM .. | .UBFM .. | .CLZ .. | .CLS .. | .RBIT .. | .REV ..
  | .REV16 .. | .REV32 .. | .EXTR .. | .LSLV .. | .LSRV .. | .ASRV .. | .RORV .. | .CSEL ..
  | .CSINC .. | .CSINV .. | .CSNEG .. | .CCMP_reg .. | .CCMP_imm .. | .CCMN_reg .. | .CCMN_imm ..
  | .BLR _ | .BR _ | .RET _ | .RETA _ | .NOP | .BTI _ | .PACISP _ | .AUTISP _
  | .MRS .. | .BRK _ | .UDF _
  -- Milestone 20's atomic forms: their address is a base register alone.
  | .DMB _ | .CLREX | .LDAR .. | .LDARB .. | .LDARH .. | .LDAPR .. | .LDAPRB .. | .LDAPRH ..
  | .STLR .. | .STLRB .. | .STLRH .. | .LDXR .. | .LDXRB .. | .LDXRH .. | .LDAXR .. | .LDAXRB ..
  | .LDAXRH .. | .LDXP .. | .LDAXP .. | .STXR .. | .STXRB .. | .STXRH .. | .STLXR .. | .STLXRB ..
  | .STLXRH .. | .STXP .. | .STLXP .. | .ATOMIC .. | .ATOMICB .. | .ATOMICH .. | .CAS .. | .CASB ..
  | .CASH .. | .CASP .. => []

/-- Every constant of an instruction, with where it appears. -/
def instrConsts (i : Instr) : List (Ctx × ConstExpr) := operation i.operation

/-- The label of a literal load (`ldr Rt, label`). -/
def litLabels : Instr → List Kraken.Label
  | ⟨_, .LDR _ (.lit (.addr { label }))⟩ | ⟨_, .LDRSW _ (.lit (.addr { label }))⟩ => [label]
  | _ => []

/-- The symbol of a literal load from a GOT entry (`ldr Rt, :got:s`), with whether the entry is
a TLS one (`gottprel`, `tlsdesc`; not `got`). -/
def litEntries : Instr → List (Kraken.Label × Bool)
  | ⟨_, .LDR _ (.lit (.got_entry e l))⟩ | ⟨_, .LDRSW _ (.lit (.got_entry e l))⟩ =>
    [(l, e != .got)]
  | _ => []

/-- Every name an instruction refers to. -/
def instrRefs (i : Instr) : List Kraken.Label :=
  (instrConsts i).flatMap (constRefs ·.2) ++ litLabels i ++ (litEntries i).map (·.1)

/-- The names under a relocation operator in a constant, each with whether the operator is a
TLS one (`:gottprel:`, `:tlsdesc:`, their `_lo12` forms, `:tprel_hi12:` and `:tprel_lo12_nc:`;
not `:got:` and `:got_lo12:`). -/
def constModRefs : ConstExpr → List (Kraken.Label × Bool)
  | .got_entry e l | .got_entry_lo12 e l => [(l, e != .got)]
  | .tprel_hi12 l _ | .tprel_lo12_nc l _ => [(l, true)]
  | .add a b | .sub a b => constModRefs a ++ constModRefs b
  | .pg_hi21 e | .lo12 e => constModRefs e
  | .label _ | .int64 _ | .before_current_instruction | .after_current_instruction => []

/-- The names an instruction refers to under a relocation operator, with whether it is a TLS
one, which the core's structural checker then requires to be `tlsObject` symbols exactly when
it is. (The TLS-descriptor call marker names its symbol as an item, `Item.tlsdescCall`.) -/
def instrModRefs (i : Instr) : List (Kraken.Label × Bool) :=
  (instrConsts i).flatMap (constModRefs ·.2) ++ litEntries i

/-- The names an instruction refers to plainly, one entry per occurrence (not under a relocation
operator; an instruction has no label differences). -/
def instrPlainRefs (i : Instr) : List Kraken.Label :=
  (instrConsts i).flatMap (constLabels ·.2) ++ litLabels i

/-! ## Form issues -/

/-- Whether a constant has a TLS relocation operator anywhere (`constModRefs`). -/
def hasTls (e : ConstExpr) : Bool := (constModRefs e).any (·.2)

/-- The parts of a constant that are refused wherever they appear inside it: a relocation
operator (`isRelocOp`), which is one only as a whole operand (`relocOpIssues`), and the current
instruction's address. -/
def refusedParts : ConstExpr → List FormIssue
  | .before_current_instruction | .after_current_instruction =>
    [.arch "the current instruction's address, not supported (Kraken prints it as `.`)"]
  | .add a b | .sub a b => refusedParts a ++ refusedParts b
  | .pg_hi21 e | .lo12 e => refusedParts e
  | e =>
    if isRelocOp e then [.arch "a relocation operator (`:got:`, `:tprel_hi12:`, …) inside an \
      expression; it must be the whole operand"]
    else []

/-! ### The relocation operators -/

/-- A relocation operator as GNU `as` writes it, without its operand. -/
def relocOpText : ConstExpr → String
  | .got_entry e _ => s!":{Kraken.AArch64.Print.gotEntry e}:"
  | .got_entry_lo12 e _ => s!":{Kraken.AArch64.Print.gotEntry e}_lo12:"
  | .tprel_hi12 .. => ":tprel_hi12:"
  | _ => ":tprel_lo12_nc:"

/-- Where a relocation operator may appear, in words. -/
def relocOpPlaces : ConstExpr → String
  | .got_entry e _ => s!"`adrp Xd, :{Kraken.AArch64.Print.gotEntry e}:s`"
  | .got_entry_lo12 .tlsdesc _ =>
    "the unsigned offset of a 64-bit `ldr Xt, [Xn, :tlsdesc_lo12:s]` and \
      `add Rd, Rn, :tlsdesc_lo12:s` (without `lsl #12`)"
  | .got_entry_lo12 e _ =>
    s!"the unsigned offset of a 64-bit `ldr Xt, [Xn, :{Kraken.AArch64.Print.gotEntry e}_lo12:s]`"
  | .tprel_hi12 .. => "`add Rd, Rn, :tprel_hi12:s, lsl #12`"
  | _ => "`add Rd, Rn, :tprel_lo12_nc:s` (without `lsl #12`)"

/-- Why a relocation operator `e` (`isRelocOp`) in context `c` would not print faithfully or mean
what the AST says: it is out of its place (each has exactly the places GNU `as` gives its
relocation), or it is a local-exec one whose addend is `Int64.minValue` (whose magnitude is not a
64-bit integer literal). The GOT entry operators take no addend: AAELF64's `G(GDAT(S))`,
`G(GTPREL(S))` and `G(GTLSDESC(S))` are the entries of `S` itself. -/
def relocOpIssues : Ctx × ConstExpr → List FormIssue
  | (.adrp, .got_entry ..) | (.ldr64, .got_entry_lo12 ..)
  | (.addLo12, .got_entry_lo12 .tlsdesc _) => []
  | (.addLo12, .tprel_lo12_nc _ a) | (.addHi12, .tprel_hi12 _ a) =>
    if a == Int64.minValue then [.arch "a local-exec addend of -2^63, not supported"] else []
  | (_, e) => [.arch s!"{relocOpText e} outside {relocOpPlaces e}"]

/-- Why a constant that must be a plain integer (or, where allowed, `:lo12:`) is not one. -/
def immIssues : ConstExpr → List FormIssue
  | .int64 _ => []
  | .label _ => [.arch "a label as an immediate (`as` reads `#l` as an immediate)"]
  | .lo12 _ => [.arch ":lo12: outside `add #imm` and single load, store or `prfm` offsets"]
  | .pg_hi21 _ => [.arch ":pg_hi21: outside `adrp`"]
  | _ => [.operandShape]

/-- Whether `constIssues` judges the place of the constant `e`: when it is a relocation operator
(`relocOpIssues`), or holds no part refused everywhere (`refusedParts`); beside those parts only
the outer operator's place is judged (`operatorIssues`). -/
def placeJudged (e : ConstExpr) : Bool := isRelocOp e || (refusedParts e).isEmpty

/-- Where the outermost operator of a constant is out of place whatever its operand: `:lo12:`
in an immediate that takes none (`add #imm` with `lsl #12`, say), and `:pg_hi21:` outside
`adrp`. -/
def operatorIssues : Ctx × ConstExpr → List FormIssue
  | (.imm, e@(.lo12 _)) | (.imm, e@(.pg_hi21 _)) | (.addHi12, e@(.lo12 _))
  | (.addHi12, e@(.pg_hi21 _)) | (.addLo12, e@(.pg_hi21 _)) | (.lo12Imm, e@(.pg_hi21 _))
  | (.ldr64, e@(.pg_hi21 _)) => immIssues e
  | _ => []

/-- Why one operand constant would not print faithfully: a relocation operator out of place
(`relocOpIssues`); otherwise the parts refused everywhere (`refusedParts`), and then why its
shape does not fit its place. A relocation operator inside an expression and the current
instruction's address leave no shape to judge, so beside them only the outer operator's place is
(`operatorIssues`). -/
def constIssues : Ctx × ConstExpr → List FormIssue
  | (c, e) =>
    if isRelocOp e then relocOpIssues (c, e) else
    let refused := refusedParts e
    if !refused.isEmpty then refused ++ operatorIssues (c, e) else
    match c, e with
    | .branch, .int64 _ => []
    | .branch, e => if isLabelAddend e then [] else [.unanchoredBranch]
    | .adrp, .pg_hi21 x =>
      if isLabelAddend x then [] else [.arch "an `adrp` target other than a label plus addend"]
    | .adrp, .int64 _ => [.arch "an integer `adrp` target (`as` rejects it)"]
    | .adrp, e =>
      if isLabelAddend e then [] else [.arch "an `adrp` target other than a label plus addend"]
    | .addLo12, .lo12 x | .lo12Imm, .lo12 x | .ldr64, .lo12 x =>
      if isLabelAddend x then [] else [.arch ":lo12: of something other than a label plus addend"]
    | .addLo12, e | .addHi12, e | .lo12Imm, e | .ldr64, e | .imm, e => immIssues e

/-- Literal loads (`ldr Rt, label`, `ldr Rt, =value`, `ldr Rt, :got:s`; decision D6), and the
addressing modes the instruction does not have, which `as` rejects whatever the registers and
values: a register offset in a pair (`ldp`, `stp`, `ldpsw`), and a pre- or post-indexed
`prfm`. Every other pairing of a load, store or `prfm` with an addressing mode of Kraken's
`AddrExpr` exists (single loads and stores have all four; pairs the three immediate ones;
`prfm` the unsigned offset and the register offset). -/
def specialIssues : Instr → List FormIssue
  | ⟨_, .LDR _ (.lit _)⟩ | ⟨_, .LDRSW _ (.lit _)⟩ =>
    [.arch "a literal load (`ldr Rt, label`, `=value` or `:got:s`), not supported"]
  | ⟨_, .LDP _ _ { off := .reg _, .. }⟩ | ⟨_, .STP _ _ { off := .reg _, .. }⟩
  | ⟨_, .LDPSW _ _ { off := .reg _, .. }⟩ =>
    [.arch "a register offset in a load or store pair (no such addressing mode)"]
  | ⟨_, .PRFM _ { off := .imm { index := some _, .. }, .. }⟩ =>
    [.arch "a pre- or post-indexed `prfm` (no such addressing mode)"]
  | _ => []

/-- Why an instruction would not print faithfully (see the module documentation). -/
def instrIssues (i : Instr) : List FormIssue :=
  match i with
  -- A literal load is refused as a whole, so its pool value's shape is not a further issue;
  -- the parts refused everywhere (a relocation operator, say) still are.
  | ⟨_, .LDR _ (.lit _)⟩ | ⟨_, .LDRSW _ (.lit _)⟩ =>
    specialIssues i ++ (instrConsts i).flatMap fun c =>
      if isRelocOp c.2 then relocOpIssues c else refusedParts c.2
  | _ => specialIssues i ++ (instrConsts i).flatMap constIssues

/-! ## Code alignment -/

/-- The `nop` encoding, `0xd503201f`. -/
def nopWord : String := "0xd503201f"

/-- Code alignment to `2 ^ k` with `nop` fill. The printer cannot see the offset, which in a
code section holding data need not be a multiple of 4, so the padding is in two steps:
`.p2align min k 2` first pads to a word (or to 2 bytes), at most 3 bytes and only after data,
and then, for `k ≥ 3`, `.p2alignl k, 0xd503201f` pads with whole `nop` words (`as` rejects a
`.p2alignl` padding that is not a multiple of 4). Each step's padding is from the offset to
the next multiple of its alignment, so the label after them is at the next multiple of
`2 ^ k`, as the layout says, and the section's alignment is at least `2 ^ k`. The first step
has no fill operand: `as` then pads with zero bytes and maps them as data (`$d`), with the
code mapping symbol `$x` at the first `nop` word; with an explicit fill (`.p2align 2,0`) it
maps the zero bytes as code, so that `objdump` decodes across the word boundary (black-box
`as` 2.45.1 and 2.46). Any padding an instruction can run through is `nop`s: instructions are
4 bytes, so after one the offset is a word. Nothing for `k = 0`. -/
def codeAlign (k : Nat) : List String :=
  if k = 0 then [] else
  s!".p2align {min k 2}" :: (if k ≥ 3 then [s!".p2alignl {k}, {nopWord}"] else [])

/-! ## Mapping-symbol names

AAELF64's mapping symbols mark the code (`$x`) and data (`$d`) in a section, and may carry a
suffix (`$x.<any>`, `$d.<any>`). ELF tools read any local symbol of such a name as one,
quoted or not: a label `$d` before an instruction makes `objdump` (and anything following the
mapping) treat that code as data. So no label or symbol of an AArch64 program may have such a
name. The rule reserves, conservatively, `$` followed by any one ASCII letter, alone or before
a `.` (which also covers AArch32's `$a`/`$t` and Morello's `$c`). -/

/-- A name of AAELF64's mapping-symbol form: `$` and one ASCII letter, alone or before `.`. -/
def isMappingSymbolName (s : String) : Bool :=
  match s.toList with
  | '$' :: c :: rest => (c.isLower || c.isUpper) && (rest.isEmpty || rest.head? == some '.')
  | _ => false

/-- The checker error for a label or symbol of mapping-symbol form. -/
def mappingNameError (l : String) : ErrorKind :=
  .arch s!"the name {Names.quote l} is reserved for AAELF64 mapping symbols ($x, $d, $x.…, $d.…)"

/-- Labels and symbols with mapping-symbol names (`isMappingSymbolName`). Not part of the core's
`Program.check`, which has no architecture hook for names: the AArch64 program checker
(step 15.6) runs it after the structural check. -/
def nameErrors {A : Arch} (p : VerifiedAsm.Program A) : List CheckError :=
  (p.sections.zipIdx.flatMap fun (s, si) => s.items.zipIdx.filterMap fun
    | (.kraken (.label l), ii) =>
      if isMappingSymbolName l then some ⟨.item si ii, mappingNameError l⟩ else none
    | _ => none) ++
  p.symbols.zipIdx.filterMap fun (sym, i) =>
    if isMappingSymbolName sym.name then some ⟨.symbol i, mappingNameError sym.name⟩ else none

/-! ## Printing -/

/-- The word of a single store-exclusive whose status register is `wzr` and whose base is
`sp`, both register 31 (`stxr`, `stlxr` and their byte and halfword forms); `none` for every
other instruction. The Arm ARM's overlap condition for the status register and the base is
`s == n && n != 31`, so the form is well defined and the encoder accepts it, but GNU `as` (2.42
to 2.46) compares the register numbers and warns "unpredictable: identical base and status
registers", an error under `--fatal-warnings`. A stored zero register as well (`stxr wzr, xzr,
[sp]`) is excluded: the status register is then the stored register, which is CONSTRAINED
UNPREDICTABLE, so the encoder refuses it and its text, which `as` refuses too, is printed rather
than a word `as` would take silently (Codex's round 2). The pairs (`stxp`, `stlxp`) and the other
forms of milestone 20 with `wzr`/`xzr` beside `sp` assemble without a warning, and are never
printed as words. -/
def statusZrSpWord? : Instr → Option Nat
  | ⟨w, .STXR st s a⟩ => word (if w = .W64 then 3 else 2) 0 st s a
  | ⟨_, .STXRB st s a⟩ => word 0 0 st s a
  | ⟨_, .STXRH st s a⟩ => word 1 0 st s a
  | ⟨w, .STLXR st s a⟩ => word (if w = .W64 then 3 else 2) 1 st s a
  | ⟨_, .STLXRB st s a⟩ => word 0 1 st s a
  | ⟨_, .STLXRH st s a⟩ => word 1 1 st s a
  | _ => none
where
  /-- `Encode.storeExcl`'s word, when the status register and the base are both 31 and the
  stored register is not. -/
  word {w} (size o0 : Nat) (st : RegOrZr .W32) (s : RegOrZr w) (a : BaseAddrExpr) : Option Nat :=
    if Encode.zrNum st = 31 ∧ Encode.spNum a.base = 31 ∧ Encode.zrNum s ≠ 31 then
      some (Encode.exclWord size 0 0 0 31 o0 31 31 (Encode.zrNum s))
    else none

/-- An instruction as GNU `as` source: Kraken's text, except a form `as` refuses under
`--fatal-warnings` (`statusZrSpWord?`), which is its word, `.inst 0x…`, with Kraken's text in a
comment. -/
def printInstr (i : Instr) : String :=
  match statusZrSpWord? i with
  | some n => s!".inst {VerifiedAsm.Print.hexWord n}\t// {Kraken.AArch64.Print.instr i}"
  | none => Kraken.AArch64.Print.instr i

/-! ## The property note -/

/-- `GNU_PROPERTY_AARCH64_FEATURE_1_AND` (AAELF64, "Program Property"): bit 0 BTI, bit 1 PAC,
bit 2 GCS (never set here). -/
def featureAndType : UInt32 := 0xc0000000

/-- The `GNU_PROPERTY_AARCH64_FEATURE_1_AND` mask declaring BTI and PAC as given, or `none`
when neither is: then no note is printed at all (an output with no note is unmarked, as one
with an empty mask would be, and `ld` gives a link with an unmarked input no property). -/
def propertyMask (bti pac : Bool) : Option UInt32 :=
  if bti || pac then some ((if bti then 1 else 0) ||| (if pac then 2 else 0)) else none

/-- The directives before the note's words. -/
def propertyNoteHeader : List String :=
  ["\t.section .note.gnu.property,\"a\",@note", "\t.p2align 3"]

/-- A `.4byte` line: on little-endian AArch64, `as` writes the value's four bytes
little-endian (`Property.le32`). -/
def fourByte (w : UInt32) : String := "\t.4byte " ++ VerifiedAsm.Print.hexWord w.toNat

/-- **The property note**: the section, aligned to 8, and the payload as eight `.4byte` words,
its little-endian chunks (`propertyNote_bytes`). `as` 2.42, 2.45.1 and 2.46 assemble it to the
payload, and `readelf -n` reads mask 3 as `AArch64 feature: BTI, PAC` (black box). -/
def propertyNote (p : Property) : List String :=
  propertyNoteHeader ++ (Property.words32 p.payload).map fourByte

/-- **The printed words are exactly the payload**: the note is the header and one `.4byte` per
word, eight words, whose little-endian bytes (as `.4byte` assembles them) are `p.payload`. -/
theorem propertyNote_bytes (p : Property) :
    ∃ ws : List UInt32, propertyNote p = propertyNoteHeader ++ ws.map fourByte ∧
      ws.length = 8 ∧ ws.flatMap Property.le32 = p.payload :=
  ⟨_, rfl, by rw [Property.payload_words]; rfl,
    Property.words32_le32 _ (by rw [Property.payload_length])⟩

/-- No note exactly when neither feature is declared. -/
theorem propertyMask_eq_none (bti pac : Bool) :
    propertyMask bti pac = none ↔ bti = false ∧ pac = false := by
  cases bti <;> cases pac <;> decide

/-- A declared mask has BTI as bit 0 and PAC as bit 1, and no other bit (GCS is never set). -/
theorem propertyMask_bits (bti pac : Bool) (m : UInt32) (h : propertyMask bti pac = some m) :
    m.toNat % 2 = bti.toNat ∧ m.toNat / 2 % 2 = pac.toNat ∧ m.toNat < 4 := by
  cases bti <;> cases pac <;> simp [propertyMask] at h <;> subst h <;> decide

end AArch64

open AArch64 in
/-- AArch64 over Kraken's AArch64 AST. Reducible, as `x86_64` is, so that a core fragment's
`prog : Kraken.Program aarch64.Instr aarch64.Const` is a `Kraken.AArch64.Program` to instance
search and `simp`. -/
@[reducible] def aarch64 : Arch where
  Instr := Kraken.AArch64.Instr
  Const := Kraken.AArch64.ConstExpr
  label := .label
  instrRefs := AArch64.instrRefs
  -- The symbols of the relocation operators.
  instrModRefs := AArch64.instrModRefs
  -- AArch64 has no `@PLT`.
  instrPltRefs _ := []
  instrPlainRefs := AArch64.instrPlainRefs
  instrDiffs _ := []
  maxInstrSize := 4
  instrIssues := AArch64.instrIssues
  wordShape := AArch64.wordShape
  printInstr := AArch64.printInstr
  printWord := AArch64.printWord
  printCodeAlign := AArch64.codeAlign
  -- The CIE's data alignment factor is `-8`, and the CFA is `sp + 0` on entry.
  cfiOffsetAlign := 8
  cfiInitialCfaOffset := 0
  commentPrefix := "//"
  featureAndNote := some ⟨AArch64.featureAndType, AArch64.propertyNote⟩
  -- `RA_SIGN_STATE` (AADWARF64), which `.cfi_negate_ra_state` toggles for PAC return signing.
  cfiRaStateReg := some 34
  -- `.tlsdesccall s`, before a TLS descriptor call's `blr`.
  hasTlsdescCall := true

/-! The program layer's types over `aarch64`, so that field notation finds the AArch64
functions on them as well as the core's (as for x86-64's `X86Asm.Program`). -/

/-- An AArch64 assembly program. -/
abbrev Program := VerifiedAsm.Program aarch64

/-- An item of an AArch64 section body. -/
abbrev Item := VerifiedAsm.Item aarch64

/-- An AArch64 section and its items. -/
abbrev Section := VerifiedAsm.Section aarch64

end AArch64Asm
