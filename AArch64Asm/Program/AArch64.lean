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
* the GOT forms (milestone 16) are exactly `adrp Xd, :got:s` (`pg_hi21 (sym got s)`) and the
  unsigned offset, without writeback, of a 64-bit `ldr Xt, [Xn, :got_lo12:s]`
  (`lo12 (sym got s)`), each of a bare symbol: Kraken prints only these two as `:got:` and
  `:got_lo12:` (anything else under the modifier as `s@got`, which `as` rejects), and
  `ADR_GOT_PAGE` and `LD64_GOT_LO12_NC` take no addend (AAELF64's `GDAT(S + A)` is a slot of
  `S + A`). Not in `str`, narrower or signed loads, `prfm`, `add`, pairs or any other place;
* every other constant field (arithmetic and logical immediates, `movz`/`movk`/`movn`, load
  and store offsets) is a plain integer: `as` reads Kraken's `#l` as an immediate, and other
  expressions are outside the shapes above;
* the TLS forms (milestone 20, step 20.9; `tlsIssues`) are exactly the operators Kraken prints
  for GNU `as` (`Kraken.AArch64.Print.symOperator`), each around a symbol (`sym m s`):
  `adrp Xd, :gottprel:s` and `adrp Xd, :tlsdesc:s` (`pg_hi21`); the unsigned offset, without
  writeback, of a 64-bit `ldr Xt, [Xn, :gottprel_lo12:s]` or `ldr Xt, [Xn, :tlsdesc_lo12:s]`
  (`lo12`); the immediate of `add` without `lsl #12` as `:tlsdesc_lo12:s` or `:tprel_lo12_nc:s`
  (`lo12`), and with it as `:tprel_hi12:s` (`hi12`); and `.tlsdesccall s` before a `blr`
  (`BLR_tlsdesc`). A TLS modifier anywhere else, or under another operator, is refused. The
  local-exec operators take an addend (`:tprel_hi12:s+a`, `:tprel_lo12_nc:s-a`; `TPREL(S + A)`,
  which the encoder takes and Kraken's printer prints since step 20.3b); the initial-exec and
  descriptor ones take none (AAELF64's `G(GTPREL(S))` and `G(GTLSDESC(S))`, though `as` accepts
  one). Which TLS accesses a program may make, in which sequences, is the code-model
  checker's (`AArch64Asm.Program.CodeModel`, `AArch64Asm.Interface.checkCodeModel`);
* nowhere `hi12` other than `:tprel_hi12:`, nor the current instruction's address
  (`before_current_instruction`, `after_current_instruction`, which Kraken prints as `.`);
* no literal load (`ldr`/`ldrsw` from a label or `=` pool, `AddrOrLit.lit`; `as` makes a hidden
  pool for `=`);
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

/-- Every name in a constant, plain or under a modifier. -/
def constRefs : ConstExpr → List Kraken.Label
  | .label l | .sym _ l => [l]
  | .add a b | .sub a b => constRefs a ++ constRefs b
  | .pg_hi21 e | .lo12 e | .hi12 e => constRefs e
  | .int64 _ | .before_current_instruction | .after_current_instruction => []

/-- The names in a constant outside a modifier (`l`, `:lo12:l`, `:pg_hi21:l`; not `l@got`). -/
def constLabels : ConstExpr → List Kraken.Label
  | .label l => [l]
  | .add a b | .sub a b => constLabels a ++ constLabels b
  | .pg_hi21 e | .lo12 e | .hi12 e => constLabels e
  | .sym .. | .int64 _ | .before_current_instruction | .after_current_instruction => []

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

/-- A load's address or literal (literal loads are refused: `literalIssue`), its unsigned
offset in the context `c`. -/
def addrOrLit (c : Ctx) : AddrOrLit → List (Ctx × ConstExpr)
  | .addr a => addr c a
  | .lit (.addr _) => []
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
  | .BLR _ | .BLR_tlsdesc .. | .BR _ | .RET _ | .RETA _ | .NOP | .BTI _ | .PACISP _ | .AUTISP _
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

/-- The symbol named by `.tlsdesccall`. -/
def tlsdescLabels : Instr → List Kraken.Label
  | ⟨_, .BLR_tlsdesc l _⟩ => [l]
  | _ => []

/-- Every name an instruction refers to. -/
def instrRefs (i : Instr) : List Kraken.Label :=
  (instrConsts i).flatMap (constRefs ·.2) ++ litLabels i ++ tlsdescLabels i

/-- The names under a relocation modifier in a constant, each with whether the modifier is a
TLS one (`gottprel`, `tlsdesc`, `tprel`; not `got`). -/
def constModRefs : ConstExpr → List (Kraken.Label × Bool)
  | .sym m l => [(l, m != .got)]
  | .add a b | .sub a b => constModRefs a ++ constModRefs b
  | .pg_hi21 e | .lo12 e | .hi12 e => constModRefs e
  | .label _ | .int64 _ | .before_current_instruction | .after_current_instruction => []

/-- The names an instruction refers to under a relocation modifier, with whether it is a TLS
one: the GOT forms' symbols (`false`), and those of the TLS modifiers and of `.tlsdesccall`
(`true`), which the core's structural checker then requires to be `tlsObject` symbols. -/
def instrModRefs (i : Instr) : List (Kraken.Label × Bool) :=
  (instrConsts i).flatMap (constModRefs ·.2) ++ (tlsdescLabels i).map (·, true)

/-- The names an instruction refers to plainly, one entry per occurrence (not under a modifier;
an instruction has no label differences). -/
def instrPlainRefs (i : Instr) : List Kraken.Label :=
  (instrConsts i).flatMap (constLabels ·.2) ++ litLabels i

/-! ## Form issues -/

/-- Whether a constant has a TLS relocation modifier (`sym` with `gottprel`, `tlsdesc` or
`tprel`) anywhere. -/
def hasTls : ConstExpr → Bool
  | .sym m _ => m != .got
  | .add a b | .sub a b => hasTls a || hasTls b
  | .pg_hi21 e | .lo12 e | .hi12 e => hasTls e
  | _ => false

/-- The parts of a constant that are refused wherever they appear: `hi12` other than around a TLS
modifier (`:tprel_hi12:`), and the current instruction's address. (The GOT modifier is refused
outside its two forms, `gotIssues`, and the TLS modifiers outside theirs, `tlsIssues`.) -/
def refusedParts : ConstExpr → List FormIssue
  | .sym _ _ => []
  | .hi12 e =>
    if hasTls e then refusedParts e
    else .arch ":hi12: other than `:tprel_hi12:`, not supported" :: refusedParts e
  | .before_current_instruction | .after_current_instruction =>
    [.arch "the current instruction's address, not supported (Kraken prints it as `.`)"]
  | .add a b | .sub a b => refusedParts a ++ refusedParts b
  | .pg_hi21 e | .lo12 e => refusedParts e
  | .label _ | .int64 _ => []

/-! ### The TLS operators -/

/-- The TLS operators Kraken's printer writes for GNU `as` (`Kraken.AArch64.Print.symOperator`),
each around a symbol, and the relocation `as` makes of it where the encoder takes it. -/
inductive TlsOp where
  /-- `:gottprel:s`, an `adrp` target (`TLSIE_ADR_GOTTPREL_PAGE21`). -/
  | gottprelPage
  /-- `:gottprel_lo12:s`, the offset of a 64-bit `ldr` (`TLSIE_LD64_GOTTPREL_LO12_NC`). -/
  | gottprelLo12
  /-- `:tlsdesc:s`, an `adrp` target (`TLSDESC_ADR_PAGE21`). -/
  | tlsdescPage
  /-- `:tlsdesc_lo12:s`, the offset of a 64-bit `ldr` (`TLSDESC_LD64_LO12`) or the immediate of
  `add` (`TLSDESC_ADD_LO12`). -/
  | tlsdescLo12
  /-- `:tprel_hi12:s`, the immediate of `add` with `lsl #12` (`TLSLE_ADD_TPREL_HI12`). -/
  | tprelHi12
  /-- `:tprel_lo12_nc:s`, the immediate of `add` without it (`TLSLE_ADD_TPREL_LO12_NC`). -/
  | tprelLo12
  deriving DecidableEq, Repr

/-- The operator as GNU `as` writes it. -/
def TlsOp.text : TlsOp → String
  | .gottprelPage => ":gottprel:" | .gottprelLo12 => ":gottprel_lo12:"
  | .tlsdescPage => ":tlsdesc:" | .tlsdescLo12 => ":tlsdesc_lo12:"
  | .tprelHi12 => ":tprel_hi12:" | .tprelLo12 => ":tprel_lo12_nc:"

/-- The modifier under the operator. -/
def TlsOp.modifier : TlsOp → SymModifier
  | .gottprelPage | .gottprelLo12 => .gottprel
  | .tlsdescPage | .tlsdescLo12 => .tlsdesc
  | .tprelHi12 | .tprelLo12 => .tprel

/-- Where the operator may appear (`Ctx`). -/
def TlsOp.allowedIn : TlsOp → Ctx → Bool
  | .gottprelPage, c | .tlsdescPage, c => c == .adrp
  | .gottprelLo12, c => c == .ldr64
  | .tlsdescLo12, c => c == .ldr64 || c == .addLo12
  | .tprelHi12, c => c == .addHi12
  | .tprelLo12, c => c == .addLo12

/-- Where the operator may appear, in words. -/
def TlsOp.places : TlsOp → String
  | .gottprelPage => "`adrp Xd, :gottprel:s`"
  | .tlsdescPage => "`adrp Xd, :tlsdesc:s`"
  | .gottprelLo12 => "the unsigned offset of a 64-bit `ldr Xt, [Xn, :gottprel_lo12:s]`"
  | .tlsdescLo12 =>
    "the unsigned offset of a 64-bit `ldr Xt, [Xn, :tlsdesc_lo12:s]` and \
      `add Rd, Rn, :tlsdesc_lo12:s`"
  | .tprelHi12 => "`add Rd, Rn, :tprel_hi12:s, lsl #12`"
  | .tprelLo12 => "`add Rd, Rn, :tprel_lo12_nc:s` (without `lsl #12`)"

/-- A local-exec operator (`TPREL(S + A)`, which takes an addend). -/
def TlsOp.localExec : TlsOp → Bool
  | .tprelHi12 | .tprelLo12 => true
  | _ => false

/-- `sym m l`, `sym m l + k` or `sym m l - k` (`k` not `Int64.minValue`): the modifier, the
symbol and the addend. -/
def symAddend : ConstExpr → Option (SymModifier × Kraken.Label × Int)
  | .sym m l => some (m, l, 0)
  | .add (.sym m l) (.int64 k) => if k == Int64.minValue then none else some (m, l, k.toInt)
  | .sub (.sym m l) (.int64 k) => if k == Int64.minValue then none else some (m, l, -k.toInt)
  | _ => none

/-- The TLS operator of a constant, with its symbol and addend: `pg_hi21`, `lo12` or `hi12`
around `sym m l` plus an addend (`symAddend`), `m` a TLS modifier, in the pairings Kraken's
printer knows (`TlsOp`). Anything else is `none`. -/
def tlsOperand : ConstExpr → Option (TlsOp × Kraken.Label × Int)
  | .pg_hi21 x => match symAddend x with
    | some (.gottprel, l, k) => some (.gottprelPage, l, k)
    | some (.tlsdesc, l, k) => some (.tlsdescPage, l, k)
    | _ => none
  | .lo12 x => match symAddend x with
    | some (.gottprel, l, k) => some (.gottprelLo12, l, k)
    | some (.tlsdesc, l, k) => some (.tlsdescLo12, l, k)
    | some (.tprel, l, k) => some (.tprelLo12, l, k)
    | _ => none
  | .hi12 x => match symAddend x with
    | some (.tprel, l, k) => some (.tprelHi12, l, k)
    | _ => none
  | _ => none

/-- Why a TLS modifier in context `c` would not print faithfully or mean what the AST says, if
the constant `e` has one (`hasTls`): it is not under one of the operators (`tlsOperand`), or the
operator is out of its place (`TlsOp.allowedIn`), or it is an initial-exec or descriptor operator
around an addend, even `+ 0` (the encoder takes none). The local-exec operators take any addend
but `Int64.minValue` (`symAddend`), which Kraken's printer writes as `s+a` or `s-a`. -/
def tlsIssues : Ctx × ConstExpr → List FormIssue
  | (c, e) =>
    if !hasTls e then [] else
    match tlsOperand e with
    | none =>
      [.arch "a TLS relocation modifier outside the operators `:gottprel:`, `:gottprel_lo12:`, \
        `:tlsdesc:`, `:tlsdesc_lo12:`, `:tprel_hi12:` and `:tprel_lo12_nc:` of a symbol"]
    | some (op, _, _) =>
      if !op.allowedIn c then [.arch s!"{op.text} outside {op.places}"]
      else if op.localExec || e matches .pg_hi21 (.sym _ _) | .lo12 (.sym _ _) then []
      else [.arch s!"an addend under {op.text} (AAELF64's G(GTPREL(S)) and G(GTLSDESC(S)) take \
        none, though GNU as accepts one)"]

/-- Whether a constant has the GOT modifier (`sym got _`) anywhere. -/
def hasGot : ConstExpr → Bool
  | .sym .got _ => true
  | .add a b | .sub a b => hasGot a || hasGot b
  | .pg_hi21 e | .lo12 e | .hi12 e => hasGot e
  | _ => false

/-- The GOT form refused in context `c`, if the constant `e` has the GOT modifier: anything but
`adrp Xd, :got:s` and a 64-bit `ldr Xt, [Xn, :got_lo12:s]` (unsigned offset). Under the right
operator in the right place, the operand is not a bare symbol (an addend, say); otherwise the
modifier is out of place. -/
def gotIssues : Ctx × ConstExpr → List FormIssue
  | (.adrp, .pg_hi21 (.sym .got _)) | (.ldr64, .lo12 (.sym .got _)) => []
  | (c, e) =>
    if !hasGot e then [] else
    match c, e with
    | .adrp, .pg_hi21 _ | .ldr64, .lo12 _ =>
      [.arch "a GOT reference to something other than a bare symbol (`:got:s` and \
        `:got_lo12:s` take no addend: AAELF64's GDAT(S + A) is the slot of S + A)"]
    | _, _ =>
      [.arch "the GOT modifier outside `adrp Xd, :got:s` and the unsigned offset of a 64-bit \
        `ldr Xt, [Xn, :got_lo12:s]`"]

/-- Why a constant that must be a plain integer (or, where allowed, `:lo12:`) is not one. -/
def immIssues : ConstExpr → List FormIssue
  | .int64 _ => []
  | .label _ => [.arch "a label as an immediate (`as` reads `#l` as an immediate)"]
  | .lo12 _ => [.arch ":lo12: outside `add #imm` and single load, store or `prfm` offsets"]
  | .pg_hi21 _ => [.arch ":pg_hi21: outside `adrp`"]
  | _ => [.operandShape]

/-- `e` with each relocation modifier dropped (`:got:g` read as `g`): the constant the other
rules see, so that an issue of its place (`:lo12:` with `lsl #12`, say) is reported beside the
modifier, not only once the modifier is removed. -/
def dropModifiers : ConstExpr → ConstExpr
  | .sym _ l => .label l
  | .add a b => .add (dropModifiers a) (dropModifiers b)
  | .sub a b => .sub (dropModifiers a) (dropModifiers b)
  | .pg_hi21 e => .pg_hi21 (dropModifiers e)
  | .lo12 e => .lo12 (dropModifiers e)
  | .hi12 e => .hi12 (dropModifiers e)
  | e => e

/-- Whether `constIssues` judges the place of the constant `e` (its shape without modifiers
against its context): not when `e` holds `:hi12:` or the current instruction's address, beside
which only the outer operator's place is judged (`operatorIssues`). -/
def placeJudged (e : ConstExpr) : Bool := (refusedParts (dropModifiers e)).isEmpty

/-- Where the outermost operator of a constant is out of place whatever its operand: `:lo12:`
in an immediate that takes none (`add #imm` with `lsl #12`, say), and `:pg_hi21:` outside
`adrp`. -/
def operatorIssues : Ctx × ConstExpr → List FormIssue
  | (.imm, e@(.lo12 _)) | (.imm, e@(.pg_hi21 _)) | (.addHi12, e@(.lo12 _))
  | (.addHi12, e@(.pg_hi21 _)) | (.addLo12, e@(.pg_hi21 _)) | (.lo12Imm, e@(.pg_hi21 _))
  | (.ldr64, e@(.pg_hi21 _)) => immIssues e
  | _ => []

/-- Why one operand constant would not print faithfully: a GOT form out of place
(`gotIssues`), a TLS form out of place or with an addend (`tlsIssues`), the parts refused
everywhere (`refusedParts`), and then why its shape does not fit its place. A relocation
modifier does not hide the last: the shape is that of the constant without its modifiers
(`dropModifiers`). `:hi12:` and the current instruction's address leave no shape to judge, so
beside them only the outer operator's place is (`operatorIssues`). The two GOT forms and the
TLS forms in their places have none. -/
def constIssues : Ctx × ConstExpr → List FormIssue
  | (c, e) =>
    let refused := gotIssues (c, e) ++ tlsIssues (c, e) ++ refusedParts e
    if !placeJudged e then refused ++ operatorIssues (c, e) else refused ++
    let e := dropModifiers e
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

/-- Literal loads (`ldr Rt, label`, `ldr Rt, =value`; decision D6), and the
addressing modes the instruction does not have, which `as` rejects whatever the registers and
values: a register offset in a pair (`ldp`, `stp`, `ldpsw`), and a pre- or post-indexed
`prfm`. Every other pairing of a load, store or `prfm` with an addressing mode of Kraken's
`AddrExpr` exists (single loads and stores have all four; pairs the three immediate ones;
`prfm` the unsigned offset and the register offset). -/
def specialIssues : Instr → List FormIssue
  | ⟨_, .LDR _ (.lit _)⟩ | ⟨_, .LDRSW _ (.lit _)⟩ =>
    [.arch "a literal load (`ldr Rt, label` or `=value`), not supported"]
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
  -- the parts refused everywhere (a relocation modifier, say) still are.
  | ⟨_, .LDR _ (.lit _)⟩ | ⟨_, .LDRSW _ (.lit _)⟩ =>
    specialIssues i ++
      (instrConsts i).flatMap fun c => gotIssues c ++ tlsIssues c ++ refusedParts c.2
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
`s == n && n != 31`, so the form is well defined and the encoder accepts it, but GNU `as` (2.42,
2.45.1 and 2.46) warns "unpredictable: identical base and status registers", an error under
`--fatal-warnings`, for every single store-exclusive whose status and base register numbers are
equal, 31 included (black box: `stxr w1, x2, [x1]`, `stxr w3, x1, [x3]` and `stxr wzr, x1, [sp]`
and its byte, halfword and release forms warn; `stxr w2, x1, [sp]` and `stxr w1, x2, [x2]` do
not). A stored zero register as well (`stxr wzr, xzr,
[sp]`) is excluded: the status register is then the stored register, which is CONSTRAINED
UNPREDICTABLE, so the encoder refuses it and its text, which `as` refuses too, is printed rather
than a word `as` would take silently (Codex's round 2). The pairs (`stxp`, `stlxp`) and the other
forms of milestone 20 with `wzr`/`xzr` beside `sp` assemble without a warning (black box, the
same versions: `stxp wzr, x1, x2, [sp]` is silent, while `stxp w1, x2, x3, [x1]` warns), and are
never printed as words. -/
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
  -- The GOT forms' symbols, and those of the TLS modifiers (refused by `instrIssues`).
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

/-! The program layer's types over `aarch64`, so that field notation finds the AArch64
functions on them as well as the core's (as for x86-64's `X86Asm.Program`). -/

/-- An AArch64 assembly program. -/
abbrev Program := VerifiedAsm.Program aarch64

/-- An item of an AArch64 section body. -/
abbrev Item := VerifiedAsm.Item aarch64

/-- An AArch64 section and its items. -/
abbrev Section := VerifiedAsm.Section aarch64

end AArch64Asm
