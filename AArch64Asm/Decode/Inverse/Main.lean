/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Decode.Inverse.Branch
public import AArch64Asm.Decode.Inverse.DataImm
public import AArch64Asm.Decode.Inverse.DataReg
public import AArch64Asm.Decode.Inverse.LoadStore
public import AArch64Asm.Decode.Inverse.Atomic
public import AArch64Asm.Check

/-!
# The inverse theorem

For every instruction `encode` accepts, and every symbol map `S` (a kind-indexed map: for a
link, `withLink L G T I D`, the symbols and the link's GOT, TP-offset, GOT TP-offset and
descriptor tables; `withGot L G` without TLS) and address `pc` under which its fragment
resolves, the decoder reads the resolved bytes back as `normalise S pc i` (milestone 19, step
19.22; the TLS forms, milestone 20 step 20.7; the ordered, exclusive and atomic forms and the
barriers, step 20.5):

  `encode i = .ok f → f.resolveWith S pc = .ok bs →
     decodeBytes bs = some (normalise S pc i)`

(`encode_resolveWith_decode`, and `checkInstr_resolveWith_decode` for the checker).

The per-class halves are the five `inverse` theorems of `Branch`, `DataImm`, `DataReg`,
`LoadStore` and `Atomic`, each under its `Covers`. `encodeOp_inverse` splits on the operation,
one case per `Operation` constructor (136; `ADD_e`, `ADDS_e`, `SUB_e` and `SUBS_e` also on the
operand, immediate or extended register), and calls the class whose `Covers` has it. So it is
`encodeOp`'s arms, case by case: every one of them is covered, and none twice. `Atomic` has the
34 constructors of milestone 20's barriers and ordered, exclusive and atomic accesses.

Kraken's `Operation` has no floating-point constructor (milestone 18 adds them), so the theorem
needs no integer-only premise: it covers every form `encode` accepts, the TLS forms included
(`adrp` of `:gottprel:` and `:tlsdesc:`, `ldr` of `:gottprel_lo12:` and `:tlsdesc_lo12:`,
`add` of `:tlsdesc_lo12:`, `:tprel_lo12_nc:` and `:tprel_hi12:`, and `blr` marked
`.tlsdesccall`) and the atomic ones (`dmb`, `clrex`, `ldar`, `ldapr`, `stlr`, the exclusives,
and FEAT_LSE's `ld<op>`, `swp`, `cas` and `casp`).
-/

@[expose] public section

namespace AArch64Asm.Decode.Inverse

open Kraken.AArch64
open AArch64Asm.Encode
open AArch64Asm.Decode
open VerifiedAsm
open VerifiedAsm.Encode (Fragment)

/-- **The encoder inverse, arm by arm.** For every operation `op` that `encodeOp` accepts, the
resolved word decodes to `normalise` of the instruction: the five class proofs, one case per
`Operation` constructor.

It holds for every arm of `encodeOp`, but for some only vacuously, because the encoder refuses them
whatever their operands: the literal loads, `LDR` and `LDRSW` of a `.lit` (decision D6). Every
other arm accepts some instructions, and the instances at the end of this file, of the `Branch`,
`DataImm`, `LoadStore` and `Atomic` class files, and (for `DataReg`) in
`tests/A64DecodeTests.lean` instantiate it on known words. -/
theorem encodeOp_inverse {w : RegWidth} {op : Operation w} {f : Fragment RelocKind}
    {S : SymMap} {pc : Int} {bs : List UInt8} (h : encodeOp op = .ok f)
    (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, op⟩) := by
  cases op with
  -- Loads and stores.
  | LDR => exact LoadStore.inverse (.LDR _ _) h hr
  | STR => exact LoadStore.inverse (.STR _ _) h hr
  | LDUR => exact LoadStore.inverse (.LDUR _ _) h hr
  | STUR => exact LoadStore.inverse (.STUR _ _) h hr
  | LDP => exact LoadStore.inverse (.LDP _ _ _) h hr
  | STP => exact LoadStore.inverse (.STP _ _ _) h hr
  | LDRB => exact LoadStore.inverse (.LDRB _ _) h hr
  | LDURB => exact LoadStore.inverse (.LDURB _ _) h hr
  | STRB => exact LoadStore.inverse (.STRB _ _) h hr
  | STURB => exact LoadStore.inverse (.STURB _ _) h hr
  | LDRSB => exact LoadStore.inverse (.LDRSB _ _) h hr
  | LDURSB => exact LoadStore.inverse (.LDURSB _ _) h hr
  | LDRH => exact LoadStore.inverse (.LDRH _ _) h hr
  | LDURH => exact LoadStore.inverse (.LDURH _ _) h hr
  | STRH => exact LoadStore.inverse (.STRH _ _) h hr
  | STURH => exact LoadStore.inverse (.STURH _ _) h hr
  | LDRSH => exact LoadStore.inverse (.LDRSH _ _) h hr
  | LDURSH => exact LoadStore.inverse (.LDURSH _ _) h hr
  | LDRSW => exact LoadStore.inverse (.LDRSW _ _) h hr
  | LDURSW => exact LoadStore.inverse (.LDURSW _ _) h hr
  | LDPSW => exact LoadStore.inverse (.LDPSW _ _ _) h hr
  | PRFM => exact LoadStore.inverse (.PRFM _ _) h hr
  -- Arithmetic: the immediate forms are data-processing immediate, the rest register.
  | ADD_e _ _ e =>
    cases e with
    | imm => exact DataImm.inverse (.ADD_e _ _ _) h hr
    | ext => exact DataReg.inverse (.ADD_e _ _ _) h hr
  | ADDS_e _ _ e =>
    cases e with
    | imm => exact DataImm.inverse (.ADDS_e _ _ _) h hr
    | ext => exact DataReg.inverse (.ADDS_e _ _ _) h hr
  | SUB_e _ _ e =>
    cases e with
    | imm => exact DataImm.inverse (.SUB_e _ _ _) h hr
    | ext => exact DataReg.inverse (.SUB_e _ _ _) h hr
  | SUBS_e _ _ e =>
    cases e with
    | imm => exact DataImm.inverse (.SUBS_e _ _ _) h hr
    | ext => exact DataReg.inverse (.SUBS_e _ _ _) h hr
  | ADD_s => exact DataReg.inverse (.ADD_s _ _ _) h hr
  | ADDS_s => exact DataReg.inverse (.ADDS_s _ _ _) h hr
  | SUB_s => exact DataReg.inverse (.SUB_s _ _ _) h hr
  | SUBS_s => exact DataReg.inverse (.SUBS_s _ _ _) h hr
  | ADC => exact DataReg.inverse (.ADC _ _ _) h hr
  | ADCS => exact DataReg.inverse (.ADCS _ _ _) h hr
  | SBC => exact DataReg.inverse (.SBC _ _ _) h hr
  | SBCS => exact DataReg.inverse (.SBCS _ _ _) h hr
  | SDIV => exact DataReg.inverse (.SDIV _ _ _) h hr
  | UDIV => exact DataReg.inverse (.UDIV _ _ _) h hr
  -- Multiply.
  | MADD => exact DataReg.inverse (.MADD _ _ _ _) h hr
  | MSUB => exact DataReg.inverse (.MSUB _ _ _ _) h hr
  | SMULH => exact DataReg.inverse (.SMULH _ _ _) h hr
  | UMULH => exact DataReg.inverse (.UMULH _ _ _) h hr
  | SMADDL => exact DataReg.inverse (.SMADDL _ _ _ _) h hr
  | UMADDL => exact DataReg.inverse (.UMADDL _ _ _ _) h hr
  | SMSUBL => exact DataReg.inverse (.SMSUBL _ _ _ _) h hr
  | UMSUBL => exact DataReg.inverse (.UMSUBL _ _ _ _) h hr
  -- Logical.
  | AND_i => exact DataImm.inverse (.AND_i _ _ _) h hr
  | AND_s => exact DataReg.inverse (.AND_s _ _ _) h hr
  | ANDS_i => exact DataImm.inverse (.ANDS_i _ _ _) h hr
  | ANDS_s => exact DataReg.inverse (.ANDS_s _ _ _) h hr
  | ORR_i => exact DataImm.inverse (.ORR_i _ _ _) h hr
  | ORR_s => exact DataReg.inverse (.ORR_s _ _ _) h hr
  | ORN_s => exact DataReg.inverse (.ORN_s _ _ _) h hr
  | EOR_i => exact DataImm.inverse (.EOR_i _ _ _) h hr
  | EOR_s => exact DataReg.inverse (.EOR_s _ _ _) h hr
  | EON_s => exact DataReg.inverse (.EON_s _ _ _) h hr
  | BIC_s => exact DataReg.inverse (.BIC_s _ _ _) h hr
  | BICS_s => exact DataReg.inverse (.BICS_s _ _ _) h hr
  -- Bitfield and bit manipulation.
  | BFM => exact DataImm.inverse (.BFM _ _ _ _) h hr
  | SBFM => exact DataImm.inverse (.SBFM _ _ _ _) h hr
  | UBFM => exact DataImm.inverse (.UBFM _ _ _ _) h hr
  | CLZ => exact DataReg.inverse (.CLZ _ _) h hr
  | CLS => exact DataReg.inverse (.CLS _ _) h hr
  | RBIT => exact DataReg.inverse (.RBIT _ _) h hr
  | REV => exact DataReg.inverse (.REV _ _) h hr
  | REV16 => exact DataReg.inverse (.REV16 _ _) h hr
  | REV32 => exact DataReg.inverse (.REV32 _ _) h hr
  | EXTR => exact DataImm.inverse (.EXTR _ _ _ _) h hr
  -- Move wide.
  | MOVZ => exact DataImm.inverse (.MOVZ _ _ _) h hr
  | MOVK => exact DataImm.inverse (.MOVK _ _ _) h hr
  | MOVN => exact DataImm.inverse (.MOVN _ _ _) h hr
  -- Variable shifts.
  | LSLV => exact DataReg.inverse (.LSLV _ _ _) h hr
  | LSRV => exact DataReg.inverse (.LSRV _ _ _) h hr
  | ASRV => exact DataReg.inverse (.ASRV _ _ _) h hr
  | RORV => exact DataReg.inverse (.RORV _ _ _) h hr
  -- Conditional select and compare.
  | CSEL => exact DataReg.inverse (.CSEL _ _ _ _) h hr
  | CSINC => exact DataReg.inverse (.CSINC _ _ _ _) h hr
  | CSINV => exact DataReg.inverse (.CSINV _ _ _ _) h hr
  | CSNEG => exact DataReg.inverse (.CSNEG _ _ _ _) h hr
  | CCMP_reg => exact DataReg.inverse (.CCMP_reg _ _ _ _) h hr
  | CCMP_imm => exact DataReg.inverse (.CCMP_imm _ _ _ _) h hr
  | CCMN_reg => exact DataReg.inverse (.CCMN_reg _ _ _ _) h hr
  | CCMN_imm => exact DataReg.inverse (.CCMN_imm _ _ _ _) h hr
  -- PC-relative addressing.
  | ADR => exact DataImm.inverse (.ADR _ _) h hr
  | ADRP => exact DataImm.inverse (.ADRP _ _) h hr
  -- Branches.
  | B => exact Branch.inverse (.B _) h hr
  | B_cond => exact Branch.inverse (.B_cond _ _) h hr
  | BL => exact Branch.inverse (.BL _) h hr
  | BLR => exact Branch.inverse (.BLR _) h hr
  | BLR_tlsdesc => exact Branch.inverse (.BLR_tlsdesc _ _) h hr
  | BR => exact Branch.inverse (.BR _) h hr
  | RET => exact Branch.inverse (.RET _) h hr
  | RETA => exact Branch.inverse (.RETA _) h hr
  | CBZ => exact Branch.inverse (.CBZ _ _) h hr
  | CBNZ => exact Branch.inverse (.CBNZ _ _) h hr
  | TBZ => exact Branch.inverse (.TBZ _ _ _) h hr
  | TBNZ => exact Branch.inverse (.TBNZ _ _ _) h hr
  -- Hints, system and exceptions.
  | NOP => exact Branch.inverse (.NOP _) h hr
  | BTI => exact Branch.inverse (.BTI _) h hr
  | PACISP => exact Branch.inverse (.PACISP _) h hr
  | AUTISP => exact Branch.inverse (.AUTISP _) h hr
  | MRS => exact Branch.inverse (.MRS _ _) h hr
  | BRK => exact Branch.inverse (.BRK _) h hr
  | UDF => exact Branch.inverse (.UDF _) h hr
  -- Milestone 20's barriers, and the ordered, exclusive and atomic accesses.
  | DMB => exact Atomic.inverse (.DMB _) h hr
  | CLREX => exact Atomic.inverse .CLREX h hr
  | LDAR => exact Atomic.inverse (.LDAR _ _) h hr
  | LDARB => exact Atomic.inverse (.LDARB _ _) h hr
  | LDARH => exact Atomic.inverse (.LDARH _ _) h hr
  | LDAPR => exact Atomic.inverse (.LDAPR _ _) h hr
  | LDAPRB => exact Atomic.inverse (.LDAPRB _ _) h hr
  | LDAPRH => exact Atomic.inverse (.LDAPRH _ _) h hr
  | STLR => exact Atomic.inverse (.STLR _ _) h hr
  | STLRB => exact Atomic.inverse (.STLRB _ _) h hr
  | STLRH => exact Atomic.inverse (.STLRH _ _) h hr
  | LDXR => exact Atomic.inverse (.LDXR _ _) h hr
  | LDXRB => exact Atomic.inverse (.LDXRB _ _) h hr
  | LDXRH => exact Atomic.inverse (.LDXRH _ _) h hr
  | LDAXR => exact Atomic.inverse (.LDAXR _ _) h hr
  | LDAXRB => exact Atomic.inverse (.LDAXRB _ _) h hr
  | LDAXRH => exact Atomic.inverse (.LDAXRH _ _) h hr
  | LDXP => exact Atomic.inverse (.LDXP _ _ _) h hr
  | LDAXP => exact Atomic.inverse (.LDAXP _ _ _) h hr
  | STXR => exact Atomic.inverse (.STXR _ _ _) h hr
  | STXRB => exact Atomic.inverse (.STXRB _ _ _) h hr
  | STXRH => exact Atomic.inverse (.STXRH _ _ _) h hr
  | STLXR => exact Atomic.inverse (.STLXR _ _ _) h hr
  | STLXRB => exact Atomic.inverse (.STLXRB _ _ _) h hr
  | STLXRH => exact Atomic.inverse (.STLXRH _ _ _) h hr
  | STXP => exact Atomic.inverse (.STXP _ _ _ _) h hr
  | STLXP => exact Atomic.inverse (.STLXP _ _ _ _) h hr
  | ATOMIC => exact Atomic.inverse (.ATOMIC _ _ _ _ _) h hr
  | ATOMICB => exact Atomic.inverse (.ATOMICB _ _ _ _ _) h hr
  | ATOMICH => exact Atomic.inverse (.ATOMICH _ _ _ _ _) h hr
  | CAS => exact Atomic.inverse (.CAS _ _ _ _) h hr
  | CASB => exact Atomic.inverse (.CASB _ _ _ _) h hr
  | CASH => exact Atomic.inverse (.CASH _ _ _ _) h hr
  | CASP => exact Atomic.inverse (.CASP _ _ _ _ _ _) h hr

/-- **The encode–resolve–decode inverse.** For every instruction `i` that `encode` accepts, and
every symbol map `S` (for a link, `withLink L G T I D`) and address `pc` under which its
fragment resolves, the decoder reads the resolved bytes (one word: `decodeBytes` refuses any
other length) back as `normalise S pc i`.

This is every form `encode` accepts: Kraken's `Operation` has no floating-point constructor
yet, so there is no integer-only premise. The literal loads are covered only vacuously, since
`encode` refuses them (`encodeOp_inverse`). -/
theorem encode_resolveWith_decode {i : Instr} {f : Fragment RelocKind}
    {S : SymMap} {pc : Int} {bs : List UInt8} (h : encode i = .ok f)
    (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc i) :=
  encodeOp_inverse (op := i.operation) h hr

/-- The inverse for every instruction the checker accepts (`checkInstr_ok_iff`: it accepts
only what `encode` does). -/
theorem checkInstr_resolveWith_decode {fs : FeatureSet} {i : Instr} {f : Fragment RelocKind}
    {S : SymMap} {pc : Int} {bs : List UInt8} (h : checkInstr fs i = .ok f)
    (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc i) :=
  encode_resolveWith_decode ((checkInstr_ok_iff fs i f).mp h).1 hr

/-! ## Instances

The theorem on words GNU `as` gives, one per class, so that a statement whose hypotheses
cannot hold shows: `add x0, x1, #4095`, `smulh x0, x1, x2`, `ldr x0, [x1, #8]` and `ret`. -/

section instances

variable (N : SymMap)

example : decodeBytes (Elf.le 4 0x913ffc20) =
    some (normalise N 0 ⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.int64 4095, .S0⟩)⟩) :=
  encode_resolveWith_decode (f := word 0x913ffc20) rfl rfl

example : decodeBytes (Elf.le 4 0x9B427C20) =
    some (normalise N 0 ⟨.W64, .SMULH .X0 .X1 .X2⟩) :=
  encode_resolveWith_decode rfl rfl

example : decodeBytes (Elf.le 4 0xF9400420) =
    some (normalise N 0 ⟨.W64, .LDR (.low (.reg .X0) .W64)
      (.addr ⟨.low (.reg .X1) .W64, .imm ⟨.int64 8, none⟩⟩)⟩) :=
  checkInstr_resolveWith_decode (fs := []) rfl rfl

example : decodeBytes (Elf.le 4 0xD65F03C0) =
    some (normalise N 0 ⟨.W64, .RET (.low (.reg .X30) .W64)⟩) :=
  checkInstr_resolveWith_decode (fs := []) rfl rfl

end instances

end AArch64Asm.Decode.Inverse
