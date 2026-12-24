/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Encode.DataProc
public import AArch64Asm.Encode.LoadStore
public import AArch64Asm.Encode.Branch
public import AArch64Asm.Encode.Atomic

/-!
# The AArch64 encoder

`encode : Instr → Except EncodeError (Fragment RelocKind)` gives the one 32-bit little-endian
word of a Kraken AArch64 instruction, with at most one fixup (a symbol's field), or says why it
has none. Every integer form of Kraken's `Operation` encodes, by the Arm ARM's A64 encoding
index, except the literal loads (`LDR`/`LDRSW` of a label or a literal pool entry, decision D6),
which are `unsupported`. (The `.tlsdesccall s` before a descriptor call's `blr` is an item, not
an instruction: the object writer adds its `TLSDESC_CALL` relocation.) Milestone 20's
forms (`dmb`, `clrex`, the load-acquires, store-releases and exclusives, and FEAT_LSE's atomic
memory operations and compare and swaps) are in `Atomic`, with the unpredictable operand
combinations they refuse. Which of them need a feature (`lse`, `rcpc`) is the checker's
(`AArch64Asm.features`), not the encoder's.

The dispatch here only selects the class and its fixed fields; `DataProc`, `LoadStore` and
`Branch` and `Atomic` build the words and check the ranges.
-/

@[expose] public section

namespace AArch64Asm.Encode

open Kraken.AArch64
open VerifiedAsm.Encode (Fragment)

/-- A load or store's `Single` descriptor. -/
def sgl {w} (mn : String) (size opc : Nat) (r : RegOrZr w) : Single :=
  { mn, size, opc, rt := zrNum r, reg := zrReg? r }

/-- The `size` of a 32- or 64-bit register access. -/
def regSize : RegWidth → Nat
  | .W32 => 2
  | .W64 => 3

/-- The `opc` of a sign-extending load to a register of width `w`. -/
def signedOpc : RegWidth → Nat
  | .W32 => 3
  | .W64 => 2

/-- Literal loads are refused (decision D6). -/
def literal (mn : String) : Except EncodeError (Fragment RelocKind) :=
  .error (.unsupported s!"{mn} of a literal (label or =constant)")

/-- Encode one operation of width `w` (see the module docstring). -/
def encodeOp {w : RegWidth} (op : Operation w) : Except EncodeError (Fragment RelocKind) :=
  match w, op with
  -- Loads and stores.
  | w, .LDR d (.addr a) => single (sgl "ldr" (regSize w) 1 d) a
  | _, .LDR _ (.lit _) => literal "ldr"
  | w, .STR s a => single (sgl "str" (regSize w) 0 s) a
  | w, .LDUR d a => unscaled (sgl "ldur" (regSize w) 1 d) a
  | w, .STUR s a => unscaled (sgl "stur" (regSize w) 0 s) a
  | w, .LDP d1 d2 a =>
    pair "ldp" (if w = .W64 then 2 else 0) 1 (regSize w) (zrNum d1) (zrNum d2) (zrReg? d1)
      (zrReg? d2) a
  | w, .STP s1 s2 a =>
    pair "stp" (if w = .W64 then 2 else 0) 0 (regSize w) (zrNum s1) (zrNum s2) (zrReg? s1)
      (zrReg? s2) a
  | _, .LDRB d a => single (sgl "ldrb" 0 1 d) a
  | _, .LDURB d a => unscaled (sgl "ldurb" 0 1 d) a
  | _, .STRB s a => single (sgl "strb" 0 0 s) a
  | _, .STURB s a => unscaled (sgl "sturb" 0 0 s) a
  | w, .LDRSB d a => single (sgl "ldrsb" 0 (signedOpc w) d) a
  | w, .LDURSB d a => unscaled (sgl "ldursb" 0 (signedOpc w) d) a
  | _, .LDRH d a => single (sgl "ldrh" 1 1 d) a
  | _, .LDURH d a => unscaled (sgl "ldurh" 1 1 d) a
  | _, .STRH s a => single (sgl "strh" 1 0 s) a
  | _, .STURH s a => unscaled (sgl "sturh" 1 0 s) a
  | w, .LDRSH d a => single (sgl "ldrsh" 1 (signedOpc w) d) a
  | w, .LDURSH d a => unscaled (sgl "ldursh" 1 (signedOpc w) d) a
  | _, .LDRSW d (.addr a) => single (sgl "ldrsw" 2 2 d) a
  | _, .LDRSW _ (.lit _) => literal "ldrsw"
  | _, .LDURSW d a => unscaled (sgl "ldursw" 2 2 d) a
  | _, .LDPSW d1 d2 a => pair "ldpsw" 1 1 2 (zrNum d1) (zrNum d2) (zrReg? d1) (zrReg? d2) a
  -- Arithmetic.
  | w, .ADD_e d s1 (.imm i) => addSubImm "add" w 0 0 (spNum d) (spNum s1) i true
  | w, .ADD_e d s1 (.ext e) => addSubExt "add" w 0 0 (spNum d) (spNum s1) e
  | w, .ADD_s d s1 s2 => addSubShift "add" w 0 0 (zrNum d) (zrNum s1) s2
  | w, .ADDS_e d s1 (.imm i) => addSubImm "adds" w 0 1 (zrNum d) (spNum s1) i false
  | w, .ADDS_e d s1 (.ext e) => addSubExt "adds" w 0 1 (zrNum d) (spNum s1) e
  | w, .ADDS_s d s1 s2 => addSubShift "adds" w 0 1 (zrNum d) (zrNum s1) s2
  | w, .SUB_e d s1 (.imm i) => addSubImm "sub" w 1 0 (spNum d) (spNum s1) i false
  | w, .SUB_e d s1 (.ext e) => addSubExt "sub" w 1 0 (spNum d) (spNum s1) e
  | w, .SUB_s d s1 s2 => addSubShift "sub" w 1 0 (zrNum d) (zrNum s1) s2
  | w, .SUBS_e d s1 (.imm i) => addSubImm "subs" w 1 1 (zrNum d) (spNum s1) i false
  | w, .SUBS_e d s1 (.ext e) => addSubExt "subs" w 1 1 (zrNum d) (spNum s1) e
  | w, .SUBS_s d s1 s2 => addSubShift "subs" w 1 1 (zrNum d) (zrNum s1) s2
  | w, .ADC d s1 s2 => .ok (addSubCarry w 0 0 (zrNum d) (zrNum s1) (zrNum s2))
  | w, .ADCS d s1 s2 => .ok (addSubCarry w 0 1 (zrNum d) (zrNum s1) (zrNum s2))
  | w, .SBC d s1 s2 => .ok (addSubCarry w 1 0 (zrNum d) (zrNum s1) (zrNum s2))
  | w, .SBCS d s1 s2 => .ok (addSubCarry w 1 1 (zrNum d) (zrNum s1) (zrNum s2))
  | w, .SDIV d s1 s2 => .ok (dp2 w 3 (zrNum d) (zrNum s1) (zrNum s2))
  | w, .UDIV d s1 s2 => .ok (dp2 w 2 (zrNum d) (zrNum s1) (zrNum s2))
  -- Multiply.
  | w, .MADD d s1 s2 s3 =>
    .ok (dp3 (sf w <<< 31 ||| 0x1B000000) (zrNum d) (zrNum s1) (zrNum s2) (zrNum s3))
  | w, .MSUB d s1 s2 s3 =>
    .ok (dp3 (sf w <<< 31 ||| 0x1B008000) (zrNum d) (zrNum s1) (zrNum s2) (zrNum s3))
  | _, .SMULH d s1 s2 => .ok (dp3 0x9B400000 (zrNum d) (zrNum s1) (zrNum s2) 31)
  | _, .UMULH d s1 s2 => .ok (dp3 0x9BC00000 (zrNum d) (zrNum s1) (zrNum s2) 31)
  | _, .SMADDL d s1 s2 s3 => .ok (dp3 0x9B200000 (zrNum d) (zrNum s1) (zrNum s2) (zrNum s3))
  | _, .UMADDL d s1 s2 s3 => .ok (dp3 0x9BA00000 (zrNum d) (zrNum s1) (zrNum s2) (zrNum s3))
  | _, .SMSUBL d s1 s2 s3 => .ok (dp3 0x9B208000 (zrNum d) (zrNum s1) (zrNum s2) (zrNum s3))
  | _, .UMSUBL d s1 s2 s3 => .ok (dp3 0x9BA08000 (zrNum d) (zrNum s1) (zrNum s2) (zrNum s3))
  -- Logical.
  | w, .AND_i d s1 imm => logicalImm "and" w 0 (spNum d) (zrNum s1) imm
  | w, .AND_s d s1 s2 => logicalShift "and" w 0 0 (zrNum d) (zrNum s1) s2
  | w, .ANDS_i d s1 imm => logicalImm "ands" w 3 (zrNum d) (zrNum s1) imm
  | w, .ANDS_s d s1 s2 => logicalShift "ands" w 3 0 (zrNum d) (zrNum s1) s2
  | w, .ORR_i d s1 imm => logicalImm "orr" w 1 (spNum d) (zrNum s1) imm
  | w, .ORR_s d s1 s2 => logicalShift "orr" w 1 0 (zrNum d) (zrNum s1) s2
  | w, .ORN_s d s1 s2 => logicalShift "orn" w 1 1 (zrNum d) (zrNum s1) s2
  | w, .EOR_i d s1 imm => logicalImm "eor" w 2 (spNum d) (zrNum s1) imm
  | w, .EOR_s d s1 s2 => logicalShift "eor" w 2 0 (zrNum d) (zrNum s1) s2
  | w, .EON_s d s1 s2 => logicalShift "eon" w 2 1 (zrNum d) (zrNum s1) s2
  | w, .BIC_s d s1 s2 => logicalShift "bic" w 0 1 (zrNum d) (zrNum s1) s2
  | w, .BICS_s d s1 s2 => logicalShift "bics" w 3 1 (zrNum d) (zrNum s1) s2
  -- Bitfield and bit manipulation.
  | w, .BFM d s r m => bitfield "bfm" w 1 (zrNum d) (zrNum s) r m
  | w, .SBFM d s r m => bitfield "sbfm" w 0 (zrNum d) (zrNum s) r m
  | w, .UBFM d s r m => bitfield "ubfm" w 2 (zrNum d) (zrNum s) r m
  | w, .CLZ d s => .ok (dp1 w 4 (zrNum d) (zrNum s))
  | w, .CLS d s => .ok (dp1 w 5 (zrNum d) (zrNum s))
  | w, .RBIT d s => .ok (dp1 w 0 (zrNum d) (zrNum s))
  | w, .REV d s => .ok (dp1 w (if w = .W64 then 3 else 2) (zrNum d) (zrNum s))
  | w, .REV16 d s => .ok (dp1 w 1 (zrNum d) (zrNum s))
  | _, .REV32 d s => .ok (dp1 .W64 2 (zrNum d) (zrNum s))
  | w, .EXTR d s1 s2 lsb => extract w (zrNum d) (zrNum s1) (zrNum s2) lsb
  -- Move wide.
  | w, .MOVZ d imm sh => moveWide "movz" w 2 (zrNum d) imm sh
  | w, .MOVK d imm sh => moveWide "movk" w 3 (zrNum d) imm sh
  | w, .MOVN d imm sh => moveWide "movn" w 0 (zrNum d) imm sh
  -- Variable shifts.
  | w, .LSLV d s1 s2 => .ok (dp2 w 8 (zrNum d) (zrNum s1) (zrNum s2))
  | w, .LSRV d s1 s2 => .ok (dp2 w 9 (zrNum d) (zrNum s1) (zrNum s2))
  | w, .ASRV d s1 s2 => .ok (dp2 w 10 (zrNum d) (zrNum s1) (zrNum s2))
  | w, .RORV d s1 s2 => .ok (dp2 w 11 (zrNum d) (zrNum s1) (zrNum s2))
  -- Conditional select and compare.
  | w, .CSEL d s1 s2 c => .ok (condSelect w 0 0 (zrNum d) (zrNum s1) (zrNum s2) c)
  | w, .CSINC d s1 s2 c => .ok (condSelect w 0 1 (zrNum d) (zrNum s1) (zrNum s2) c)
  | w, .CSINV d s1 s2 c => .ok (condSelect w 1 0 (zrNum d) (zrNum s1) (zrNum s2) c)
  | w, .CSNEG d s1 s2 c => .ok (condSelect w 1 1 (zrNum d) (zrNum s1) (zrNum s2) c)
  | w, .CCMP_reg s1 s2 nzcv c => condCompare "ccmp" w 1 (zrNum s1) (zrNum s2) false nzcv c
  | w, .CCMP_imm s1 imm nzcv c => condCompare "ccmp" w 1 (zrNum s1) imm true nzcv c
  | w, .CCMN_reg s1 s2 nzcv c => condCompare "ccmn" w 0 (zrNum s1) (zrNum s2) false nzcv c
  | w, .CCMN_imm s1 imm nzcv c => condCompare "ccmn" w 0 (zrNum s1) imm true nzcv c
  -- PC-relative addressing.
  | _, .ADR d t => adr (zrNum d) t
  | _, .ADRP d t => adrp (zrNum d) t
  -- Branches.
  | _, .B t => branchRel "b" 0x14000000 .jump26 0 26 t
  | _, .B_cond c t => branchRel "b.cond" (0x54000000 ||| condNum c) .condbr19 5 19 t
  | _, .BL t => branchRel "bl" 0x94000000 .call26 0 26 t
  | _, .BLR r => .ok (word (0xD63F0000 ||| zrNum r <<< 5))
  | _, .BR r => .ok (word (0xD61F0000 ||| zrNum r <<< 5))
  | _, .RET r => .ok (word (0xD65F0000 ||| zrNum r <<< 5))
  | _, .RETA .A => .ok (word 0xD65F0BFF)
  | _, .RETA .B => .ok (word 0xD65F0FFF)
  | w, .CBZ r t => branchRel "cbz" (sf w <<< 31 ||| 0x34000000 ||| zrNum r) .condbr19 5 19 t
  | w, .CBNZ r t => branchRel "cbnz" (sf w <<< 31 ||| 0x35000000 ||| zrNum r) .condbr19 5 19 t
  | w, .TBZ r bit t => testBranch "tbz" w 0 (zrNum r) bit t
  | w, .TBNZ r bit t => testBranch "tbnz" w 1 (zrNum r) bit t
  -- Hints, system and exceptions.
  | _, .NOP => .ok (word 0xD503201F)
  | _, .PRFM p a => single { mn := "prfm", size := 3, opc := 2, rt := prfopNum p, reg := none } a
      (writeback := false)
  | _, .BTI none => .ok (word 0xD503241F)
  | _, .BTI (some .C) => .ok (word 0xD503245F)
  | _, .BTI (some .J) => .ok (word 0xD503249F)
  | _, .BTI (some .JC) => .ok (word 0xD50324DF)
  | _, .PACISP .A => .ok (word 0xD503233F)
  | _, .PACISP .B => .ok (word 0xD503237F)
  | _, .AUTISP .A => .ok (word 0xD50323BF)
  | _, .AUTISP .B => .ok (word 0xD50323FF)
  | _, .MRS d .TPIDR_EL0 => .ok (word (0xD53BD040 ||| zrNum d))
  | _, .BRK imm => .ok (word (0xD4200000 ||| imm.toNat <<< 5))
  | _, .UDF imm => .ok (word imm.toNat)
  -- Barriers and the exclusive monitor (milestone 20; `Atomic`).
  | _, .DMB o => .ok (word (0xD50330BF ||| barrierNum o <<< 8))
  | _, .CLREX => .ok (word 0xD5033F5F)
  -- Load-acquire, load-acquire RCpc and store-release.
  | w, .LDAR d a => .ok (ordered (regSize w) 1 (zrNum d) a)
  | _, .LDARB d a => .ok (ordered 0 1 (zrNum d) a)
  | _, .LDARH d a => .ok (ordered 1 1 (zrNum d) a)
  | w, .LDAPR d a => .ok (ldapr (regSize w) (zrNum d) a)
  | _, .LDAPRB d a => .ok (ldapr 0 (zrNum d) a)
  | _, .LDAPRH d a => .ok (ldapr 1 (zrNum d) a)
  | w, .STLR s a => .ok (ordered (regSize w) 0 (zrNum s) a)
  | _, .STLRB s a => .ok (ordered 0 0 (zrNum s) a)
  | _, .STLRH s a => .ok (ordered 1 0 (zrNum s) a)
  -- Load-exclusive and store-exclusive, single and pair.
  | w, .LDXR d a => .ok (loadExcl (regSize w) 0 (zrNum d) a)
  | _, .LDXRB d a => .ok (loadExcl 0 0 (zrNum d) a)
  | _, .LDXRH d a => .ok (loadExcl 1 0 (zrNum d) a)
  | w, .LDAXR d a => .ok (loadExcl (regSize w) 1 (zrNum d) a)
  | _, .LDAXRB d a => .ok (loadExcl 0 1 (zrNum d) a)
  | _, .LDAXRH d a => .ok (loadExcl 1 1 (zrNum d) a)
  | w, .LDXP d1 d2 a => loadExclPair "ldxp" (regSize w) 0 (zrNum d1) (zrNum d2) a
  | w, .LDAXP d1 d2 a => loadExclPair "ldaxp" (regSize w) 1 (zrNum d1) (zrNum d2) a
  | w, .STXR st s a => storeExcl "stxr" (regSize w) 0 (zrNum st) (zrNum s) a
  | _, .STXRB st s a => storeExcl "stxrb" 0 0 (zrNum st) (zrNum s) a
  | _, .STXRH st s a => storeExcl "stxrh" 1 0 (zrNum st) (zrNum s) a
  | w, .STLXR st s a => storeExcl "stlxr" (regSize w) 1 (zrNum st) (zrNum s) a
  | _, .STLXRB st s a => storeExcl "stlxrb" 0 1 (zrNum st) (zrNum s) a
  | _, .STLXRH st s a => storeExcl "stlxrh" 1 1 (zrNum st) (zrNum s) a
  | w, .STXP st s1 s2 a => storeExclPair "stxp" (regSize w) 0 (zrNum st) (zrNum s1) (zrNum s2) a
  | w, .STLXP st s1 s2 a => storeExclPair "stlxp" (regSize w) 1 (zrNum st) (zrNum s1) (zrNum s2) a
  -- FEAT_LSE: atomic memory operations, compare and swap, compare and swap pair.
  | w, .ATOMIC op o s d a => .ok (lse (regSize w) op o (zrNum s) (zrNum d) a)
  | _, .ATOMICB op o s d a => .ok (lse 0 op o (zrNum s) (zrNum d) a)
  | _, .ATOMICH op o s d a => .ok (lse 1 op o (zrNum s) (zrNum d) a)
  | w, .CAS o c n a => .ok (cas (regSize w) o (zrNum c) (zrNum n) a)
  | _, .CASB o c n a => .ok (cas 0 o (zrNum c) (zrNum n) a)
  | _, .CASH o c n a => .ok (cas 1 o (zrNum c) (zrNum n) a)
  | w, .CASP o c1 c2 n1 n2 a =>
    casp "casp" (if w = .W64 then 1 else 0) o (zrNum c1) (zrNum c2) (zrNum n1) (zrNum n2) a

/-- Encode one instruction (see the module docstring). -/
def encode (i : Instr) : Except EncodeError (Fragment RelocKind) := encodeOp i.operation

/-- The relocation of the TLS-descriptor call marker of `sym` (`.tlsdesccall sym`,
`VerifiedAsm.Item.tlsdescCall`): `TLSDESC_CALL` against `sym`, with addend 0, at the marker's
offset. The marker occupies no bytes, so that is the offset of the next instruction, the
descriptor call's `blr`, whose word the relocation leaves unchanged. -/
def tlsdescCallFixup (sym : Kraken.Label) : VerifiedAsm.Encode.Fixup RelocKind :=
  { offset := 0, kind := .tlsdescCall, symbol := sym, addend := 0 }

end AArch64Asm.Encode
