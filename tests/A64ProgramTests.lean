/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Program.AArch64
import VerifiedAsm.Program.Check
import AArch64Asm.Json.Program
import AArch64Asm.Check
import AArch64Asm.Clobbers

/-!
# Unit tests of the AArch64 program layer

`#guard`s on the exact text `aarch64`'s printers produce (instructions through Kraken's
printer, data words, code alignment, whole programs), on the forms `instrIssues` refuses and the
reason each one gives, and on the core's structural checker over `aarch64`. They run at build
time (`lake build A64ProgramTests`).

The programs `forms` (representative encodable forms that `instrIssues` accepts, one or more
per constructor of Kraken's `Operation` but the refused ones), `pauthForms` (`retaa`/`retab`), `aligned` (data
and explicit alignment in code) and `sample` (a function with CFI, line information, comments
and alignment, and data words of every shape) are also printed by `lake exe a64-printed` and
assembled with the AArch64 `as --fatal-warnings` by `tests/aarch64/printed.sh` (the CI step
"AArch64: printed programs assemble"), which checks the size of `.text` and the offset of each
of its labels against `textLayout`.
-/

open VerifiedAsm AArch64Asm AArch64Asm.AArch64 Kraken.AArch64

/-! ## The AArch64 program types are the core's over `aarch64` -/

example : AArch64Asm.Program = VerifiedAsm.Program aarch64 := rfl
example : AArch64Asm.Item = VerifiedAsm.Item aarch64 := rfl
example : AArch64Asm.Section = VerifiedAsm.Section aarch64 := rfl
example : aarch64.Instr = Kraken.AArch64.Instr := rfl
example : aarch64.Const = Kraken.AArch64.ConstExpr := rfl

namespace A64ProgramTests

/-! ## Operand helpers -/

def I {w} (op : Operation w) : Instr := ⟨w, op⟩
def L (l : String) : ConstExpr := .label l
def plus (l : String) (k : Int64) : ConstExpr := .add (.label l) (.int64 k)
def minus (l : String) (k : Int64) : ConstExpr := .sub (.label l) (.int64 k)
def imm (k : Int64) (s : ImmShift := .S0) : ExtOrImmReg := .imm { imm := .int64 k, shift := s }
def immE (e : ConstExpr) : ExtOrImmReg := .imm { imm := e, shift := .S0 }
def sh {w} (r : RegOrZr w) (s : ShiftType) (k : Int64) : ShiftRegExpr w :=
  { reg := r, amount := k, shift := s }
def ext {w} (r : RegOrZr w) (t : ExtendType) (a : ExtendAmount) : ExtOrImmReg :=
  .ext { reg := ⟨w, r⟩, ext := { type := t, amount := a } }
def off (b : RegOrSp .W64) (k : Int64) : AddrExpr := { base := b, off := .imm { imm := .int64 k, index := none } }
def offE (b : RegOrSp .W64) (e : ConstExpr) : AddrExpr := { base := b, off := .imm { imm := e, index := none } }
def pre (b : RegOrSp .W64) (k : Int64) : AddrExpr := { base := b, off := .imm { imm := .int64 k, index := some .Pre } }
def post (b : RegOrSp .W64) (k : Int64) : AddrExpr := { base := b, off := .imm { imm := .int64 k, index := some .Post } }
def roff {w} (b : RegOrSp .W64) (r : RegOrZr w) (t : MemExtendType) (a : MemExtendAmount) : AddrExpr :=
  { base := b, off := .reg { reg := ⟨w, r⟩, ext := { type := t, amount := a } } }
def ua (b : RegOrSp .W64) (k : Int64) : UnscaledAddrExpr := { base := b, imm := .int64 k }

/-! ## Instructions: every accepted form, and its text -/

/-- Representative encodable forms `instrIssues` accepts (one or more per constructor of Kraken's
`Operation`, but the refused literal loads, and `RETA`, in `pauthPairs`), with
the text Kraken's printer gives it. The values are encodable, and `as --fatal-warnings` accepts
each (`tests/aarch64/printed.sh`). -/
def formPairs : List (Instr × String) := [
  -- Loads and stores: unsigned offset (and `:lo12:`), pre- and post-index, register offset.
  (I (.LDR (w := .W64) .X0 (.addr (off .X1 8))), "ldr x0, [x1, #8]"),
  (I (.LDR (w := .W64) .X0 (.addr (off .SP 0))), "ldr x0, [sp]"),
  (I (.LDR (w := .W32) .W0 (.addr (pre .X1 (-4)))), "ldr w0, [x1, #-4]!"),
  (I (.LDR (w := .W64) .X0 (.addr (post .X1 16))), "ldr x0, [x1], #16"),
  (I (.LDR (w := .W64) .X0 (.addr (roff .X1 RegOrZr.X2 .UXTX .E3))), "ldr x0, [x1, x2, lsl #3]"),
  (I (.LDR (w := .W32) .W0 (.addr (roff .X1 RegOrZr.W2 .SXTW .E2))), "ldr w0, [x1, w2, sxtw #2]"),
  (I (.LDR (w := .W64) .X0 (.addr (roff .X1 RegOrZr.X2 .SXTX .E0))), "ldr x0, [x1, x2, sxtx #0]"),
  (I (.LDR (w := .W64) .X1 (.addr (offE .X0 (.lo12 (plus "d" 8))))), "ldr x1, [x0, :lo12:(d + 8)]"),
  (I (.STR (w := .W64) .X0 (off .SP 8)), "str x0, [sp, #8]"),
  (I (.STR (w := .W32) .WZR (offE .X0 (.lo12 (L "d")))), "str wzr, [x0, :lo12:d]"),
  (I (.STR (w := .W64) .X0 (pre .SP (-16))), "str x0, [sp, #-16]!"),
  (I (.LDUR (w := .W64) .X0 (ua .X1 (-8))), "ldur x0, [x1, #-8]"),
  (I (.STUR (w := .W32) .W0 (ua .X1 3)), "stur w0, [x1, #3]"),
  (I (.LDP (w := .W64) .X29 .X30 (post .SP 16)), "ldp x29, x30, [sp], #16"),
  (I (.STP (w := .W64) .X29 .X30 (pre .SP (-16))), "stp x29, x30, [sp, #-16]!"),
  (I (.LDP (w := .W32) .W0 .W1 (off .X2 8)), "ldp w0, w1, [x2, #8]"),
  (I (.STP (w := .W64) .X0 .X1 (off .SP 0)), "stp x0, x1, [sp]"),
  (I (.LDRB .W0 (off .X1 4095)), "ldrb w0, [x1, #4095]"),
  (I (.LDRB .W0 (roff .X1 RegOrZr.X2 .UXTX .E0)), "ldrb w0, [x1, x2, lsl #0]"),
  (I (.LDRB .W0 (offE .X1 (.lo12 (plus "d" 1)))), "ldrb w0, [x1, :lo12:(d + 1)]"),
  (I (.LDURB .W0 (ua .X1 (-1))), "ldurb w0, [x1, #-1]"),
  (I (.STRB .W0 (post .X1 1)), "strb w0, [x1], #1"),
  (I (.STURB .W0 (ua .X1 0)), "sturb w0, [x1]"),
  (I (.LDRSB (w := .W64) .X0 (off .X1 1)), "ldrsb x0, [x1, #1]"),
  (I (.LDRSB (w := .W32) .W0 (off .X1 0)), "ldrsb w0, [x1]"),
  (I (.LDURSB (w := .W64) .X0 (ua .X1 (-3))), "ldursb x0, [x1, #-3]"),
  (I (.LDRH .W0 (off .X1 2)), "ldrh w0, [x1, #2]"),
  (I (.LDRH .W0 (offE .X1 (.lo12 (plus "d" 2)))), "ldrh w0, [x1, :lo12:(d + 2)]"),
  (I (.STRH .W0 (offE .X1 (.lo12 (L "d")))), "strh w0, [x1, :lo12:d]"),
  (I (.LDURH .W0 (ua .X1 1)), "ldurh w0, [x1, #1]"),
  (I (.STRH .W0 (roff .X1 RegOrZr.W2 .UXTW .E1)), "strh w0, [x1, w2, uxtw #1]"),
  (I (.STURH .W0 (ua .X1 (-2))), "sturh w0, [x1, #-2]"),
  (I (.LDRSH (w := .W64) .X0 (off .X1 6)), "ldrsh x0, [x1, #6]"),
  (I (.LDURSH (w := .W32) .W0 (ua .X1 5)), "ldursh w0, [x1, #5]"),
  (I (.LDRSW .X0 (.addr (off .X1 4))), "ldrsw x0, [x1, #4]"),
  (I (.LDRSW .X0 (.addr (offE .X1 (.lo12 (minus "d" 4))))), "ldrsw x0, [x1, :lo12:(d - 4)]"),
  (I (.LDURSW .X0 (ua .X1 (-4))), "ldursw x0, [x1, #-4]"),
  (I (.LDPSW .X0 .X1 (off .X2 8)), "ldpsw x0, x1, [x2, #8]"),
  -- Arithmetic.
  (I (.ADD_e (w := .W64) .X0 .X1 (imm 4095)), "add x0, x1, #4095"),
  (I (.ADD_e (w := .W64) .SP .SP (imm 1 .S12)), "add sp, sp, #1, lsl #12"),
  (I (.ADD_e (w := .W64) .X0 .SP (ext RegOrZr.W1 .UXTW .E4)), "add x0, sp, w1, uxtw #4"),
  (I (.ADD_e (w := .W64) .X0 .X0 (immE (.lo12 (L "d")))), "add x0, x0, :lo12:d"),
  (I (.ADD_e (w := .W64) .X0 .X0 (immE (.lo12 (plus "d" 16)))), "add x0, x0, :lo12:(d + 16)"),
  (I (.ADD_s (w := .W32) .W0 .W1 (sh .W2 .LSL 3)), "add w0, w1, w2, lsl #3"),
  (I (.ADD_s (w := .W64) .X0 .X1 (sh .X2 .LSL 0)), "add x0, x1, x2"),
  (I (.ADDS_e (w := .W64) .XZR .X1 (imm 7)), "adds xzr, x1, #7"),
  (I (.ADDS_s (w := .W64) .X0 .X1 (sh .X2 .ASR 63)), "adds x0, x1, x2, asr #63"),
  (I (.SUB_e (w := .W64) .SP .SP (imm 32)), "sub sp, sp, #32"),
  (I (.SUB_e (w := .W32) .W0 .W1 (ext RegOrZr.W2 .SXTB .E0)), "sub w0, w1, w2, sxtb #0"),
  (I (.SUB_s (w := .W32) .W0 .WZR (sh .W1 .LSR 31)), "sub w0, wzr, w1, lsr #31"),
  (I (.SUBS_e (w := .W64) .XZR .X0 (imm 3)), "subs xzr, x0, #3"),
  (I (.SUBS_s (w := .W64) .X0 .X1 (sh .X2 .LSL 1)), "subs x0, x1, x2, lsl #1"),
  (I (.ADC (w := .W64) .X0 .X1 .X2), "adc x0, x1, x2"),
  (I (.ADCS (w := .W32) .W0 .W1 .W2), "adcs w0, w1, w2"),
  (I (.SBC (w := .W64) .X0 .XZR .X2), "sbc x0, xzr, x2"),
  (I (.SBCS (w := .W32) .W0 .W1 .W2), "sbcs w0, w1, w2"),
  (I (.SDIV (w := .W64) .X0 .X1 .X2), "sdiv x0, x1, x2"),
  (I (.UDIV (w := .W32) .W0 .W1 .W2), "udiv w0, w1, w2"),
  (I (.MADD (w := .W64) .X0 .X1 .X2 .XZR), "madd x0, x1, x2, xzr"),
  (I (.MSUB (w := .W32) .W0 .W1 .W2 .W3), "msub w0, w1, w2, w3"),
  (I (.SMULH .X0 .X1 .X2), "smulh x0, x1, x2"),
  (I (.UMULH .X0 .X1 .X2), "umulh x0, x1, x2"),
  (I (.SMADDL .X0 .W1 .W2 .X3), "smaddl x0, w1, w2, x3"),
  (I (.UMADDL .X0 .W1 .W2 .XZR), "umaddl x0, w1, w2, xzr"),
  (I (.SMSUBL .X0 .W1 .W2 .X3), "smsubl x0, w1, w2, x3"),
  (I (.UMSUBL .X0 .W1 .W2 .X3), "umsubl x0, w1, w2, x3"),
  -- Logic.
  (I (.AND_i (w := .W64) .SP .X1 0xfff0), "and sp, x1, #65520"),
  (I (.AND_i (w := .W64) .X0 .X1 (.int64 (-2))), "and x0, x1, #-2"),
  (I (.ANDS_i (w := .W32) .W0 .W1 0xff), "ands w0, w1, #255"),
  (I (.ORR_i (w := .W64) .X0 .XZR 0x5555555555555555), "orr x0, xzr, #6148914691236517205"),
  (I (.EOR_i (w := .W32) .W0 .W1 1), "eor w0, w1, #1"),
  (I (.AND_s (w := .W64) .X0 .X1 (sh .X2 .ROR 7)), "and x0, x1, x2, ror #7"),
  (I (.ANDS_s (w := .W32) .WZR .W1 (sh .W2 .LSL 0)), "ands wzr, w1, w2"),
  (I (.ORR_s (w := .W64) .X0 .XZR (sh .X1 .LSL 0)), "orr x0, xzr, x1"),
  (I (.ORN_s (w := .W64) .X0 .XZR (sh .X1 .LSR 2)), "orn x0, xzr, x1, lsr #2"),
  (I (.EOR_s (w := .W32) .W0 .W1 (sh .W2 .ASR 5)), "eor w0, w1, w2, asr #5"),
  (I (.EON_s (w := .W64) .X0 .X1 (sh .X2 .LSL 0)), "eon x0, x1, x2"),
  (I (.BIC_s (w := .W64) .X0 .X1 (sh .X2 .LSL 4)), "bic x0, x1, x2, lsl #4"),
  (I (.BICS_s (w := .W32) .W0 .W1 (sh .W2 .ROR 31)), "bics w0, w1, w2, ror #31"),
  -- Bitfields and bit manipulation.
  (I (.BFM (w := .W64) .X0 .X1 60 3), "bfm x0, x1, #60, #3"),
  (I (.SBFM (w := .W32) .W0 .W1 0 7), "sbfm w0, w1, #0, #7"),
  (I (.UBFM (w := .W64) .X0 .X1 4 63), "ubfm x0, x1, #4, #63"),
  (I (.CLZ (w := .W64) .X0 .X1), "clz x0, x1"),
  (I (.CLS (w := .W32) .W0 .W1), "cls w0, w1"),
  (I (.RBIT (w := .W64) .X0 .X1), "rbit x0, x1"),
  (I (.REV (w := .W32) .W0 .W1), "rev w0, w1"),
  (I (.REV16 (w := .W64) .X0 .X1), "rev16 x0, x1"),
  (I (.REV32 .X0 .X1), "rev32 x0, x1"),
  (I (.EXTR (w := .W64) .X0 .X1 .X2 63), "extr x0, x1, x2, #63"),
  -- Move wide.
  (I (.MOVZ (w := .W64) .X0 65535 .LSL48), "movz x0, #65535, lsl #48"),
  (I (.MOVK (w := .W32) .W0 1 .LSL16), "movk w0, #1, lsl #16"),
  (I (.MOVN (w := .W64) .X0 0 .LSL0), "movn x0, #0, lsl #0"),
  (I (.MOVZ (w := .W64) .X1 7 .LSL32), "movz x1, #7, lsl #32"),
  -- Variable shifts.
  (I (.LSLV (w := .W64) .X0 .X1 .X2), "lslv x0, x1, x2"),
  (I (.LSRV (w := .W32) .W0 .W1 .W2), "lsrv w0, w1, w2"),
  (I (.ASRV (w := .W64) .X0 .X1 .X2), "asrv x0, x1, x2"),
  (I (.RORV (w := .W32) .W0 .W1 .W2), "rorv w0, w1, w2"),
  -- Conditional select and compare.
  (I (.CSEL (w := .W64) .X0 .X1 .X2 .EQ), "csel x0, x1, x2, eq"),
  (I (.CSINC (w := .W32) .W0 .WZR .WZR .NE), "csinc w0, wzr, wzr, ne"),
  (I (.CSINV (w := .W64) .X0 .X1 .X2 .CS), "csinv x0, x1, x2, cs"),
  (I (.CSNEG (w := .W64) .X0 .X1 .X1 .AL), "csneg x0, x1, x1, al"),
  (I (.CSEL (w := .W32) .W0 .W1 .W2 .NV), "csel w0, w1, w2, nv"),
  (I (.CCMP_reg (w := .W64) .X0 .X1 15 .GT), "ccmp x0, x1, #15, gt"),
  (I (.CCMP_imm (w := .W32) .W0 31 0 .LE), "ccmp w0, #31, #0, le"),
  (I (.CCMN_reg (w := .W32) .W0 .W1 4 .HI), "ccmn w0, w1, #4, hi"),
  (I (.CCMN_imm (w := .W64) .X0 1 2 .CC), "ccmn x0, #1, #2, cc"),
  -- Addresses and branches.
  (I (.ADR .X0 (L ".Lt")), "adr x0, .Lt"),
  (I (.ADR .X0 (plus ".Lt" 4)), "adr x0, (.Lt + 4)"),
  (I (.ADR .X1 (.int64 (-8))), "adr x1, #-8"),
  (I (.ADRP .X0 (L "d")), "adrp x0, d"),
  (I (.ADRP .X0 (plus "d" 8)), "adrp x0, (d + 8)"),
  (I (.ADRP .X0 (.pg_hi21 (L "d"))), "adrp x0, :pg_hi21:d"),
  (I (.ADRP .X0 (.pg_hi21 (minus "d" 4))), "adrp x0, :pg_hi21:(d - 4)"),
  (I (.B (L ".Lt")), "b .Lt"),
  (I (.B (minus ".Lf_end" 4)), "b (.Lf_end - 4)"),
  (I (.B (minus ".Lt" (-4))), "b (.Lt - -4)"),
  (I (.B (.int64 8)), "b #8"),
  (I (.B (L "ext")), "b ext"),
  (I (.B_cond .EQ (L ".Lt")), "b.eq .Lt"),
  (I (.B_cond .GE (.int64 (-4))), "b.ge #-4"),
  (I (.B_cond .NV (plus ".Lt" 4)), "b.nv (.Lt + 4)"),
  (I (.BL (L "ext")), "bl ext"),
  (I (.BL (plus "f" 8)), "bl (f + 8)"),
  (I (.BL (.int64 8)), "bl #8"),
  (I (.BLR .X16), "blr x16"),
  (I (.BR .X17), "br x17"),
  (I (.RET .X30), "ret"),
  (I (.RET .X1), "ret x1"),
  (I (.CBZ (w := .W64) .X0 (L ".Lt")), "cbz x0, .Lt"),
  (I (.CBNZ (w := .W32) .W0 (.int64 12)), "cbnz w0, #12"),
  (I (.TBZ (w := .W32) .W0 31 (L ".Lt")), "tbz w0, #31, .Lt"),
  (I (.TBNZ (w := .W64) .X0 63 (plus ".Lt" 8)), "tbnz x0, #63, (.Lt + 8)"),
  -- Hints, system registers, exceptions.
  (I (.NOP (w := .W64)), "nop"),
  (I (.NOP (w := .W32)), "nop"),
  (I (.PRFM .pldl1keep (off .X0 8)), "prfm pldl1keep, [x0, #8]"),
  (I (.PRFM .pstl3strm (roff .X0 RegOrZr.X1 .UXTX .E3)), "prfm pstl3strm, [x0, x1, lsl #3]"),
  (I (.PRFM .pldl1keep (offE .X0 (.lo12 (L "d")))), "prfm pldl1keep, [x0, :lo12:d]"),
  (I (.BTI none), "bti"),
  (I (.BTI (some .C)), "bti c"),
  (I (.BTI (some .J)), "bti j"),
  (I (.BTI (some .JC)), "bti jc"),
  (I (.PACISP .A), "paciasp"),
  (I (.PACISP .B), "pacibsp"),
  (I (.AUTISP .A), "autiasp"),
  (I (.AUTISP .B), "autibsp"),
  (I (.MRS .X0 .TPIDR_EL0), "mrs x0, tpidr_el0"),
  (I (.BRK 65535), "brk #65535"),
  (I (.UDF 0), "udf #0") ]

/-- `retaa`/`retab` (FEAT_PAuth): accepted forms, which `as` assembles only after
`.arch_extension pauth`. -/
def pauthPairs : List (Instr × String) :=
  [(I (.RETA .A), "retaa"), (I (.RETA .B), "retab")]

/-- The GOT forms (milestone 16, step 16.3): `adrp Xd, :got:s` and a 64-bit `ldr` from
`:got_lo12:s`. They print faithfully and encode, and `check` accepts them under every code model
(step 16.4; `gotForms`, `tests/A64LayoutTests.lean`). -/
def gotPairs : List (Instr × String) :=
  [(I (.ADRP .X0 (.got_entry .got "ext")), "adrp x0, :got:ext"),
   (I (.LDR (w := .W64) .X1 (.addr (offE .X0 (.got_entry_lo12 .got "ext")))),
     "ldr x1, [x0, :got_lo12:ext]"),
   (I (.ADRP .X17 (.got_entry .got "f")), "adrp x17, :got:f"),
   (I (.LDR (w := .W64) .X17 (.addr (offE .X17 (.got_entry_lo12 .got "f")))),
     "ldr x17, [x17, :got_lo12:f]")]

/-- The TLS forms (milestone 20, step 20.9): Kraken's six operators, each in its place. They
print faithfully and encode; which sequences of them a program may hold is the code-model
checker's (`tests/A64LinkTests.lean`). A 32-bit `add` takes the `add` operators as GNU `as` does
(black-box `as` 2.45.1: the same relocations); the sequences the checker accepts are 64-bit. The
descriptor call is a plain `blr` after the `.tlsdesccall` marker item (`tlsdescCallItems`). -/
def tlsPairs : List (Instr × String) :=
  [(I (.ADRP .X0 (.got_entry .gottprel "t")), "adrp x0, :gottprel:t"),
   (I (.LDR (w := .W64) .X0 (.addr (offE .X0 (.got_entry_lo12 .gottprel "t")))),
     "ldr x0, [x0, :gottprel_lo12:t]"),
   (I (.ADRP .X0 (.got_entry .tlsdesc "t")), "adrp x0, :tlsdesc:t"),
   (I (.LDR (w := .W64) .X1 (.addr (offE .X0 (.got_entry_lo12 .tlsdesc "t")))),
     "ldr x1, [x0, :tlsdesc_lo12:t]"),
   (I (.ADD_e (w := .W64) .X0 .X0 (immE (.got_entry_lo12 .tlsdesc "t"))),
     "add x0, x0, :tlsdesc_lo12:t"),
   (I (.ADD_e (w := .W64) .X0 .X1 (.imm { imm := .tprel_hi12 "t" 0, shift := .S12 })),
     "add x0, x1, :tprel_hi12:t, lsl #12"),
   (I (.ADD_e (w := .W64) .X0 .X0 (immE (.tprel_lo12_nc "t" 0))), "add x0, x0, :tprel_lo12_nc:t"),
   (I (.ADD_e (w := .W32) .W0 .W0 (immE (.tprel_lo12_nc "t" 0))), "add w0, w0, :tprel_lo12_nc:t")]

/-- A TLS-descriptor call: the `.tlsdesccall` marker (an item, no bytes), then a plain `blr`. -/
def tlsdescCallItems : List AArch64Asm.Item := [.tlsdescCall "t", .instr (I (.BLR .X1))]

#guard (formPairs ++ pauthPairs ++ gotPairs ++ tlsPairs).all fun (i, s) => aarch64.printInstr i == s
#guard (formPairs ++ pauthPairs ++ gotPairs ++ tlsPairs).all fun (i, _) => aarch64.instrIssues i == []
-- The local-exec operators take an addend (`TPREL(S + A)`), negative ones included, which
-- Kraken prints as GNU `as` reads it; an addend of 0 prints as none. The initial-exec,
-- descriptor and GOT operators take none (their constructors have no addend).
def tlsAddendPairs : List (Instr × String) :=
  [(I (.ADD_e (w := .W64) .X0 .X0 (.imm { imm := .tprel_hi12 "t" 4, shift := .S12 })),
     "add x0, x0, :tprel_hi12:t+4, lsl #12"),
   (I (.ADD_e (w := .W64) .X0 .X0 (immE (.tprel_lo12_nc "t" (-4)))),
     "add x0, x0, :tprel_lo12_nc:t-4"),
   (I (.ADD_e (w := .W64) .X0 .X0 (immE (.tprel_lo12_nc "t" (-8)))),
     "add x0, x0, :tprel_lo12_nc:t-8"),
   (I (.ADD_e (w := .W32) .W0 .W0 (immE (.tprel_lo12_nc "t" 16))),
     "add w0, w0, :tprel_lo12_nc:t+16")]
#guard tlsAddendPairs.all fun (i, s) => aarch64.printInstr i == s && aarch64.instrIssues i == []

/-! ## Instructions: refused forms, and the reason each gives -/

def opOut (op places : String) : FormIssue := .arch s!"{op} outside {places}"
def ldrPlace (op : String) : String := s!"the unsigned offset of a 64-bit `ldr Xt, [Xn, {op}s]`"
def tlsdescLo12Place : String :=
  ldrPlace ":tlsdesc_lo12:" ++ " and `add Rd, Rn, :tlsdesc_lo12:s` (without `lsl #12`)"
def gotOut : FormIssue := opOut ":got:" "`adrp Xd, :got:s`"
def gotLo12Out : FormIssue := opOut ":got_lo12:" (ldrPlace ":got_lo12:")
def gottprelLo12Out : FormIssue := opOut ":gottprel_lo12:" (ldrPlace ":gottprel_lo12:")
def hi12Out : FormIssue := opOut ":tprel_hi12:" "`add Rd, Rn, :tprel_hi12:s, lsl #12`"
def tprelLo12Out : FormIssue :=
  opOut ":tprel_lo12_nc:" "`add Rd, Rn, :tprel_lo12_nc:s` (without `lsl #12`)"
def nested : FormIssue := .arch "a relocation operator (`:got:`, `:tprel_hi12:`, …) inside an \
  expression; it must be the whole operand"
def leMin : FormIssue := .arch "a local-exec addend of -2^63, not supported"
def pgOut : FormIssue := .arch ":pg_hi21: outside `adrp`"
def dotArch : FormIssue := .arch "the current instruction's address, not supported (Kraken prints it as `.`)"
def labelImm : FormIssue := .arch "a label as an immediate (`as` reads `#l` as an immediate)"
def lo12Out : FormIssue := .arch ":lo12: outside `add #imm` and single load, store or `prfm` offsets"
def lo12Shape : FormIssue := .arch ":lo12: of something other than a label plus addend"
def adrpShape : FormIssue := .arch "an `adrp` target other than a label plus addend"
def pairReg : FormIssue := .arch "a register offset in a load or store pair (no such addressing mode)"
def prfmIndex : FormIssue := .arch "a pre- or post-indexed `prfm` (no such addressing mode)"
def literal : FormIssue :=
  .arch "a literal load (`ldr Rt, label`, `=value` or `:got:s`), not supported"

-- A GOT operator is a whole operand: `+ 0` around it is an expression.
#guard aarch64.instrIssues (I (.ADRP .X0 (.add (.got_entry .got "g") (.int64 0)))) == [nested]

def refused : List (Instr × List FormIssue) := [
  -- Branch targets: Kraken reads integer expressions other than a literal as absolute, and
  -- `pg_hi21`/`lo12` are no branch targets.
  (I (.B (.add (.int64 4) (.int64 4))), [.unanchoredBranch]),
  (I (.B (.sub (L "a") (L "b"))), [.unanchoredBranch]),
  (I (.B (plus ".Lt" Int64.minValue)), [.unanchoredBranch]),
  (I (.B (.add (plus ".Lt" 4) (.int64 4))), [.unanchoredBranch]),
  (I (.BL (.add (.int64 4) (L "f"))), [.unanchoredBranch]),
  (I (.CBZ (w := .W64) .X0 (.lo12 (L ".Lt"))), [.unanchoredBranch]),
  (I (.ADR .X0 (.pg_hi21 (L "d"))), [.unanchoredBranch]),
  (I (.B (.sub (L ".Lt") .after_current_instruction)), [dotArch]),
  (I (.TBZ (w := .W32) .W0 1 .before_current_instruction), [dotArch]),
  -- `adrp`.
  (I (.ADRP .X0 (.int64 4096)), [.arch "an integer `adrp` target (`as` rejects it)"]),
  (I (.ADRP .X0 (.pg_hi21 (.int64 0))), [adrpShape]),
  (I (.ADRP .X0 (.lo12 (L "d"))), [adrpShape]),
  -- The GOT operators outside their two forms (`:got_lo12:` in an `adrp`, a store, a narrower or
  -- signed load, `prfm`, a pair, with writeback, `add`; `:got:` in a load, a branch and a
  -- `movz`), and inside an expression (`:pg_hi21:(:got:g + 8)`).
  (I (.ADRP .X0 (.got_entry_lo12 .got "g")), [gotLo12Out]),
  (I (.STR (w := .W64) .X0 (offE .X0 (.got_entry_lo12 .got "g"))), [gotLo12Out]),
  (I (.LDR (w := .W32) .W0 (.addr (offE .X0 (.got_entry_lo12 .got "g")))), [gotLo12Out]),
  (I (.LDRSW .X0 (.addr (offE .X0 (.got_entry_lo12 .got "g")))), [gotLo12Out]),
  (I (.LDRB .W0 (offE .X0 (.got_entry_lo12 .got "g"))), [gotLo12Out]),
  (I (.PRFM .pldl1keep (offE .X0 (.got_entry_lo12 .got "g"))), [gotLo12Out]),
  (I (.LDP (w := .W64) .X0 .X1 (offE .X2 (.got_entry_lo12 .got "g"))), [gotLo12Out]),
  (I (.LDR (w := .W64) .X0
      (.addr { base := .X1, off := .imm { imm := .got_entry_lo12 .got "g", index := some .Pre } })),
    [gotLo12Out]),
  (I (.ADD_e (w := .W64) .X0 .X0 (immE (.got_entry_lo12 .got "g"))), [gotLo12Out]),
  (I (.ADD_e (w := .W64) .X0 .X0 (.imm { imm := .got_entry_lo12 .got "g", shift := .S12 })),
    [gotLo12Out]),
  (I (.LDR (w := .W64) .X0 (.addr (offE .X0 (.got_entry .got "g")))), [gotOut]),
  (I (.B (.got_entry .got "g")), [gotOut]),
  (I (.MOVZ (w := .W64) .X0 (.got_entry .got "g") .LSL0), [gotOut]),
  (I (.ADRP .X0 (.pg_hi21 (.add (.got_entry .got "g") (.int64 8)))), [nested]),
  (I (.LDR (w := .W64) .X0 (.addr (offE .X0 (.add (.got_entry_lo12 .got "g") (.int64 8))))),
    [nested]),
  -- The TLS operators out of place (each message names the operator's places), inside an
  -- expression, and with a local-exec addend of `Int64.minValue`.
  (I (.ADRP .X0 (.got_entry_lo12 .gottprel "t")), [gottprelLo12Out]),
  (I (.ADRP .X0 (.tprel_hi12 "t" 0)), [hi12Out]),
  (I (.MOVZ (w := .W64) .X0 (.tprel_lo12_nc "t" 0) .LSL0), [tprelLo12Out]),
  (I (.ADD_e (w := .W64) .X0 .X0 (immE (.add (.int64 4) (.tprel_lo12_nc "t" 0)))), [nested]),
  (I (.STR (w := .W64) .X0 (offE .X0 (.got_entry_lo12 .gottprel "t"))), [gottprelLo12Out]),
  (I (.ADD_e (w := .W64) .X0 .X0 (immE (.got_entry_lo12 .gottprel "t"))), [gottprelLo12Out]),
  (I (.LDR (w := .W32) .W0 (.addr (offE .X0 (.got_entry_lo12 .tlsdesc "t")))),
    [opOut ":tlsdesc_lo12:" tlsdescLo12Place]),
  (I (.ADD_e (w := .W64) .X0 .X0 (.imm { imm := .got_entry_lo12 .tlsdesc "t", shift := .S12 })),
    [opOut ":tlsdesc_lo12:" tlsdescLo12Place]),
  (I (.LDR (w := .W64) .X0
      (.addr { base := .X1
               off := .imm { imm := .got_entry_lo12 .gottprel "t", index := some .Pre } })),
    [gottprelLo12Out]),
  (I (.ADD_e (w := .W64) .X0 .X0 (immE (.tprel_hi12 "t" 0))), [hi12Out]),
  (I (.ADDS_e (w := .W64) .X0 .X0 (immE (.tprel_lo12_nc "t" 0))), [tprelLo12Out]),
  (I (.ADD_e (w := .W64) .X0 .X0 (.imm { imm := .tprel_lo12_nc "t" 0, shift := .S12 })),
    [tprelLo12Out]),
  (I (.LDR (w := .W64) .X0 (.addr (offE .X0 (.add (.got_entry_lo12 .tlsdesc "t") (.int64 8))))),
    [nested]),
  (I (.ADRP .X0 (.pg_hi21 (.got_entry .gottprel "t"))), [nested]),
  (I (.ADD_e (w := .W64) .X0 .X0 (immE (.tprel_lo12_nc "t" Int64.minValue))), [leMin]),
  (I (.ADD_e (w := .W64) .X0 .X0 (.imm { imm := .tprel_hi12 "t" Int64.minValue, shift := .S12 })),
    [leMin]),
  -- `:lo12:` only in `add #imm` (no `lsl #12`) and single unsigned-offset loads and stores.
  (I (.ADD_e (w := .W64) .X0 .X0 (.imm { imm := .lo12 (L "d"), shift := .S12 })), [lo12Out]),
  (I (.SUB_e (w := .W64) .X0 .X0 (immE (.lo12 (L "d")))), [lo12Out]),
  (I (.ADDS_e (w := .W64) .X0 .X0 (immE (.lo12 (L "d")))), [lo12Out]),
  (I (.MOVZ (w := .W64) .X0 (.lo12 (L "d")) .LSL0), [lo12Out]),
  (I (.LDR (w := .W64) .X0 (.addr { base := .X1, off := .imm { imm := .lo12 (L "d"), index := some .Pre } })),
    [lo12Out]),
  (I (.LDP (w := .W64) .X0 .X1 (offE .X2 (.lo12 (L "d")))), [lo12Out]),
  (I (.LDUR (w := .W64) .X0 { base := .X1, imm := .lo12 (L "d") }), [lo12Out]),
  (I (.LDR (w := .W64) .X0 (.addr (offE .X1 (.lo12 (.lo12 (L "d")))))), [lo12Shape]),
  (I (.ADD_e (w := .W64) .X0 .X0 (immE (.lo12 (.int64 8)))), [lo12Shape]),
  -- An operator inside `:lo12:` is inside an expression, and the place of `:lo12:` is still
  -- judged.
  (I (.ADD_e (w := .W64) .X0 .X0 (immE (.lo12 (.got_entry .got "g")))), [nested]),
  (I (.ADD_e (w := .W64) .X0 .X0 (.imm { imm := .lo12 (.got_entry .got "g"), shift := .S12 })),
    [nested, lo12Out]),
  -- Every other constant is a plain integer.
  (I (.ADD_e (w := .W64) .X0 .X0 (immE (L "d"))), [labelImm]),
  (I (.ADD_e (w := .W64) .X0 .X0 (immE (.add (.int64 1) (.int64 2)))), [.operandShape]),
  (I (.MOVZ (w := .W64) .X0 (L "d") .LSL0), [labelImm]),
  (I (.AND_i (w := .W64) .X0 .X1 (.pg_hi21 (L "d"))), [pgOut]),
  (I (.STR (w := .W64) .X0 (offE .SP .before_current_instruction)), [dotArch]),
  (I (.STUR (w := .W64) .X0 { base := .SP, imm := L "d" }), [labelImm]),
  -- Literal loads (decision D6), a GOT one and a TLS one too.
  (I (.LDR (w := .W64) .X0 (.lit (.addr { label := ".Lc" }))), [literal]),
  (I (.LDR (w := .W32) .W0 (.lit (.pool { expr := .int64 5 }))), [literal]),
  (I (.LDRSW .X0 (.lit (.addr { label := ".Lc" }))), [literal]),
  (I (.LDR (w := .W64) .X0 (.lit (.got_entry .got "g"))), [literal]),
  (I (.LDR (w := .W64) .X0 (.lit (.pool { expr := .tprel_lo12_nc "t" 0 }))),
    [literal, tprelLo12Out]),
  -- Addressing modes the instruction does not have (`as` rejects every one, whatever the
  -- registers and values): register offsets in pairs, writeback on `prfm`.
  (I (.LDP (w := .W64) .X0 .X1 (roff .X2 RegOrZr.X3 .UXTX .E3)), [pairReg]),
  (I (.STP (w := .W32) .W0 .W1 (roff .X2 RegOrZr.W3 .UXTW .E0)), [pairReg]),
  (I (.LDPSW .X0 .X1 (roff .X2 RegOrZr.X3 .UXTX .E0)), [pairReg]),
  (I (.PRFM .pldl1keep (pre .X0 8)), [prfmIndex]),
  (I (.PRFM .pstl2strm (post .X0 8)), [prfmIndex]) ]

#guard refused.all fun (i, is) => aarch64.instrIssues i == is

/-! ## References -/

#guard aarch64.instrRefs (I (.ADRP .X0 (.pg_hi21 (plus "d" 8)))) == ["d"]
#guard aarch64.instrPlainRefs (I (.ADRP .X0 (.pg_hi21 (plus "d" 8)))) == ["d"]
#guard aarch64.instrRefs (I (.LDR (w := .W64) .X1 (.addr (offE .X0 (.lo12 (L "d")))))) == ["d"]
#guard aarch64.instrRefs (I (.B (L ".Lt"))) == [".Lt"]
#guard aarch64.instrRefs (I (.ADRP .X0 (.got_entry .got "g"))) == ["g"]
#guard aarch64.instrPlainRefs (I (.ADRP .X0 (.got_entry .got "g"))) == []
#guard aarch64.instrRefs (I (.LDR (w := .W64) .X0 (.lit (.addr { label := ".Lc" })))) == [".Lc"]
#guard aarch64.instrRefs (I (.LDR (w := .W64) .X0 (.lit (.got_entry .got "g")))) == ["g"]
-- The descriptor call's `blr` names nothing; its marker item names the symbol (the core's
-- `itemModRefs`, `tlsForms` below).
#guard aarch64.instrRefs (I (.BLR .X1)) == [] && aarch64.instrModRefs (I (.BLR .X1)) == []
#guard aarch64.instrRefs (I (.ADD_e (w := .W64) .X0 .X1 (imm 4))) == []
#guard aarch64.instrModRefs (I (.ADRP .X0 (.got_entry .got "g"))) == [("g", false)]
#guard aarch64.instrModRefs
    (I (.LDR (w := .W64) .X1 (.addr (offE .X0 (.got_entry_lo12 .got "g"))))) == [("g", false)]
#guard aarch64.instrModRefs (I (.ADRP .X0 (.got_entry .tlsdesc "t"))) == [("t", true)]
#guard aarch64.instrModRefs (I (.ADD_e (w := .W64) .X0 .X0 (immE (.tprel_lo12_nc "t" 4)))) ==
  [("t", true)]
#guard aarch64.instrModRefs (I (.LDR (w := .W64) .X0 (.lit (.got_entry .gottprel "t")))) ==
  [("t", true)]
#guard aarch64.instrModRefs (I (.ADRP .X0 (.pg_hi21 (plus "d" 8)))) == [] &&
  aarch64.instrPltRefs (I (.BL (L "f"))) == [] && aarch64.instrDiffs (I (.B (L "f"))) == []

/-! ## Printer faithfulness and encodability

`instrIssues` covers only whether Kraken's printer renders an instruction faithfully;
encodability (ranges, register classes, unpredictable forms) is the encoder's, through
`checkInstr`, which the AArch64 program checker (step 15.6) runs after the structural check.
Every accepted form here also encodes, and these forms, which print faithfully, are refused by
`checkInstr` as unencodable: an unsigned offset `as` would truncate, `ror` in an arithmetic
shift, writeback to the transferred register, and a pair load into one register. -/

def unencodable (i : Instr) : Bool :=
  match AArch64Asm.checkInstr [] i with
  | .error (.unencodable _) => true
  | _ => false

#guard (formPairs ++ gotPairs).all fun (i, _) => (AArch64Asm.checkInstr [] i).toOption.isSome
#guard pauthPairs.all fun (i, _) => (AArch64Asm.checkInstr [.pauth] i).toOption.isSome
#guard [I (.LDR (w := .W64) .X0 (.addr (off .X1 4294967304))),
  I (.ADD_s (w := .W64) .X0 .X1 (sh .X2 .ROR 0)),
  I (.LDR (w := .W64) .X0 (.addr (pre .X0 8))),
  I (.LDP (w := .W64) .X0 .X0 (off .X1 0))].all fun i =>
    aarch64.instrIssues i == [] && unencodable i

/-! ## Data words -/

def word (n : Nat) (e : ConstExpr) : Option WordShape × String :=
  (aarch64.wordShape n e, aarch64.printWord n e)

#guard word 8 (L "f") == (some (.abs "f" 0), ".8byte f")
#guard word 4 (plus "f" 4) == (some (.abs "f" 4), ".4byte f+4")
#guard word 8 (minus "f" 4) == (some (.abs "f" (-4)), ".8byte f-4")
#guard word 8 (minus "f" (-4)) == (some (.abs "f" 4), ".8byte f+4")
#guard word 4 (.sub (plus "f" 4) .before_current_instruction) == (some (.pcRel "f" 4), ".4byte f+4-.")
#guard word 8 (.sub (L "f") .before_current_instruction) == (some (.pcRel "f" 0), ".8byte f-.")
#guard word 2 (.sub (L ".Lb") (L ".La")) == (some (.diff ".Lb" ".La"), ".2byte .Lb-.La")
#guard word 1 (.int64 (-1)) == (some (.constant (-1)), ".byte (-1)")
#guard word 2 (.add (.int64 1) (.int64 2)) == (some (.constant 3), ".2byte 3")
#guard word 8 (.int64 Int64.minValue) ==
  (some (.constant (-(2 ^ 63))), ".8byte (-9223372036854775807-1)")
#guard word 8 (plus "a b" 4) == (some (.abs "a b" 4), ".8byte \"a b\"+4")
-- Unsupported: absolute and PC-relative words of 1 or 2 bytes, other widths, modifiers,
-- operators, the word's own address alone, addends of `Int64.minValue`.
#guard [word 2 (L "f"), word 1 (.sub (L "f") .before_current_instruction), word 3 (.int64 0),
  word 8 (.got_entry .got "g"), word 8 (.lo12 (L "d")), word 8 .before_current_instruction,
  word 8 (plus "f" Int64.minValue), word 8 (.add (L "f") (L "g"))].all (·.1 == none)
#guard (word 2 (L "f")).2 == ".2byte f"

/-! ## Code alignment -/

-- Zero bytes up to a word first (only after data in code; `as` maps them as data), then whole
-- `nop` words.
#guard aarch64.printCodeAlign 0 == []
#guard aarch64.printCodeAlign 1 == [".p2align 1"]
#guard aarch64.printCodeAlign 2 == [".p2align 2"]
#guard aarch64.printCodeAlign 3 == [".p2align 2", ".p2alignl 3, 0xd503201f"]
#guard aarch64.printCodeAlign 12 == [".p2align 2", ".p2alignl 12, 0xd503201f"]
#guard aarch64.maxInstrSize == 4 && aarch64.cfiOffsetAlign == 8 &&
  aarch64.cfiInitialCfaOffset == 0 && aarch64.commentPrefix == "//" &&
  aarch64.cfiRaStateReg == some 34 && aarch64.featureAndNote.map (·.prType) == some 0xc0000000

/-! ## The property note (milestone 21, step 21.1)

`GNU_PROPERTY_AARCH64_FEATURE_1_AND` with BTI (bit 0) and PAC (bit 1): no note with neither, and
otherwise the payload's eight words (`propertyNote_bytes`). The text below assembled with `as`
2.42, 2.45.1 and 2.46 gives the 32 bytes of `Property.payload`, which `readelf -n` reads as
`AArch64 feature: BTI, PAC` for mask 3 (black box). -/

#guard propertyMask false false == none && propertyMask true false == some 1 &&
  propertyMask false true == some 2 && propertyMask true true == some 3

/-- The note for a mask. -/
def noteFor (m : UInt32) : List String := propertyNote ⟨featureAndType, m⟩

#guard noteFor 3 ==
  ["\t.section .note.gnu.property,\"a\",@note", "\t.p2align 3", "\t.4byte 0x00000004",
    "\t.4byte 0x00000010", "\t.4byte 0x00000005", "\t.4byte 0x00554e47", "\t.4byte 0xc0000000",
    "\t.4byte 0x00000004", "\t.4byte 0x00000003", "\t.4byte 0x00000000"]
#guard (noteFor 1)[8]? == some "\t.4byte 0x00000001" &&
  (noteFor 2)[8]? == some "\t.4byte 0x00000002"
-- The printer adds it after `.note.GNU-stack` for a mask, and nothing without one.
#guard (Program.print ({ sections := [], symbols := [] } : AArch64Asm.Program)
    { featureAnd := some 3 }) ==
  String.join ((["\t.section .note.GNU-stack,\"\",@progbits"] ++ noteFor 3).map (· ++ "\n"))
#guard (Program.print ({ sections := [], symbols := [] } : AArch64Asm.Program) {}) ==
  "\t.section .note.GNU-stack,\"\",@progbits\n"

/-! ## Programs -/

def ins {w} (op : Operation w) : AArch64Asm.Item := .instr ⟨w, op⟩

/-- The label `.Lt` the forms branch to, `d` (data), `f` (the function) and `ext` (undefined). -/
def formsSymbols : List Symbol := [
  { name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Lf_end")) },
  { name := "d", type := .object, definition := some (.atLabel (.bytes 8) 3) },
  { name := "ext" } ]

def formsData : AArch64Asm.Section :=
  { name := .data, items := [Item.align 3 .explicit, .zero 8, Item.align 3 .explicit, Item.label "d", Item.int 8 0,
      .zero 16] }

/-- Every accepted instruction form, in a function. -/
def forms : AArch64Asm.Program where
  sections := [
    { name := .text, items :=
        [Item.label "f", Item.label ".Lt"] ++ formPairs.map (Item.instr ·.1) ++ [Item.label ".Lf_end"] },
    formsData ]
  symbols := formsSymbols

/-- `retaa`/`retab`, printed after `.arch_extension pauth` (`tests/A64Printed.lean`). -/
def pauthForms : AArch64Asm.Program where
  sections := [
    { name := .text, items :=
        [Item.label "f", Item.label ".Lt"] ++ pauthPairs.map (Item.instr ·.1) ++ [Item.label ".Lf_end"] },
    formsData ]
  symbols := formsSymbols

/-- The GOT forms (`gotPairs`), in a function: they pass the structural checker, and are
assembled by `tests/aarch64/printed.sh`. -/
def gotForms : AArch64Asm.Program where
  sections := [
    { name := .text, items :=
        [Item.label "f", Item.label ".Lt"] ++ gotPairs.map (Item.instr ·.1) ++ [Item.label ".Lf_end"] },
    formsData ]
  symbols := formsSymbols

/-- The TLS forms (`tlsPairs`, then `tlsdescCallItems`), in a function, with the TLS object `t`
they name in `.tbss`: they
pass the structural checker, and are assembled by `tests/aarch64/printed.sh`. (No sequence of
them is a TLS access: the code-model checker refuses them, `tests/A64LinkTests.lean`.) -/
def tlsForms : AArch64Asm.Program where
  sections := [
    { name := .text, items :=
        [Item.label "f", Item.label ".Lt"] ++ tlsPairs.map (Item.instr ·.1) ++ tlsdescCallItems ++
          [Item.label ".Lf_end"] },
    formsData, { name := .tbss, items := [Item.align 3 .explicit, Item.label "t", .zero 8] } ]
  symbols := formsSymbols ++
    [{ name := "t", type := .tlsObject, definition := some (.atLabel (.bytes 8) 3) }]

#guard forms.check == [] && pauthForms.check == [] && gotForms.check == [] && tlsForms.check == []
-- A TLS operator or `.tlsdesccall` naming a symbol that is not a TLS object, and the GOT
-- modifier naming one (`modifierSymbolType`, the core's rule over `instrModRefs`).
#guard (Program.check { tlsForms with
    sections := tlsForms.sections.take 2
    symbols := formsSymbols ++ [{ name := "t", type := .object }] }).map (·.kind) ==
  List.replicate (tlsPairs.length + 1) (.modifierSymbolType "t" true)
#guard (Program.check { gotForms with
    symbols := formsSymbols.map fun y => if y.name == "ext" then { y with type := .tlsObject } else y }).map (·.kind) ==
  [.modifierSymbolType "ext" false, .modifierSymbolType "ext" false]

/-- A small program with CFI, line information, comments, code alignment, and data words of
every shape. -/
def sample : AArch64Asm.Program where
  sections := [
    { name := .text, items := [
        Item.label "f", .cfi .startproc, .loc 1 1 0, .comment "the frame record",
        ins (.STP (w := .W64) .X29 .X30 (pre .SP (-16))),
        .cfi (.defCfaOffset 16), .cfi (.offset 29 (-16)), .cfi (.offset 30 (-8)),
        ins (.ADD_e (w := .W64) .X29 .SP (imm 0)),
        .loc 1 2 0,
        ins (.ADRP .X0 (L "d")),
        ins (.LDR (w := .W64) .X0 (.addr (offE .X0 (.lo12 (plus "d" 8))))),
        ins (.BL (L "ext")),
        ins (.LDP (w := .W64) .X29 .X30 (post .SP 16)),
        .cfi (.restore 29), .cfi (.restore 30), .cfi (.defCfaOffset 0),
        ins (.RET .X30), .cfi .endproc, Item.label ".Lf_end",
        .align 4 .explicit, .align 2 .explicit, Item.label "g", .cfi .startproc,
        ins (.CBZ (w := .W64) .X0 (L ".Lg")), ins (.B_cond .NE (minus ".Lg" 4)), Item.label ".Lg",
        ins (.RET .X30), .cfi .endproc, Item.label ".Lg_end", .align 3 .assembler ] },
    { name := .data, items := [
        Item.align 3 .explicit, Item.label "d",
        .kraken (.word 8 (L "f")), .kraken (.word 8 (plus "g" 4)),
        .kraken (.word 4 (.sub (L "f") .before_current_instruction)),
        .kraken (.word 4 (.sub (L ".Lf_end") (L "f"))), .kraken (.word 2 (.int64 7)),
        .kraken (.word 1 (.int64 (-1))), Item.int 1 5, .zero 4 ] },
    { name := .bss, items := [Item.align 4 .explicit, Item.label "buf", .zero 64] } ]
  symbols := [
    { name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Lf_end")) },
    { name := "g", binding := .«local», type := .function,
      definition := some (.atLabel (.untilLabel ".Lg_end") 4) },
    { name := "d", type := .object, definition := some (.atLabel (.bytes 32) 3) },
    { name := "buf", binding := .«local», type := .object, definition := some (.atLabel (.bytes 64) 4) },
    { name := "ext", type := .function } ]
  files := ["a.c"]

#guard sample.check == []

-- The printed program: the core's layout, with Kraken's instructions, `//` comments, `nop`
-- code alignment (nothing for 4 bytes) and the AArch64 data words.
#guard sample.print == String.join ([
  "\t.file 1 \"a.c\"",
  "\t.globl f",
  "\t.type f, @function",
  "\t.type g, @function",
  "\t.globl d",
  "\t.type d, @object",
  "\t.type buf, @object",
  "\t.globl ext",
  "\t.section .text,\"ax\",@progbits",
  "f:",
  "\t.cfi_startproc",
  "\t.loc 1 1 0",
  "\t// the frame record",
  "\tstp x29, x30, [sp, #-16]!",
  "\t.cfi_def_cfa_offset 16",
  "\t.cfi_offset 29, -16",
  "\t.cfi_offset 30, -8",
  "\tadd x29, sp, #0",
  "\t.loc 1 2 0",
  "\tadrp x0, d",
  "\tldr x0, [x0, :lo12:(d + 8)]",
  "\tbl ext",
  "\tldp x29, x30, [sp], #16",
  "\t.cfi_restore 29",
  "\t.cfi_restore 30",
  "\t.cfi_def_cfa_offset 0",
  "\tret",
  "\t.cfi_endproc",
  ".Lf_end:",
  "\t.p2align 2",
  "\t.p2alignl 4, 0xd503201f",
  "\t.p2align 2",
  "g:",
  "\t.cfi_startproc",
  "\tcbz x0, .Lg",
  "\tb.ne (.Lg - 4)",
  ".Lg:",
  "\tret",
  "\t.cfi_endproc",
  ".Lg_end:",
  "\t.p2align 3",
  "\t.section .data,\"aw\",@progbits",
  "\t.p2align 3,0",
  "d:",
  "\t.8byte f",
  "\t.8byte g+4",
  "\t.4byte f-.",
  "\t.4byte .Lf_end-f",
  "\t.2byte 7",
  "\t.byte (-1)",
  "\t.byte 0x05",
  "\t.zero 4",
  "\t.section .bss,\"aw\",@nobits",
  "\t.p2align 4",
  "buf:",
  "\t.zero 64",
  "\t.size f, .Lf_end-f",
  "\t.size g, .Lg_end-g",
  "\t.size d, 32",
  "\t.size buf, 64",
  "\t.section .note.GNU-stack,\"\",@progbits"].map (· ++ "\n"))

/-- The `.text` layout of a program: its size, and the offset of each label in it. Every
instruction is 4 bytes, data its size, and an alignment item pads to its boundary (the core's
layout); `tests/aarch64/printed.sh` checks both against the object `as` makes. -/
def textLayout (p : AArch64Asm.Program) : Nat × List (String × Nat) :=
  p.sections.foldl (init := (0, [])) fun (off, ls) s =>
    if s.name != .text then (off, ls) else
    s.items.foldl (init := (off, ls)) fun (off, ls) it => match it with
      | .kraken (.instr _) => (off + 4, ls)
      | .kraken (.label l) => (off, ls ++ [(l, off)])
      | .kraken (.byteArray b) => (off + b.size, ls)
      | .kraken (.word n _) => (off + n, ls)
      | .zero n => (off + n, ls)
      | .align k _ => (off + (2 ^ k - off % 2 ^ k) % 2 ^ k, ls)
      | _ => (off, ls)

/-- What the bytes of `.text` are, as AArch64's mapping symbols must say (AAELF64: `$x` code,
`$d` data): `(offset, length, 'x' or 'd')` for each instruction (code), data item (data) and
alignment padding, whose bytes up to the next word are data (zeros, after data) and whose
whole words are code (`nop`s). `tests/aarch64/printed.sh` checks every byte against the
mapping symbols `as` emits. -/
def textMapping (p : AArch64Asm.Program) : List (Nat × Nat × Char) :=
  (p.sections.foldl (init := (0, [])) fun (off, rs) s =>
    if s.name != .text then (off, rs) else
    s.items.foldl (init := (off, rs)) fun (off, rs) it => match it with
      | .kraken (.instr _) => (off + 4, rs ++ [(off, 4, 'x')])
      | .kraken (.byteArray b) => (off + b.size, if b.size = 0 then rs else rs ++ [(off, b.size, 'd')])
      | .kraken (.word n _) => (off + n, rs ++ [(off, n, 'd')])
      | .zero n => (off + n, if n = 0 then rs else rs ++ [(off, n, 'd')])
      | .align k _ =>
        let pad := (2 ^ k - off % 2 ^ k) % 2 ^ k
        let sub := min pad ((4 - off % 4) % 4)
        (off + pad, rs ++ (if sub = 0 then [] else [(off, sub, 'd')]) ++
          (if pad = sub then [] else [(off + sub, pad - sub, 'x')]))
      | _ => (off, rs)).2

/-- Data in code, then explicit code alignment to 2, 4, 8 and 16 bytes: each label is at the
boundary the layout gives it (the zero bytes up to a word, then `nop` words), and the
instructions after the alignments are words. -/
def aligned : AArch64Asm.Program where
  sections := [
    { name := .text, items := [
        .align 5 .explicit, Item.label "h", ins (.B (L ".La3")), Item.int 1 1, .align 1 .explicit, Item.label ".La1",
        Item.int 1 2, .align 2 .explicit, Item.label ".La2", Item.int 1 3, .align 3 .explicit,
        Item.label ".La3", ins (.RET .X30), Item.bytes ⟨#[1, 2, 3, 4, 5]⟩, .align 4 .explicit,
        Item.label ".La4", ins (.RET .X30), Item.int 2 7, .align 5 .explicit, Item.label ".La5",
        ins (.NOP (w := .W64)), Item.label ".Lh_end"] } ]
  symbols := [{ name := "h", type := .function, definition := some (.atLabel (.untilLabel ".Lh_end") 5) }]

#guard aligned.check == []
#guard textLayout aligned ==
  (68, [("h", 0), (".La1", 6), (".La2", 8), (".La3", 16), (".La4", 32), (".La5", 64), (".Lh_end", 68)])
#guard textMapping aligned == [(0, 4, 'x'), (4, 1, 'd'), (5, 1, 'd'), (6, 1, 'd'), (7, 1, 'd'),
  (8, 1, 'd'), (9, 3, 'd'), (12, 4, 'x'), (16, 4, 'x'), (20, 5, 'd'), (25, 3, 'd'), (28, 4, 'x'),
  (32, 4, 'x'), (36, 2, 'd'), (38, 2, 'd'), (40, 24, 'x'), (64, 4, 'x')]
#guard textLayout sample == (48, [("f", 0), (".Lf_end", 28), ("g", 32), (".Lg", 40), (".Lg_end", 44)])
#guard (textLayout forms).1 == 4 * formPairs.length

/-! ## JSON over `aarch64` (`AArch64Asm.JsonFmt.codec`) -/

#guard [forms, pauthForms, aligned, sample].all fun p =>
  match VerifiedAsm.Program.decodeJson (A := aarch64) p.encodeJson with
  | .ok q => q.print == p.print
  | .error _ => false

/-! ## Mapping-symbol names (`AArch64.nameErrors`) -/

#guard ["$x", "$d", "$x.1", "$d.foo", "$a", "$c.x", "$X"].all isMappingSymbolName
#guard !(["$", "$xy", "$1", "x", "a$d", "$$d", "$x_1", "$d$"].any isMappingSymbolName)
-- A `$d` label (and its symbol) between instructions: the core accepts it, the AArch64 rule
-- refuses both.
def dollarD : AArch64Asm.Program where
  sections := [{ name := .text, items := [Item.label "f", ins (.NOP (w := .W64)), Item.label "$d",
    ins (.RET .X30), Item.label ".Le"] }]
  symbols := [
    { name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Le")) },
    { name := "$d", binding := .«local», definition := some (.atLabel (.bytes 4)) }]
#guard dollarD.check == []
#guard (nameErrors dollarD).map (fun e => (e.pos, e.kind)) == [
  (.item 0 2, .arch "the name \"$d\" is reserved for AAELF64 mapping symbols ($x, $d, $x.…, $d.…)"),
  (.symbol 1, .arch "the name \"$d\" is reserved for AAELF64 mapping symbols ($x, $d, $x.…, $d.…)")]
#guard [forms, pauthForms, aligned, sample].all (nameErrors · == [])

/-! ## The structural checker over `aarch64` -/

def kinds (secs : List AArch64Asm.Section) (syms : List Symbol) : List ErrorKind :=
  (Program.check { sections := secs, symbols := syms }).map (·.kind)

def fn (items : List AArch64Asm.Item) (extra : List Symbol := []) : List ErrorKind :=
  kinds [{ name := .text, items := [Item.label "f"] ++ items ++ [Item.label ".Le"] }]
    ({ name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Le")) } :: extra)

#guard fn [ins (.RET .X30)] == []
-- Each form issue is reported at its instruction.
#guard fn [ins (.LDR (w := .W64) .X0 (.lit (.addr { label := ".Le" })))] == [.form literal]
#guard fn [ins (.ADRP .X0 (.int64 4096))] ==
  [.form (.arch "an integer `adrp` target (`as` rejects it)")]
#guard fn [ins (.B (.add (.int64 4) (.int64 4)))] == [.form .unanchoredBranch]
-- A name Kraken's printer would need to quote, an undefined name, and a thread-local name
-- referred to plainly.
#guard fn [ins (.BL (L "a b"))] [{ name := "a b" }] == [.quotedNameInInstr "a b"]
#guard fn [ins (.BL (L "nowhere"))] == [.undefinedReference "nowhere"]
#guard fn [ins (.ADRP .X0 (L "t"))] [{ name := "t", type := .tlsObject }] == [.plainTlsReference "t"]
-- No instructions outside code; data words outside the shapes.
#guard kinds [{ name := .data, items := [ins (.RET .X30)] }] [] == [.instrOutsideCode]
#guard kinds [{ name := .data, items := [.kraken (.word 2 (L "x"))] }] [{ name := "x" }] ==
  [.form .wordShape]
-- `.cfi_offset` offsets are multiples of 8 (the CIE's data alignment factor is `-8`).
#guard (fn [.cfi .startproc, .cfi (.offset 30 (-4)), .cfi .endproc]).length == 1
-- `.cfi_negate_ra_state` is AArch64's; the signing state's column 34 has no other rule.
#guard fn [.cfi .startproc, ins (.RET .X30), .cfi .negateRaState, .cfi .endproc] == []
#guard fn [.cfi .startproc, .cfi (.offset 34 (-8)), .cfi (.restore 34), .cfi (.defCfa 34 0),
  .cfi (.relOffset 34 0), .cfi (.defCfaRegister 34), .cfi .endproc] ==
  List.replicate 5 (.cfiRaStateRegister 34)
#guard VerifiedAsm.Print.cfi .negateRaState == "\t.cfi_negate_ra_state"


/-! ## The AArch64 machine (`AArch64Asm.machine`)

The core's verified fragments over the AArch64 instance: the empty program as a fragment that
may clobber `x0`, `sp` and NZCV, and its sequence with itself, at any PAC algorithm. -/

section
variable [PACFunction]

/-- The empty program, with clobbers it does not use. -/
def emptyV : Verified machine Unit where
  prog := []
  clobbers := { xregs := [.X0], sp := true, nzcv := true }
  pre _ _ _ := True
  post _ _ s s' := s' = s
  closed := List.nil_subset _
  spec l _ := FragmentSpec.weaken machine (FragmentSpec.nil machine (l := l) _) (fun _ h => h)
    fun _ _ _ h => ⟨h, by subst h; exact machine.agree_refl _ _⟩

example : (emptyV.seq emptyV fun _ _ _ _ _ _ _ => trivial).clobbers =
    { xregs := [.X0, .X0], sp := true, nzcv := true } := rfl

example : (emptyV.seq emptyV fun _ _ _ _ _ _ _ => trivial).prog = [] := rfl

/-- `sp` is not an `XReg`: a fact about `sp` survives a fragment that clobbers only `x0`. -/
example (s s' : MachineData) (h : machine.Agree { xregs := [.X0] } s s') : s'.regs.SP = s.regs.SP :=
  machine.frame (d := { sp := true }) (F := fun t => t.regs.SP = s.regs.SP) rfl
    (fun _ _ ⟨_, hsp, _⟩ hF => (hsp rfl).trans hF) h rfl

end

end A64ProgramTests
