/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Check
import AArch64Asm.Link.Range
import Kraken.AArch64.Parser
import Kraken.AArch64.Print

/-!
# AArch64 encoder unit tests (milestone 15, step 15.3)

* `known`: every `Operation` constructor the encoder accepts, at both widths where it has
  them, with edge values of every field. The instructions are written in Kraken's assembly
  syntax (its compile-time parser, `⸨instr| … ⸩`); the expected words and relocations are what
  GNU `as` 2.45.1 (Arm GNU toolchain) and 2.46 (Ubuntu's `binutils-aarch64-linux-gnu`) both
  give for Kraken's *printed* form of each instruction (`Kraken.AArch64.Print.instr`, with
  `--fatal-warnings`; `retaa`/`retab` under `.arch_extension pauth`), used as black boxes.
  Kraken's parser itself rewrites some spellings (`ldr x0, [x1, #4]` is `LDUR`, `mov` is `orr`
  or `add`), so it is the printed form that was assembled.
* Forms the encoder accepts that GNU `as` refuses or spells differently: `adrp` to a literal
  page displacement (the decoder's normal form, step 15.4; the printer's rules refuse it).
* `tls`: the eight TLS relocation kinds (milestone 20, step 20.7), with GNU `as`'s words.
* `atomicKnown` and `lseKnown`: milestone 20's ordered, exclusive and atomic accesses and the
  barriers (step 20.5), with GNU `as` 2.46's words, the FEAT_LRCPC and FEAT_LSE forms under
  their `.arch_extension`.
* `refused`: every range the types leave open, out by one, and every unpredictable or
  silently-rewritten form, each with its class (`unsupported` or `unencodable`). Kraken's
  parser refuses most of these, so they are written as constructors.
* Relocations: `Fragment.resolve` on the encoder's fragments and on data words, at the ends of
  each kind's range, out of range and misaligned; the GOT and TLS kinds through
  `Fragment.resolveWith (withLink L G T I D)`, each against its own table.
* Logical immediates: every `N:immr:imms`, at both widths.
* `checkInstr`: the three classes, `retaa`/`retab` behind `pauth`, the FEAT_LSE forms behind
  `lse` and `ldapr` behind `rcpc`.
-/

open Kraken.AArch64 AArch64Asm AArch64Asm.Encode VerifiedAsm.Encode

namespace A64EncodeTests

/-- What the encoder gives for an instruction: a word, a word with one fixup, or an error's
class. -/
inductive Expect where
  | word (w : Nat)
  | fix (w : Nat) (k : RelocKind) (s : String) (a : Int)
  | unsupported
  | unencodable
  | other
  deriving DecidableEq, Repr

def expect (i : Instr) : Expect :=
  match encode i with
  | .ok { bytes, fixups := [] } => if bytes.length = 4 then .word (readLe bytes) else .other
  | .ok { bytes, fixups := [x] } =>
    if bytes.length = 4 ∧ x.offset = 0 then .fix (readLe bytes) x.kind x.symbol x.addend else .other
  | .ok _ => .other
  | .error e => if e.isUnsupported then .unsupported else .unencodable

/-- The encoder's error message for an instruction, if it refuses it. -/
def message (i : Instr) : String :=
  match encode i with
  | .ok _ => ""
  | .error e => toString e

def mentions (i : Instr) (what : String) : Bool := ((message i).splitOn what).length > 1

def failing (cases : List (Instr × Expect)) : List String :=
  cases.filterMap fun (i, e) =>
    if expect i = e then none else some s!"{Print.instr i}: {repr (expect i)}, expected {repr e}"

/-! ## Known words -/

def known : List (Instr × Expect) := [
  (⸨instr| add x0, x1, #0 ⸩, .word 0x91000020),
  (⸨instr| add x0, x1, #4095 ⸩, .word 0x913ffc20),
  (⸨instr| add w3, w4, #1, lsl #12 ⸩, .word 0x11400483),
  (⸨instr| add sp, sp, #16 ⸩, .word 0x910043ff),
  (⸨instr| add x0, sp, #4095, lsl #12 ⸩, .word 0x917fffe0),
  (⸨instr| add wsp, w1, #7 ⸩, .word 0x11001c3f),
  (⸨instr| add x0, x1, :lo12:sym ⸩, .fix 0x91000020 .addAbsLo12Nc "sym" 0),
  (⸨instr| add w0, w1, :lo12:sym ⸩, .fix 0x11000020 .addAbsLo12Nc "sym" 0),
  (⸨instr| add x0, x1, w2, uxtw #2 ⸩, .word 0x8b224820),
  (⸨instr| add x0, x1, x2, sxtx #3 ⸩, .word 0x8b22ec20),
  (⸨instr| add x0, sp, x2, uxtx #0 ⸩, .word 0x8b2263e0),
  (⸨instr| add w0, w1, w2, uxtb #4 ⸩, .word 0x0b221020),
  (⸨instr| add w0, wsp, w2, sxth #1 ⸩, .word 0x0b22a7e0),
  (⸨instr| add sp, x1, w2, sxtb #0 ⸩, .word 0x8b22803f),
  (⸨instr| add x0, x1, x2 ⸩, .word 0x8b020020),
  (⸨instr| add x0, x1, x2, lsl #63 ⸩, .word 0x8b02fc20),
  (⸨instr| add w0, w1, w2, lsr #31 ⸩, .word 0x0b427c20),
  (⸨instr| add x0, x1, x2, asr #4 ⸩, .word 0x8b821020),
  (⸨instr| adds x0, x1, #42 ⸩, .word 0xb100a820),
  (⸨instr| adds w0, wsp, #4095 ⸩, .word 0x313fffe0),
  (⸨instr| adds x0, sp, w2, sxtw #1 ⸩, .word 0xab22c7e0),
  (⸨instr| adds x0, x1, x2, lsl #2 ⸩, .word 0xab020820),
  (⸨instr| cmn x1, #10 ⸩, .word 0xb100283f),
  (⸨instr| sub x0, x1, #5 ⸩, .word 0xd1001420),
  (⸨instr| sub sp, sp, #4095, lsl #12 ⸩, .word 0xd17fffff),
  (⸨instr| sub sp, sp, w2, uxtb #1 ⸩, .word 0xcb2207ff),
  (⸨instr| sub x0, x1, x2, lsr #1 ⸩, .word 0xcb420420),
  (⸨instr| subs x0, x1, #5 ⸩, .word 0xf1001420),
  (⸨instr| subs x0, sp, w2, sxth #2 ⸩, .word 0xeb22abe0),
  (⸨instr| subs x0, x1, x2, asr #3 ⸩, .word 0xeb820c20),
  (⸨instr| subs w0, w1, w2, asr #31 ⸩, .word 0x6b827c20),
  (⸨instr| cmp x1, x2 ⸩, .word 0xeb02003f),
  (⸨instr| cmp sp, #4 ⸩, .word 0xf10013ff),
  (⸨instr| neg x0, x1 ⸩, .word 0xcb0103e0),
  (⸨instr| negs w0, w1 ⸩, .word 0x6b0103e0),
  (⸨instr| adc x0, x1, x2 ⸩, .word 0x9a020020),
  (⸨instr| adcs w3, w4, w5 ⸩, .word 0x3a050083),
  (⸨instr| sbc x6, x7, x8 ⸩, .word 0xda0800e6),
  (⸨instr| sbcs w9, w10, w11 ⸩, .word 0x7a0b0149),
  (⸨instr| sdiv x0, x1, x2 ⸩, .word 0x9ac20c20),
  (⸨instr| udiv w0, w1, w2 ⸩, .word 0x1ac20820),
  (⸨instr| madd x0, x1, x2, x3 ⸩, .word 0x9b020c20),
  (⸨instr| msub w0, w1, w2, w3 ⸩, .word 0x1b028c20),
  (⸨instr| mul x0, x1, x2 ⸩, .word 0x9b027c20),
  (⸨instr| mneg w0, w1, w2 ⸩, .word 0x1b02fc20),
  (⸨instr| smulh x0, x1, x2 ⸩, .word 0x9b427c20),
  (⸨instr| umulh x29, x30, xzr ⸩, .word 0x9bdf7fdd),
  (⸨instr| smaddl x0, w1, w2, x3 ⸩, .word 0x9b220c20),
  (⸨instr| umaddl x0, w1, w2, x3 ⸩, .word 0x9ba20c20),
  (⸨instr| smsubl x0, w1, w2, x3 ⸩, .word 0x9b228c20),
  (⸨instr| umsubl x0, w1, w2, x3 ⸩, .word 0x9ba28c20),
  (⸨instr| and x0, x1, #255 ⸩, .word 0x92401c20),
  (⸨instr| and sp, x1, #15 ⸩, .word 0x92400c3f),
  (⸨instr| and x0, x1, x2, lsr #4 ⸩, .word 0x8a421020),
  (⸨instr| and w0, w1, #0xfffffffe ⸩, .word 0x121f7820),
  (⸨instr| and w0, w1, #-2 ⸩, .word 0x121f7820),
  (⸨instr| and x0, x1, #0x5555555555555555 ⸩, .word 0x9200f020),
  (⸨instr| and x0, x1, #-2 ⸩, .word 0x927ff820),
  (⸨instr| and w0, w1, #0x80000000 ⸩, .word 0x12010020),
  (⸨instr| and x0, x1, #0x8000000000000000 ⸩, .word 0x92410020),
  (⸨instr| and x0, x1, #0x7fffffffffffffff ⸩, .word 0x9240f820),
  (⸨instr| and w0, w1, #0x7fffffff ⸩, .word 0x12007820),
  (⸨instr| and x0, x1, #0x0f0f0f0f0f0f0f0f ⸩, .word 0x9200cc20),
  (⸨instr| and x0, x1, #0xff00ff00ff00ff00 ⸩, .word 0x92089c20),
  (⸨instr| and w0, w1, #0x3c3c3c3c ⸩, .word 0x1206cc20),
  (⸨instr| ands w5, w6, #255 ⸩, .word 0x72001cc5),
  (⸨instr| ands x0, x1, x2 ⸩, .word 0xea020020),
  (⸨instr| tst x1, #255 ⸩, .word 0xf2401c3f),
  (⸨instr| tst x1, x2 ⸩, .word 0xea02003f),
  (⸨instr| orr w2, w3, #255 ⸩, .word 0x32001c62),
  (⸨instr| orr x0, x1, x2, ror #4 ⸩, .word 0xaac21020),
  (⸨instr| orr w0, w1, w2, ror #31 ⸩, .word 0x2ac27c20),
  (⸨instr| orr x0, xzr, #0xaaaaaaaaaaaaaaaa ⸩, .word 0xb201f3e0),
  (⸨instr| orn x0, x1, x2 ⸩, .word 0xaa220020),
  (⸨instr| eor sp, x4, #255 ⸩, .word 0xd2401c9f),
  (⸨instr| eor x0, x1, x2 ⸩, .word 0xca020020),
  (⸨instr| eor w0, w1, #1 ⸩, .word 0x52000020),
  (⸨instr| eon x0, x1, x2 ⸩, .word 0xca220020),
  (⸨instr| bic x0, x1, x2 ⸩, .word 0x8a220020),
  (⸨instr| bic w0, w1, w2, asr #3 ⸩, .word 0x0aa20c20),
  (⸨instr| bics x0, x1, x2 ⸩, .word 0xea220020),
  (⸨instr| mov x0, x1 ⸩, .word 0xaa0103e0),
  (⸨instr| mov sp, x0 ⸩, .word 0x9100001f),
  (⸨instr| mvn x2, x3 ⸩, .word 0xaa2303e2),
  (⸨instr| bfm w0, w1, #4, #11 ⸩, .word 0x33042c20),
  (⸨instr| bfm x0, x1, #63, #0 ⸩, .word 0xb37f0020),
  (⸨instr| sbfm x0, x1, #0, #15 ⸩, .word 0x93403c20),
  (⸨instr| ubfm w0, w1, #31, #31 ⸩, .word 0x531f7c20),
  (⸨instr| ubfm x0, x1, #63, #63 ⸩, .word 0xd37ffc20),
  (⸨instr| ubfx w0, w1, #4, #8 ⸩, .word 0x53042c20),
  (⸨instr| sbfx x0, x1, #0, #16 ⸩, .word 0x93403c20),
  (⸨instr| bfi w0, w1, #8, #8 ⸩, .word 0x33181c20),
  (⸨instr| sxtw x0, w1 ⸩, .word 0x93407c20),
  (⸨instr| clz w0, w1 ⸩, .word 0x5ac01020),
  (⸨instr| clz x0, x1 ⸩, .word 0xdac01020),
  (⸨instr| cls x0, x1 ⸩, .word 0xdac01420),
  (⸨instr| cls w0, w1 ⸩, .word 0x5ac01420),
  (⸨instr| rbit w0, w1 ⸩, .word 0x5ac00020),
  (⸨instr| rbit x0, x1 ⸩, .word 0xdac00020),
  (⸨instr| rev x0, x1 ⸩, .word 0xdac00c20),
  (⸨instr| rev w0, w1 ⸩, .word 0x5ac00820),
  (⸨instr| rev16 w0, w1 ⸩, .word 0x5ac00420),
  (⸨instr| rev16 x0, x1 ⸩, .word 0xdac00420),
  (⸨instr| rev32 x0, x1 ⸩, .word 0xdac00820),
  (⸨instr| extr w0, w1, w2, #8 ⸩, .word 0x13822020),
  (⸨instr| extr x0, x1, x2, #63 ⸩, .word 0x93c2fc20),
  (⸨instr| lsl x0, x1, #4 ⸩, .word 0xd37cec20),
  (⸨instr| ror w0, w1, #4 ⸩, .word 0x13811020),
  (⸨instr| movz x0, #1234, lsl #16 ⸩, .word 0xd2a09a40),
  (⸨instr| movz w0, #65535, lsl #16 ⸩, .word 0x52bfffe0),
  (⸨instr| movz x0, #0, lsl #0 ⸩, .word 0xd2800000),
  (⸨instr| movk w1, #5678, lsl #0 ⸩, .word 0x7282c5c1),
  (⸨instr| movk x1, #1, lsl #32 ⸩, .word 0xf2c00021),
  (⸨instr| movn x2, #65535, lsl #48 ⸩, .word 0x92ffffe2),
  (⸨instr| movn w2, #0, lsl #0 ⸩, .word 0x12800002),
  (⸨instr| lslv w0, w1, w2 ⸩, .word 0x1ac22020),
  (⸨instr| lsrv x0, x1, x2 ⸩, .word 0x9ac22420),
  (⸨instr| asrv x0, x1, x2 ⸩, .word 0x9ac22820),
  (⸨instr| rorv x0, x1, x2 ⸩, .word 0x9ac22c20),
  (⸨instr| rorv w0, w1, w2 ⸩, .word 0x1ac22c20),
  (⸨instr| csel x0, x1, x2, eq ⸩, .word 0x9a820020),
  (⸨instr| csel w0, w1, w2, al ⸩, .word 0x1a82e020),
  (⸨instr| csel w0, w1, w2, nv ⸩, .word 0x1a82f020),
  (⸨instr| csinc x0, x1, x2, cs ⸩, .word 0x9a822420),
  (⸨instr| csinv x0, x1, x2, mi ⸩, .word 0xda824020),
  (⸨instr| csneg w0, w1, w2, le ⸩, .word 0x5a82d420),
  (⸨instr| csneg x0, x1, x2, hi ⸩, .word 0xda828420),
  (⸨instr| cset x0, eq ⸩, .word 0x9a9f17e0),
  (⸨instr| csetm w0, ne ⸩, .word 0x5a9f03e0),
  (⸨instr| ccmp x0, x1, #4, eq ⸩, .word 0xfa410004),
  (⸨instr| ccmp x0, #10, #2, ne ⸩, .word 0xfa4a1802),
  (⸨instr| ccmp x1, #31, #15, gt ⸩, .word 0xfa5fc82f),
  (⸨instr| ccmn w0, w1, #0, hs ⸩, .word 0x3a412000),
  (⸨instr| ccmn w0, #1, #0, lo ⸩, .word 0x3a413800),
  (⸨instr| ccmn w0, #0, #15, al ⸩, .word 0x3a40e80f),
  (⸨instr| adr x0, #4096 ⸩, .word 0x10008000),
  (⸨instr| adr x0, #0 ⸩, .word 0x10000000),
  (⸨instr| adr x0, #-1048576 ⸩, .word 0x10800000),
  (⸨instr| adr x0, #1048575 ⸩, .word 0x707fffe0),
  (⸨instr| adr x0, main ⸩, .fix 0x10000000 .adrPrelLo21 "main" 0),
  (⸨instr| adrp x0, main ⸩, .fix 0x90000000 .adrPrelPgHi21 "main" 0),
  (⸨instr| adrp x0, :pg_hi21:main ⸩, .fix 0x90000000 .adrPrelPgHi21 "main" 0),
  (⸨instr| adrp x3, :got:main ⸩, .fix 0x90000003 .adrGotPage "main" 0),
  (⸨instr| b main ⸩, .fix 0x14000000 .jump26 "main" 0),
  (⸨instr| b #16 ⸩, .word 0x14000004),
  (⸨instr| b #-134217728 ⸩, .word 0x16000000),
  (⸨instr| b #134217724 ⸩, .word 0x15ffffff),
  (⸨instr| b.eq loop ⸩, .fix 0x54000000 .condbr19 "loop" 0),
  (⸨instr| b.nv exit ⸩, .fix 0x5400000f .condbr19 "exit" 0),
  (⸨instr| b.al #8 ⸩, .word 0x5400004e),
  (⸨instr| b.ne #-1048576 ⸩, .word 0x54800001),
  (⸨instr| b.lt #1048572 ⸩, .word 0x547fffeb),
  (⸨instr| bl foo ⸩, .fix 0x94000000 .call26 "foo" 0),
  (⸨instr| bl #-4 ⸩, .word 0x97ffffff),
  (⸨instr| blr x16 ⸩, .word 0xd63f0200),
  (⸨instr| br x30 ⸩, .word 0xd61f03c0),
  (⸨instr| ret ⸩, .word 0xd65f03c0),
  (⸨instr| ret x19 ⸩, .word 0xd65f0260),
  (⸨instr| ret xzr ⸩, .word 0xd65f03e0),
  (⸨instr| retaa ⸩, .word 0xd65f0bff),
  (⸨instr| retab ⸩, .word 0xd65f0fff),
  (⸨instr| cbz x0, target ⸩, .fix 0xb4000000 .condbr19 "target" 0),
  (⸨instr| cbnz w1, loop ⸩, .fix 0x35000001 .condbr19 "loop" 0),
  (⸨instr| cbz w5, #1048572 ⸩, .word 0x347fffe5),
  (⸨instr| cbnz x5, #-1048576 ⸩, .word 0xb5800005),
  (⸨instr| tbz x2, #5, label ⸩, .fix 0x36280002 .tstbr14 "label" 0),
  (⸨instr| tbnz w3, #31, exit ⸩, .fix 0x37f80003 .tstbr14 "exit" 0),
  (⸨instr| tbz x3, #63, #32764 ⸩, .word 0xb6fbffe3),
  (⸨instr| tbnz w3, #0, #-32768 ⸩, .word 0x37040003),
  (⸨instr| tbz x0, #3, #8 ⸩, .word 0x36180040),
  (⸨instr| bti c ⸩, .word 0xd503245f),
  (⸨instr| bti j ⸩, .word 0xd503249f),
  (⸨instr| bti jc ⸩, .word 0xd50324df),
  (⸨instr| paciasp ⸩, .word 0xd503233f),
  (⸨instr| pacibsp ⸩, .word 0xd503237f),
  (⸨instr| autiasp ⸩, .word 0xd50323bf),
  (⸨instr| autibsp ⸩, .word 0xd50323ff),
  (⸨instr| mrs x0, tpidr_el0 ⸩, .word 0xd53bd040),
  (⸨instr| mrs xzr, tpidr_el0 ⸩, .word 0xd53bd05f),
  (⸨instr| nop ⸩, .word 0xd503201f),
  (⸨instr| brk #0 ⸩, .word 0xd4200000),
  (⸨instr| brk #1000 ⸩, .word 0xd4207d00),
  (⸨instr| brk #65535 ⸩, .word 0xd43fffe0),
  (⸨instr| udf #0 ⸩, .word 0x00000000),
  (⸨instr| udf #65535 ⸩, .word 0x0000ffff),
  (⸨instr| prfm pldl1keep, [sp] ⸩, .word 0xf98003e0),
  (⸨instr| prfm pldl2strm, [x1, #64] ⸩, .word 0xf9802023),
  (⸨instr| prfm plil3keep, [x0, :lo12:sym] ⸩, .fix 0xf980000c .ldst64AbsLo12Nc "sym" 0),
  (⸨instr| prfm pstl1keep, [x0, x2, lsl #3] ⸩, .word 0xf8a27810),
  (⸨instr| prfm pstl2strm, [x0, x2, sxtx #0] ⸩, .word 0xf8a2e813),
  (⸨instr| prfm pldl3strm, [x0, w2, uxtw #3] ⸩, .word 0xf8a25805),
  (⸨instr| prfm plil1strm, [x0, w2, sxtw #3] ⸩, .word 0xf8a2d809),
  (⸨instr| prfm pstl3strm, [x0, #32760] ⸩, .word 0xf9bffc15),
  (⸨instr| prfm pldl3keep, [x0] ⸩, .word 0xf9800004),
  (⸨instr| prfm plil2keep, [x0] ⸩, .word 0xf980000a),
  (⸨instr| prfm pstl3keep, [x0] ⸩, .word 0xf9800014),
  (⸨instr| ldr x0, [sp] ⸩, .word 0xf94003e0),
  (⸨instr| ldr w1, [x2, #12] ⸩, .word 0xb9400c41),
  (⸨instr| ldr x3, [sp, #-16]! ⸩, .word 0xf85f0fe3),
  (⸨instr| ldr x4, [x5], #8 ⸩, .word 0xf84084a4),
  (⸨instr| ldr x0, [x1, x2, lsl #3] ⸩, .word 0xf8627820),
  (⸨instr| ldr x0, [x1, x2, sxtx #0] ⸩, .word 0xf862e820),
  (⸨instr| ldr w0, [x1, w2, uxtw #2] ⸩, .word 0xb8625820),
  (⸨instr| ldr x0, [x1, w2, sxtw #3] ⸩, .word 0xf862d820),
  (⸨instr| ldr x0, [x1, w2, uxtw #0] ⸩, .word 0xf8624820),
  (⸨instr| ldr x0, [x1, :lo12:sym] ⸩, .fix 0xf9400020 .ldst64AbsLo12Nc "sym" 0),
  (⸨instr| ldr x1, [x0, :got_lo12:sym] ⸩, .fix 0xf9400001 .ld64GotLo12Nc "sym" 0),
  (⸨instr| ldr w0, [x1, :lo12:sym] ⸩, .fix 0xb9400020 .ldst32AbsLo12Nc "sym" 0),
  (⸨instr| ldr x0, [x1, #32760] ⸩, .word 0xf97ffc20),
  (⸨instr| ldr w0, [x1, #16380] ⸩, .word 0xb97ffc20),
  (⸨instr| ldr x0, [x1, #-256]! ⸩, .word 0xf8500c20),
  (⸨instr| ldr x0, [x1], #255 ⸩, .word 0xf84ff420),
  (⸨instr| ldr xzr, [x1], #8 ⸩, .word 0xf840843f),
  (⸨instr| str x0, [sp, #16] ⸩, .word 0xf9000be0),
  (⸨instr| str w1, [x2, #-8]! ⸩, .word 0xb81f8c41),
  (⸨instr| str x3, [x4], #16 ⸩, .word 0xf8010483),
  (⸨instr| str xzr, [sp, #-16]! ⸩, .word 0xf81f0fff),
  (⸨instr| str x0, [x1, :lo12:sym] ⸩, .fix 0xf9000020 .ldst64AbsLo12Nc "sym" 0),
  (⸨instr| str x0, [x1, x2, sxtx #3] ⸩, .word 0xf822f820),
  (⸨instr| str w0, [x1, w2, sxtw] ⸩, .word 0xb822c820),
  (⸨instr| ldur x0, [x1, #-8] ⸩, .word 0xf85f8020),
  (⸨instr| ldur x0, [x1, #-256] ⸩, .word 0xf8500020),
  (⸨instr| ldur w0, [x1, #255] ⸩, .word 0xb84ff020),
  (⸨instr| ldur x0, [x1] ⸩, .word 0xf8400020),
  (⸨instr| stur w2, [x3, #13] ⸩, .word 0xb800d062),
  (⸨instr| stur x2, [sp, #-1] ⸩, .word 0xf81ff3e2),
  (⸨instr| ldp x0, x1, [sp, #16] ⸩, .word 0xa94107e0),
  (⸨instr| ldp w2, w3, [x4, #-16]! ⸩, .word 0x29fe0c82),
  (⸨instr| stp x5, x6, [sp], #32 ⸩, .word 0xa8821be5),
  (⸨instr| stp x29, x30, [sp, #-16]! ⸩, .word 0xa9bf7bfd),
  (⸨instr| ldp x29, x30, [sp], #16 ⸩, .word 0xa8c17bfd),
  (⸨instr| ldp x0, x1, [sp, #504] ⸩, .word 0xa95f87e0),
  (⸨instr| ldp x0, x1, [sp, #-512] ⸩, .word 0xa96007e0),
  (⸨instr| ldp w0, w1, [sp, #252] ⸩, .word 0x295f87e0),
  (⸨instr| stp w0, w1, [sp, #-256] ⸩, .word 0x292007e0),
  (⸨instr| stp x0, x0, [sp, #8] ⸩, .word 0xa90083e0),
  (⸨instr| ldp x0, x1, [x0, #16] ⸩, .word 0xa9410400),
  (⸨instr| ldrb w0, [x1, #5] ⸩, .word 0x39401420),
  (⸨instr| ldrb w0, [x1, #4095] ⸩, .word 0x397ffc20),
  (⸨instr| ldrb w0, [x1, :lo12:sym] ⸩, .fix 0x39400020 .ldst8AbsLo12Nc "sym" 0),
  (⸨instr| ldrb w0, [x1, x2] ⸩, .word 0x38627820),
  (⸨instr| ldrb w0, [x1, w2, uxtw #0] ⸩, .word 0x38625820),
  (⸨instr| ldrb w0, [x1, x2, sxtx #0] ⸩, .word 0x3862f820),
  (⸨instr| ldrb w0, [x1, #-1]! ⸩, .word 0x385ffc20),
  (⸨instr| ldurb w0, [x1, #-5] ⸩, .word 0x385fb020),
  (⸨instr| strb w0, [x1, #10] ⸩, .word 0x39002820),
  (⸨instr| strb w0, [x1, w2, sxtw #0] ⸩, .word 0x3822d820),
  (⸨instr| strb w0, [x1], #1 ⸩, .word 0x38001420),
  (⸨instr| sturb w0, [x1, #-10] ⸩, .word 0x381f6020),
  (⸨instr| ldrsb w0, [x1, #5] ⸩, .word 0x39c01420),
  (⸨instr| ldrsb x0, [x1, #5] ⸩, .word 0x39801420),
  (⸨instr| ldrsb x0, [x1, :lo12:sym] ⸩, .fix 0x39800020 .ldst8AbsLo12Nc "sym" 0),
  (⸨instr| ldrsb w0, [x1, x2] ⸩, .word 0x38e27820),
  (⸨instr| ldrsb x0, [x1], #-2 ⸩, .word 0x389fe420),
  (⸨instr| ldursb x0, [x1, #-5] ⸩, .word 0x389fb020),
  (⸨instr| ldursb w0, [x1, #-5] ⸩, .word 0x38dfb020),
  (⸨instr| ldrh w0, [x1, #6] ⸩, .word 0x79400c20),
  (⸨instr| ldrh w0, [x1, #8190] ⸩, .word 0x797ffc20),
  (⸨instr| ldrh w0, [x1, :lo12:sym] ⸩, .fix 0x79400020 .ldst16AbsLo12Nc "sym" 0),
  (⸨instr| ldrh w0, [x1, x2, lsl #1] ⸩, .word 0x78627820),
  (⸨instr| ldrh w0, [x1, x2] ⸩, .word 0x78626820),
  (⸨instr| ldrh w0, [x1, w2, sxtw #1] ⸩, .word 0x7862d820),
  (⸨instr| ldurh w0, [x1, #-6] ⸩, .word 0x785fa020),
  (⸨instr| strh w0, [x1, #8] ⸩, .word 0x79001020),
  (⸨instr| strh w0, [x1, #-2]! ⸩, .word 0x781fec20),
  (⸨instr| strh w0, [x1, :lo12:sym] ⸩, .fix 0x79000020 .ldst16AbsLo12Nc "sym" 0),
  (⸨instr| sturh w0, [x1, #-8] ⸩, .word 0x781f8020),
  (⸨instr| ldrsh w0, [x1, #6] ⸩, .word 0x79c00c20),
  (⸨instr| ldrsh x0, [x1, #6] ⸩, .word 0x79800c20),
  (⸨instr| ldrsh x0, [x1], #-2 ⸩, .word 0x789fe420),
  (⸨instr| ldrsh w0, [x1, :lo12:sym] ⸩, .fix 0x79c00020 .ldst16AbsLo12Nc "sym" 0),
  (⸨instr| ldrsh x0, [x1, x2, lsl #1] ⸩, .word 0x78a27820),
  (⸨instr| ldursh x0, [x1, #-6] ⸩, .word 0x789fa020),
  (⸨instr| ldursh w0, [x1, #255] ⸩, .word 0x78cff020),
  (⸨instr| ldrsw x0, [x1, #8] ⸩, .word 0xb9800820),
  (⸨instr| ldrsw x0, [x1, #16380] ⸩, .word 0xb9bffc20),
  (⸨instr| ldrsw x0, [x1, x2] ⸩, .word 0xb8a26820),
  (⸨instr| ldrsw x0, [x1, x2, lsl #2] ⸩, .word 0xb8a27820),
  (⸨instr| ldrsw x0, [x1, w2, uxtw #2] ⸩, .word 0xb8a25820),
  (⸨instr| ldrsw x0, [x1, :lo12:sym] ⸩, .fix 0xb9800020 .ldst32AbsLo12Nc "sym" 0),
  (⸨instr| ldrsw x0, [x1, #4]! ⸩, .word 0xb8804c20),
  (⸨instr| ldursw x0, [x1, #-8] ⸩, .word 0xb89f8020),
  (⸨instr| ldpsw x0, x1, [sp, #8] ⸩, .word 0x694107e0),
  (⸨instr| ldpsw x0, x1, [x2, #8]! ⸩, .word 0x69c10440),
  (⸨instr| ldpsw x0, x1, [x2], #-256 ⸩, .word 0x68e00440),
  (⸨instr| ldpsw x0, x1, [x2, #252] ⸩, .word 0x695f8440)
]

/-- info: [] -/
#guard_msgs in
#eval failing known

#guard known.length = 286

/-! ## The ordered, exclusive and atomic accesses and the barriers

Milestone 20's forms (step 20.5), with GNU `as` 2.46's words for Kraken's printed form
(`--fatal-warnings`; `ldapr` after `.arch_extension rcpc`, the FEAT_LSE forms after
`.arch_extension lse`): every `dmb` option and `clrex`; every load-acquire, load-acquire RCpc,
store-release and exclusive at every size, at bases `x1`, `sp` and `x30`, with the zero register
transferred, as the status register and as `ldxp`'s first destination (atomicsabi64's 128-bit
store), and a status register equal to the base when the base is `sp`; every atomic memory
operation, `cas` and `casp` at every ordering and size; the `x30`, `xzr` pair of `casp`; and the
LSE operand overlaps the Arm ARM permits (`Rs = Rt`, `Rt = Rn`, a `casp` base inside a pair). -/

def atomicKnown : List (Instr × Expect) := [
  (⸨instr| dmb oshld ⸩, .word 0xd50331bf),
  (⸨instr| dmb oshst ⸩, .word 0xd50332bf),
  (⸨instr| dmb osh ⸩, .word 0xd50333bf),
  (⸨instr| dmb nshld ⸩, .word 0xd50335bf),
  (⸨instr| dmb nshst ⸩, .word 0xd50336bf),
  (⸨instr| dmb nsh ⸩, .word 0xd50337bf),
  (⸨instr| dmb ishld ⸩, .word 0xd50339bf),
  (⸨instr| dmb ishst ⸩, .word 0xd5033abf),
  (⸨instr| dmb ish ⸩, .word 0xd5033bbf),
  (⸨instr| dmb ld ⸩, .word 0xd5033dbf),
  (⸨instr| dmb st ⸩, .word 0xd5033ebf),
  (⸨instr| dmb sy ⸩, .word 0xd5033fbf),
  (⸨instr| clrex ⸩, .word 0xd5033f5f),
  (⸨instr| ldarb w0, [x1] ⸩, .word 0x08dffc20),
  (⸨instr| ldarb w30, [sp] ⸩, .word 0x08dffffe),
  (⸨instr| ldarb wzr, [x30] ⸩, .word 0x08dfffdf),
  (⸨instr| ldarh w0, [x1] ⸩, .word 0x48dffc20),
  (⸨instr| ldarh w30, [sp] ⸩, .word 0x48dffffe),
  (⸨instr| ldarh wzr, [x30] ⸩, .word 0x48dfffdf),
  (⸨instr| ldar w0, [x1] ⸩, .word 0x88dffc20),
  (⸨instr| ldar w30, [sp] ⸩, .word 0x88dffffe),
  (⸨instr| ldar wzr, [x30] ⸩, .word 0x88dfffdf),
  (⸨instr| ldar x0, [x1] ⸩, .word 0xc8dffc20),
  (⸨instr| ldar x30, [sp] ⸩, .word 0xc8dffffe),
  (⸨instr| ldar xzr, [x17] ⸩, .word 0xc8dffe3f),
  (⸨instr| stlrb w0, [x1] ⸩, .word 0x089ffc20),
  (⸨instr| stlrb w30, [sp] ⸩, .word 0x089ffffe),
  (⸨instr| stlrb wzr, [x30] ⸩, .word 0x089fffdf),
  (⸨instr| stlrh w0, [x1] ⸩, .word 0x489ffc20),
  (⸨instr| stlrh w30, [sp] ⸩, .word 0x489ffffe),
  (⸨instr| stlrh wzr, [x30] ⸩, .word 0x489fffdf),
  (⸨instr| stlr w0, [x1] ⸩, .word 0x889ffc20),
  (⸨instr| stlr w30, [sp] ⸩, .word 0x889ffffe),
  (⸨instr| stlr wzr, [x30] ⸩, .word 0x889fffdf),
  (⸨instr| stlr x0, [x1] ⸩, .word 0xc89ffc20),
  (⸨instr| stlr x30, [sp] ⸩, .word 0xc89ffffe),
  (⸨instr| stlr xzr, [x17] ⸩, .word 0xc89ffe3f),
  (⸨instr| ldaprb w0, [x1] ⸩, .word 0x38bfc020),
  (⸨instr| ldaprb w30, [sp] ⸩, .word 0x38bfc3fe),
  (⸨instr| ldaprb wzr, [x30] ⸩, .word 0x38bfc3df),
  (⸨instr| ldaprh w0, [x1] ⸩, .word 0x78bfc020),
  (⸨instr| ldaprh w30, [sp] ⸩, .word 0x78bfc3fe),
  (⸨instr| ldaprh wzr, [x30] ⸩, .word 0x78bfc3df),
  (⸨instr| ldapr w0, [x1] ⸩, .word 0xb8bfc020),
  (⸨instr| ldapr w30, [sp] ⸩, .word 0xb8bfc3fe),
  (⸨instr| ldapr wzr, [x30] ⸩, .word 0xb8bfc3df),
  (⸨instr| ldapr x0, [x1] ⸩, .word 0xf8bfc020),
  (⸨instr| ldapr x30, [sp] ⸩, .word 0xf8bfc3fe),
  (⸨instr| ldapr xzr, [x17] ⸩, .word 0xf8bfc23f),
  (⸨instr| ldxrb w0, [x1] ⸩, .word 0x085f7c20),
  (⸨instr| ldxrb w30, [sp] ⸩, .word 0x085f7ffe),
  (⸨instr| ldxrb wzr, [x30] ⸩, .word 0x085f7fdf),
  (⸨instr| ldxrh w0, [x1] ⸩, .word 0x485f7c20),
  (⸨instr| ldxrh w30, [sp] ⸩, .word 0x485f7ffe),
  (⸨instr| ldxrh wzr, [x30] ⸩, .word 0x485f7fdf),
  (⸨instr| ldxr w0, [x1] ⸩, .word 0x885f7c20),
  (⸨instr| ldxr w30, [sp] ⸩, .word 0x885f7ffe),
  (⸨instr| ldxr wzr, [x30] ⸩, .word 0x885f7fdf),
  (⸨instr| ldxr x0, [x1] ⸩, .word 0xc85f7c20),
  (⸨instr| ldxr x30, [sp] ⸩, .word 0xc85f7ffe),
  (⸨instr| ldxr xzr, [x17] ⸩, .word 0xc85f7e3f),
  (⸨instr| ldaxrb w0, [x1] ⸩, .word 0x085ffc20),
  (⸨instr| ldaxrb w30, [sp] ⸩, .word 0x085ffffe),
  (⸨instr| ldaxrb wzr, [x30] ⸩, .word 0x085fffdf),
  (⸨instr| ldaxrh w0, [x1] ⸩, .word 0x485ffc20),
  (⸨instr| ldaxrh w30, [sp] ⸩, .word 0x485ffffe),
  (⸨instr| ldaxrh wzr, [x30] ⸩, .word 0x485fffdf),
  (⸨instr| ldaxr w0, [x1] ⸩, .word 0x885ffc20),
  (⸨instr| ldaxr w30, [sp] ⸩, .word 0x885ffffe),
  (⸨instr| ldaxr wzr, [x30] ⸩, .word 0x885fffdf),
  (⸨instr| ldaxr x0, [x1] ⸩, .word 0xc85ffc20),
  (⸨instr| ldaxr x30, [sp] ⸩, .word 0xc85ffffe),
  (⸨instr| ldaxr xzr, [x17] ⸩, .word 0xc85ffe3f),
  (⸨instr| stxrb w0, w1, [x2] ⸩, .word 0x08007c41),
  (⸨instr| stxrb w30, wzr, [sp] ⸩, .word 0x081e7fff),
  (⸨instr| stxrb wzr, w3, [x30] ⸩, .word 0x081f7fc3),
  (⸨instr| stxrb w2, w1, [sp] ⸩, .word 0x08027fe1),
  (⸨instr| stxrh w0, w1, [x2] ⸩, .word 0x48007c41),
  (⸨instr| stxrh w30, wzr, [sp] ⸩, .word 0x481e7fff),
  (⸨instr| stxrh wzr, w3, [x30] ⸩, .word 0x481f7fc3),
  (⸨instr| stxrh w2, w1, [sp] ⸩, .word 0x48027fe1),
  (⸨instr| stxr w0, w1, [x2] ⸩, .word 0x88007c41),
  (⸨instr| stxr w30, wzr, [sp] ⸩, .word 0x881e7fff),
  (⸨instr| stxr wzr, w3, [x30] ⸩, .word 0x881f7fc3),
  (⸨instr| stxr w2, w1, [sp] ⸩, .word 0x88027fe1),
  (⸨instr| stxr w0, x1, [x2] ⸩, .word 0xc8007c41),
  (⸨instr| stxr w30, xzr, [sp] ⸩, .word 0xc81e7fff),
  (⸨instr| stxr wzr, x3, [x30] ⸩, .word 0xc81f7fc3),
  (⸨instr| stxr w4, x5, [sp] ⸩, .word 0xc8047fe5),
  (⸨instr| stlxrb w0, w1, [x2] ⸩, .word 0x0800fc41),
  (⸨instr| stlxrb w30, wzr, [sp] ⸩, .word 0x081effff),
  (⸨instr| stlxrb wzr, w3, [x30] ⸩, .word 0x081fffc3),
  (⸨instr| stlxrb w2, w1, [sp] ⸩, .word 0x0802ffe1),
  (⸨instr| stlxrh w0, w1, [x2] ⸩, .word 0x4800fc41),
  (⸨instr| stlxrh w30, wzr, [sp] ⸩, .word 0x481effff),
  (⸨instr| stlxrh wzr, w3, [x30] ⸩, .word 0x481fffc3),
  (⸨instr| stlxrh w2, w1, [sp] ⸩, .word 0x4802ffe1),
  (⸨instr| stlxr w0, w1, [x2] ⸩, .word 0x8800fc41),
  (⸨instr| stlxr w30, wzr, [sp] ⸩, .word 0x881effff),
  (⸨instr| stlxr wzr, w3, [x30] ⸩, .word 0x881fffc3),
  (⸨instr| stlxr w2, w1, [sp] ⸩, .word 0x8802ffe1),
  (⸨instr| stlxr w0, x1, [x2] ⸩, .word 0xc800fc41),
  (⸨instr| stlxr w30, xzr, [sp] ⸩, .word 0xc81effff),
  (⸨instr| stlxr wzr, x3, [x30] ⸩, .word 0xc81fffc3),
  (⸨instr| stlxr w4, x5, [sp] ⸩, .word 0xc804ffe5),
  (⸨instr| ldxp w0, w1, [x2] ⸩, .word 0x887f0440),
  (⸨instr| ldxp w30, wzr, [sp] ⸩, .word 0x887f7ffe),
  (⸨instr| ldxp x0, x1, [x2] ⸩, .word 0xc87f0440),
  (⸨instr| ldxp xzr, x1, [x4] ⸩, .word 0xc87f049f),
  (⸨instr| ldxp x30, x29, [sp] ⸩, .word 0xc87f77fe),
  (⸨instr| ldxp x1, x0, [x1] ⸩, .word 0xc87f0021),
  (⸨instr| ldaxp w0, w1, [x2] ⸩, .word 0x887f8440),
  (⸨instr| ldaxp w30, wzr, [sp] ⸩, .word 0x887ffffe),
  (⸨instr| ldaxp x0, x1, [x2] ⸩, .word 0xc87f8440),
  (⸨instr| ldaxp xzr, x1, [x4] ⸩, .word 0xc87f849f),
  (⸨instr| ldaxp x30, x29, [sp] ⸩, .word 0xc87ff7fe),
  (⸨instr| ldaxp x1, x0, [x1] ⸩, .word 0xc87f8021),
  (⸨instr| stxp w0, w1, w2, [x3] ⸩, .word 0x88200861),
  (⸨instr| stxp wzr, w30, w29, [sp] ⸩, .word 0x883f77fe),
  (⸨instr| stxp w5, x0, x1, [x2] ⸩, .word 0xc8250440),
  (⸨instr| stxp w30, xzr, x1, [sp] ⸩, .word 0xc83e07ff),
  (⸨instr| stxp w0, x1, x2, [sp] ⸩, .word 0xc8200be1),
  (⸨instr| stlxp w0, w1, w2, [x3] ⸩, .word 0x88208861),
  (⸨instr| stlxp wzr, w30, w29, [sp] ⸩, .word 0x883ff7fe),
  (⸨instr| stlxp w5, x0, x1, [x2] ⸩, .word 0xc8258440),
  (⸨instr| stlxp w30, xzr, x1, [sp] ⸩, .word 0xc83e87ff),
  (⸨instr| stlxp w0, x1, x2, [sp] ⸩, .word 0xc8208be1)]

/-- info: [] -/
#guard_msgs in
#eval failing atomicKnown

#guard atomicKnown.length = 127

/-- The FEAT_LSE forms (`.arch_extension lse`). -/
def lseKnown : List (Instr × Expect) := [
  (⸨instr| ldaddb w0, w1, [x2] ⸩, .word 0x38200041),
  (⸨instr| ldaddh w0, w1, [x2] ⸩, .word 0x78200041),
  (⸨instr| ldadd w3, w4, [sp] ⸩, .word 0xb82303e4),
  (⸨instr| ldadd x5, x6, [x7] ⸩, .word 0xf82500e6),
  (⸨instr| ldaddab w0, w1, [x2] ⸩, .word 0x38a00041),
  (⸨instr| ldaddah w0, w1, [x2] ⸩, .word 0x78a00041),
  (⸨instr| ldadda w3, w4, [sp] ⸩, .word 0xb8a303e4),
  (⸨instr| ldadda x5, x6, [x7] ⸩, .word 0xf8a500e6),
  (⸨instr| ldaddlb w0, w1, [x2] ⸩, .word 0x38600041),
  (⸨instr| ldaddlh w0, w1, [x2] ⸩, .word 0x78600041),
  (⸨instr| ldaddl w3, w4, [sp] ⸩, .word 0xb86303e4),
  (⸨instr| ldaddl x5, x6, [x7] ⸩, .word 0xf86500e6),
  (⸨instr| ldaddalb w0, w1, [x2] ⸩, .word 0x38e00041),
  (⸨instr| ldaddalh w0, w1, [x2] ⸩, .word 0x78e00041),
  (⸨instr| ldaddal w3, w4, [sp] ⸩, .word 0xb8e303e4),
  (⸨instr| ldaddal x5, x6, [x7] ⸩, .word 0xf8e500e6),
  (⸨instr| ldclrb w0, w1, [x2] ⸩, .word 0x38201041),
  (⸨instr| ldclrh w0, w1, [x2] ⸩, .word 0x78201041),
  (⸨instr| ldclr w3, w4, [sp] ⸩, .word 0xb82313e4),
  (⸨instr| ldclr x5, x6, [x7] ⸩, .word 0xf82510e6),
  (⸨instr| ldclrab w0, w1, [x2] ⸩, .word 0x38a01041),
  (⸨instr| ldclrah w0, w1, [x2] ⸩, .word 0x78a01041),
  (⸨instr| ldclra w3, w4, [sp] ⸩, .word 0xb8a313e4),
  (⸨instr| ldclra x5, x6, [x7] ⸩, .word 0xf8a510e6),
  (⸨instr| ldclrlb w0, w1, [x2] ⸩, .word 0x38601041),
  (⸨instr| ldclrlh w0, w1, [x2] ⸩, .word 0x78601041),
  (⸨instr| ldclrl w3, w4, [sp] ⸩, .word 0xb86313e4),
  (⸨instr| ldclrl x5, x6, [x7] ⸩, .word 0xf86510e6),
  (⸨instr| ldclralb w0, w1, [x2] ⸩, .word 0x38e01041),
  (⸨instr| ldclralh w0, w1, [x2] ⸩, .word 0x78e01041),
  (⸨instr| ldclral w3, w4, [sp] ⸩, .word 0xb8e313e4),
  (⸨instr| ldclral x5, x6, [x7] ⸩, .word 0xf8e510e6),
  (⸨instr| ldeorb w0, w1, [x2] ⸩, .word 0x38202041),
  (⸨instr| ldeorh w0, w1, [x2] ⸩, .word 0x78202041),
  (⸨instr| ldeor w3, w4, [sp] ⸩, .word 0xb82323e4),
  (⸨instr| ldeor x5, x6, [x7] ⸩, .word 0xf82520e6),
  (⸨instr| ldeorab w0, w1, [x2] ⸩, .word 0x38a02041),
  (⸨instr| ldeorah w0, w1, [x2] ⸩, .word 0x78a02041),
  (⸨instr| ldeora w3, w4, [sp] ⸩, .word 0xb8a323e4),
  (⸨instr| ldeora x5, x6, [x7] ⸩, .word 0xf8a520e6),
  (⸨instr| ldeorlb w0, w1, [x2] ⸩, .word 0x38602041),
  (⸨instr| ldeorlh w0, w1, [x2] ⸩, .word 0x78602041),
  (⸨instr| ldeorl w3, w4, [sp] ⸩, .word 0xb86323e4),
  (⸨instr| ldeorl x5, x6, [x7] ⸩, .word 0xf86520e6),
  (⸨instr| ldeoralb w0, w1, [x2] ⸩, .word 0x38e02041),
  (⸨instr| ldeoralh w0, w1, [x2] ⸩, .word 0x78e02041),
  (⸨instr| ldeoral w3, w4, [sp] ⸩, .word 0xb8e323e4),
  (⸨instr| ldeoral x5, x6, [x7] ⸩, .word 0xf8e520e6),
  (⸨instr| ldsetb w0, w1, [x2] ⸩, .word 0x38203041),
  (⸨instr| ldseth w0, w1, [x2] ⸩, .word 0x78203041),
  (⸨instr| ldset w3, w4, [sp] ⸩, .word 0xb82333e4),
  (⸨instr| ldset x5, x6, [x7] ⸩, .word 0xf82530e6),
  (⸨instr| ldsetab w0, w1, [x2] ⸩, .word 0x38a03041),
  (⸨instr| ldsetah w0, w1, [x2] ⸩, .word 0x78a03041),
  (⸨instr| ldseta w3, w4, [sp] ⸩, .word 0xb8a333e4),
  (⸨instr| ldseta x5, x6, [x7] ⸩, .word 0xf8a530e6),
  (⸨instr| ldsetlb w0, w1, [x2] ⸩, .word 0x38603041),
  (⸨instr| ldsetlh w0, w1, [x2] ⸩, .word 0x78603041),
  (⸨instr| ldsetl w3, w4, [sp] ⸩, .word 0xb86333e4),
  (⸨instr| ldsetl x5, x6, [x7] ⸩, .word 0xf86530e6),
  (⸨instr| ldsetalb w0, w1, [x2] ⸩, .word 0x38e03041),
  (⸨instr| ldsetalh w0, w1, [x2] ⸩, .word 0x78e03041),
  (⸨instr| ldsetal w3, w4, [sp] ⸩, .word 0xb8e333e4),
  (⸨instr| ldsetal x5, x6, [x7] ⸩, .word 0xf8e530e6),
  (⸨instr| swpb w0, w1, [x2] ⸩, .word 0x38208041),
  (⸨instr| swph w0, w1, [x2] ⸩, .word 0x78208041),
  (⸨instr| swp w3, w4, [sp] ⸩, .word 0xb82383e4),
  (⸨instr| swp x5, x6, [x7] ⸩, .word 0xf82580e6),
  (⸨instr| swpab w0, w1, [x2] ⸩, .word 0x38a08041),
  (⸨instr| swpah w0, w1, [x2] ⸩, .word 0x78a08041),
  (⸨instr| swpa w3, w4, [sp] ⸩, .word 0xb8a383e4),
  (⸨instr| swpa x5, x6, [x7] ⸩, .word 0xf8a580e6),
  (⸨instr| swplb w0, w1, [x2] ⸩, .word 0x38608041),
  (⸨instr| swplh w0, w1, [x2] ⸩, .word 0x78608041),
  (⸨instr| swpl w3, w4, [sp] ⸩, .word 0xb86383e4),
  (⸨instr| swpl x5, x6, [x7] ⸩, .word 0xf86580e6),
  (⸨instr| swpalb w0, w1, [x2] ⸩, .word 0x38e08041),
  (⸨instr| swpalh w0, w1, [x2] ⸩, .word 0x78e08041),
  (⸨instr| swpal w3, w4, [sp] ⸩, .word 0xb8e383e4),
  (⸨instr| swpal x5, x6, [x7] ⸩, .word 0xf8e580e6),
  (⸨instr| casb w0, w1, [x2] ⸩, .word 0x08a07c41),
  (⸨instr| cash w0, w1, [x2] ⸩, .word 0x48a07c41),
  (⸨instr| cas w3, w4, [sp] ⸩, .word 0x88a37fe4),
  (⸨instr| cas x5, x6, [x7] ⸩, .word 0xc8a57ce6),
  (⸨instr| casp w0, w1, w2, w3, [x4] ⸩, .word 0x08207c82),
  (⸨instr| casp x0, x1, x2, x3, [sp] ⸩, .word 0x48207fe2),
  (⸨instr| casab w0, w1, [x2] ⸩, .word 0x08e07c41),
  (⸨instr| casah w0, w1, [x2] ⸩, .word 0x48e07c41),
  (⸨instr| casa w3, w4, [sp] ⸩, .word 0x88e37fe4),
  (⸨instr| casa x5, x6, [x7] ⸩, .word 0xc8e57ce6),
  (⸨instr| caspa w0, w1, w2, w3, [x4] ⸩, .word 0x08607c82),
  (⸨instr| caspa x0, x1, x2, x3, [sp] ⸩, .word 0x48607fe2),
  (⸨instr| caslb w0, w1, [x2] ⸩, .word 0x08a0fc41),
  (⸨instr| caslh w0, w1, [x2] ⸩, .word 0x48a0fc41),
  (⸨instr| casl w3, w4, [sp] ⸩, .word 0x88a3ffe4),
  (⸨instr| casl x5, x6, [x7] ⸩, .word 0xc8a5fce6),
  (⸨instr| caspl w0, w1, w2, w3, [x4] ⸩, .word 0x0820fc82),
  (⸨instr| caspl x0, x1, x2, x3, [sp] ⸩, .word 0x4820ffe2),
  (⸨instr| casalb w0, w1, [x2] ⸩, .word 0x08e0fc41),
  (⸨instr| casalh w0, w1, [x2] ⸩, .word 0x48e0fc41),
  (⸨instr| casal w3, w4, [sp] ⸩, .word 0x88e3ffe4),
  (⸨instr| casal x5, x6, [x7] ⸩, .word 0xc8e5fce6),
  (⸨instr| caspal w0, w1, w2, w3, [x4] ⸩, .word 0x0860fc82),
  (⸨instr| caspal x0, x1, x2, x3, [sp] ⸩, .word 0x4860ffe2),
  (⸨instr| ldadd wzr, wzr, [x0] ⸩, .word 0xb83f001f),
  (⸨instr| ldadd x30, xzr, [sp] ⸩, .word 0xf83e03ff),
  (⸨instr| ldset x0, x0, [x0] ⸩, .word 0xf8203000),
  (⸨instr| swpal x1, x1, [x1] ⸩, .word 0xf8e18021),
  (⸨instr| cas x0, x0, [x1] ⸩, .word 0xc8a07c20),
  (⸨instr| cas x1, x0, [x0] ⸩, .word 0xc8a17c00),
  (⸨instr| casp x30, xzr, x2, x3, [x4] ⸩, .word 0x483e7c82),
  (⸨instr| casp x0, x1, x30, xzr, [x0] ⸩, .word 0x48207c1e),
  (⸨instr| caspal w28, w29, w0, w1, [x0] ⸩, .word 0x087cfc00),
  (⸨instr| casb wzr, wzr, [sp] ⸩, .word 0x08bf7fff)]

/-- info: [] -/
#guard_msgs in
#eval failing lseKnown

#guard lseKnown.length = 114

-- The two tables hold distinct instructions.
#guard ((atomicKnown ++ lseKnown).map (·.1)).eraseDups.length == 241

/-! ## Accepted beyond GNU `as`'s spellings

Constructor forms the parser can't write: symbol addends (the printed `b (sym + 8)` and so on
assemble to the same words, with the addend in the relocation), `nop` at 32 bits, and `adrp`
to a literal page displacement, which GNU `as` refuses ("bad expression"): the decoder (step
15.4) produces it, and the printer's rules (step 15.2) refuse it. Its words follow the Arm ARM
(`immlo` holds bits 13 and 12 of the displacement, `immhi` bits 32 to 14). -/

def sym (l : String) (k : Int64) : ConstExpr := .add (.label l) (.int64 k)

def accepted : List (Instr × Expect) := [
  (⟨.W64, .B (sym "sym" 8)⟩, .fix 0x14000000 .jump26 "sym" 8),
  (⟨.W64, .BL (.sub (.label "sym") (.int64 4))⟩, .fix 0x94000000 .call26 "sym" (-4)),
  (⟨.W64, .ADRP .X0 (sym "sym" 4096)⟩, .fix 0x90000000 .adrPrelPgHi21 "sym" 4096),
  (⟨.W64, .ADRP .X0 (.pg_hi21 (sym "sym" 16))⟩, .fix 0x90000000 .adrPrelPgHi21 "sym" 16),
  (⟨.W64, .ADD_e .X0 .X0 (.imm ⟨.lo12 (sym "sym" 16), .S0⟩)⟩,
    .fix 0x91000000 .addAbsLo12Nc "sym" 16),
  (⟨.W64, .LDR .X0 (.addr ⟨.X0, .imm ⟨.lo12 (sym "sym" 16), none⟩⟩)⟩,
    .fix 0xf9400000 .ldst64AbsLo12Nc "sym" 16),
  (⟨.W32, .TBZ .W0 1 (sym "sym" 4)⟩, .fix 0x36080000 .tstbr14 "sym" 4),
  (⟨.W64, .ADR .X1 (.sub (.label "sym") (.int64 12))⟩, .fix 0x10000001 .adrPrelLo21 "sym" (-12)),
  (⟨.W32, .LDRH .W0 ⟨.X0, .imm ⟨.lo12 (sym "sym" 2), none⟩⟩⟩,
    .fix 0x79400000 .ldst16AbsLo12Nc "sym" 2),
  -- `k + sym` is `sym + k`.
  (⟨.W64, .B (.add (.int64 8) (.label "sym"))⟩, .fix 0x14000000 .jump26 "sym" 8),
  (⟨.W32, .NOP⟩, .word 0xd503201f),
  -- `tbz` of an X register below bit 32 is the W form (`b5 = 0`).
  (⟨.W64, .TBZ .X0 3 (.int64 8)⟩, .word 0x36180040),
  (⟨.W64, .ADRP .X0 (.int64 4096)⟩, .word 0xb0000000),
  (⟨.W64, .ADRP .X0 (.int64 (-4294967296))⟩, .word 0x90800000),
  (⟨.W64, .ADRP .X0 (.int64 4294963200)⟩, .word 0xf07fffe0),
  (⟨.W64, .ADRP .X3 (.int64 (-4096))⟩, .word 0xf0ffffe3)]

/-- info: [] -/
#guard_msgs in
#eval failing accepted

#guard accepted.length = 16

/-! ## TLS

The eight TLS relocation kinds (milestone 20, step 20.7), each with GNU `as` 2.46's word and
relocation for the printed form (`objdump -dr`, the same source as `known`), with the
addends of `:tprel_lo12_nc:tv+16` and `:tprel_hi12:tv+4096` as GNU `as` gives them
(`tv+0x10`, `tv+0x1000`). A 32-bit `add` takes the TLS low-12 forms too, with the same
relocation, as GNU `as` does. The eighth kind, `TLSDESC_CALL`, belongs to the `.tlsdesccall`
marker item, not to an instruction: it is checked after the list. -/

def tls : List (Instr × Expect) := [
  (⟨.W64, .ADRP .X0 (.got_entry .gottprel "tv")⟩,
    .fix 0x90000000 .tlsieAdrGottprelPage21 "tv" 0),
  (⟨.W64, .LDR .X0 (.addr ⟨.X0, .imm ⟨.got_entry_lo12 .gottprel "tv", none⟩⟩)⟩,
    .fix 0xf9400000 .tlsieLd64GottprelLo12Nc "tv" 0),
  (⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.tprel_hi12 "tv" 0, .S12⟩)⟩,
    .fix 0x91400020 .tlsleAddTprelHi12 "tv" 0),
  (⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.tprel_lo12_nc "tv" 0, .S0⟩)⟩,
    .fix 0x91000020 .tlsleAddTprelLo12Nc "tv" 0),
  (⟨.W32, .ADD_e .W0 .W1 (.imm ⟨.tprel_lo12_nc "tv" 0, .S0⟩)⟩,
    .fix 0x11000020 .tlsleAddTprelLo12Nc "tv" 0),
  (⟨.W64, .ADD_e .X2 .X3 (.imm ⟨.tprel_lo12_nc "tv" 16, .S0⟩)⟩,
    .fix 0x91000062 .tlsleAddTprelLo12Nc "tv" 16),
  (⟨.W64, .ADD_e .X2 .X3 (.imm ⟨.tprel_hi12 "tv" 4096, .S12⟩)⟩,
    .fix 0x91400062 .tlsleAddTprelHi12 "tv" 4096),
  (⟨.W64, .ADD_e .SP .SP (.imm ⟨.tprel_lo12_nc "tv" 0, .S0⟩)⟩,
    .fix 0x910003ff .tlsleAddTprelLo12Nc "tv" 0),
  (⟨.W64, .ADRP .X0 (.got_entry .tlsdesc "tv")⟩, .fix 0x90000000 .tlsdescAdrPage21 "tv" 0),
  (⟨.W64, .LDR .X1 (.addr ⟨.X0, .imm ⟨.got_entry_lo12 .tlsdesc "tv", none⟩⟩)⟩,
    .fix 0xf9400001 .tlsdescLd64Lo12 "tv" 0),
  (⟨.W64, .ADD_e .X0 .X0 (.imm ⟨.got_entry_lo12 .tlsdesc "tv", .S0⟩)⟩,
    .fix 0x91000000 .tlsdescAddLo12 "tv" 0),
  (⟨.W32, .ADD_e .W0 .W0 (.imm ⟨.got_entry_lo12 .tlsdesc "tv", .S0⟩)⟩,
    .fix 0x11000000 .tlsdescAddLo12 "tv" 0)]

/-- info: [] -/
#guard_msgs in
#eval failing tls

#guard tls.length = 12

-- `.tlsdesccall tv` then `blr x1`: the descriptor call is a plain `blr`, and the marker's
-- relocation (`tlsdescCallFixup`) sits at the marker's offset, which is the `blr`'s.
#guard expect ⟨.W64, .BLR .X1⟩ = .word 0xd63f0020
#guard tlsdescCallFixup "tv" = { offset := 0, kind := .tlsdescCall, symbol := "tv", addend := 0 }

/-! ## Refused forms -/

def x0x1 (off : AddrOff) : AddrExpr := ⟨.X1, off⟩
def at_ (b : RegOrSp .W64) (k : Int64) (ix : Option Index := none) : AddrExpr :=
  ⟨b, .imm ⟨.int64 k, ix⟩⟩
def idx (r : RegOrZrW) (t : MemExtendType) (a : MemExtendAmount) : AddrExpr :=
  ⟨.X1, .reg ⟨r, ⟨t, a⟩⟩⟩
def at_' (b : RegOrSp .W64) (e : ConstExpr) : AddrExpr := ⟨b, .imm ⟨e, none⟩⟩
def imm (k : Int64) (s : ImmShift := .S0) : ExtOrImmReg := .imm ⟨.int64 k, s⟩
def shifted {w} (r : RegOrZr w) (s : ShiftType) (a : Int64) : ShiftRegExpr w := ⟨r, a, s⟩

def refused : List (Instr × Expect) := [
  -- Arithmetic immediates: `[0, 4095]`; GNU `as` would rewrite the others (`sub`, `lsl #12`).
  (⟨.W64, .ADD_e .X0 .X1 (imm 4096)⟩, .unencodable),
  (⟨.W64, .ADD_e .X0 .X1 (imm (-1))⟩, .unencodable),
  (⟨.W64, .SUBS_e .XZR .X0 (imm (-3))⟩, .unencodable),
  (⟨.W32, .ADD_e .W0 .W1 (imm 4096 .S12)⟩, .unencodable),
  -- `:lo12:` only in `add` without `lsl #12`.
  (⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.lo12 (.label "s"), .S12⟩)⟩, .unsupported),
  (⟨.W64, .ADDS_e .X0 .X1 (.imm ⟨.lo12 (.label "s"), .S0⟩)⟩, .unsupported),
  (⟨.W64, .SUB_e .X0 .X1 (.imm ⟨.lo12 (.label "s"), .S0⟩)⟩, .unsupported),
  -- A symbol, or an operator on a constant, in a plain immediate.
  (⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.label "s", .S0⟩)⟩, .unsupported),
  (⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.lo12 (.int64 5), .S0⟩)⟩, .unsupported),
  (⟨.W64, .MOVZ .X0 (.label "s") .LSL0⟩, .unsupported),
  -- Shifted registers: no `ror` in arithmetic, amounts in `[0, width)`.
  (⟨.W64, .ADD_s .X0 .X1 (shifted .X2 .ROR 3)⟩, .unencodable),
  (⟨.W32, .ADD_s .W0 .W1 (shifted .W2 .LSL 32)⟩, .unencodable),
  (⟨.W64, .SUBS_s .X0 .X1 (shifted .X2 .ASR 64)⟩, .unencodable),
  (⟨.W64, .AND_s .X0 .X1 (shifted .X2 .LSL (-1))⟩, .unencodable),
  (⟨.W32, .ORR_s .W0 .W1 (shifted .W2 .ROR 32)⟩, .unencodable),
  -- Extended registers: W, except X with `uxtx`/`sxtx` at 64 bits.
  (⟨.W64, .ADD_e .X0 .X1 (.ext ⟨⟨.W64, .X2⟩, ⟨.UXTW, .E0⟩⟩)⟩, .unencodable),
  (⟨.W32, .ADD_e .W0 .W1 (.ext ⟨⟨.W64, .X2⟩, ⟨.UXTX, .E0⟩⟩)⟩, .unencodable),
  (⟨.W64, .ADD_e .X0 .X1 (.ext ⟨⟨.W32, .W2⟩, ⟨.UXTX, .E0⟩⟩)⟩, .unencodable),
  (⟨.W64, .SUBS_e .X0 .X1 (.ext ⟨⟨.W32, .W2⟩, ⟨.SXTX, .E2⟩⟩)⟩, .unencodable),
  -- Move wide: `[0, 65535]`.
  (⟨.W64, .MOVZ .X0 (.int64 (-1)) .LSL0⟩, .unencodable),
  (⟨.W64, .MOVK .X0 (.int64 65536) .LSL16⟩, .unencodable),
  (⟨.W32, .MOVN .W0 (.int64 (-65536)) .LSL0⟩, .unencodable),
  -- Logical immediates: bitmasks only; at 32 bits in `[-2^31, 2^32)`.
  (⟨.W64, .AND_i .X0 .X1 (.int64 0)⟩, .unencodable),
  (⟨.W64, .ORR_i .X0 .X1 (.int64 (-1))⟩, .unencodable),
  (⟨.W32, .EOR_i .W0 .W1 (.int64 0xffffffff)⟩, .unencodable),
  (⟨.W32, .ANDS_i .W0 .W1 (.int64 5)⟩, .unencodable),
  (⟨.W32, .AND_i .W0 .W1 (.int64 0x100000001)⟩, .unencodable),
  (⟨.W32, .AND_i .W0 .W1 (.int64 (-4294967295))⟩, .unencodable),
  (⟨.W32, .AND_i .W0 .W1 (.int64 (-2147483649))⟩, .unencodable),
  -- Bitfields and extract: fields below the width.
  (⟨.W64, .BFM .X0 .X1 64 0⟩, .unencodable),
  (⟨.W32, .UBFM .W0 .W1 32 0⟩, .unencodable),
  (⟨.W32, .SBFM .W0 .W1 0 32⟩, .unencodable),
  (⟨.W32, .EXTR .W0 .W1 .W2 32⟩, .unencodable),
  (⟨.W64, .EXTR .X0 .X1 .X2 64⟩, .unencodable),
  -- Test bits, conditional compares. (The exception immediates are `BitVec 16`, so `brk` and
  -- `udf` have no out-of-range form.)
  (⟨.W32, .TBZ .W0 32 (.int64 8)⟩, .unencodable),
  (⟨.W64, .TBNZ .X0 64 (.int64 8)⟩, .unencodable),
  (⟨.W64, .CCMP_imm .X1 32 0 .NE⟩, .unencodable),
  (⟨.W64, .CCMN_reg .X1 .X2 16 .NE⟩, .unencodable),
  (⟨.W32, .CCMP_imm .W1 0 16 .AL⟩, .unencodable),
  -- Literal displacements: multiples of 4 (of 4096 for `adrp`), in range.
  (⟨.W64, .B (.int64 2)⟩, .unencodable),
  (⟨.W64, .B (.int64 134217728)⟩, .unencodable),
  (⟨.W64, .BL (.int64 (-134217732))⟩, .unencodable),
  (⟨.W64, .B_cond .EQ (.int64 1048576)⟩, .unencodable),
  (⟨.W64, .CBZ .X0 (.int64 (-1048580))⟩, .unencodable),
  (⟨.W32, .CBNZ .W0 (.int64 6)⟩, .unencodable),
  (⟨.W64, .TBZ .X0 1 (.int64 32768)⟩, .unencodable),
  (⟨.W64, .TBZ .X0 1 (.int64 (-32772))⟩, .unencodable),
  (⟨.W64, .ADR .X0 (.int64 1048576)⟩, .unencodable),
  (⟨.W64, .ADR .X0 (.int64 (-1048577))⟩, .unencodable),
  (⟨.W64, .ADRP .X0 (.int64 4095)⟩, .unencodable),
  (⟨.W64, .ADRP .X0 (.int64 4294967296)⟩, .unencodable),
  -- Targets Kraken reads as absolute, or that are no single relocation.
  (⟨.W64, .B (.add (.int64 4) (.int64 4))⟩, .unsupported),
  (⟨.W64, .B (.sub (.label "a") (.label "b"))⟩, .unsupported),
  (⟨.W64, .B (.add (.label "a") (.label "a"))⟩, .unsupported),
  -- Labels are never cancelled away, in any field: each named label must stay a relocation.
  (⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.add (.int64 8) (.sub (.label "m") (.label "m")), .S0⟩)⟩,
    .unsupported),
  (⟨.W64, .MOVZ .X0 (.sub (.label "m") (.label "m")) .LSL0⟩, .unsupported),
  (⟨.W64, .AND_i .X0 .X1 (.add (.int64 1) (.sub (.label "m") (.label "m")))⟩, .unsupported),
  (⟨.W64, .LDR .X0 (.addr (at_' .X1 (.sub (.label "m") (.label "m"))))⟩, .unsupported),
  (⟨.W64, .LDUR .X0 ⟨.X1, .sub (.label "m") (.label "m")⟩⟩, .unsupported),
  (⟨.W64, .STP .X0 .X1 (at_' .SP (.sub (.label "m") (.label "m")))⟩, .unsupported),
  (⟨.W64, .B (.sub (.add (.label "a") (.label "m")) (.label "m"))⟩, .unsupported),
  (⟨.W64, .B (.sub (.add (.label "a") (.label "a")) (.label "a"))⟩, .unsupported),
  (⟨.W64, .ADRP .X0 (.pg_hi21 (.sub (.add (.label "a") (.label "m")) (.label "m")))⟩,
    .unsupported),
  (⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.lo12 (.add (.label "a") (.sub (.label "m") (.label "m"))), .S0⟩)⟩,
    .unsupported),
  (⟨.W64, .LDR .X0 (.addr ⟨.X1, .imm ⟨.lo12 (.sub (.label "a") (.sub (.label "m") (.label "m"))), none⟩⟩)⟩,
    .unsupported),
  (⟨.W64, .ADR .X0 (.sub (.int64 8) (.label "a"))⟩, .unsupported),
  (⟨.W64, .B .after_current_instruction⟩, .unsupported),
  (⟨.W64, .BL (.sub (.label "a") .before_current_instruction)⟩, .unsupported),
  (⟨.W64, .ADR .X0 (.pg_hi21 (.label "s"))⟩, .unsupported),
  (⟨.W64, .ADRP .X0 (.lo12 (.label "s"))⟩, .unsupported),
  (⟨.W64, .ADRP .X0 (.pg_hi21 (.int64 4096))⟩, .unsupported),
  -- The GOT operators outside `adrp Xd, :got:s` and a 64-bit `ldr Xt, [Xn, :got_lo12:s]`
  -- (unsigned offset), inside a page operator, and with an addend.
  (⟨.W64, .STR .X0 ⟨.X0, .imm ⟨.got_entry_lo12 .got "foo", none⟩⟩⟩, .unsupported),
  (⟨.W32, .LDR .W0 (.addr ⟨.X0, .imm ⟨.got_entry_lo12 .got "foo", none⟩⟩)⟩, .unsupported),
  (⟨.W64, .LDRSW .X0 (.addr ⟨.X0, .imm ⟨.got_entry_lo12 .got "foo", none⟩⟩)⟩, .unsupported),
  (⟨.W32, .LDRB .W0 ⟨.X0, .imm ⟨.got_entry_lo12 .got "foo", none⟩⟩⟩, .unsupported),
  (⟨.W64, .PRFM .pldl1keep ⟨.X0, .imm ⟨.got_entry_lo12 .got "foo", none⟩⟩⟩, .unsupported),
  (⟨.W64, .LDR .X0 (.addr ⟨.X0, .imm ⟨.got_entry_lo12 .got "foo", some .Pre⟩⟩)⟩, .unsupported),
  (⟨.W64, .LDP .X0 .X1 ⟨.X2, .imm ⟨.got_entry_lo12 .got "foo", none⟩⟩⟩, .unsupported),
  (⟨.W64, .ADD_e .X0 .X0 (.imm ⟨.got_entry_lo12 .got "foo", .S0⟩)⟩, .unsupported),
  (⟨.W64, .ADRP .X0 (.got_entry_lo12 .got "foo")⟩, .unsupported),
  (⟨.W64, .ADRP .X0 (.pg_hi21 (.got_entry .got "foo"))⟩, .unsupported),
  (⟨.W64, .LDR .X0 (.addr ⟨.X0, .imm ⟨.got_entry .got "foo", none⟩⟩)⟩, .unsupported),
  (⟨.W64, .ADRP .X0 (.add (.got_entry .got "foo") (.int64 8))⟩, .unsupported),
  (⟨.W64, .LDR .X0 (.addr ⟨.X0, .imm ⟨.add (.got_entry_lo12 .got "foo") (.int64 8), none⟩⟩)⟩,
    .unsupported),
  -- The TLS modifiers only where `tls` lists them: `:tprel_hi12:` with `lsl #12`, the
  -- `:tprel_lo12_nc:` and `:tlsdesc_lo12:` adds without it, never in `adds` or `sub` (GNU `as`
  -- refuses those too); `:gottprel_lo12:` and `:tlsdesc_lo12:` loads only in a 64-bit `ldr Xt`
  -- (GNU `as` also takes a `ldr Wt` or `str`, with the 64-bit relocation); the GOT-indirect and
  -- descriptor forms with a bare symbol (their relocations take no addend).
  (⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.tprel_lo12_nc "tv" 0, .S12⟩)⟩, .unsupported),
  (⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.got_entry_lo12 .tlsdesc "tv", .S12⟩)⟩, .unsupported),
  (⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.tprel_hi12 "tv" 0, .S0⟩)⟩, .unsupported),
  (⟨.W64, .ADDS_e .X0 .X1 (.imm ⟨.tprel_lo12_nc "tv" 0, .S0⟩)⟩, .unsupported),
  (⟨.W64, .SUB_e .X0 .X1 (.imm ⟨.tprel_lo12_nc "tv" 0, .S0⟩)⟩, .unsupported),
  (⟨.W64, .SUB_e .X0 .X1 (.imm ⟨.tprel_hi12 "tv" 0, .S12⟩)⟩, .unsupported),
  (⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.pg_hi21 (.label "tv"), .S12⟩)⟩, .unsupported),
  (⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.got_entry .tlsdesc "tv", .S12⟩)⟩, .unsupported),
  (⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.got_entry_lo12 .gottprel "tv", .S0⟩)⟩, .unsupported),
  (⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.add (.tprel_lo12_nc "a" 0) (.tprel_lo12_nc "b" 0), .S0⟩)⟩,
    .unsupported),
  (⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.add (.got_entry_lo12 .tlsdesc "tv") (.int64 8), .S0⟩)⟩,
    .unsupported),
  (⟨.W64, .ADRP .X0 (.pg_hi21 (.tprel_lo12_nc "tv" 0))⟩, .unsupported),
  (⟨.W64, .ADRP .X0 (.add (.got_entry .gottprel "tv") (.int64 8))⟩, .unsupported),
  (⟨.W64, .ADRP .X0 (.tprel_hi12 "tv" 0)⟩, .unsupported),
  (⟨.W64, .LDR .X0 (.addr ⟨.X0, .imm ⟨.tprel_lo12_nc "tv" 0, none⟩⟩)⟩, .unsupported),
  (⟨.W64, .LDR .X0 (.addr ⟨.X0, .imm ⟨.tprel_hi12 "tv" 0, none⟩⟩)⟩, .unsupported),
  (⟨.W32, .LDR .W0 (.addr ⟨.X0, .imm ⟨.got_entry_lo12 .gottprel "tv", none⟩⟩)⟩, .unsupported),
  (⟨.W64, .STR .X1 ⟨.X0, .imm ⟨.got_entry_lo12 .gottprel "tv", none⟩⟩⟩, .unsupported),
  (⟨.W64, .LDR .X1 (.addr ⟨.X0, .imm ⟨.got_entry_lo12 .tlsdesc "tv", some .Pre⟩⟩)⟩, .unsupported),
  (⟨.W64, .LDR .X0 (.addr ⟨.X0, .imm ⟨.add (.got_entry_lo12 .tlsdesc "tv") (.int64 8), none⟩⟩)⟩,
    .unsupported),
  -- The rest of the addend forms GNU `as` accepts (`:gottprel:tv+8` and so on): a GOT-entry
  -- operator under `+`/`-`, refused for good (`GTPREL` and `GTLSDESC` take no addend), each
  -- operator, both signs, either order.
  (⟨.W64, .LDR .X0 (.addr ⟨.X0, .imm ⟨.add (.got_entry_lo12 .gottprel "tv") (.int64 8), none⟩⟩)⟩,
    .unsupported),
  (⟨.W64, .ADRP .X0 (.add (.got_entry .tlsdesc "tv") (.int64 8))⟩, .unsupported),
  (⟨.W64, .ADRP .X0 (.sub (.got_entry .gottprel "tv") (.int64 8))⟩, .unsupported),
  (⟨.W64, .ADRP .X0 (.add (.int64 8) (.got_entry .tlsdesc "tv"))⟩, .unsupported),
  (⟨.W64, .ADD_e .X0 .X0 (.imm ⟨.sub (.got_entry_lo12 .tlsdesc "tv") (.int64 8), .S0⟩)⟩,
    .unsupported),
  -- Literal loads (decision D6).
  (⟨.W64, .LDR .X0 (.lit (.addr ⟨"label"⟩))⟩, .unsupported),
  (⟨.W64, .LDR .X0 (.lit (.pool ⟨.int64 5⟩))⟩, .unsupported),
  (⟨.W64, .LDRSW .X0 (.lit (.addr ⟨"label"⟩))⟩, .unsupported),
  -- Unsigned offsets: scaled only (decision D3; GNU `as` would assemble `ldur`/`prfum`).
  (⟨.W64, .LDR .X0 (.addr (at_ .X1 4))⟩, .unencodable),
  (⟨.W64, .LDR .X0 (.addr (at_ .X1 (-8)))⟩, .unencodable),
  (⟨.W64, .STR .X0 (at_ .X1 32768)⟩, .unencodable),
  (⟨.W32, .LDR .W0 (.addr (at_ .X1 2))⟩, .unencodable),
  (⟨.W32, .LDRH .W0 (at_ .X1 1)⟩, .unencodable),
  (⟨.W32, .LDRB .W0 (at_ .X1 4096)⟩, .unencodable),
  (⟨.W64, .LDRSW .X0 (.addr (at_ .X1 (-4)))⟩, .unencodable),
  (⟨.W64, .PRFM .pldl1keep (at_ .X0 4)⟩, .unencodable),
  -- Pre- and post-index: `[-256, 255]`; never for `prfm`; no `:lo12:`.
  (⟨.W64, .STR .X0 (at_ .X1 256 (some .Pre))⟩, .unencodable),
  (⟨.W64, .STR .X0 (at_ .X1 (-257) (some .Post))⟩, .unencodable),
  (⟨.W64, .PRFM .pldl1keep (at_ .X0 8 (some .Pre))⟩, .unencodable),
  (⟨.W64, .STR .X0 ⟨.X1, .imm ⟨.lo12 (.label "s"), some .Pre⟩⟩⟩, .unsupported),
  -- Writeback to a transferred register.
  (⟨.W64, .LDR .X0 (.addr (at_ .X0 8 (some .Pre)))⟩, .unencodable),
  (⟨.W64, .LDR .X0 (.addr (at_ .X0 8 (some .Post)))⟩, .unencodable),
  (⟨.W64, .STR .X0 (at_ .X0 8 (some .Pre))⟩, .unencodable),
  (⟨.W32, .LDRB .W1 (at_ .X1 1 (some .Post))⟩, .unencodable),
  (⟨.W32, .STRH .W1 (at_ .X1 2 (some .Pre))⟩, .unencodable),
  (⟨.W64, .LDP .X0 .X1 (at_ .X0 16 (some .Pre))⟩, .unencodable),
  (⟨.W64, .STP .X0 .X1 (at_ .X1 16 (some .Post))⟩, .unencodable),
  (⟨.W64, .LDPSW .X3 .X4 (at_ .X4 8 (some .Post))⟩, .unencodable),
  -- A pair load into one register.
  (⟨.W64, .LDP .X0 .X0 (at_ .X1 0)⟩, .unencodable),
  (⟨.W64, .LDP .XZR .XZR (at_ .X1 0)⟩, .unencodable),
  (⟨.W64, .LDPSW .X0 .X0 (at_ .X1 0)⟩, .unencodable),
  -- Pairs: `imm7` scaled, immediate offsets only, no `:lo12:`.
  (⟨.W64, .LDP .X0 .X1 (at_ .SP 4)⟩, .unencodable),
  (⟨.W64, .LDP .X0 .X1 (at_ .SP 512)⟩, .unencodable),
  (⟨.W64, .STP .X0 .X1 (at_ .SP (-520))⟩, .unencodable),
  (⟨.W32, .LDP .W0 .W1 (at_ .SP (-260))⟩, .unencodable),
  (⟨.W32, .STP .W0 .W1 (at_ .SP 256)⟩, .unencodable),
  (⟨.W64, .LDP .X0 .X1 (idx ⟨.W64, .X2⟩ .UXTX .E0)⟩, .unencodable),
  (⟨.W64, .LDP .X0 .X1 ⟨.SP, .imm ⟨.lo12 (.label "s"), none⟩⟩⟩, .unsupported),
  -- Register offsets: shift 0 or log2 of the size, index width by extend.
  (⟨.W64, .LDR .X0 (.addr (idx ⟨.W64, .X2⟩ .UXTX .E2))⟩, .unencodable),
  (⟨.W32, .LDRB .W0 (idx ⟨.W64, .X2⟩ .UXTX .E1)⟩, .unencodable),
  (⟨.W32, .LDR .W0 (.addr (idx ⟨.W64, .X2⟩ .UXTX .E3))⟩, .unencodable),
  (⟨.W32, .STRH .W0 (idx ⟨.W64, .X2⟩ .SXTX .E2)⟩, .unencodable),
  (⟨.W64, .LDR .X0 (.addr (idx ⟨.W32, .W2⟩ .UXTX .E0))⟩, .unencodable),
  (⟨.W64, .LDR .X0 (.addr (idx ⟨.W64, .X2⟩ .UXTW .E0))⟩, .unencodable),
  (⟨.W64, .PRFM .pldl1keep (idx ⟨.W64, .X2⟩ .UXTX .E1)⟩, .unencodable),
  -- Unscaled offsets: `[-256, 255]`, constants only.
  (⟨.W64, .LDUR .X0 ⟨.X1, .int64 256⟩⟩, .unencodable),
  (⟨.W32, .STURB .W0 ⟨.X1, .int64 (-257)⟩⟩, .unencodable),
  (⟨.W64, .LDUR .X0 ⟨.X1, .lo12 (.label "s")⟩⟩, .unsupported),
  -- A store-exclusive's status register: not a stored register (the zero registers included)
  -- and not the base, unless the base is `sp` (CONSTRAINED UNPREDICTABLE; GNU `as` warns).
  (⟨.W32, .STXR .W0 .W0 ⟨.X1⟩⟩, .unencodable),
  (⟨.W64, .STLXR .W0 .X0 ⟨.X1⟩⟩, .unencodable),
  (⟨.W32, .STXRB .WZR .WZR ⟨.X1⟩⟩, .unencodable),
  (⟨.W32, .STLXRH .W3 .W3 ⟨.SP⟩⟩, .unencodable),
  (⟨.W64, .STXR .W1 .X0 ⟨.X1⟩⟩, .unencodable),
  (⟨.W32, .STXRB .W1 .W0 ⟨.X1⟩⟩, .unencodable),
  (⟨.W32, .STXP .W0 .W0 .W1 ⟨.X2⟩⟩, .unencodable),
  (⟨.W32, .STXP .W1 .W0 .W1 ⟨.X2⟩⟩, .unencodable),
  (⟨.W64, .STLXP .W0 .X0 .X1 ⟨.X2⟩⟩, .unencodable),
  (⟨.W64, .STXP .W2 .X0 .X1 ⟨.X2⟩⟩, .unencodable),
  (⟨.W64, .STLXP .WZR .X0 .XZR ⟨.SP⟩⟩, .unencodable),
  -- A load-exclusive pair into one register.
  (⟨.W64, .LDXP .X0 .X0 ⟨.X1⟩⟩, .unencodable),
  (⟨.W32, .LDAXP .W0 .W0 ⟨.X1⟩⟩, .unencodable),
  (⟨.W64, .LDXP .XZR .XZR ⟨.X1⟩⟩, .unencodable),
  -- `casp`: two even-numbered pairs, each register and the next.
  (⟨.W64, .CASP .plain .X1 .X2 .X4 .X5 ⟨.X6⟩⟩, .unencodable),
  (⟨.W64, .CASP .acquire .X0 .X1 .X3 .X4 ⟨.X6⟩⟩, .unencodable),
  (⟨.W64, .CASP .release .X0 .X2 .X4 .X5 ⟨.X6⟩⟩, .unencodable),
  (⟨.W64, .CASP .plain .X0 .X1 .X4 .X6 ⟨.X6⟩⟩, .unencodable),
  (⟨.W32, .CASP .acquireRelease .W29 .W30 .W0 .W1 ⟨.X6⟩⟩, .unencodable),
  (⟨.W64, .CASP .plain .X0 .X1 .X30 .X0 ⟨.X6⟩⟩, .unencodable)]

/-- info: [] -/
#guard_msgs in
#eval failing refused

#guard refused.length = 172

-- The diagnostics name what GNU `as` would have done instead.
#guard mentions ⟨.W64, .LDR .X0 (.addr (at_ .X1 4))⟩ "ldur/stur"
#guard mentions ⟨.W64, .ADD_e .X0 .X1 (imm (-1))⟩ "sub"
#guard mentions ⟨.W64, .SUB_e .X0 .X1 (imm 4096)⟩ "lsl #12"
#guard mentions ⟨.W64, .LDR .X0 (.addr (at_ .X0 8 (some .Pre)))⟩ "writeback"
#guard mentions ⟨.W64, .LDP .X0 .X0 (at_ .X1 0)⟩ "the same register twice"
#guard mentions ⟨.W64, .ADD_e .X0 .X1 (.ext ⟨⟨.W64, .X2⟩, ⟨.UXTW, .E0⟩⟩)⟩ "32-bit register"
#guard mentions ⟨.W64, .B (.int64 134217728)⟩ "displacement 134217728 outside"
#guard mentions ⟨.W64, .STXR .W1 .X0 ⟨.X1⟩⟩ "stxr: a status register that is also"
#guard mentions ⟨.W64, .LDXP .X0 .X0 ⟨.X1⟩⟩ "ldxp: loading the same register twice"
#guard mentions ⟨.W64, .CASP .plain .X1 .X2 .X4 .X5 ⟨.X6⟩⟩ "even-numbered pairs"

/-! ## Relocations -/

def at' (l : Kraken.Label) (a : Int) : Kraken.Label → Option Int :=
  fun x => if x == l then some a else none

/-- The word `i` resolves to at `pc`, with `s` at `a`. -/
def resolved (i : Instr) (pc a : Int) : Option Nat :=
  match encode i with
  | .ok f => (f.resolve (at' "s" a) pc).toOption.map readLe
  | .error _ => none

/-- Whether `i` encodes and resolving it fails, with a message mentioning `what`. -/
def resolveFails (i : Instr) (pc a : Int) (what : String) : Bool :=
  match encode i with
  | .ok f =>
    match f.resolve (at' "s" a) pc with
    | .error e => (e.splitOn what).length > 1
    | .ok _ => false
  | .error _ => false

def s : ConstExpr := .label "s"

-- `b`/`bl`: the ends of `±2^27`, out of range, misaligned.
#guard resolved ⟨.W64, .B s⟩ 0 8 == some 0x14000002
#guard resolved ⟨.W64, .BL s⟩ 8 0 == some 0x97fffffe
#guard resolved ⟨.W64, .B s⟩ 0 (2 ^ 27 - 4) == some 0x15ffffff
#guard resolved ⟨.W64, .BL s⟩ (2 ^ 27) 0 == some 0x96000000
#guard resolveFails ⟨.W64, .B s⟩ 0 (2 ^ 27) "R_AARCH64_JUMP26 against s at offset 0: 134217728 is out of range"
#guard resolveFails ⟨.W64, .BL s⟩ 0 6 "not a multiple of 4"
-- `b.cond`, `cbz`: `±2^20`; the condition and register fields are kept.
#guard resolved ⟨.W64, .B_cond .NE s⟩ 0 (2 ^ 20 - 4) == some 0x547fffe1
#guard resolved ⟨.W64, .B_cond .NE s⟩ (2 ^ 20) 0 == some 0x54800001
#guard resolveFails ⟨.W64, .B_cond .NE s⟩ 0 (2 ^ 20) "R_AARCH64_CONDBR19"
#guard resolved ⟨.W32, .CBNZ .W5 s⟩ 0 (2 ^ 20 - 4) == some 0x357fffe5
#guard resolveFails ⟨.W64, .CBZ .X5 s⟩ (2 ^ 20 + 4) 0 "out of range"
-- `tbz`: `±2^15`, the bit kept.
#guard resolved ⟨.W32, .TBNZ .W5 31 s⟩ 32768 0 == some 0x37fc0005
#guard resolved ⟨.W64, .TBZ .X3 63 s⟩ 0 32764 == some 0xb6fbffe3
#guard resolveFails ⟨.W64, .TBZ .X3 63 s⟩ 0 32768 "R_AARCH64_TSTBR14"
-- `adr`: `±2^20`, `immlo` and `immhi`.
#guard resolved ⟨.W64, .ADR .X0 s⟩ 0 (2 ^ 20 - 1) == some 0x707fffe0
#guard resolved ⟨.W64, .ADR .X0 s⟩ (2 ^ 20) 0 == some 0x10800000
#guard resolveFails ⟨.W64, .ADR .X0 s⟩ 0 (2 ^ 20) "R_AARCH64_ADR_PREL_LO21"
-- `adrp`: the page difference, `±2^32`.
#guard resolved ⟨.W64, .ADRP .X0 s⟩ 0x1004 0x3000 == some 0xd0000000
#guard resolved ⟨.W64, .ADRP .X0 (.pg_hi21 s)⟩ 0 0x12345678 == some 0xb0091a20
#guard resolveFails ⟨.W64, .ADRP .X0 s⟩ 0 (2 ^ 32) "R_AARCH64_ADR_PREL_PG_HI21"
-- `:lo12:`: unchecked in `add` and byte accesses, scaled and aligned in the others.
#guard resolved ⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.lo12 s, .S0⟩)⟩ 0 0x12345678 == some 0x9119e020
#guard resolved ⟨.W32, .LDRB .W0 ⟨.X1, .imm ⟨.lo12 s, none⟩⟩⟩ 0 0x12345fff == some 0x397ffc20
#guard resolved ⟨.W32, .STRH .W0 ⟨.X1, .imm ⟨.lo12 s, none⟩⟩⟩ 0 0x12345ffe == some 0x791ffc20
#guard resolveFails ⟨.W32, .STRH .W0 ⟨.X1, .imm ⟨.lo12 s, none⟩⟩⟩ 0 0x12345fff "not a multiple of 2"
#guard resolved ⟨.W64, .LDRSW .X0 (.addr ⟨.X1, .imm ⟨.lo12 s, none⟩⟩)⟩ 0 0x1ffc == some 0xb98ffc20
#guard resolveFails ⟨.W32, .LDR .W0 (.addr ⟨.X1, .imm ⟨.lo12 s, none⟩⟩)⟩ 0 0x1ffe "not a multiple of 4"
#guard resolved ⟨.W64, .PRFM .pstl3strm ⟨.X1, .imm ⟨.lo12 s, none⟩⟩⟩ 0 0x1ff8 == some 0xf987fc35
#guard resolveFails ⟨.W64, .PRFM .pstl3strm ⟨.X1, .imm ⟨.lo12 s, none⟩⟩⟩ 0 0x1ffc "not a multiple of 8"

/-- The word `i` resolves to at `pc`, with `s` at `a` and its GOT slot at `g`. -/
def resolvedGot (i : Instr) (pc a g : Int) : Option Nat :=
  match encode i with
  | .ok f => (f.resolveWith (withGot (at' "s" a) (at' "s" g)) pc).toOption.map readLe
  | .error _ => none

/-- Whether `i` encodes and resolving it with `s`'s GOT slot at `g` fails, with a message
mentioning `what`. -/
def resolveGotFails (i : Instr) (pc a g : Int) (what : String) : Bool :=
  match encode i with
  | .ok f =>
    match f.resolveWith (withGot (at' "s" a) (at' "s" g)) pc with
    | .error e => (e.splitOn what).length > 1
    | .ok _ => false
  | .error _ => false

def gotPage : Instr := ⟨.W64, .ADRP .X0 (.got_entry .got "s")⟩
def gotLo12 : Instr := ⟨.W64, .LDR .X1 (.addr ⟨.X0, .imm ⟨.got_entry_lo12 .got "s", none⟩⟩)⟩

-- The GOT kinds measure to the slot, not the symbol (here 0x7000, far from the slot).
#guard resolvedGot gotPage 0x1004 0x7000 0x3010 == some 0xd0000000
#guard resolvedGot gotLo12 0 0x7000 0x12345ff8 == some 0xf947fc01
#guard resolvedGot gotLo12 0x9000 0x7000 0x3010 == some 0xf9400801
-- `ADR_GOT_PAGE`: the ends of `±2^32` (in pages, `[-2^20, 2^20)`), and one page past each.
#guard resolvedGot gotPage 0 0 (2 ^ 32 - 1) == some 0xf07fffe0
#guard resolvedGot gotPage (2 ^ 32) 0 0 == some 0x90800000
#guard resolveGotFails gotPage 0 0 (2 ^ 32) "R_AARCH64_ADR_GOT_PAGE against s at offset 0: 4294967296 is out of range"
#guard resolveGotFails gotPage (2 ^ 32 + 4096) 0 0 "out of range"
-- `LD64_GOT_LO12_NC`: the slot 8-aligned.
#guard resolveGotFails gotLo12 0 0 0x12345674 "R_AARCH64_LD64_GOT_LO12_NC against s at offset 0: 1652 is not a multiple of 8"
-- With no slot for `s`, neither resolves; `resolve` (one address per symbol) refuses both.
#guard (match encode gotPage with
  | .ok f => match f.resolveWith (withGot (at' "s" 0) (fun _ => none)) 0 with
    | .error e => e == "no GOT slot for s"
    | .ok _ => false
  | .error _ => false)
#guard (match encode gotLo12 with
  | .ok f => match f.resolveWith (withGot (fun _ => none) (at' "s" 0x3010)) 0 with
    | .ok bs => readLe bs == 0xf9400801
    | .error _ => false
  | .error _ => false)
-- `Fixup.value` (one address per symbol) refuses a GOT fixup too; `valueWith` computes it
-- from the slot: `ADR_GOT_PAGE` at 0x1000, `s` at 0x7000 and its slot at 0x3010, 2 pages.
#guard (match encode gotPage with
  | .ok { fixups := [x], .. } =>
    (match x.value (at' "s" 0x7000) 0x1000 with
      | .error e => e == "R_AARCH64_ADR_GOT_PAGE against s at offset 0: a fixup against a GOT slot, which Fixup.value (one address per symbol) can't resolve: use Fixup.valueWith (withLink L G T I D), with a GOT slot at G"
      | .ok _ => false) &&
    (x.valueWith (withGot (at' "s" 0x7000) (at' "s" 0x3010)) 0x1000).toOption == some 0x2000
  | _ => false)
#guard (match encode ⟨.W64, .ADRP .X0 (.pg_hi21 (.label "s"))⟩ with
  | .ok { fixups := [x], .. } => (x.value (at' "s" 0x7000) 0x1000).toOption == some 0x6000
  | _ => false)
#guard resolveFails gotPage 0 0x7000 "R_AARCH64_ADR_GOT_PAGE against s at offset 0: a fixup against a GOT slot, which Fragment.resolve (one address per symbol) can't resolve: use Fragment.resolveWith (withLink L G T I D), with a GOT slot at G"
#guard resolveFails gotLo12 0 0x7000 "Fragment.resolveWith (withLink L G T I D)"
-- One fragment with a direct and a GOT fixup against the same `s`, at distinct addresses:
-- `s` at 0x7000 and its slot at 0x3010, the fragment at 0x1000. Each field is patched from
-- its own map (an `adrp` to `s`'s page, then one to its slot's: pages 6 and 2 ahead).
def mixed : Fragment RelocKind :=
  { bytes := VerifiedAsm.Elf.le 4 0x90000000 ++ VerifiedAsm.Elf.le 4 0x90000001,
    fixups := [{ offset := 0, kind := .adrPrelPgHi21, symbol := "s", addend := 0 },
      { offset := 4, kind := .adrGotPage, symbol := "s", addend := 0 }] }
#guard (match encode ⟨.W64, .ADRP .X0 (.pg_hi21 (.label "s"))⟩, encode ⟨.W64, .ADRP .X1 (.got_entry .got "s")⟩ with
  | .ok a, .ok b => a.bytes ++ b.bytes == mixed.bytes && a.fixups.map (·.kind) ++ b.fixups.map (·.kind) == mixed.fixups.map (·.kind)
  | _, _ => false)
#guard (mixed.resolveWith (withGot (at' "s" 0x7000) (at' "s" 0x3010)) 0x1000).toOption ==
  some (VerifiedAsm.Elf.le 4 (resolved ⟨.W64, .ADRP .X0 (.pg_hi21 (.label "s"))⟩ 0x1000 0x7000).get! ++
    VerifiedAsm.Elf.le 4 (resolvedGot ⟨.W64, .ADRP .X1 (.got_entry .got "s")⟩ 0x1004 0 0x3010).get!)
#guard (mixed.resolveWith (withGot (at' "s" 0x7000) (at' "s" 0x3010)) 0x1000).toOption.map
  (fun bs => (readLe (bs.take 4), readLe (bs.drop 4))) == some (0xd0000020, 0xd0000001)
#guard (mixed.resolve (at' "s" 0x7000) 0x1000).toOption.isNone
-- A fragment without a GOT kind resolves the same under `withGot L G` as under `L`.
#guard resolvedGot ⟨.W64, .ADRP .X0 s⟩ 0 0x12345678 0 == resolved ⟨.W64, .ADRP .X0 s⟩ 0 0x12345678

/-- A data word of `n` bytes holding `s + a` of kind `k`. -/
def dataWord (n : Nat) (k : RelocKind) (a : Int := 0) : Fragment RelocKind :=
  { bytes := List.replicate n 0, fixups := [{ offset := 0, kind := k, symbol := "s", addend := a }] }

def data (n : Nat) (k : RelocKind) (pc v : Int) (a : Int := 0) : Option Nat :=
  ((dataWord n k a).resolve (at' "s" v) pc).toOption.map readLe

-- A GOT fixup with a nonzero addend (only a `Fixup` made by hand has one: the encoder's have
-- none) is refused by `resolveWith`, `resolve` and `relocs`, of either GOT kind.
def gotFixup (k : RelocKind) (a : Int) : Fragment RelocKind :=
  { bytes := VerifiedAsm.Elf.le 4 0xf9400001, fixups := [{ offset := 0, kind := k, symbol := "s", addend := a }] }
#guard ((gotFixup .ld64GotLo12Nc 0).resolveWith (withGot (at' "s" 0) (at' "s" 0x2020)) 0).toOption.map readLe
  == some 0xf9401001
#guard match (gotFixup .ld64GotLo12Nc 8).resolveWith (withGot (at' "s" 0) (at' "s" 0x2020)) 0 with
  | .error e => e == "R_AARCH64_LD64_GOT_LO12_NC against s at offset 0: addend 8, but the relocation takes none (its addend must be 0)"
  | .ok _ => false
#guard ((gotFixup .adrGotPage (-4)).resolveWith (withGot (at' "s" 0) (at' "s" 0x2020)) 0).toOption.isNone
#guard ((gotFixup .adrGotPage 4096).resolve (at' "s" 0) 0).toOption.isNone
#guard ((gotFixup .ld64GotLo12Nc 8).relocs 0).toOption.isNone
#guard ((gotFixup .adrGotPage 1).relocs 0).toOption.isNone
#guard ((gotFixup .adrGotPage 0).relocs 0).toOption.map (·.map (·.addend)) == some [0]
-- Only the GOT kinds take no addend.
#guard ((dataWord 8 .abs64 8).relocs 0).toOption.map (·.map (·.addend)) == some [8]
#guard ((gotFixup .ldst64AbsLo12Nc 8).relocs 0).toOption.map (·.map (·.addend)) == some [8]

-- `ABS64`/`PREL64`: unchecked; `ABS32`/`PREL32`: `[-2^31, 2^32)`.
#guard data 8 .abs64 0 0x400000 8 == some 0x400008
#guard data 8 .abs64 0 (-1) == some (2 ^ 64 - 1)
#guard data 8 .prel64 0x10 0 == some (2 ^ 64 - 16)
#guard data 4 .abs32 0 (2 ^ 32 - 1) == some (2 ^ 32 - 1)
#guard data 4 .abs32 0 (-2 ^ 31) == some (2 ^ 31)
#guard data 4 .abs32 0 (2 ^ 32) == none
#guard data 4 .abs32 0 (-2 ^ 31 - 1) == none
#guard data 4 .prel32 8 0 == some (2 ^ 32 - 8)
-- `PREL32` is signed (PLAN.md's link model): `[-2^31, 2^31)`, both ends.
#guard data 4 .prel32 0 (2 ^ 31 - 1) == some (2 ^ 31 - 1)
#guard data 4 .prel32 0 (2 ^ 31) == none
#guard data 4 .prel32 0 (2 ^ 32 - 1) == none
#guard data 4 .prel32 (2 ^ 31) 0 == some (2 ^ 31)
#guard data 4 .prel32 (2 ^ 31 + 1) 0 == none
#guard data 4 .prel32 0 (2 ^ 32) == none
-- 64-bit arithmetic: values that wrap around 2^64 to a representable one fit, as at the linker.
#guard data 4 .abs32 0 (2 ^ 64 - 1) == some (2 ^ 32 - 1)
#guard data 4 .abs32 0 (2 ^ 64 + 2 ^ 32) == none
#guard data 4 .prel32 16 (2 ^ 64 - 16) 4 == some (2 ^ 32 - 28)
#guard data 8 .prel64 (2 ^ 64 - 8) 8 == some 16
#guard resolved ⟨.W64, .ADR .X0 s⟩ 0x10000 (2 ^ 64 - 16) == some 0x10f7ff80
#guard resolved ⟨.W64, .B s⟩ (2 ^ 64 - 4) 4 == some 0x14000002
#guard resolved ⟨.W64, .BL s⟩ 0 (2 ^ 64 - 4) == some 0x97ffffff
#guard resolved ⟨.W64, .ADRP .X0 s⟩ (2 ^ 64 - 4096) 0 == some 0xb0000000
#guard resolveFails ⟨.W64, .B s⟩ 0 (2 ^ 63) "out of range"
-- The range theorem's bounds use the same 64-bit arithmetic (`RelocKind.InRange` is on
-- `RelocKind.value`): a place in the high half, given unsigned, and a binding one page higher,
-- given signed as the link model's are, is a page displacement of 4096, as with both signed.
#guard RelocKind.adrPrelPgHi21.value (0xffff800080001000 - 2 ^ 64) 0xffff800080000000 == 4096 &&
  decide (RelocKind.adrPrelPgHi21.InRange (0xffff800080001000 - 2 ^ 64) 0xffff800080000000) &&
  decide (RelocKind.adrPrelPgHi21.InRange (0xffff800080001000 - 2 ^ 64)
    (0xffff800080000000 - 2 ^ 64))
#guard decide (RelocKind.call26.InRange 4 (2 ^ 64 - 4)) &&
  decide (RelocKind.prel32.InRange 16 (2 ^ 64 - 16)) &&
  !decide (RelocKind.call26.InRange 0 (2 ^ 63)) && !decide (RelocKind.abs32.InRange (2 ^ 64 + 2 ^ 32) 0)
/-- Every relocation kind, in declaration order. -/
def allKinds : List RelocKind := [.call26, .jump26, .condbr19, .tstbr14, .adrPrelLo21,
  .adrPrelPgHi21, .addAbsLo12Nc, .ldst8AbsLo12Nc, .ldst16AbsLo12Nc, .ldst32AbsLo12Nc,
  .ldst64AbsLo12Nc, .abs64, .abs32, .prel32, .prel64, .adrGotPage, .ld64GotLo12Nc,
  .tlsleAddTprelHi12, .tlsleAddTprelLo12Nc, .tlsieAdrGottprelPage21, .tlsieLd64GottprelLo12Nc,
  .tlsdescAdrPage21, .tlsdescLd64Lo12, .tlsdescAddLo12, .tlsdescCall]
-- Each kind's ELF type, as `readelf -r` shows it for GNU `as`'s objects.
#guard allKinds.map RelocKind.elfType ==
  [283, 282, 280, 279, 274, 275, 277, 278, 284, 285, 286, 257, 258, 261, 260, 311, 312,
    549, 551, 541, 542, 562, 563, 564, 569]
#guard (allKinds.drop 17).map RelocKind.elfName ==
  ["R_AARCH64_TLSLE_ADD_TPREL_HI12", "R_AARCH64_TLSLE_ADD_TPREL_LO12_NC",
    "R_AARCH64_TLSIE_ADR_GOTTPREL_PAGE21", "R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC",
    "R_AARCH64_TLSDESC_ADR_PAGE21", "R_AARCH64_TLSDESC_LD64_LO12", "R_AARCH64_TLSDESC_ADD_LO12",
    "R_AARCH64_TLSDESC_CALL"]
-- The target classes: the GOT kinds are against the slot, the TLS kinds against the
-- thread-pointer offset, its GOT entry or the descriptor.
#guard allKinds.filter (RelocKind.targetClass · == .got) == [.adrGotPage, .ld64GotLo12Nc]
#guard allKinds.filter (RelocKind.targetClass · == .tprel) ==
  [.tlsleAddTprelHi12, .tlsleAddTprelLo12Nc]
#guard allKinds.filter (RelocKind.targetClass · == .gottprel) ==
  [.tlsieAdrGottprelPage21, .tlsieLd64GottprelLo12Nc]
#guard allKinds.filter (RelocKind.targetClass · == .tlsdesc) ==
  [.tlsdescAdrPage21, .tlsdescLd64Lo12, .tlsdescAddLo12, .tlsdescCall]
-- The GOT, GOT-indirect TLS and descriptor kinds take no addend; the TP-relative ones do.
#guard allKinds.filter RelocKind.addendZero ==
  [.adrGotPage, .ld64GotLo12Nc, .tlsieAdrGottprelPage21, .tlsieLd64GottprelLo12Nc,
    .tlsdescAdrPage21, .tlsdescLd64Lo12, .tlsdescAddLo12, .tlsdescCall]
-- The ELF relocations of a fragment, as the object writer records them.
#guard (match encode ⟨.W64, .BL (sym "s" 4)⟩ with
  | .ok f => (f.relocs 16).toOption.map (·.map fun r => (r.offset, r.type, r.addend))
  | .error _ => none) == some [(16, 283, 4)]

/-! ### TLS relocations

Each TLS kind is resolved against its own table of `withLink L G T I D`: the thread-pointer
offsets at `T`, their GOT slots at `I`, the descriptors at `D`. Here `s` is at 0x7000, far
from every table entry, so a fixup resolved against the wrong map is caught. -/

/-- The link with `s` at 0x7000, no GOT, and its TLS entries at `t`, `i` and `d`. -/
def tlsLink (t i d : Option Int) : RelocKind → Kraken.Label → Option Int :=
  withLink (at' "s" 0x7000) (fun _ => none) (fun x => if x == "s" then t else none)
    (fun x => if x == "s" then i else none) (fun x => if x == "s" then d else none)

def tlsResolveFrag (f : Fragment RelocKind) (pc : Int) (t ig d : Option Int) :
    Except String Nat :=
  (f.resolveWith (tlsLink t ig d) pc).map readLe

def tlsResolve (i : Instr) (pc : Int) (t ig d : Option Int) : Except String Nat :=
  match encode i with
  | .ok f => tlsResolveFrag f pc t ig d
  | .error e => .error (toString e)

def tlsResolved (i : Instr) (pc : Int) (t ig d : Option Int) : Option Nat :=
  (tlsResolve i pc t ig d).toOption

def tlsError (i : Instr) (pc : Int) (t ig d : Option Int) : Option String :=
  match tlsResolve i pc t ig d with
  | .error e => some e
  | .ok _ => none

def tlsFails (i : Instr) (pc : Int) (t ig d : Option Int) (what : String) : Bool :=
  match tlsResolve i pc t ig d with
  | .error e => (e.splitOn what).length > 1
  | .ok _ => false

def tprelHi : Instr := ⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.tprel_hi12 "s" 0, .S12⟩)⟩
def tprelLo : Instr := ⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.tprel_lo12_nc "s" 0, .S0⟩)⟩
def gottprelPage : Instr := ⟨.W64, .ADRP .X0 (.got_entry .gottprel "s")⟩
def gottprelLd : Instr := ⟨.W64, .LDR .X0 (.addr ⟨.X0, .imm ⟨.got_entry_lo12 .gottprel "s", none⟩⟩)⟩
def descPage : Instr := ⟨.W64, .ADRP .X0 (.got_entry .tlsdesc "s")⟩
def descLd : Instr := ⟨.W64, .LDR .X1 (.addr ⟨.X0, .imm ⟨.got_entry_lo12 .tlsdesc "s", none⟩⟩)⟩
def descAdd : Instr := ⟨.W64, .ADD_e .X0 .X0 (.imm ⟨.got_entry_lo12 .tlsdesc "s", .S0⟩)⟩
/-- `.tlsdesccall s` then `blr x1`: the `blr`'s word with the marker's fixup at offset 0. -/
def descCall : Fragment RelocKind :=
  match encode ⟨.W64, .BLR .X1⟩ with
  | .ok f => { f with fixups := tlsdescCallFixup "s" :: f.fixups }
  | .error _ => default

-- `TLSLE_ADD_TPREL_HI12`: bits 23 to 12 of `TPREL(S) + A`, checked `0 ≤ X < 2^24`; both ends,
-- and one past each.
#guard tlsResolved tprelHi 0 (some 0) none none == some 0x91400020
#guard tlsResolved tprelHi 0 (some 0x123456) none none == some 0x91448c20
#guard tlsResolved tprelHi 0 (some (2 ^ 24 - 1)) none none == some 0x917ffc20
#guard tlsFails tprelHi 0 (some (2 ^ 24)) none none
  "R_AARCH64_TLSLE_ADD_TPREL_HI12 against s at offset 0: 16777216 is out of range"
#guard tlsFails tprelHi 0 (some (-1)) none none "out of range"
-- With an addend: `TPREL(S) + A`, here 0x1000 + 0x1000 (page 2).
#guard (match encode ⟨.W64, .ADD_e .X2 .X3 (.imm ⟨.tprel_hi12 "s" 4096, .S12⟩)⟩ with
  | .ok f => (f.resolveWith (tlsLink (some 0x1000) none none) 0).toOption.map readLe
  | .error _ => none) == some 0x91400862
-- `TLSLE_ADD_TPREL_LO12_NC`: bits 11 to 0, unchecked (`_NC`), with an addend.
#guard tlsResolved tprelLo 0 (some 0x123456) none none == some 0x91115820
#guard tlsResolved tprelLo 0 (some (2 ^ 24 + 5)) none none == some 0x91001420
#guard tlsResolved tprelLo 0 (some (-1)) none none == some 0x913ffc20
#guard (match encode ⟨.W64, .ADD_e .X2 .X3 (.imm ⟨.tprel_lo12_nc "s" 16, .S0⟩)⟩ with
  | .ok f => (f.resolveWith (tlsLink (some 0x10) none none) 0).toOption.map readLe
  | .error _ => none) == some 0x91008062
-- The place doesn't matter to the TP-relative kinds.
#guard tlsResolved tprelLo 0x12345678 (some 0x123456) none none == some 0x91115820
-- `TLSIE_ADR_GOTTPREL_PAGE21`: the page of the slot, as `ADR_GOT_PAGE` (here two pages
-- ahead), with its range ends; `TLSIE_LD64_GOTTPREL_LO12_NC`: the slot 8-aligned.
#guard tlsResolved gottprelPage 0x1004 none (some 0x3010) none == some 0xd0000000
#guard tlsResolved gottprelPage 0 none (some (2 ^ 32 - 1)) none == some 0xf07fffe0
#guard tlsFails gottprelPage 0 none (some (2 ^ 32)) none "out of range"
#guard tlsResolved gottprelLd 0 none (some 0x12345ff8) none == some 0xf947fc00
#guard tlsFails gottprelLd 0 none (some 0x3014) none
  "R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC against s at offset 0: 20 is not a multiple of 8"
-- The descriptor kinds: its page, its offset 8-aligned in the `ldr`, unchecked in the `add`;
-- the call marker leaves the `blr` as it is.
#guard tlsResolved descPage 0x1004 none none (some 0x3010) == some 0xd0000000
#guard tlsFails descPage 0 none none (some (2 ^ 32)) "out of range"
#guard tlsResolved descLd 0 none none (some 0x3010) == some 0xf9400801
#guard tlsFails descLd 0 none none (some 0x3014) "not a multiple of 8"
#guard tlsResolved descAdd 0 none none (some 0x3014) == some 0x91005000
#guard (tlsResolveFrag descCall 0 none none (some 0x3010)).toOption == some 0xd63f0020
-- Each kind needs its own table: an entry in another doesn't do.
#guard tlsError tprelLo 0 none (some 0) (some 0) ==
  some "no thread-pointer offset for s"
#guard tlsError gottprelLd 0 (some 0) none (some 0) ==
  some "no GOT slot of a thread-pointer offset for s"
#guard (match tlsResolveFrag descCall 0 (some 0) (some 0) none with
  | .error e => e == "no TLS descriptor for s"
  | .ok _ => false)
#guard tlsError descAdd 0 (some 0) (some 0) none == some "no TLS descriptor for s"
-- `withGot L G` has no TLS tables; `resolve` and `Fixup.value` (one address per symbol)
-- refuse every TLS fixup, the marker too.
#guard (match encode tprelLo with
  | .ok f => (f.resolveWith (withGot (at' "s" 0) (at' "s" 0)) 0).toOption.isNone
  | .error _ => false)
#guard resolveFails tprelLo 0 0x7000 "R_AARCH64_TLSLE_ADD_TPREL_LO12_NC against s at offset 0: a fixup against a thread-pointer offset, which Fragment.resolve (one address per symbol) can't resolve: use Fragment.resolveWith (withLink L G T I D), with a thread-pointer offset at T"
#guard resolveFails gottprelPage 0 0x7000 "with a GOT slot of a thread-pointer offset at I"
#guard (match descCall.resolve (at' "s" 0x7000) 0 with
  | .error e => (e.splitOn "with a TLS descriptor at D").length > 1
  | .ok _ => false)
#guard (match encode descAdd with
  | .ok { fixups := [x], .. } =>
    (match x.value (at' "s" 0x7000) 0 with
      | .error e => e == "R_AARCH64_TLSDESC_ADD_LO12 against s at offset 0: a fixup against a TLS descriptor, which Fixup.value (one address per symbol) can't resolve: use Fixup.valueWith (withLink L G T I D), with a TLS descriptor at D"
      | .ok _ => false) &&
    (x.valueWith (tlsLink none none (some 0x3010)) 0).toOption == some 0x3010
  | _ => false)
-- A hand-made fixup of a no-addend TLS kind with an addend is refused.
def descFixup (a : Int) : Fragment RelocKind :=
  { bytes := VerifiedAsm.Elf.le 4 0x91000000,
    fixups := [{ offset := 0, kind := .tlsdescAddLo12, symbol := "s", addend := a }] }
#guard ((descFixup 0).resolveWith (tlsLink none none (some 0x3010)) 0).toOption.map readLe ==
  some 0x91004000
#guard match (descFixup 8).resolveWith (tlsLink none none (some 0)) 0 with
  | .error e => e == "R_AARCH64_TLSDESC_ADD_LO12 against s at offset 0: addend 8, but the relocation takes none (its addend must be 0)"
  | .ok _ => false
#guard ((descFixup 8).relocs 0).toOption.isNone
-- The object writer's records: the TP-relative addend kept, the call marker's type.
#guard (match encode ⟨.W64, .ADD_e .X2 .X3 (.imm ⟨.tprel_lo12_nc "s" 16, .S0⟩)⟩ with
  | .ok f => (f.relocs 8).toOption.map (·.map fun r => (r.offset, r.type, r.addend))
  | .error _ => none) == some [(8, 551, 16)]
#guard (descCall.relocs 0).toOption.map (·.map fun r => (r.offset, r.type, r.addend)) ==
  some [(0, 569, 0)]

/-! ## Logical immediates

Every `N:immr:imms` at both widths: each one that decodes is a bitmask the encoder finds, and
the encodings the encoder gives back unchanged are exactly one per bitmask (5334 at 64 bits,
1302 at 32), so it finds each value's unique encoding with `immr` below the element size. -/

def allFields : List BitMaskImm :=
  (List.range 2).flatMap fun n => (List.range 64).flatMap fun r =>
    (List.range 64).map fun s => ⟨n, r, s⟩

def bitMaskStats (w : RegWidth) : Nat × Nat × Bool :=
  allFields.foldl (init := (0, 0, true)) fun (dec, fixed, ok) b =>
    match decodeBitMask w b with
    | none => (dec, fixed, ok)
    | some v =>
      match encodeBitMask w v with
      | none => (dec + 1, fixed, false)
      | some b' => (dec + 1, if b' = b then fixed + 1 else fixed, ok)

#guard (bitMaskStats .W64).2 == (5334, true)
#guard (bitMaskStats .W32).2 == (1302, true)
-- No `N = 1` at 32 bits, no element all ones, nothing but bitmasks.
#guard decodeBitMask .W32 ⟨1, 0, 0⟩ == none
#guard decodeBitMask .W64 ⟨0, 0, 0b111111⟩ == none
#guard decodeBitMask .W64 ⟨1, 0, 0b111111⟩ == none
#guard decodeBitMask .W64 ⟨0, 0, 0b111101⟩ == none
#guard encodeBitMask .W64 0 == none
#guard encodeBitMask .W64 (2 ^ 64 - 1) == none
#guard encodeBitMask .W32 (2 ^ 32 - 1) == none
#guard encodeBitMask .W32 0x5 == none
#guard encodeBitMask .W64 0x5555555555555555 == some ⟨0, 0, 0b111100⟩
#guard encodeBitMask .W32 0xfffffffe == some ⟨0, 31, 30⟩
#guard encodeBitMask .W64 0x8000000000000000 == some ⟨1, 1, 0⟩

/-! ## The checker -/

def classOf (fs : FeatureSet) (i : Instr) : String :=
  match checkInstr fs i with
  | .ok _ => "ok"
  | .error (.unsupported _) => "unsupported"
  | .error (.unencodable _) => "unencodable"
  | .error (.featureDisabled f) => s!"needs {f}"

#guard classOf [] ⟨.W64, .RETA .A⟩ == "needs pauth"
#guard classOf [] ⟨.W64, .RETA .B⟩ == "needs pauth"
#guard classOf [.pauth] ⟨.W64, .RETA .B⟩ == "ok"
-- The hint-space instructions need no feature.
#guard classOf [] ⟨.W64, .PACISP .A⟩ == "ok"
#guard classOf [] ⟨.W64, .BTI (some .JC)⟩ == "ok"
#guard classOf [] ⟨.W64, .LDR .X0 (.lit (.addr ⟨"label"⟩))⟩ == "unsupported"
#guard classOf [.pauth] ⟨.W64, .LDR .X0 (.addr (at_ .X1 4))⟩ == "unencodable"
#guard Feature.parse? "PAuth" == some .pauth
#guard Feature.parse? "LSE" == some .lse
#guard Feature.parse? "rcpc" == some .rcpc
#guard Feature.parse? "lse2" == none
#guard Feature.all.map (Feature.parse? ∘ Feature.name) == Feature.all.map some
-- FEAT_LSE gates the atomic memory operations, `cas` and `casp`, at every size and ordering;
-- FEAT_LRCPC gates `ldapr`, `ldaprb` and `ldaprh`; the rest of milestone 20's forms need none.
#guard lseKnown.all fun (i, _) => classOf [] i == "needs lse" && classOf [.rcpc, .pauth] i ==
  "needs lse" && classOf [.lse] i == "ok"
#guard atomicKnown.all fun (i, _) =>
  classOf [.lse] i == (if (Print.instr i).startsWith "ldapr" then "needs rcpc" else "ok") &&
  classOf [.rcpc] i == "ok"
#guard (atomicKnown.filter fun (i, _) => classOf [] i == "needs rcpc").length == 12
-- The unpredictable forms are unencodable with every feature enabled.
#guard classOf Feature.all ⟨.W64, .STXR .W1 .X0 ⟨.X1⟩⟩ == "unencodable"

/-! ### Store-exclusives with status `wzr` and base `sp`

GNU `as` 2.42 to 2.46 warn "unpredictable: identical base and status registers" for a single
store-exclusive with status `wzr` and base `sp` (both register 31), though the Arm ARM permits
it, so `AArch64.printInstr` prints its word with `.inst` (Codex's round 1 on step 20.5). The
words are GNU `as` 2.46's for the mnemonic (assembled without `--fatal-warnings`). -/

/-- The eight forms, with `as`'s words. -/
def statusZrSp : List (Instr × Nat) := [
  (⟨.W64, .STXR .WZR .X1 ⟨.SP⟩⟩, 0xc81f7fe1), (⟨.W32, .STXR .WZR .W1 ⟨.SP⟩⟩, 0x881f7fe1),
  (⟨.W32, .STXRB .WZR .W1 ⟨.SP⟩⟩, 0x081f7fe1), (⟨.W32, .STXRH .WZR .W1 ⟨.SP⟩⟩, 0x481f7fe1),
  (⟨.W64, .STLXR .WZR .X1 ⟨.SP⟩⟩, 0xc81fffe1), (⟨.W32, .STLXR .WZR .W1 ⟨.SP⟩⟩, 0x881fffe1),
  (⟨.W32, .STLXRB .WZR .W1 ⟨.SP⟩⟩, 0x081fffe1), (⟨.W32, .STLXRH .WZR .W1 ⟨.SP⟩⟩, 0x481fffe1)]

#guard statusZrSp.length == 8 && (statusZrSp.map (·.2)).eraseDups.length == 8
-- The encoder accepts each, with `as`'s word, and the printer writes that word.
#guard statusZrSp.all fun (i, n) => expect i == .word n &&
  AArch64.printInstr i == s!".inst {VerifiedAsm.Print.hexWord n}\t// {Print.instr i}"
#guard AArch64.printInstr ⟨.W64, .STXR .WZR .X1 ⟨.SP⟩⟩ == ".inst 0xc81f7fe1\t// stxr wzr, x1, [sp]"
-- The clean twins print as Kraken prints them: another status register, another base, the
-- pairs, and the other forms with a zero register beside `sp` (which `as` accepts silently).
#guard ([⟨.W64, .STXR .W2 .X1 ⟨.SP⟩⟩, ⟨.W64, .STXR .WZR .X1 ⟨.X0⟩⟩, ⟨.W32, .STLXRB .W2 .W1 ⟨.SP⟩⟩,
    ⟨.W64, .STXP .WZR .X1 .X2 ⟨.SP⟩⟩, ⟨.W32, .STLXP .WZR .W1 .W2 ⟨.SP⟩⟩,
    ⟨.W64, .STXR .W1 .XZR ⟨.SP⟩⟩, ⟨.W64, .LDXP .XZR .X1 ⟨.SP⟩⟩, ⟨.W64, .STLR .XZR ⟨.SP⟩⟩,
    ⟨.W32, .ATOMIC .ADD .plain .WZR .W1 ⟨.SP⟩⟩, ⟨.W32, .CAS .plain .WZR .W1 ⟨.SP⟩⟩,
    ⟨.W64, .LDAPR .XZR ⟨.SP⟩⟩] : List Instr).all fun i =>
  expect i matches .word _ && AArch64.printInstr i == Print.instr i
-- A stored zero register too is a status register equal to the stored one, CONSTRAINED
-- UNPREDICTABLE (Codex's round 2): the encoder refuses each, and the printer writes the text, which
-- GNU `as` refuses under `--fatal-warnings`, not a word it would take silently. The pairs, which
-- are never printed as words, likewise.
#guard ([⟨.W64, .STXR .WZR .XZR ⟨.SP⟩⟩, ⟨.W32, .STXR .WZR .WZR ⟨.SP⟩⟩, ⟨.W32, .STXRB .WZR .WZR ⟨.SP⟩⟩,
    ⟨.W32, .STXRH .WZR .WZR ⟨.SP⟩⟩, ⟨.W64, .STLXR .WZR .XZR ⟨.SP⟩⟩, ⟨.W32, .STLXR .WZR .WZR ⟨.SP⟩⟩,
    ⟨.W32, .STLXRB .WZR .WZR ⟨.SP⟩⟩, ⟨.W32, .STLXRH .WZR .WZR ⟨.SP⟩⟩,
    ⟨.W64, .STXP .WZR .XZR .X1 ⟨.SP⟩⟩, ⟨.W64, .STXP .WZR .X1 .XZR ⟨.SP⟩⟩,
    ⟨.W32, .STLXP .WZR .WZR .W1 ⟨.SP⟩⟩, ⟨.W32, .STLXP .WZR .W1 .WZR ⟨.SP⟩⟩] : List Instr).all fun i =>
  expect i == .unencodable && AArch64.printInstr i == Print.instr i &&
    AArch64.statusZrSpWord? i == none
#guard AArch64.printInstr ⟨.W64, .STXR .WZR .XZR ⟨.SP⟩⟩ == "stxr wzr, xzr, [sp]"
#guard classOf Feature.all ⟨.W64, .CASP .plain .X1 .X2 .X4 .X5 ⟨.X6⟩⟩ == "unencodable"
#guard classOf [] ⟨.W64, .CASP .plain .X1 .X2 .X4 .X5 ⟨.X6⟩⟩ == "unencodable"

/-- The table-driven checks again, for `lake test` (`tests/Tests.lean`). -/
def failures : List String :=
  failing known ++ failing atomicKnown ++ failing lseKnown ++ failing accepted ++ failing tls ++
    failing refused ++
    (if (bitMaskStats .W64).2 == (5334, true) && (bitMaskStats .W32).2 == (1302, true) then []
     else ["logical immediates"])

end A64EncodeTests
