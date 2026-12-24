/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Encoding.RoundTrip

/-!
# Encoder unit tests

Exact expected bytes and fixups for representative forms (cross-checked with GNU `as`, and for
`nop` with the SDM's table of recommended multi-byte forms), and the three-way classification
of rejected forms by the checker.
-/

namespace Encoding

open X86Asm X86Asm.Encode

def parseHexBytes (s : String) : List UInt8 :=
  (s.splitOn " ").filter (· ≠ "") |>.map fun b =>
    UInt8.ofNat (b.foldl (fun a c => a * 16 + (if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10)) 0)

def absMem (d : Int) : AddrExpr := { base := none, idx := none, disp := i64 d }

def memE (b : Reg64) (d : ConstExpr) : AddrExpr := { base := some (.reg b), idx := none, disp := d }
def absE (d : ConstExpr) : AddrExpr := { base := none, idx := none, disp := d }

def ripE (d : ConstExpr) : AddrExpr := { base := some .rip, idx := none, disp := ripRel d }

def mem (b : Reg64) (d : Int := 0) : AddrExpr := { base := some (.reg b), idx := none, disp := i64 d }

/-- `(instruction, branch form, expected bytes, expected fixups)`. Fixups on `SELF` are resolved
with `SELF` at the instruction's own address. -/
def byteTests : List (Instr × BranchSize × String × List Fixup) :=
  let fx (o : Nat) (k : RelocKind) (a : Int) (s := "sym") : Fixup := { offset := o, kind := k, symbol := s, addend := a }
  [ (ins .W32 (.add (.reg (r32 .rax)) (.imm (i64 1))), .near, "83 c0 01", []),
    (ins .W32 (.add (.reg (r32 .rax)) (.imm (i64 1000))), .near, "05 e8 03 00 00", []),
    (ins .W32 (.add (.reg (r32 .rbx)) (.imm (i64 1000))), .near, "81 c3 e8 03 00 00", []),
    (ins .W8 (.add (.reg (r8 .rax)) (.imm (i64 1))), .near, "04 01", []),
    (ins .W8 (.add (.reg (r8 .rax)) (.imm (i64 255))), .near, "04 ff", []),
    (ins .W32 (.add (.reg (r32 .rax)) (.imm (i64 0xffffffff))), .near, "83 c0 ff", []),
    (ins .W64 (.add (.reg (r64 .rax)) (.imm sym)), .near, "48 05 00 00 00 00", [fx 2 .abs32s 0]),
    (ins .W32 (.add (.reg (r32 .rbx)) (.imm sym)), .near, "81 c3 00 00 00 00", [fx 2 .abs32 0]),
    (ins .W8 (.add (.reg (r8 .rax)) (.imm sym)), .near, "04 00", [fx 1 .abs8 0]),
    (ins .W16 (.add (.reg (.low .rax .W16)) (.imm sym)), .near, "66 05 00 00", [fx 2 .abs16 0]),
    (ins .W32 (.test (.reg (r32 .rax)) (.imm (i64 1))), .near, "a9 01 00 00 00", []),
    (ins .W32 (.test (.reg (r32 .rbx)) (.imm (i64 1))), .near, "f7 c3 01 00 00 00", []),
    (ins .W32 (.test (.reg (r32 .rax)) (.regOrMem (.mem (mem .rbx)))), .near, "85 03", []),
    (ins .W32 (.xchg (.reg (r32 .rbx)) (r32 .rax)), .near, "93", []),
    (ins .W32 (.xchg (.reg (r32 .rax)) (r32 .rbx)), .near, "93", []),
    (ins .W32 (.xchg (.reg (r32 .rax)) (r32 .rax)), .near, "87 c0", []),
    (ins .W64 (.xchg (.reg (r64 .rax)) (r64 .r8)), .near, "49 90", []),
    (ins .W32 (.mov (.reg (r32 .rbx)) (.reg (r32 .rax))), .near, "89 c3", []),
    (ins .W32 (.mov (.reg (r32 .rax)) (.imm (i64 1))), .near, "b8 01 00 00 00", []),
    (ins .W64 (.mov (.reg (r64 .rax)) (.imm (i64 1))), .near, "48 c7 c0 01 00 00 00", []),
    (ins .W64 (.mov (.reg (r64 .rax)) (.imm (i64 0xffffffff))), .near, "48 b8 ff ff ff ff 00 00 00 00", []),
    (ins .W64 (.mov (.reg (r64 .rax)) (.imm (i64 (-1)))), .near, "48 c7 c0 ff ff ff ff", []),
    (ins .W64 (.mov (.reg (r64 .rax)) (.imm sym)), .near, "48 c7 c0 00 00 00 00", [fx 3 .abs32s 0]),
    (ins .W32 (.mov (.reg (r32 .rax)) (.imm sym)), .near, "b8 00 00 00 00", [fx 1 .abs32 0]),
    (ins .W8 (.mov (.reg .ah) (.reg (r8 .rax))), .near, "88 c4", []),
    (ins .W8 (.mov (.reg (r8 .rsi)) (.reg (r8 .rax))), .near, "40 88 c6", []),
    (ins .W32 (.shl (.reg (r32 .rax)) (.imm8 (i64 1))), .near, "d1 e0", []),
    (ins .W32 (.shl (.reg (r32 .rax)) .cl), .near, "d3 e0", []),
    (ins .W32 (.shl (.reg (r32 .rax)) (.imm8 (i64 255))), .near, "c1 e0 ff", []),
    (ins .W32 (.add (.mem { base := some (.reg .rbx), idx := none, seg := some .fs }) (.reg (r32 .rax))) (lock := true), .near, "64 f0 01 03", []),
    (ins .W16 (.add (.mem { base := some (.reg .rbx), idx := none, seg := some .gs }) (.reg (.low .rax .W16))) (aw := .W32) (lock := true), .near, "65 67 66 f0 01 03", []),
    (ins .W8 (.movs true), .near, "f3 a4", []),
    (ins .W64 (.stos true), .near, "f3 48 ab", []),
    (ins .W16 (.popcnt (.low .rbx .W16) (.reg (.low .rax .W16))), .near, "66 f3 0f b8 d8", []),
    (sse (.movIn .W64 (.xmm .mm0) (.mem (mem .rax))), .near, "f3 0f 7e 00", []),
    (sse (.movIn .W64 (.xmm .mm0) (.reg (r64 .rax))), .near, "66 48 0f 6e c0", []),
    (sse (.movOut .W64 (.mem (mem .rax)) (.xmm .mm0)), .near, "66 0f d6 00", []),
    (sse (.movOut .W64 (.reg (r64 .rax)) (.xmm .mm0)), .near, "66 48 0f 7e c0", []),
    (sse (.movq (.xmm .mm0) (.xmm .mm1)), .near, "f3 0f 7e c1", []),
    (sse (.movss (.avx (.xmm .mm0)) (.avx (.xmm .mm1))), .near, "f3 0f 10 c1", []),
    (sse (.movaps (.avx (.xmm .mm8)) (.avx (.xmm .mm1))), .near, "44 0f 28 c1", []),
    (sse (.addsd (.xmm .mm1) (.avx (.xmm .mm2))), .near, "f2 0f 58 ca", []),
    (sse (.addss (.xmm .mm9) (.mem (mem .rax 8))), .near, "f3 44 0f 58 48 08", []),
    (sse (.sqrtsd (.xmm .mm0) (.avx (.xmm .mm15))), .near, "f2 41 0f 51 c7", []),
    (sse (.ucomisd (.xmm .mm0) (.avx (.xmm .mm1))), .near, "66 0f 2e c1", []),
    (sse (.comiss (.xmm .mm0) (.mem (mem .rsp))), .near, "0f 2f 04 24", []),
    (sse (.cvtss2sd (.xmm .mm2) (.avx (.xmm .mm1))), .near, "f3 0f 5a d1", []),
    (sse (.cvtsd2ss (.xmm .mm8) (.avx (.xmm .mm12))), .near, "f2 45 0f 5a c4", []),
    (sse (.subss (.xmm .mm4) (.avx (.xmm .mm3))), .near, "f3 0f 5c e3", []),
    (sse (.mulsd (.xmm .mm6) (.avx (.xmm .mm5))), .near, "f2 0f 59 f5", []),
    (sse (.divss (.xmm .mm0) (.avx (.xmm .mm7))), .near, "f3 0f 5e c7", []),
    (sse (.minsd (.xmm .mm2) (.avx (.xmm .mm1))), .near, "f2 0f 5d d1", []),
    (sse (.maxss (.xmm .mm4) (.avx (.xmm .mm3))), .near, "f3 0f 5f e3", []),
    (sse (.ucomiss (.xmm .mm10) (.avx (.xmm .mm9))), .near, "45 0f 2e d1", []),
    (sse (.comisd (.xmm .mm12) (.avx (.xmm .mm11))), .near, "66 45 0f 2f e3", []),
    (sse (.cvtsi2sd .W32 (.xmm .mm0) (.reg (r32 .rax))), .near, "f2 0f 2a c0", []),
    (sse (.cvtsi2sd .W64 (.xmm .mm0) (.reg (r64 .rax))), .near, "f2 48 0f 2a c0", []),
    (sse (.cvtsi2ss .W64 (.xmm .mm1) (.mem (mem .rax))), .near, "f3 48 0f 2a 08", []),
    (sse (.cvtsi2ss .W32 (.xmm .mm10) (.reg (r32 .r9))), .near, "f3 45 0f 2a d1", []),
    (sse (.cvttsd2si .W32 (r32 .rax) (.avx (.xmm .mm0))), .near, "f2 0f 2c c0", []),
    (sse (.cvttsd2si .W64 (r64 .r10) (.avx (.xmm .mm9))), .near, "f2 4d 0f 2c d1", []),
    (sse (.cvttss2si .W64 (r64 .r8) (.mem (mem .rax))), .near, "f3 4c 0f 2c 00", []),
    (sse (.addsd (.xmm .mm3) (.mem { mem .rax 8 with seg := some .fs })) (aw := .W32), .near,
      "64 67 f2 0f 58 58 08", []),
    (sse (.cvtsi2sd .W64 (.xmm .mm14) (.mem { mem .r8 with seg := some .fs })), .near,
      "64 f2 4d 0f 2a 30", []),
    (ins .W64 (.call (.rel (ripRel sym)) false), .near, "e8 00 00 00 00", [fx 1 .pc32 (-4)]),
    (ins .W64 (.jmp (.rel (ripRel sym)) false), .near, "e9 00 00 00 00", [fx 1 .pc32 (-4)]),
    (ins .W64 (.jcc .z "sym"), .near, "0f 84 00 00 00 00", [fx 2 .pc32 (-4)]),
    (ins .W64 (.jcc .z "sym"), .short, "74 00", [fx 1 .pc8 (-1)]),
    (ins .W64 (.jcc .nz "SELF"), .short, "75 fe", []),
    (ins .W64 (.jmp (.rel (ripRel (.label "SELF"))) false), .short, "eb fe", []),
    (ins .W64 (.jmp (.rel (ripRel (.label "SELF"))) false), .near, "e9 fb ff ff ff", []),
    (ins .W64 (.jrcxz "sym"), .short, "e3 00", [fx 1 .pc8 (-1)]),
    (ins .W64 (.jmp (.reg (r64 .rax)) false), .near, "ff e0", []),
    (ins .W64 (.call (.reg (r64 .r11)) false), .near, "41 ff d3", []),
    (ins .W64 (.jmp (.mem (mem .rax)) false), .near, "ff 20", []),
    (ins .W32 (.mov (.reg (r32 .rax)) (.regOrMem (.mem { base := some .rip, idx := none, disp := ripRel sym }))), .near, "8b 05 00 00 00 00", [fx 2 .pc32 (-4)]),
    (ins .W32 (.mov (.mem { base := some .rip, idx := none, disp := ripRel sym }) (.imm (i64 5))), .near, "c7 05 00 00 00 00 05 00 00 00", [fx 2 .pc32 (-8)]),
    (ins .W32 (.mov (.reg (r32 .rax)) (.regOrMem (.mem { base := none, idx := none, disp := sym }))), .near, "8b 04 25 00 00 00 00", [fx 3 .abs32s 0]),
    (ins .W32 (.mov (.reg (r32 .rax)) (.regOrMem (.mem { base := none, idx := none, disp := i64 0x7fffffff }))), .near, "8b 04 25 ff ff ff 7f", []),
    (ins .W32 (.mov (.reg (r32 .rax)) (.regOrMem (.mem (mem .rbp)))), .near, "8b 45 00", []),
    (ins .W32 (.mov (.reg (r32 .rax)) (.regOrMem (.mem (mem .r12)))), .near, "41 8b 04 24", []),
    (ins .W32 (.mov (.reg (r32 .rax)) (.regOrMem (.mem (mem .r13)))), .near, "41 8b 45 00", []),
    (ins .W32 (.mov (.reg (r32 .rax)) (.regOrMem (.mem (mem .rax 128)))), .near, "8b 80 80 00 00 00", []),
    (ins .W32 (.mov (.reg (r32 .rax)) (.regOrMem (.mem (mem .rax (-128))))), .near, "8b 40 80", []),
    (ins .W32 (.mov (.reg (r32 .rax)) (.regOrMem (.mem { base := some (.reg .rax), idx := none, disp := i64 0xffffffff }))) (aw := .W32), .near, "67 8b 40 ff", []),
    (ins .W64 (.lea (r64 .rcx) { base := some (.reg .r13), idx := some ⟨.r12, .W32⟩, disp := i64 (-200) }), .near, "4b 8d 8c a5 38 ff ff ff", []),
    (ins .W32 (.lea (r32 .rcx) { base := some (.reg .rax), idx := some ⟨.rbx, .W32⟩ }), .near, "8d 0c 98", []),
    (ins .W32 (.lea (r32 .rax) { base := none, idx := none, disp := sym }), .near, "8d 04 25 00 00 00 00", [fx 3 .abs32 0]),
    (ins .W64 (.movsx (.reg (r64 .rax)) (.reg (r32 .rax))), .near, "48 63 c0", []),
    (ins .W64 (.movzx (.reg (r64 .rax)) (.reg (.low .rax .W16))), .near, "48 0f b7 c0", []),
    (ins .W32 (.imul none (.reg (r32 .rax)) (.imm (i64 3))), .near, "6b c0 03", []),
    (ins .W32 (.imul (some (.reg (r32 .rbx))) (.reg (r32 .rax)) (.imm (i64 3))), .near, "6b d8 03", []),
    (ins .W32 (.bswap (r32 .rax)), .near, "0f c8", []),
    (ins .W64 (.push (.imm (i64 1))), .near, "6a 01", []),
    (ins .W64 (.push (.imm (i64 1000))), .near, "68 e8 03 00 00", []),
    (ins .W64 (.push (.imm sym)), .near, "68 00 00 00 00", [fx 1 .abs32s 0]),
    (ins .W16 (.push (.imm (i64 1))), .near, "66 6a 01", []),
    (ins .W64 (.push (.reg (r64 .r12))), .near, "41 54", []),
    (ins .W16 (.push (.reg (.low .rax .W16))), .near, "66 50", []),
    (ins .W64 (.cmpxchg16b (mem .rax)) (lock := true), .near, "f0 48 0f c7 08", []),
    (ins .W32 (.btc (.mem (mem .rbx)) (.reg (r32 .rax))) (lock := true), .near, "f0 0f bb 03", []),
    (ins .W32 (.xadd (.mem (mem .rbx)) (r32 .rax)) (lock := true), .near, "f0 0f c1 03", []),
    (ins .W32 (.btc (.reg (r32 .rax)) (.imm (i64 255))), .near, "0f ba f8 ff", []),
    (ins .W64 (.prefetch .t0 (mem .rax)), .near, "0f 18 08", []),
    -- ADX and BMI2 (GNU `as` 2.41's bytes).
    (ins .W32 (.adcx (r32 .rax) (.reg (r32 .rbx))), .near, "66 0f 38 f6 c3", []),
    (ins .W64 (.adcx (r64 .rax) (.reg (r64 .rbx))), .near, "66 48 0f 38 f6 c3", []),
    (ins .W64 (.adox (r64 .r10) (.reg (r64 .r9))), .near, "f3 4d 0f 38 f6 d1", []),
    (ins .W32 (.adcx (r32 .r8) (.mem (mem .rax))), .near, "66 44 0f 38 f6 00", []),
    (ins .W64 (.adcx (r64 .rax) (.mem (ripE (.sym .got "sym")))), .near,
      "66 48 0f 38 f6 05 00 00 00 00", [fx 6 .gotpcrel (-4)]),
    (ins .W32 (.adcx (r32 .rax) (.mem { base := some (.reg .rbx), idx := none, disp := i64 8, seg := some .fs }))
      (aw := .W32), .near, "64 67 66 0f 38 f6 43 08", []),
    (ins .W32 (.rorx (r32 .rax) (.reg (r32 .rbx)) (i64 3)), .near, "c4 e3 7b f0 c3 03", []),
    (ins .W64 (.rorx (r64 .rax) (.reg (r64 .rbx)) (i64 3)), .near, "c4 e3 fb f0 c3 03", []),
    (ins .W64 (.rorx (r64 .rax) (.reg (r64 .r9)) (i64 3)), .near, "c4 c3 fb f0 c1 03", []),
    (ins .W64 (.rorx (r64 .r9) (.reg (r64 .rbx)) (i64 3)), .near, "c4 63 fb f0 cb 03", []),
    (ins .W32 (.rorx (r32 .r9) (.mem { base := some (.reg .r12), idx := some ⟨.r13, .W32⟩ }) (i64 255)),
      .near, "c4 03 7b f0 0c ac ff", []),
    (ins .W32 (.rorx (r32 .rax) (.reg (r32 .rbx)) (i64 (-1))), .near, "c4 e3 7b f0 c3 ff", []),
    (ins .W32 (.rorx (r32 .rcx) (.mem (ripE (.sym .got "sym"))) (i64 1)), .near,
      "c4 e3 7b f0 0d 00 00 00 00 01", [fx 5 .gotpcrel (-5)]),
    (ins .W32 (.rorx (r32 .rax) (.reg (r32 .rbx)) sym), .near, "c4 e3 7b f0 c3 00", [fx 5 .abs8 0]),
    (ins .W32 (.shlx (r32 .rax) (.reg (r32 .rbx)) (r32 .rcx)), .near, "c4 e2 71 f7 c3", []),
    (ins .W64 (.shlx (r64 .rax) (.reg (r64 .rbx)) (r64 .rcx)), .near, "c4 e2 f1 f7 c3", []),
    (ins .W64 (.shrx (r64 .rax) (.reg (r64 .rbx)) (r64 .r15)), .near, "c4 e2 83 f7 c3", []),
    (ins .W32 (.sarx (r32 .rax) (.reg (r32 .rbx)) (r32 .rcx)), .near, "c4 e2 72 f7 c3", []),
    (ins .W32 (.shlx (r32 .rax) (.mem (mem .rbx)) (r32 .rcx)) (aw := .W32), .near, "67 c4 e2 71 f7 03", []),
    (ins .W32 (.shlx (r32 .rax) (.mem { base := some (.reg .rbx), idx := none, disp := i64 8, seg := some .fs })
      (r32 .rcx)), .near, "64 c4 e2 71 f7 43 08", []),
    (ins .W32 (.mulx (r32 .rcx) (r32 .rax) (.reg (r32 .rbx))), .near, "c4 e2 7b f6 cb", []),
    (ins .W64 (.mulx (r64 .rcx) (r64 .rax) (.reg (r64 .rbx))), .near, "c4 e2 fb f6 cb", []),
    (ins .W64 (.mulx (r64 .rcx) (r64 .rax) (.mem (ripE (.sym .got "sym")))), .near,
      "c4 e2 fb f6 0d 00 00 00 00", [fx 5 .gotpcrel (-4)]),
    -- FMA3 scalar (GNU `as` 2.46's bytes; AT&T `src3, src2, dst`, the AST `dst src2 src3`).
    (sse (.vfmadd132ss (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2))), .near, "c4 e2 71 99 c2", []),
    (sse (.vfmadd132sd (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2))), .near, "c4 e2 f1 99 c2", []),
    (sse (.vfmadd213ss (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2))), .near, "c4 e2 71 a9 c2", []),
    (sse (.vfmadd231sd (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2))), .near, "c4 e2 f1 b9 c2", []),
    (sse (.vfmsub132sd (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2))), .near, "c4 e2 f1 9b c2", []),
    (sse (.vfmsub231ss (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2))), .near, "c4 e2 71 bb c2", []),
    (sse (.vfnmadd213sd (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2))), .near, "c4 e2 f1 ad c2", []),
    (sse (.vfnmadd231ss (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2))), .near, "c4 e2 71 bd c2", []),
    (sse (.vfnmsub132ss (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2))), .near, "c4 e2 71 9f c2", []),
    (sse (.vfnmsub231sd (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2))), .near, "c4 e2 f1 bf c2", []),
    (sse (.vfmadd231sd (.xmm .mm13) (.xmm .mm14) (.avx (.xmm .mm15))), .near, "c4 42 89 b9 ef", []),
    (sse (.vfmadd231sd (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm9))), .near, "c4 c2 f1 b9 c1", []),
    (sse (.vfmadd231sd (.xmm .mm0) (.xmm .mm9) (.avx (.xmm .mm1))), .near, "c4 e2 b1 b9 c1", []),
    (sse (.vfmadd231sd (.xmm .mm9) (.xmm .mm0) (.avx (.xmm .mm1))), .near, "c4 62 f9 b9 c9", []),
    (sse (.vfmadd213ss (.xmm .mm0) (.xmm .mm1) (.mem (mem .rax))), .near, "c4 e2 71 a9 00", []),
    (sse (.vfmadd213ss (.xmm .mm0) (.xmm .mm1)
      (.mem { base := some (.reg .r12), idx := some ⟨.r13, .W32⟩, disp := i64 8 })), .near,
      "c4 82 71 a9 44 ac 08", []),
    (sse (.vfmadd213sd (.xmm .mm0) (.xmm .mm1) (.mem (mem .rax))) (aw := .W32), .near, "67 c4 e2 f1 a9 00", []),
    (sse (.vfmadd213sd (.xmm .mm0) (.xmm .mm1) (.mem { mem .rbx 8 with seg := some .fs })), .near,
      "64 c4 e2 f1 a9 43 08", []),
    (sse (.vfnmsub213sd (.xmm .mm0) (.xmm .mm1) (.mem (ripE (.sym .got "sym")))), .near,
      "c4 e2 f1 af 05 00 00 00 00", [fx 5 .gotpcrel (-4)]),
    (sse (.vfmsub231ss (.xmm .mm0) (.xmm .mm1) (.mem (ripE sym))), .near,
      "c4 e2 71 bb 05 00 00 00 00", [fx 5 .pc32 (-4)]),
    (ins .W64 .endbr64, .near, "f3 0f 1e fa", []),
    (ins .W64 .mfence, .near, "0f ae f0", []),
    (ins .W64 .ud2, .near, "0f 0b", []),
    (ins .W64 .hlt, .near, "f4", []),
    (ins .W64 .leave, .near, "c9", []),
    (ins .W64 .ret, .near, "c3", []),
    (ins .W64 .cwd, .near, "48 99", []),
    (ins .W64 .cbw, .near, "48 98", []),
    (ins .W32 .cbw, .near, "98", []),
    (ins .W16 .cbw, .near, "66 98", []),
    (ins .W64 (.nop 1), .near, "90", []),
    (ins .W64 (.nop 2), .near, "66 90", []),
    (ins .W64 (.nop 3), .near, "0f 1f 00", []),
    (ins .W64 (.nop 4), .near, "0f 1f 40 00", []),
    (ins .W64 (.nop 5), .near, "0f 1f 44 00 00", []),
    (ins .W64 (.nop 6), .near, "66 0f 1f 44 00 00", []),
    (ins .W64 (.nop 7), .near, "0f 1f 80 00 00 00 00", []),
    (ins .W64 (.nop 8), .near, "0f 1f 84 00 00 00 00 00", []),
    (ins .W64 (.nop 9), .near, "66 0f 1f 84 00 00 00 00 00", []),
    (ins .W64 (.nop 10), .near, "66 2e 0f 1f 84 00 00 00 00 00", []),
    (ins .W64 (.nop 11), .near, "66 66 2e 0f 1f 84 00 00 00 00 00", []),
    -- `moffs` forms, for absolute addresses beyond a 32-bit displacement.
    (ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (absMem 0x100000000)))), .near,
      "48 a1 00 00 00 00 01 00 00 00", []),
    (ins .W32 (.mov (.mem (absMem (-0x80000001))) (.reg (r32 .rax))), .near,
      "a3 ff ff ff 7f ff ff ff ff", []),
    (ins .W8 (.mov (.reg (r8 .rax)) (.regOrMem (.mem { absMem 0x123456789 with seg := some .fs }))),
      .near, "64 a0 89 67 45 23 01 00 00 00", []),
    (ins .W16 (.mov (.mem (absMem 0x7fffffffffffffff)) (.reg (.low .rax .W16))), .near,
      "66 a3 ff ff ff ff ff ff ff 7f", []),
    (ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (absMem 0x1234)))), .near,
      "48 8b 04 25 34 12 00 00", []),
    -- `moffs32`: the accumulator and an absolute address at a 32-bit address size (issue #57).
    (ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (absMem (-16))))) (aw := .W32), .near,
      "67 48 a1 f0 ff ff ff", []),
    (ins .W16 (.mov (.reg (.low .rax .W16)) (.regOrMem (.mem (absMem 0x1234)))) (aw := .W32),
      .near, "67 66 a1 34 12 00 00", []),
    (ins .W8 (.mov (.mem { absMem 0xFFFFFFFF with seg := some .gs }) (.reg (r8 .rax))) (aw := .W32),
      .near, "65 67 a2 ff ff ff ff", []),
    (ins .W32 (.mov (.reg (r32 .rcx)) (.regOrMem (.mem (absMem 0x1234)))) (aw := .W32), .near,
      "67 8b 0c 25 34 12 00 00", []),
    (ins .W16 .leave, .near, "66 c9", []),
    (ins .W64 .leave, .near, "c9", []),
    -- A branch displacement given as an unanchored symbol is an absolute value.
    (ins .W64 (.jmp (.rel sym) false), .near, "e9 00 00 00 00", [fx 1 .abs32s 0]),
    (ins .W64 (.call (.rel (symPlus 4)) false), .near, "e8 00 00 00 00", [fx 1 .abs32s 4]),
    (ins .W64 (.jmp (.rel (ripRel sym)) false), .near, "e9 00 00 00 00", [fx 1 .pc32 (-4)]),
    -- Bit tests.
    (ins .W16 (.bt (.reg (.low .rbx .W16)) (.reg (.low .rax .W16))), .near, "66 0f a3 c3", []),
    (ins .W32 (.bts (.mem (mem .rax)) (.reg (r32 .rax))), .near, "0f ab 00", []),
    (ins .W64 (.btr (.mem (mem .r8)) (.reg (r64 .rax))), .near, "49 0f b3 00", []),
    (ins .W16 (.bt (.reg (.low .rax .W16)) (.imm (i64 3))), .near, "66 0f ba e0 03", []),
    (ins .W32 (.bts (.mem (mem .rax)) (.imm (i64 255))), .near, "0f ba 28 ff", []),
    (ins .W64 (.btr (.mem (mem .rax)) (.imm (i64 7))), .near, "48 0f ba 30 07", []),
    (ins .W32 (.bts (.mem (mem .rax)) (.imm (i64 1))) (lock := true), .near, "f0 0f ba 28 01", []),
    (ins .W32 (.btr (.mem (mem .rax)) (.reg (r32 .rax))) (lock := true), .near, "f0 0f b3 00", []),
    -- notrack (`3E`, before `67`).
    (ins .W64 (.jmp (.reg (r64 .rax)) true), .near, "3e ff e0", []),
    (ins .W64 (.call (.reg (r64 .r11)) true), .near, "3e 41 ff d3", []),
    (ins .W64 (.jmp (.mem (mem .rax)) true) (aw := .W32), .near, "3e 67 ff 20", []),
    -- Relocation modifiers (bytes and relocations as GNU `as` emits them).
    (ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (ripE (.sym .got "sym"))))), .near,
      "48 8b 05 00 00 00 00", [fx 3 .rexGotpcrelx (-4)]),
    (ins .W32 (.mov (.reg (r32 .rax)) (.regOrMem (.mem (ripE (.sym .got "sym"))))), .near,
      "8b 05 00 00 00 00", [fx 2 .gotpcrelx (-4)]),
    (ins .W32 (.mov (.reg (r32 .r8)) (.regOrMem (.mem (ripE (.sym .got "sym"))))), .near,
      "44 8b 05 00 00 00 00", [fx 3 .rexGotpcrelx (-4)]),
    (ins .W64 (.lea (r64 .rax) (ripE (.sym .got "sym"))), .near, "48 8d 05 00 00 00 00", [fx 3 .gotpcrel (-4)]),
    (ins .W64 (.mov (.mem (ripE (.sym .got "sym"))) (.reg (r64 .rax))), .near, "48 89 05 00 00 00 00", [fx 3 .gotpcrel (-4)]),
    (ins .W16 (.add (.reg (.low .rax .W16)) (.regOrMem (.mem (ripE (.sym .got "sym"))))), .near,
      "66 03 05 00 00 00 00", [fx 3 .gotpcrel (-4)]),
    (ins .W64 (.call (.mem (ripE (.sym .got "sym"))) false), .near, "ff 15 00 00 00 00", [fx 2 .gotpcrelx (-4)]),
    (ins .W64 (.jmp (.mem (ripE (.sym .got "sym"))) true), .near, "3e ff 25 00 00 00 00", [fx 3 .gotpcrelx (-4)]),
    -- (A 64-bit `push` of a GOT slot is unsupported: `as` 2.41 and 2.46 relocate it differently.)
    (ins .W16 (.push (.regOrMem (.mem (ripE (.sym .got "sym"))))), .near, "66 ff 35 00 00 00 00", [fx 3 .gotpcrel (-4)]),
    (ins .W64 (.pop (.mem (ripE (.sym .got "sym")))), .near, "8f 05 00 00 00 00", [fx 2 .gotpcrel (-4)]),
    (ins .W64 (.add (.mem (ripE (.sym .got "sym"))) (.imm (i64 1))), .near, "48 83 05 00 00 00 00 01", [fx 3 .gotpcrel (-5)]),
    (ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (ripE (.add (.sym .got "sym") (i64 4)))))), .near,
      "48 8b 05 00 00 00 00", [fx 3 .rexGotpcrelx 0]),
    (ins .W64 (.call (.rel (ripRel (.sym .plt "sym"))) false), .near, "e8 00 00 00 00", [fx 1 .plt32 (-4)]),
    (ins .W64 (.jmp (.rel (ripRel (.add (.sym .plt "sym") (i64 4)))) false), .near, "e9 00 00 00 00", [fx 1 .plt32 0]),
    (ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (ripE (.sym .gottpoff "sym"))))), .near,
      "48 8b 05 00 00 00 00", [fx 3 .gottpoff (-4)]),
    (ins .W64 (.mov (.reg (r64 .r15)) (.regOrMem (.mem (ripE (.add (.sym .gottpoff "sym") (i64 8)))))), .near,
      "4c 8b 3d 00 00 00 00", [fx 3 .gottpoff 4]),
    (ins .W64 (.add (.reg (r64 .rax)) (.regOrMem (.mem (ripE (.sym .gottpoff "sym"))))), .near,
      "48 03 05 00 00 00 00", [fx 3 .gottpoff (-4)]),
    (ins .W64 (.add (.reg (r64 .rsp)) (.regOrMem (.mem (ripE (.sym .gottpoff "sym"))))), .near,
      "48 03 25 00 00 00 00", [fx 3 .gottpoff (-4)]),
    (ins .W64 (.lea (r64 .rdi) (ripE (.sym .tlsgd "sym"))), .near, "48 8d 3d 00 00 00 00", [fx 3 .tlsgd (-4)]),
    (ins .W64 (.lea (r64 .rdi) (ripE (.add (.sym .tlsgd "sym") (i64 4)))), .near, "48 8d 3d 00 00 00 00", [fx 3 .tlsgd 0]),
    (ins .W64 (.lea (r64 .rdi) (ripE (.sym .tlsld "sym"))), .near, "48 8d 3d 00 00 00 00", [fx 3 .tlsld (-4)]),
    (ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem { absE (.sym .tpoff "sym") with seg := some .fs }))), .near,
      "64 48 8b 04 25 00 00 00 00", [fx 5 .tpoff32 0]),
    (ins .W64 (.mov (.reg (r64 .rax)) (.imm (.sym .tpoff "sym"))), .near, "48 c7 c0 00 00 00 00", [fx 3 .tpoff32 0]),
    (ins .W64 (.lea (r64 .rdx) (memE .rax (.sym .dtpoff "sym"))), .near, "48 8d 90 00 00 00 00", [fx 3 .dtpoff32 0]) ]

/-- Failures of the byte tests. -/
def byteFailures : List String :=
  byteTests.filterMap fun (i, bs, want, wantFx) =>
    let att := Kraken.X64.ATT.instr i
    match encode i bs with
    | .error e => some s!"{att}: {e}"
    | .ok f =>
      let selfFx := f.fixups.filter (·.symbol = "SELF")
      let bytes := match ({ f with fixups := selfFx } : Fragment).resolve (fun _ => some 0x1000) 0x1000 with
        | .ok b => b
        | .error _ => []
      let rest := f.fixups.filter (·.symbol ≠ "SELF")
      if bytes == parseHexBytes want && rest == wantFx then none
      else some s!"{att}: got [{hex bytes}] {repr rest}, want [{want}] {repr wantFx}"

/-! ### The PC-relative TLS forms and the GOT push

The boundary `Encode.modifierCheck` draws (part of `encodeChecks`, so `lower` and `encodeNorm`
share it): `@gottpoff` only in `movq`/`addq sym@gottpoff(%rip), %r64`, `@tlsgd`/`@tlsld` only in
`leaq sym@tlsgd(%rip), %rdi` (the forms GNU `as` 2.46 accepts), and no 64-bit `push` of a GOT
slot. -/

/-- Whether `e` is the unencodable error for modifier `m`. -/
def isModErr {α} (m : SymModifier) : Except EncodeError α → Bool
  | .error (.modifierField m' _) => m' == m
  | _ => false

def encodes (i : Instr) : Bool := encode i matches .ok _

/-- `@gottpoff` through `lower`: the accepted forms, at any addend and into any 64-bit register,
and a sample of the refused ones. -/
def tlsGottpoffOk : Bool :=
  let gt (k : Int := 0) : AddrExpr := ripE (.add (.sym .gottpoff "t") (i64 k))
  let refusedForms : List Instr := [
    ins .W32 (.mov (.reg (r32 .rax)) (.regOrMem (.mem (gt)))),
    ins .W16 (.add (.reg (.low .rax .W16)) (.regOrMem (.mem (gt)))),
    ins .W8 (.mov (.reg (r8 .rcx)) (.regOrMem (.mem (gt)))),
    ins .W64 (.mov (.mem (gt)) (.reg (r64 .rax))),
    ins .W64 (.add (.mem (gt 4)) (.reg (r64 .rax))),
    ins .W64 (.add (.mem (gt)) (.imm (i64 1))),
    ins .W64 (.sub (.reg (r64 .rax)) (.regOrMem (.mem (gt)))),
    ins .W64 (.cmp (.reg (r64 .rax)) (.regOrMem (.mem (gt)))),
    ins .W64 (.adc (.reg (r64 .rax)) (.regOrMem (.mem (gt)))),
    ins .W64 (.test (.mem (gt)) (.reg (r64 .rax))),
    ins .W64 (.lea (r64 .rax) (gt)),
    ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (gt)))) (aw := .W32),
    ins .W64 (.add (.reg (r64 .rax)) (.regOrMem (.mem (gt 8)))) (aw := .W32),
    ins .W64 (.push (.regOrMem (.mem (gt)))),
    ins .W64 (.pop (.mem (gt))),
    ins .W64 (.call (.mem (gt)) false),
    ins .W64 (.movsx (.reg (r64 .rax)) (.mem (gt)) (w' := .W32)),
    ins .W64 (.imul none (.reg (r64 .rax)) (.regOrMem (.mem (gt)))),
    ins .W64 (.xadd (.mem (gt)) (r64 .rcx)),
    ins .W64 (.adcx (r64 .rax) (.mem (gt))),
    ins .W64 (.mulx (r64 .rax) (r64 .rbx) (.mem (gt))),
    ins .W32 (.rorx (r32 .rax) (.mem (gt)) (i64 1)),
    sse (.movdqu (.avx (.xmm .mm1)) (.mem (gt))),
    sse (.movIn .W64 (.xmm .mm9) (.mem (gt))),
    sse (.cvtsi2sd .W64 (.xmm .mm0) (.mem (gt))),
    ins .W64 (.jmp (.rel (ripRel (.sym .gottpoff "t"))) false),
    ins .W64 (.call (.rel (ripRel (.sym .gottpoff "t"))) false)]
  let withSeg := ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem { gt 0 with seg := some .fs })))
  ([Reg64.rax, .rsp, .rdi, .r9, .r12, .r15].all fun r =>
    encodes (ins .W64 (.mov (.reg (r64 r)) (.regOrMem (.mem (gt))))) &&
    encodes (ins .W64 (.mov (.reg (r64 r)) (.regOrMem (.mem (gt 8))))) &&
    encodes (ins .W64 (.add (.reg (r64 r)) (.regOrMem (.mem (gt (-12))))))) &&
  refusedForms.all (fun i => isModErr .gottpoff (encode i) &&
    checkInstr [.adx, .bmi2] i matches .error (.unencodable (.modifierField ..))) &&
  -- `as` accepts a segment override on the load; the encoder doesn't support it.
  encode withSeg matches .error (.unsupported _) &&
  checkInstr [] withSeg matches .error (.unsupported (.unsupported _)) &&
  encode (ins .W64 (.add (.reg (r64 .r9)) (.regOrMem (.mem { gt 8 with seg := some .gs })))) matches .error (.unsupported _)

/-- `@tlsgd` and `@tlsld` through `lower`: `leaq sym@MOD+k(%rip), %rdi` and a sample of the
refused forms. -/
def tlsGdLdOk : Bool :=
  [SymModifier.tlsgd, .tlsld].all fun m =>
    let a (k : Int := 0) : AddrExpr := ripE (.add (.sym m "t") (i64 k))
    let refusedForms : List Instr := [
      ins .W64 (.lea (r64 .rax) (a)),
      ins .W64 (.lea (r64 .r15) (a 8)),
      ins .W32 (.lea (r32 .rdi) (a)),
      ins .W16 (.lea (.low .rdi .W16) (a)),
      ins .W64 (.lea (r64 .rdi) (a)) (aw := .W32),
      ins .W64 (.mov (.reg (r64 .rdi)) (.regOrMem (.mem (a)))),
      ins .W64 (.add (.reg (r64 .rdi)) (.regOrMem (.mem (a)))),
      ins .W64 (.mov (.mem (a)) (.reg (r64 .rdi))),
      ins .W64 (.push (.regOrMem (.mem (a)))),
      ins .W64 (.call (.mem (a)) false),
      ins .W32 (.adox (r32 .rax) (.mem (a))),
      ins .W64 (.shlx (r64 .rdx) (.mem (a)) (r64 .r14)),
      sse (.movdqu (.avx (.xmm .mm1)) (.mem (a))),
      sse (.addsd (.xmm .mm0) (.mem (a))),
      ins .W64 (.jmp (.rel (ripRel (.sym m "t"))) false)]
    encodes (ins .W64 (.lea (r64 .rdi) (a))) && encodes (ins .W64 (.lea (r64 .rdi) (a 8))) &&
    encodes (ins .W64 (.lea (r64 .rdi) (a (-2 ^ 31)))) &&
    refusedForms.all (fun i => isModErr m (encode i) &&
      checkInstr [.adx, .bmi2] i matches .error (.unencodable (.modifierField ..))) &&
    -- A segment override on `lea` (`as` warns that it is ineffectual).
    checkInstr [] (ins .W64 (.lea (r64 .rdi) { a 0 with seg := some .fs })) matches .error (.unencodable _)

/-- The same boundary on `NormInstr`s built directly, without `lower`, including the shapes
`lower` doesn't produce (an anchored TLS immediate or branch target, another base, an index). -/
def tlsNormOk : Bool :=
  let r (n : Reg64) : Arg Value := .reg ⟨.W64, .low n .W64⟩
  let v (m : SymModifier) (k : Int := 0) : Value := .sym "t" k (some .finish) (some m)
  let rip (m : SymModifier) (k : Int := 0) (seg : Option Segment := none) : Arg Value :=
    .mem { base := some .rip, index := none, disp := v m k, seg }
  let other (m : SymModifier) : List (Arg Value) := [
    .mem { base := some (.reg .rbx), index := none, disp := v m },
    .mem { base := some .rip, index := some ⟨.rcx, .W8⟩, disp := v m },
    .mem { base := none, index := none, disp := v m }]
  let ok (n : NormInstr Value) := encodeNorm .near n matches .ok _
  ok { mnem := .mov, args := [r .rax, rip .gottpoff] } &&
  ok { mnem := .mov, args := [r .rsp, rip .gottpoff 12] } &&
  ok { mnem := .alu .add, args := [r .r15, rip .gottpoff (-4)] } &&
  ok { mnem := .lea, args := [r .rdi, rip .tlsgd] } &&
  ok { mnem := .lea, args := [r .rdi, rip .tlsld 4] } &&
  ([{ mnem := .mov, args := [rip .gottpoff, r .rax] },
    { mnem := .alu .sub, args := [r .rax, rip .gottpoff] },
    { mnem := .alu .add, args := [rip .gottpoff, r .rax] },
    { mnem := .mov, size := .W32, args := [.reg ⟨.W32, .low .rax .W32⟩, rip .gottpoff] },
    { mnem := .mov, addr := .W32, args := [r .rax, rip .gottpoff] },
    { mnem := .lea, args := [r .rax, rip .gottpoff] },
    { mnem := .lea, args := [r .rdi, rip .gottpoff] },
    { mnem := .mov, args := [r .rax, .imm (v .gottpoff)] },
    { mnem := .push, args := [.imm (v .gottpoff)] },
    { mnem := .jmp, args := [.imm (v .gottpoff)] },
    { mnem := .adx .adcx, args := [r .rax, rip .gottpoff] },
    { mnem := .sseMov .movups, args := [.xmm 0, rip .gottpoff] },
    { mnem := .mulx, args := [r .rax, r .rcx, rip .gottpoff] }] ++
   (other .gottpoff).map (fun a => { mnem := .mov, args := [r .rax, a] })
   : List (NormInstr Value)).all (isModErr .gottpoff <| encodeNorm .near ·) &&
  encodeNorm .near { mnem := .mov, args := [r .rax, rip .gottpoff 0 (some .gs)] } matches .error (.unsupported _) &&
  [SymModifier.tlsgd, .tlsld].all (fun m =>
    ([{ mnem := .lea, args := [r .rax, rip m] },
      { mnem := .lea, size := .W32, args := [.reg ⟨.W32, .low .rdi .W32⟩, rip m] },
      { mnem := .lea, addr := .W32, args := [r .rdi, rip m] },
      { mnem := .lea, args := [r .rdi, rip m 0 (some .fs)] },
      { mnem := .mov, args := [r .rdi, rip m] },
      { mnem := .alu .add, args := [r .rdi, rip m] },
      { mnem := .call, args := [rip m] },
      { mnem := .call, args := [.imm (v m)] },
      { mnem := .push, args := [.imm (v m)] },
      { mnem := .sseMov .movups, args := [.xmm 0, rip m] }] ++
     (other m).map (fun a => { mnem := .lea, args := [r .rdi, a] })
     : List (NormInstr Value)).all (isModErr m <| encodeNorm .near ·))

/-- A 64-bit `push` of a GOT slot is unsupported (GNU `as` 2.41 gives it `R_X86_64_GOTPCREL`,
2.46 `R_X86_64_GOTPCRELX`); a 16-bit `push`, `pop` and other pushes are unchanged. -/
def pushGotOk : Bool :=
  let g (k : Int := 0) : AddrExpr := ripE (.add (.sym .got "s") (i64 k))
  let gotMem : Arg Value := .mem { base := some .rip, index := none, disp := .sym "s" 0 (some .finish) (some .got) }
  encode (ins .W64 (.push (.regOrMem (.mem (g))))) matches .error (.unsupported _) &&
  encode (ins .W64 (.push (.regOrMem (.mem (g 8))))) matches .error (.unsupported _) &&
  encode (ins .W64 (.push (.regOrMem (.mem (g)))) (aw := .W32)) matches .error (.unsupported _) &&
  checkInstr [] (ins .W64 (.push (.regOrMem (.mem (g))))) matches .error (.unsupported (.unsupported _)) &&
  encodeNorm .near { mnem := .push, args := [gotMem] } matches .error (.unsupported _) &&
  encodeNorm .near { mnem := .push, size := .W16, args := [gotMem] } matches .ok _ &&
  encodes (ins .W16 (.push (.regOrMem (.mem (g))))) &&
  encodes (ins .W64 (.pop (.mem (g)))) && encodes (ins .W64 (.pop (.mem (g 8))) (aw := .W32)) &&
  encodes (ins .W64 (.push (.regOrMem (.mem (ripE (.sym .plt "s")))))) &&
  encodes (ins .W64 (.push (.regOrMem (.mem (ripE sym))))) &&
  encodes (ins .W64 (.call (.mem (g)) false))

open X86Asm.Decode in
/-- Decoder, resolver and encoder edge cases. -/
def edgeFailures : List String :=
  let dec (s : String) := (decodeList (parseHexBytes s)).toOption
  let insn (s : String) := (dec s).map (·.1)
  let rax : Arg Value := .reg ⟨.W64, .low .rax .W64⟩
  let res32 (k : RelocKind) (a : Int) : Option (List UInt8) :=
    (({ bytes := [0, 0, 0, 0], fixups := [{ offset := 0, kind := k, symbol := "s", addend := 0 }] }
      : Fragment).resolve (fun _ => some a) 0).toOption
  let res8 (a : Int) : Option (List UInt8) :=
    (({ bytes := [0], fixups := [{ offset := 0, kind := .abs8, symbol := "s", addend := 0 }] }
      : Fragment).resolve (fun _ => some a) 0).toOption
  let res16 (a : Int) : Option (List UInt8) :=
    (({ bytes := [0, 0], fixups := [{ offset := 0, kind := .abs16, symbol := "s", addend := 0 }] }
      : Fragment).resolve (fun _ => some a) 0).toOption
  -- PC-relative fields at offset 0 of a fragment at 0: the value is `S + A`.
  let res16pc (a : Int) : Option (List UInt8) :=
    (({ bytes := [0, 0], fixups := [{ offset := 0, kind := .pc16, symbol := "s", addend := 0 }] }
      : Fragment).resolve (fun _ => some a) 0).toOption
  let res8pc (a : Int) : Option (List UInt8) :=
    (({ bytes := [0], fixups := [{ offset := 0, kind := .pc8, symbol := "s", addend := 0 }] }
      : Fragment).resolve (fun _ => some a) 0).toOption
  let bytesOf (i : Instr) : Option (List UInt8) := (encode i).toOption.map (·.bytes)
  let far : Mem Value := { base := none, index := none, disp := .const (2 ^ 63) }
  let checks : List (String × Bool) := [
    ("movabs immediate 2^63 is rejected",
      encodeNorm .near { mnem := .mov, size := .W64, args := [rax, .imm (.const (2 ^ 63))] }
        matches .error (.immOutOfRange ..)),
    ("movabs immediate 2^64 + 1 is rejected",
      encodeNorm .near { mnem := .mov, size := .W64, args := [rax, .imm (.const (2 ^ 64 + 1))] }
        matches .error (.immOutOfRange ..)),
    ("movabs immediate -2^63 is accepted",
      encodeNorm .near { mnem := .mov, size := .W64, args := [rax, .imm (.const (-2 ^ 63))] }
        matches .ok _),
    ("moffs address 2^63 is rejected",
      encodeNorm .near { mnem := .mov, size := .W64, args := [rax, .mem far] }
        matches .error (.dispOutOfRange _)),
    ("a non-accumulator absolute load beyond 32 bits is rejected",
      encode (ins .W64 (.mov (.reg (r64 .rbx)) (.regOrMem (.mem (absMem 0x100000000)))))
        matches .error (.dispOutOfRange _)),
    ("32-bit leave is rejected", encode (ins .W32 .leave) matches .error (.invalidOperands _)),
    ("a short branch with an absolute symbolic displacement is unsupported",
      encode (ins .W64 (.jmp (.rel sym) false)) .short matches .error (.unsupported _)),
    -- Scalar SSE: the mandatory prefix selects the form; the others are refused.
    ("addsd, addss and addps decode", dec "f2 0f 58 ca" != none ∧ dec "f3 0f 58 ca" != none ∧
      dec "0f 58 ca" != none),
    ("66 0F 58 (addpd) doesn't decode", dec "66 0f 58 ca" == none),
    ("F3/F2 0F 2E (ucomiss with a rep prefix) doesn't decode",
      dec "f3 0f 2e c1" == none ∧ dec "f2 0f 2f c1" == none),
    ("0F 51 (sqrtps) and 0F 5A (cvtps2pd) don't decode", dec "0f 51 c1" == none ∧ dec "0f 5a c1" == none),
    ("0F 2A and 66 0F 2C (MMX conversions) don't decode",
      dec "0f 2a c0" == none ∧ dec "66 0f 2c c0" == none),
    ("66 F2 0F 2A (both prefixes) doesn't decode", dec "66 f2 0f 2a c0" == none),
    ("REX.W on addsd doesn't decode", dec "f2 48 0f 58 ca" == none),
    ("cvtsi2sd reads a 32-bit source without REX.W and a 64-bit one with it",
      (insn "f2 0f 2a c0").map (·.size) == some .W32 ∧ (insn "f2 48 0f 2a c0").map (·.size) == some .W64),
    ("lock ret doesn't decode", dec "f0 c3" == none),
    ("lock add to a register doesn't decode", dec "f0 01 c3" == none),
    ("lock cmp doesn't decode", dec "f0 39 03" == none),
    ("lock add to memory decodes", dec "f0 01 03" != none),
    -- Malformed VEX (SDM Vol. 2A, 2.3): the encoder never writes these, so only raw bytes test
    -- the decoder's checks. `c4 e2 72 f7 c3` is `sarx %ecx, %ebx, %eax`, `c4 c3 7b f0 c5 07`
    -- `rorx $7, %r13d, %eax`.
    ("VEX sarx and rorx decode", dec "c4 e2 72 f7 c3" != none ∧ dec "c4 c3 7b f0 c5 07" != none),
    ("VEX.L = 1 doesn't decode", dec "c4 e2 76 f7 c3" == none ∧ dec "c4 c3 7f f0 c5 07" == none),
    ("rorx with VEX.vvvv ≠ 1111 doesn't decode",
      dec "c4 c3 73 f0 c5 07" == none ∧ dec "c4 c3 03 f0 c5 07" == none),
    ("a REX, 66, F2, F3 or lock before VEX doesn't decode",
      ["40", "48", "41", "66", "f2", "f3", "f0"].all fun p =>
        dec (p ++ " c4 e2 72 f7 c3") == none ∧ dec (p ++ " c4 c3 7b f0 c5 07") == none),
    ("a segment or 67 prefix before VEX decodes",
      dec "64 c4 e2 72 f7 03" != none ∧ dec "67 c4 e2 72 f7 03" != none),
    -- FMA3: `c4 e2 f1 b9 c2` is `vfmadd231sd %xmm2, %xmm1, %xmm0`.
    ("VEX FMA decodes", dec "c4 e2 f1 b9 c2" != none ∧ dec "c4 e2 71 9f c2" != none),
    ("FMA with VEX.L = 1 doesn't decode", dec "c4 e2 f5 b9 c2" == none ∧ dec "c4 e2 75 9f c2" == none),
    ("FMA without the 66 VEX.pp doesn't decode",
      dec "c4 e2 f0 b9 c2" == none ∧ dec "c4 e2 f2 b9 c2" == none ∧ dec "c4 e2 f3 b9 c2" == none),
    ("FMA outside map 0F38 doesn't decode", dec "c4 e1 f1 b9 c2" == none ∧ dec "c4 e3 f1 b9 c2 00" == none),
    ("the packed and other 0F38 FMA opcodes don't decode",
      ["98", "a8", "b8", "96", "a6", "b6", "9a", "9c", "9e", "a0", "b0", "c0"].all fun o =>
        dec ("c4 e2 71 " ++ o ++ " c2") == none),
    ("a REX, 66, F2, F3 or lock before an FMA VEX prefix doesn't decode",
      ["40", "48", "44", "66", "f2", "f3", "f0"].all fun p => dec (p ++ " c4 e2 f1 b9 c2") == none),
    ("FMA W selects sd", (insn "c4 e2 f1 b9 c2").map (·.mnem) == some (.fma .fmadd .o231 true) ∧
      (insn "c4 e2 71 b9 c2").map (·.mnem) == some (.fma .fmadd .o231 false)),
    ("0F 38 F6 needs 66 or F3",
      dec "66 0f 38 f6 c3" != none ∧ dec "f3 0f 38 f6 c3" != none ∧ dec "0f 38 f6 c3" == none ∧
        dec "f2 0f 38 f6 c3" == none),
    ("xchg %rax, %rcx (87 /r) decodes canonically", insn "48 87 c8" == insn "48 91" ∧ insn "48 91" != none),
    ("xchg %ax, %cx (87 /r) decodes canonically", insn "66 87 c8" == insn "66 91" ∧ insn "66 91" != none),
    ("66 0F D6 register form is movq", insn "66 0f d6 c1" == insn "f3 0f 7e c8" ∧ dec "66 0f d6 c1" != none),
    ("67 A1 decodes", dec "67 a1 00 00 00 80" != none),
    ("66 C9 decodes to a 16-bit leave",
      dec "66 c9" == some ({ mnem := .leave, size := .W16 }, 2)),
    ("decode reads at an offset",
      (decode (ByteArray.mk #[0x90, 0xc3, 0x90]) 1).toOption == some ({ mnem := .ret }, 1)),
    ("decode at the end is truncated", decode (ByteArray.mk #[0x90]) 1 matches .error .truncated),
    ("R_X86_64_32S accepts an unsigned spelling of a sign-extended address",
      res32 .abs32s 0xffffffff80000000 == some [0, 0, 0, 0x80]),
    ("R_X86_64_32S rejects 0x80000000",
      res32 .abs32s 0x80000000 == none),
    ("R_X86_64_32 accepts a negative spelling of a 32-bit address",
      res32 .abs32 (-2 ^ 64 + 0xfffffffe) == some [0xfe, 0xff, 0xff, 0xff]),
    ("a PC-relative displacement wraps around the address space",
      (do
        let f ← (encode (ins .W64 (.jmp (.rel (ripRel (.label "t"))) false))).toOption
        (f.resolve (fun _ => some 0x10) 0xfffffffffffffff0).toOption) == some [0xe9, 27, 0, 0, 0]),
    ("R_X86_64_8 accepts 0xffffffffffffffff", res8 0xffffffffffffffff == some [0xff]),
    ("R_X86_64_8 accepts 255 and -128", res8 255 == some [0xff] ∧ res8 (-128) == some [0x80]),
    ("R_X86_64_8 rejects 256", res8 256 == none),
    ("32-bit lea with an unsigned displacement",
      bytesOf (ins .W32 (.lea (r32 .rcx) { base := some (.reg .rax), idx := none, disp := i64 0xffffffff }))
        == some [0x8d, 0x48, 0xff]),
    ("16-bit lea with an unsigned displacement",
      bytesOf (ins .W16 (.lea (.low .rcx .W16) { base := some (.reg .rax), idx := none, disp := i64 0x80000000 }))
        == some [0x66, 0x8d, 0x88, 0, 0, 0, 0x80]),
    ("64-bit lea with an unsigned displacement is rejected",
      encode (ins .W64 (.lea (r64 .rcx) { base := some (.reg .rax), idx := none, disp := i64 0xffffffff }))
        matches .error (.dispOutOfRange _)),
    ("movabs of a symbol on request",
      (encode (ins .W64 (.mov (.reg (r64 .r11)) (.imm (symPlus 8)))) .near (movabs := true)).toOption.map
        (fun f => (f.bytes, f.fixups)) ==
        some ([0x49, 0xbb, 0, 0, 0, 0, 0, 0, 0, 0],
              [{ offset := 2, kind := .abs64, symbol := "sym", addend := 8 }])),
    ("movabs of a small constant on request",
      (encode (ins .W64 (.mov (.reg (r64 .rax)) (.imm (i64 1)))) .near (movabs := true)).toOption.map
        (·.bytes) == some [0x48, 0xb8, 1, 0, 0, 0, 0, 0, 0, 0]),
    ("a symbolic mov defaults to the small code model",
      (encode (ins .W64 (.mov (.reg (r64 .r11)) (.imm sym)))).toOption.map (·.bytes) ==
        some [0x49, 0xc7, 0xc3, 0, 0, 0, 0]),
    ("32-bit lea displacement 2^32 is rejected",
      encode (ins .W32 (.lea (r32 .rcx) { base := some (.reg .rax), idx := none, disp := i64 (2 ^ 32) }))
        matches .error (.dispOutOfRange _)),
    ("32-bit lea displacement given as a sum",
      bytesOf (ins .W32 (.lea (r32 .rcx) (memE .rax (.add (i64 0x7fffffff) (i64 0x80000000)))))
        == some [0x8d, 0x48, 0xff]),
    ("a negated 32-bit address displacement",
      bytesOf (ins .W32 (.mov (.reg (r32 .rbx)) (.regOrMem (.mem (memE .rax (i64 (-2147483649))))))
        (aw := .W32)) == some [0x67, 0x8b, 0x98, 0xff, 0xff, 0xff, 0x7f]),
    ("movb $-128", bytesOf (ins .W8 (.mov (.reg (r8 .rax)) (.imm (i64 (-128))))) == some [0xb0, 0x80]),
    ("movb $-129 is rejected", encode (ins .W8 (.mov (.reg (r8 .rax)) (.imm (i64 (-129)))))
      matches .error (.immOutOfRange ..)),
    ("addl $-4294967295 is rejected", encode (ins .W32 (.add (.reg (r32 .r15)) (.imm (i64 (-4294967295)))))
      matches .error (.immOutOfRange ..)),
    ("addl $4294967295 is imm8 -1", bytesOf (ins .W32 (.add (.reg (r32 .r15)) (.imm (i64 4294967295))))
      == some [0x41, 0x83, 0xc7, 0xff]),
    ("movb $-256 is rejected", encode (ins .W8 (.mov (.reg (r8 .rax)) (.imm (i64 (-256)))))
      matches .error (.immOutOfRange ..)),
    ("pshufd $-1", bytesOf (sse (.pshufd (.avx (.xmm .mm1)) (.avx (.xmm .mm0)) (i64 (-1)))) ==
      some [0x66, 0x0f, 0x70, 0xc8, 0xff]),
    ("pshufd $-129 is rejected", encode (sse (.pshufd (.avx (.xmm .mm1)) (.avx (.xmm .mm0)) (i64 (-129))))
      matches .error (.immOutOfRange ..)),
    ("rorx $-129 and $256 are rejected",
      encode (ins .W32 (.rorx (r32 .rax) (.reg (r32 .rbx)) (i64 (-129)))) matches .error (.immOutOfRange ..) ∧
      encode (ins .W32 (.rorx (r32 .rax) (.reg (r32 .rbx)) (i64 256))) matches .error (.immOutOfRange ..)),
    -- The PC-relative TLS modifiers only in their psABI forms (`tlsForm`; the forms GNU `as`
    -- 2.46 accepts), through `lower` and at the `NormInstr` boundary.
    ("@gottpoff only in movq/addq sym@gottpoff(%rip), %r64", tlsGottpoffOk),
    ("@tlsgd/@tlsld only in leaq sym@tlsgd(%rip), %rdi", tlsGdLdOk),
    ("the TLS forms are checked at the NormInstr boundary", tlsNormOk),
    ("a 64-bit push of a GOT slot is unsupported, a 16-bit one and pop are not", pushGotOk),
    -- Outside a `%rip`-relative displacement `lower` refuses a TLS reference itself, with the
    -- same error as `modifierCheck` (not `unsupportedExpr`/`unsupported`).
    ("TLS references outside (%rip) are unencodable",
      [(SymModifier.gottpoff, ins .W64 (.mov (.reg (r64 .rax)) (.imm (.sym .gottpoff "t")))),
       (.gottpoff, ins .W64 (.add (.reg (r64 .rax)) (.imm (.sub (.sym .gottpoff "t") (i64 4))))),
       (.gottpoff, ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (memE .rax (.sym .gottpoff "t")))))),
       (.gottpoff, ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (memE .rax (ripRel (.sym .gottpoff "t"))))))),
       (.gottpoff, ins .W64 (.jmp (.rel (.sym .gottpoff "t")) false)),
       (.tlsgd, ins .W64 (.push (.imm (.sym .tlsgd "t")))),
       (.tlsgd, ins .W64 (.lea (r64 .rdi) (memE .rbx (.sym .tlsgd "t")))),
       (.tlsld, ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (absE (.add (.sym .tlsld "t") (i64 4))))))),
       (.tlsld, ins .W64 (.call (.rel (.sym .tlsld "t")) false))].all fun (m, i) =>
        isModErr m (encode i) && checkInstr [] i matches .error (.unencodable (.modifierField ..))),
    ("shl $-1 is rejected", encode (ins .W32 (.shl (.reg (r32 .rax)) (.imm8 (i64 (-1)))))
      matches .error (.immOutOfRange ..)),
    ("R_X86_64_8 bit-field range", res8 (-256) == some [0] ∧ res8 (-257) == none ∧ res8 (-129) == some [0x7f]),
    ("R_X86_64_16 bit-field range", res16 (-65536) == some [0, 0] ∧ res16 (-65537) == none ∧
      res16 (-32769) == some [0xff, 0x7f] ∧ res16 65536 == none),
    ("movabs of a symbolic absolute load",
      (encode (ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (absE sym)))))
        .near (movabs := true)).toOption.map (fun f => (f.bytes, f.fixups)) ==
        some ([0x48, 0xa1, 0, 0, 0, 0, 0, 0, 0, 0], [{ offset := 2, kind := .abs64, symbol := "sym", addend := 0 }])),
    ("a symbolic absolute load defaults to the small code model",
      (encode (ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (absE sym)))))).toOption.map
        (·.fixups) == some [{ offset := 4, kind := .abs32s, symbol := "sym", addend := 0 }]),
    ("addr32 movl sym, %eax is moffs32, R_X86_64_32 after 67 A1 (issue #57)",
      (encode (ins .W32 (.mov (.reg (r32 .rax)) (.regOrMem (.mem (absE sym)))) (aw := .W32))).toOption.map
        (fun f => (f.bytes, f.fixups)) ==
        some ([0x67, 0xa1, 0, 0, 0, 0], [{ offset := 2, kind := .abs32, symbol := "sym", addend := 0 }])),
    ("addr32 movl %eax, %fs:sym+8 is moffs32 (issue #57)",
      (encode (ins .W32 (.mov (.mem { absE (.add sym (i64 8)) with seg := some .fs }) (.reg (r32 .rax)))
        (aw := .W32))).toOption.map (fun f => (f.bytes, f.fixups)) ==
        some ([0x64, 0x67, 0xa3, 0, 0, 0, 0], [{ offset := 3, kind := .abs32, symbol := "sym", addend := 8 }])),
    ("a symbolic moffs address normalises to 64 bits",
      (X86Asm.Decode.normalise (fun _ => some 0x123456789) 0
        (ins .W64 (.mov (.mem (absE sym)) (.reg (r64 .rax)))) .near (movabs := true)).toOption ==
        some { mnem := .mov, args := [.mem { base := none, index := none, disp := 0x123456789 }, .reg ⟨.W64, .low .rax .W64⟩] }),
    ("0F 1F /0 with a register is a 3-byte nop", dec "0f 1f c0" == some ({ mnem := .nop 3 }, 3)),
    ("push and pop through ModRM with a register",
      insn "ff f0" == insn "50" ∧ insn "8f c0" == insn "58" ∧ insn "66 41 ff f1" == insn "66 41 51" ∧
        insn "50" != none ∧ insn "66 41 51" != none),
    ("nop 12 is rejected", encode (ins .W64 (.nop 12)) matches .error (.nopLength 12)),
    ("as's 10- and 11-byte padding nops decode",
      dec "66 2e 0f 1f 84 00 00 00 00 00" == some ({ mnem := .nop 10 }, 10) ∧
      dec "2e 66 0f 1f 84 00 00 00 00 00" == some ({ mnem := .nop 10 }, 10) ∧
      dec "66 66 2e 0f 1f 84 00 00 00 00 00" == some ({ mnem := .nop 11 }, 11)),
    ("CS and repeated 66 prefixes only on nop", dec "2e 01 c0" == none ∧ dec "66 66 01 c0" == none),
    ("an instruction longer than 15 bytes doesn't decode",
      decodeList (parseHexBytes "64 67 66 f0 48 81 84 08 00 00 00 00 00 00 00 00")
        matches .error (.invalid _)),
    ("a 15-byte instruction decodes with bytes after it",
      dec "64 67 66 f0 81 84 08 00 00 00 00 00 00 00 00 c3" != none),
    ("a short list is truncated", decodeList (parseHexBytes "48 81") matches .error .truncated),
    ("R_X86_64_PC16 bit-field range",
      res16pc (-65536) == some [0, 0] ∧ res16pc (-65537) == none ∧ res16pc 65535 == some [0xff, 0xff] ∧
        res16pc 65536 == none ∧ res16pc 0x8000 == some [0, 0x80]),
    ("R_X86_64_PC8 stays signed", res8pc 127 == some [0x7f] ∧ res8pc 128 == none ∧
      res8pc (-128) == some [0x80] ∧ res8pc (-129) == none),
    ("a redundant REX on nop counts in its length",
      dec "40 90 c3" == some ({ mnem := .nop 2 }, 2)),
    ("a 16-bit bswap doesn't decode", dec "66 0f c8" == none),
    ("lock bt doesn't decode", dec "f0 0f a3 00" == none ∧ dec "f0 0f ba 20 01" == none),
    ("0F BA /0-/3 don't decode", dec "0f ba 00 01" == none ∧ dec "0f ba 18 01" == none),
    ("bt family decodes",
      let m0 : Arg Int := .mem { base := some (.reg .rax), index := none, disp := 0 }
      let bts : NormInstr Int := { mnem := .bt .bts, size := .W32, args := [m0, .imm 255] }
      let btr : NormInstr Int := { mnem := .bt .btr, args := [.reg ⟨.W64, .low .rax .W64⟩, .reg ⟨.W64, .low .rcx .W64⟩] }
      insn "0f ba 28 ff" == some bts ∧ insn "48 0f b3 c8" == some btr),
    ("notrack decodes on indirect branches only",
      insn "3e ff e0" == some { mnem := .jmp, notrack := true, args := [.reg ⟨.W64, .low .rax .W64⟩] } ∧
      dec "3e e9 00 00 00 00" == none ∧ dec "3e 01 c0" == none ∧ dec "3e 8b 00" == none ∧
      dec "64 3e ff 20" == none),
    ("notrack on a direct branch is rejected",
      encode (ins .W64 (.jmp (.rel (ripRel sym)) true)) matches .error (.notrackNotAllowed _)),
    ("notrack with a segment override is rejected",
      encode (ins .W64 (.call (.mem { mem .rax with seg := some .fs }) true)) matches .error (.notrackNotAllowed _)),
    ("a direct jmp to @GOTPCREL is unencodable, a call to it unsupported",
      encode (ins .W64 (.jmp (.rel (ripRel (.sym .got "s"))) false)) matches .error (.modifierField ..) ∧
      encode (ins .W64 (.jmp (.rel (ripRel (.sym .got "s"))) false)) .short matches .error (.modifierField ..) ∧
      encode (ins .W64 (.call (.rel (ripRel (.sym .got "s"))) false)) matches .error (.unsupported _)),
    ("direct branches take no TLS modifier (unencodable)",
      [SymModifier.gottpoff, .tlsgd, .tlsld].all fun m =>
        encode (ins .W64 (.jmp (.rel (ripRel (.sym m "s"))) false)) matches .error (.modifierField ..) ∧
        encode (ins .W64 (.call (.rel (ripRel (.add (.sym m "s") (i64 4)))) false)) matches .error (.modifierField ..)),
    ("@GOTPCREL with %fs/%gs is unsupported, in every role and with every addend",
      let got (seg : Option Segment) (k : Int := 0) : AddrExpr := { ripE (.add (.sym .got "s") (i64 k)) with seg }
      [some Segment.fs, some .gs].all fun seg =>
        encode (ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (got seg))))) matches .error (.unsupported _) ∧
        encode (ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (got seg 8))))) matches .error (.unsupported _) ∧
        encode (ins .W16 (.mov (.reg (.low .rax .W16)) (.regOrMem (.mem (got seg))))) matches .error (.unsupported _) ∧
        encode (ins .W32 (.add (.reg (r32 .rcx)) (.regOrMem (.mem (got seg))))) matches .error (.unsupported _) ∧
        encode (ins .W64 (.test (.mem (got seg)) (.reg (r64 .rdx)))) matches .error (.unsupported _) ∧
        encode (ins .W64 (.mov (.mem (got seg)) (.reg (r64 .rax)))) matches .error (.unsupported _) ∧
        encode (ins .W8 (.add (.mem (got seg (-4))) (.imm (i64 1)))) matches .error (.unsupported _) ∧
        encode (ins .W64 (.jmp (.mem (got seg)) false)) matches .error (.unsupported _) ∧
        encode (ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem { ripE (.sym .plt "s") with seg })))) matches .ok _),
    ("jrcxz and short branches take no modifier (unencodable)",
      let tgt (m : SymModifier) : Value := .sym "s" 0 (some .finish) (some m)
      [SymModifier.got, .plt, .gottpoff, .tlsgd, .tlsld].all fun m =>
        encodeNorm .short { mnem := .jrcxz, args := [.imm (tgt m)] } matches .error (.modifierField ..) ∧
        encodeNorm .short { mnem := .jmp, args := [.imm (tgt m)] } matches .error (.modifierField ..) ∧
        encodeNorm .short { mnem := .jcc .z, args := [.imm (tgt m)] } matches .error (.modifierField ..)),
    ("an unanchored TLS displacement is unencodable in a rel8 branch, unsupported in a near one",
      [SymModifier.tpoff, .dtpoff].all fun m =>
        encode (ins .W64 (.jmp (.rel (.sym m "tls")) false)) .short matches .error (.modifierField ..) ∧
        checkInstr [] (ins .W64 (.jmp (.rel (.sym m "tls")) false)) .short matches .error (.unencodable (.modifierField ..)) ∧
        encodeNorm .short { mnem := .jrcxz, args := [.imm (.sym "tls" 0 none (some m))] } matches .error (.modifierField ..) ∧
        -- In a near branch (rel32) they are only unsupported.
        encode (ins .W64 (.jmp (.rel (.sym m "tls")) false)) .near matches .error (.unsupported _) ∧
        checkInstr [] (ins .W64 (.call (.rel (.sym m "tls")) false)) .near matches .error (.unsupported (.unsupported _)) ∧
        encodeNorm .near { mnem := .jmp, args := [.imm (.sym "tls" 0 none (some m))] } matches .error (.unsupported _)),
    ("a PC-relative addend wraps to signed 64 bits after the PC adjustment",
      (encode (ins .W64 (.call (.rel (ripRel (.add (.sym .plt "f") (i64 (-2 ^ 63))))) false))).toOption.map (·.fixups) ==
        some [{ offset := 1, kind := .plt32, symbol := "f", addend := 2 ^ 63 - 4 }] ∧
      (encode (ins .W64 (.call (.rel (ripRel (.add (.label "f") (i64 (-2 ^ 63))))) false))).toOption.map (·.fixups) ==
        some [{ offset := 1, kind := .pc32, symbol := "f", addend := 2 ^ 63 - 4 }]),
    ("@PLT has no short branch", encode (ins .W64 (.jmp (.rel (ripRel (.sym .plt "s"))) false)) .short
      matches .error (.modifierField ..)),
    ("@tpoff in a zero-extended 32-bit immediate is rejected",
      encode (ins .W32 (.mov (.reg (r32 .rax)) (.imm (.sym .tpoff "s")))) matches .error (.modifierField ..)),
    ("@GOTPCREL outside %rip is unsupported",
      encode (ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (memE .rax (ripRel (.sym .got "s")))))))
        matches .error (.unsupported _) ∧
      encode (ins .W64 (.mov (.reg (r64 .rax)) (.imm (.sym .got "s")))) matches .error (.unsupportedExpr _)),
    ("@tpoff anchored is unsupported",
      encode (ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (ripE (.sym .tpoff "s")))))) matches .error (.unsupportedExpr _)),
    ("a GOT reference resolves to the slot, not the symbol",
      (do
        let f ← (encode (ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (ripE (.sym .got "s"))))))).toOption
        (f.resolve (fun _ => some 0x9999) 0x1000 (fun m _ => if m == .got then some 0x2007 else none)).toOption)
        == some [0x48, 0x8b, 0x05, 0, 0x10, 0, 0]),
    ("a GOT reference without a GOT value doesn't resolve",
      (do
        let f ← (encode (ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (ripE (.sym .got "s"))))))).toOption
        pure (f.resolve (fun _ => some 0x9999) 0x1000 matches .error (.undefinedModifier ..))) == some true),
    ("TPOFF64 through movabs",
      (encode (ins .W64 (.mov (.reg (r64 .rax)) (.imm (.sym .tpoff "s")))) .near (movabs := true)).toOption.map
        (·.fixups) == some [{ offset := 2, kind := .tpoff64, symbol := "s", addend := 0 }]),
    ("an unanchored branch displacement resolves to its value",
      (do
        let f ← (encode (ins .W64 (.jmp (.rel (.label "offset")) false))).toOption
        let bytes ← (f.resolve (fun _ => some 16) 0x1000).toOption
        (decodeList bytes).toOption) == some ({ mnem := .jmp, args := [.imm 16] }, 5)) ]
  checks.filterMap fun (d, ok) => if ok then none else some d

/-- Failures of the three-way classification. -/
def classificationFailures (m : Mode) (seed : Nat) : List String :=
  let all : FeatureSet := [.popcnt, .lzcnt, .bmi1, .cx16, .adx, .bmi2, .fma]
  let unenc := unencodable ++ unencodable246 ++ refused ++
    (highByteCases m seed).map fun i => ("high byte with REX", i)
  (unenc.filterMap fun (d, i) =>
    match checkInstr all i with
    | .error (.unencodable _) => none
    | .error e => some s!"{d} ({Kraken.X64.ATT.instr i}): want unencodable, got {e}"
    | .ok _ => some s!"{d} ({Kraken.X64.ATT.instr i}): want unencodable, accepted") ++
  (featureGated.flatMap fun (f, i) =>
    let att := Kraken.X64.ATT.instr i
    (match checkInstr (all.filter (· ≠ f)) i with
     | .error (.featureDisabled g) => if g = f then [] else [s!"{att}: wrong feature {g}"]
     | _ => [s!"{att}: want feature {f} disabled"]) ++
    (match checkInstr [f] i with
     | .ok _ => []
     | .error e => [s!"{att}: rejected with {f} enabled: {e}"])) ++
  (unsupported.filterMap fun (d, i) =>
    match checkInstr all i with
    | .error (.unsupported _) => none
    | .error e => some s!"{d}: want unsupported, got {e}"
    | .ok _ => some s!"{d}: want unsupported, accepted")

end Encoding
