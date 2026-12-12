/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Call.Varargs
import Kraken.X64.PrintATT

/-!
# Unit tests of the classifier and the varargs sequences

Fixed cases whose expected results were observed from GCC (compiling callers with `-O2 -S`
and reading the generated code). The randomised comparison with GCC is `tests/calls-harness.sh`.
-/

namespace CallTests

open LeanX86Asm.Call LeanX86Asm.Varargs

open ArgClass in
def classCases : List (String × CType × List ArgClass) :=
  let s := fun ds => Layout.struct ds
  [ ("double,long", s [.field .double, .field .long], [sse, integer]),
    ("float,float,float", s [.field .float, .field .float, .field .float], [sse, sse]),
    ("float,int,double", s [.field .float, .field .int, .field .double], [integer, sse]),
    ("char[17]", s [.field (.array .char 17)], [memory, memory, memory]),
    ("packed char,int", Layout.struct [.field .char, .field .int] (packed := true), [memory]),
    ("packed char,long", Layout.struct [.field .char, .field .long] (packed := true),
      [memory, memory]),
    ("packed char,int:20", Layout.struct [.field .char, .bitfield .b4 true 20] (packed := true),
      [integer]),
    ("packed char,long:60", Layout.struct [.field .char, .bitfield .b8 true 60] (packed := true),
      [integer, integer]),
    ("aligned(16) long", Layout.struct [.field .long] (minAlign := 16), [integer, noClass]),
    ("aligned(16) double", Layout.struct [.field .double] (minAlign := 16), [sse, noClass]),
    ("double,int:32 unnamed", s [.field .double, .bitfield .b4 true 32 false], [sse, integer]),
    ("empty", s [], []),
    ("int,double[]", s [.field .int, .field (.array .double 0)], [integer]),
    ("int[0],double", s [.field (.array .int 0), .field .double], [sse]),
    ("long double", .longDouble, [x87, x87Up]),
    ("struct long double", s [.field .longDouble], [x87, x87Up]),
    ("complex long double", .complexLongDouble, [complexX87, complexX87, complexX87, complexX87]),
    ("union long double,char[16]", Layout.union [.field .longDouble, .field (.array .char 16)],
      [integer, integer]),
    ("union long double,long", Layout.union [.field .longDouble, .field .long], [memory, memory]),
    ("union float,int", Layout.union [.field .float, .field .int], [integer]),
    ("__int128", .int128, [integer, integer]),
    ("_Float128", .float128, [sse, sseUp]),
    ("struct _Float128,double", s [.field .float128, .field .double], [memory, memory, memory, memory]),
    ("_Complex float", .complexFloat, [sse]),
    ("_Complex double", .complexDouble, [sse, sse]),
    ("union _Complex float,double", Layout.union [.field .complexFloat, .field .double], [sse]) ]

def check (name : String) (ok : Bool) : StateT (Array String) IO Unit :=
  unless ok do modify (·.push name)

def run : StateT (Array String) IO Unit := do
  for (n, t, cs) in classCases do
    check s!"classify {n}" (classifyType t == cs)
  -- Layouts of a few declarations (sizes and alignments as GCC reports them).
  let pc := Layout.struct [.field .char,
    .field (Layout.struct [.field (.array .char 8)] (minAlign := 8))] (packed := true)
  check "packed char + aligned(8) char[8]: size" (pc.size == 9 && pc.align == 1)
  check "packed char + aligned(8) char[8]: INTEGER, INTEGER"
    (classifyType pc == [.integer, .integer])
  let fam := Layout.struct [.field .int, .field (.array .double 0)]
  check "flexible array member layout" (fam.size == 8 && fam.align == 8)
  -- Five longs then __int128: only %r9 is left, so the __int128 goes on the stack and
  -- %r9 stays free for the next INTEGER argument (rollback).
  let l := classify ⟨none, [.long, .long, .long, .long, .long, .int128, .long], false⟩
  check "int128 rollback" <|
    (l.args.map (·.loc)) ==
      ([.rdi, .rsi, .rdx, .rcx, .r8].map fun r => .regs [⟨.gpr r, 0, 8⟩]) ++
        [.stack 0, .regs [⟨.gpr .r9, 0, 8⟩]]
  -- Six longs, an int and __int128: the __int128 is 16-byte aligned on the stack.
  let l := classify ⟨none, List.replicate 6 .long ++ [.int, .int128], false⟩
  check "int128 stack alignment" ((l.args.drop 6).map (·.loc) == [.stack 0, .stack 16])
  -- A 32-aligned stack argument raises the required call-site alignment.
  let a32 := Layout.struct [.field .long] (minAlign := 32)
  let l := classify ⟨none, [.int, a32], false⟩
  check "aligned(32) on the stack" (l.stackAlign == 32 && (l.args.map (·.loc)).getLast? == some (.stack 0))
  -- Struct return in memory: hidden pointer in %rdi.
  let big := Layout.struct [.field .long, .field .long, .field .long]
  let l := classify ⟨some big, [.long], false⟩
  check "sret" (l.ret == .memory && l.gpRegs == [.rdi, .rsi])
  -- Return in %st0/%st1, and mixed rax/xmm0.
  check "ret complex long double"
    ((classify ⟨some .complexLongDouble, [], false⟩).ret == .regs [⟨.st 0, 0, 10⟩, ⟨.st 1, 16, 10⟩])
  check "ret long,double"
    ((classify ⟨some (Layout.struct [.field .long, .field .double]), [], false⟩).ret ==
      .regs [⟨.gpr .rax, 0, 8⟩, ⟨.xmm 0, 8, 8⟩])
  check "ret float,float,float"
    ((classify ⟨some (Layout.struct [.field .float, .field .float, .field .float]), [], false⟩).ret
      == .regs [⟨.xmm 0, 0, 8⟩, ⟨.xmm 1, 8, 4⟩])
  -- %al counts the vector registers of named and unnamed arguments.
  check "al" ((classify ⟨none, [.double], true⟩ [.double, .long, .double]).al == some 3)
  -- 7 and 8 named longs: same gp_offset, different overflow_arg_area.
  check "7 longs" (Start.ofSignature ⟨none, List.replicate 7 .long, true⟩ == ⟨48, 48, 8⟩)
  check "8 longs" (Start.ofSignature ⟨none, List.replicate 8 .long, true⟩ == ⟨48, 48, 16⟩)
  check "sret varargs" (Start.ofSignature ⟨some big, [.double], true⟩ == ⟨8, 64, 0⟩)
  -- The printed sequences.
  let s := Start.ofSignature ⟨none, [.long, .double], true⟩
  check "spill text" <| Kraken.X64.toATT (spill s ⟨.rbp, -176⟩ ".Lskip") ==
    "movq %rsi, -168(%rbp)\nmovq %rdx, -160(%rbp)\nmovq %rcx, -152(%rbp)\n" ++
    "movq %r8, -144(%rbp)\nmovq %r9, -136(%rbp)\ntestb %al, %al\nje .Lskip\n" ++
    "movaps %xmm1, -112(%rbp)\nmovaps %xmm2, -96(%rbp)\nmovaps %xmm3, -80(%rbp)\n" ++
    "movaps %xmm4, -64(%rbp)\nmovaps %xmm5, -48(%rbp)\nmovaps %xmm6, -32(%rbp)\n" ++
    "movaps %xmm7, -16(%rbp)\n.Lskip:"
  check "spill all named" <|
    spill (Start.ofSignature ⟨none, List.replicate 6 .long ++ List.replicate 8 .double, true⟩)
      ⟨.rbp, -176⟩ ".L" == []
  check "start text" <| Kraken.X64.toATT (start s ⟨.rbp, -200⟩ ⟨.rbp, -176⟩ ⟨.rbp, 16⟩ .r11) ==
    "movl $8, -200(%rbp)\nmovl $64, -196(%rbp)\nlea 16(%rbp), %r11\nmovq %r11, -192(%rbp)\n" ++
    "lea -176(%rbp), %r11\nmovq %r11, -184(%rbp)"

end CallTests
