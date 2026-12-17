/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Call.Varargs
import Kraken.X64.PrintATT

/-!
# Unit tests of the classifier and the varargs sequences

Fixed cases whose expected results were observed from GCC (compiling callers with `-O2 -S`
and reading the generated code). The randomised comparison with GCC is `tests/calls-harness.sh`.
-/

namespace CallTests

open X86Asm.Call VerifiedAsm.Call X86Asm.Varargs

open ArgClass in
def classCases : List (String × CType × List ArgClass) :=
  let s := fun ds => Layout.struct .amd64 ds
  [ ("double,long", s [.field .double, .field .long], [sse, integer]),
    ("float,float,float", s [.field .float, .field .float, .field .float], [sse, sse]),
    ("float,int,double", s [.field .float, .field .int, .field .double], [integer, sse]),
    ("char[17]", s [.field (.array .char 17 0)], [memory, memory, memory]),
    ("packed char,int", Layout.struct .amd64 [.field .char, .field .int] (packed := true), [memory]),
    ("packed char,long", Layout.struct .amd64 [.field .char, .field .long] (packed := true),
      [memory, memory]),
    ("packed char,int:20", Layout.struct .amd64 [.field .char, .bitfield .b4 true 20] (packed := true),
      [integer]),
    ("packed char,long:60", Layout.struct .amd64 [.field .char, .bitfield .b8 true 60] (packed := true),
      [integer, integer]),
    ("aligned(16) long", Layout.struct .amd64 [.field .long] (minAlign := 16), [integer, noClass]),
    ("aligned(16) double", Layout.struct .amd64 [.field .double] (minAlign := 16), [sse, noClass]),
    ("double,int:32 unnamed", s [.field .double, .bitfield .b4 true 32 false], [sse, integer]),
    ("empty", s [], []),
    ("int,double[]", s [.field .int, .field (.array .double 0 0)], [integer]),
    ("int[0],double", s [.field (.array .int 0 0), .field .double], [sse]),
    ("long double", .longDouble, [x87, x87Up]),
    ("struct long double", s [.field .longDouble], [x87, x87Up]),
    ("complex long double", .complexLongDouble, [complexX87, complexX87, complexX87, complexX87]),
    ("union long double,char[16]", Layout.union .amd64 [.field .longDouble, .field (.array .char 16 0)],
      [integer, integer]),
    ("union long double,long", Layout.union .amd64 [.field .longDouble, .field .long], [memory, memory]),
    ("union float,int", Layout.union .amd64 [.field .float, .field .int], [integer]),
    ("__int128", .int128, [integer, integer]),
    ("_Float128", .float128, [sse, sseUp]),
    ("struct _Float128,double", s [.field .float128, .field .double], [memory, memory, memory, memory]),
    ("_Complex float", .complexFloat, [sse]),
    ("_Complex double", .complexDouble, [sse, sse]),
    ("union _Complex float,double", Layout.union .amd64 [.field .complexFloat, .field .double], [sse]),
    -- Zero-length arrays inside an eightbyte count; on a boundary they don't. Zero-width
    -- bit-fields don't count in a structure (since GCC 12), but in a union one makes the
    -- first eightbyte INTEGER.
    ("union short:0,float", Layout.union .amd64 [.bitfield .b2 true 0 false, .field .float], [integer]),
    ("float,int:0,float", s [.field .float, .bitfield .b4 true 0 false, .field .float], [sse]),
    ("float,{union{int:0}},float", s [.field .float,
      .field (Layout.union .amd64 [.bitfield .b4 true 0 false]), .field .float], [integer]),
    ("float,{union{int:0,float}}", s [.field .float,
      .field (Layout.union .amd64 [.bitfield .b4 true 0 false, .field .float])], [integer]),
    ("int:0,double", s [.bitfield .b4 true 0 false, .field .double], [sse]),
    ("double,long:0,double", s [.field .double, .bitfield .b8 true 0 false, .field .double],
      [sse, sse]),
    ("float,char[0],float", s [.field .float, .field (.array .char 0 0), .field .float], [integer]),
    ("double,int[0]", s [.field .double, .field (.array .int 0 0)], [sse]),
    ("float,{int,float}[0]", s [.field .float,
      .field (.array (s [.field .int, .field .float]) 0 0)], [integer]),
    ("packed char,int[0]", Layout.struct .amd64 [.field .char, .field (.array .int 0 0)] (packed := true),
      [memory]),
    ("float,{float[4]}[0]", s [.field .float,
      .field (.array (Layout.union .amd64 [.field (.array .float 4 0)]) 0 0)], [memory]),
    ("float,{float[3]}[0]", s [.field .float,
      .field (.array (s [.field (.array .float 3 0)]) 0 0)], [sse]),
    -- Only the element's classes within the array's eightbyte count: E's second eightbyte
    -- (INTEGER) doesn't, and the element is classified on the argument's eightbyte grid.
    ("float,{float[2],int}[0],float", s [.field .float,
      .field (.array (s [.field (.array .float 2 0), .field .int]) 0 0), .field .float], [sse]),
    ("float,{float,int}[0],float", s [.field .float,
      .field (.array (s [.field .float, .field .int]) 0 0), .field .float], [sse]),
    ("float,{int,float}[0],float", s [.field .float,
      .field (.array (s [.field .int, .field .float]) 0 0), .field .float], [integer]),
    ("float,{float,float,int}[0],float", s [.field .float,
      .field (.array (s [.field .float, .field .float, .field .int]) 0 0), .field .float], [sse]),
    -- The element is classified before its first eightbyte is taken: a `float[4]` at byte 4
    -- spans three eightbytes, so it is MEMORY.
    ("float,float[0][4],float", s [.field .float, .field (.array (.array .float 4 0) 0 0),
      .field .float], [memory]),
    ("float,float[0][1],float", s [.field .float, .field (.array (.array .float 1 0) 0 0),
      .field .float], [sse]),
    -- Zero-stride elements all count: three `int[0]` at byte 4 make the eightbyte INTEGER.
    ("float,int[3][0],float", s [.field .float, .field (.array (.array .int 0 0) 3 0),
      .field .float], [integer]),
    -- Arrays of empty structures add nothing, however long.
    ("{}[10000000],int", s [.field (.array (s []) 10000000 0), .field .int], [integer]),
    -- Unnamed bit-fields count (GccRule.unnamedBitfield).
    ("float,int:1 unnamed", s [.field .float, .bitfield .b4 true 1 false], [integer]),
    -- Union bit-fields must not straddle and must be aligned (or end at the eightbyte).
    ("short,union{int:24}", s [.field .short, .field (Layout.union .amd64 [.bitfield .b4 true 24 false])],
      [memory]),
    ("short,union{int:16}", s [.field .short, .field (Layout.union .amd64 [.bitfield .b4 true 16 false])],
      [integer]),
    ("packed char[3],union{long:40}", Layout.struct .amd64 [.field (.array .char 3 0),
      .field (Layout.union .amd64 [.bitfield .b8 true 40 false])] (packed := true), [integer]),
    ("packed char[1],union{long:40}", Layout.struct .amd64 [.field (.array .char 1 0),
      .field (Layout.union .amd64 [.bitfield .b8 true 40 false])] (packed := true), [memory]),
    -- Array elements are classified as the first one is, even when a later one is misaligned
    -- (GccRule.arrayElementAlignment; the psABI, and Clang, say MEMORY).
    ("{packed{int,char}[2]}", s [.field (.array
      (Layout.struct .amd64 [.field .int, .field .char] (packed := true)) 2 0)], [integer, integer]),
    ("{union packed{int x:24}[2]}", s [.field (.array
      (Layout.union .amd64 [.bitfield .b4 true 24] (packed := true)) 2 0)], [integer]),
    -- A nested aggregate is classified on its own: a MEMORY member makes its parent MEMORY,
    -- although merging its scalars directly would give INTEGER, INTEGER.
    ("union with MEMORY member", Layout.union .amd64 [.field (s [.field .long, .field .int]),
      .field (s [.field .double, .field .float]),
      .field (Layout.union .amd64 [.field .int, .field .longDouble])], [memory, memory]),
    -- A flexible array member is not a member.
    ("float,int[]", s [.field .float, .flexible .int], [sse]),
    -- `unsigned __int128` bit-fields (GCC 14 at -O2: rdi, rsi; rdi alone for 64 bits, whose
    -- second eightbyte holds no bits).
    ("union{u128:128}", Layout.union .amd64 [.bitfield .b16 false 128], [integer, integer]),
    ("union{u128:65}", Layout.union .amd64 [.bitfield .b16 false 65], [integer, integer]),
    ("union{u128:64}", Layout.union .amd64 [.bitfield .b16 false 64], [integer, noClass]),
    ("union{char,u128:72}", Layout.union .amd64 [.field .char, .bitfield .b16 false 72],
      [integer, integer]),
    ("char,u128:100", s [.field .char, .bitfield .b16 false 100], [integer, integer]) ]

/-- Layouts with alignment modifiers, as GCC 14 (and 11) lays them out on x86-64:
`typedef __int128 i8 __attribute__((aligned(8)))`, `typedef long la16 __attribute__((aligned(16)))`,
`typedef long la4 __attribute__((aligned(4)))`. A bit-field of a typedef that lowers the alignment
sits in a container of its type's size at a multiple of the typedef's alignment. -/
def modifierLayouts : List (String × CType × Nat × Nat) :=
  [ ("{char; i8}", Layout.struct .amd64 [.field .char, .field .int128 (typeAlign := 8)], 24, 8),
    ("{char; la16}", Layout.struct .amd64 [.field .char, .field .long (typeAlign := 16)], 32, 16),
    ("packed {char; la16}", Layout.struct .amd64 [.field .char, .field .long (typeAlign := 16)]
      (packed := true), 9, 1),
    ("packed {char; i8}", Layout.struct .amd64 [.field .char, .field .int128 (typeAlign := 8)]
      (packed := true), 17, 1),
    ("{char; i8 v:65}", Layout.struct .amd64 [.field .char, .bitfield .b16 true 65 (typeAlign := 8)],
      16, 8),
    ("{long; char; i8 v:100}", Layout.struct .amd64
      [.field .long, .field .char, .bitfield .b16 true 100 (typeAlign := 8)], 24, 8),
    ("{int; la4 v:40}", Layout.struct .amd64 [.field .int, .bitfield .b8 true 40 (typeAlign := 4)],
      12, 4),
    ("packed {char; i8 v:65}", Layout.struct .amd64
      [.field .char, .bitfield .b16 true 65 (typeAlign := 8)] (packed := true), 10, 1),
    ("union {i8 v:65}", Layout.union .amd64 [.bitfield .b16 true 65 (typeAlign := 8)], 16, 8),
    -- an array of a scalar typedef has the typedef's alignment
    ("{char; i8 a[2]}", Layout.struct .amd64 [.field .char, .field (.array .int128 2 8)], 40, 8),
    ("{char; la4 a[3]}", Layout.struct .amd64 [.field .char, .field (.array .long 3 4)], 28, 4) ]

def check (name : String) (ok : Bool) : StateT (Array String) IO Unit :=
  unless ok do modify (·.push name)

def run : StateT (Array String) IO Unit := do
  for (n, t, cs) in classCases do
    check s!"classify {n}" (classifyType t == cs)
  for (n, t, sz, al) in modifierLayouts do
    check s!"layout {n}" (t.size == sz && t.align == al)
  -- Layouts of a few declarations (sizes and alignments as GCC reports them).
  let pc := Layout.struct .amd64 [.field .char,
    .field (Layout.struct .amd64 [.field (.array .char 8 0)] (minAlign := 8))] (packed := true)
  check "packed char + aligned(8) char[8]: size" (pc.size == 9 && pc.align == 1)
  check "packed char + aligned(8) char[8]: INTEGER, INTEGER"
    (classifyType pc == [.integer, .integer])
  let fam := Layout.struct .amd64 [.field .int, .field (.array .double 0 0)]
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
  let a32 := Layout.struct .amd64 [.field .long] (minAlign := 32)
  let l := classify ⟨none, [.int, a32], false⟩
  check "aligned(32) on the stack" (l.stackAlign == 32 && (l.args.map (·.loc)).getLast? == some (.stack 0))
  -- Struct return in memory: hidden pointer in %rdi.
  let big := Layout.struct .amd64 [.field .long, .field .long, .field .long]
  let l := classify ⟨some big, [.long], false⟩
  check "sret" (l.ret == .memory && l.gpRegs == [.rdi, .rsi])
  -- Return in %st0/%st1, and mixed rax/xmm0.
  check "ret complex long double"
    ((classify ⟨some .complexLongDouble, [], false⟩).ret == .regs [⟨.st 0, 0, 10⟩, ⟨.st 1, 16, 10⟩])
  check "ret long,double"
    ((classify ⟨some (Layout.struct .amd64 [.field .long, .field .double]), [], false⟩).ret ==
      .regs [⟨.gpr .rax, 0, 8⟩, ⟨.xmm 0, 8, 8⟩])
  check "ret float,float,float"
    ((classify ⟨some (Layout.struct .amd64 [.field .float, .field .float, .field .float]), [], false⟩).ret
      == .regs [⟨.xmm 0, 0, 8⟩, ⟨.xmm 1, 8, 4⟩])
  -- %al counts the vector registers of named and unnamed arguments.
  check "al" ((classify ⟨none, [.double], true⟩ [.double, .long, .double]).al == some 3)
  -- 7 and 8 named longs: same gp_offset, different overflow_arg_area.
  let start? (sig : Signature) : Option Start := (Start.ofSignature sig).toOption
  check "7 longs" (start? ⟨none, List.replicate 7 .long, true⟩ == some ⟨48, 48, 8⟩)
  check "8 longs" (start? ⟨none, List.replicate 8 .long, true⟩ == some ⟨48, 48, 16⟩)
  check "sret varargs" (start? ⟨some big, [.double], true⟩ == some ⟨8, 64, 0⟩)
  -- The printed sequences.
  let s := (start? ⟨none, [.long, .double], true⟩).getD default
  check "spill text" <| Kraken.X64.toATT (spill s ⟨.rbp, -176⟩ ".Lskip") ==
    "movq %rsi, -168(%rbp)\nmovq %rdx, -160(%rbp)\nmovq %rcx, -152(%rbp)\n" ++
    "movq %r8, -144(%rbp)\nmovq %r9, -136(%rbp)\ntestb %al, %al\nje .Lskip\n" ++
    "movaps %xmm1, -112(%rbp)\nmovaps %xmm2, -96(%rbp)\nmovaps %xmm3, -80(%rbp)\n" ++
    "movaps %xmm4, -64(%rbp)\nmovaps %xmm5, -48(%rbp)\nmovaps %xmm6, -32(%rbp)\n" ++
    "movaps %xmm7, -16(%rbp)\n.Lskip:"
  check "spill all named" <|
    ((start? ⟨none, List.replicate 6 .long ++ List.replicate 8 .double, true⟩).map
      (spill · ⟨.rbp, -176⟩ ".L")) == some []
  check "start text" <| Kraken.X64.toATT
      (start s ⟨⟨.rbp, -200⟩, ⟨.rbp, -176⟩, ⟨.rbp, 16⟩, .r11, by decide, by decide, by decide⟩) ==
    "movl $8, -200(%rbp)\nmovl $64, -196(%rbp)\nlea 16(%rbp), %r11\nmovq %r11, -192(%rbp)\n" ++
    "lea -176(%rbp), %r11\nmovq %r11, -184(%rbp)"
  -- The checked constructor rejects a scratch register that `start` would clobber too early.
  let ok : Except String StartOps → Bool := fun | .ok _ => true | .error _ => false
  check "start: scratch aliases va" (!ok (StartOps.check ⟨.r11, 0⟩ ⟨.rbp, -176⟩ ⟨.rbp, 16⟩ .r11))
  check "start: scratch aliases save" (!ok (StartOps.check ⟨.rbp, -200⟩ ⟨.r11, 0⟩ ⟨.rbp, 16⟩ .r11))
  check "start: scratch is rsp" (!ok (StartOps.check ⟨.rbp, -200⟩ ⟨.rbp, -176⟩ ⟨.rbp, 16⟩ .rsp))
  check "start: scratch is cfa's base" (ok (StartOps.check ⟨.rbp, -200⟩ ⟨.rbp, -176⟩ ⟨.r11, 16⟩ .r11))
  check "start: clobbers the scratch" <|
    match StartOps.check ⟨.rbp, -200⟩ ⟨.rbp, -176⟩ ⟨.rbp, 16⟩ .r11 with
    | .ok o => o.clobbers.gprs == [.r11] && !o.clobbers.flags
    | .error _ => false
  -- GCC-compatibility rules.
  let pk := Layout.struct .amd64 [.field .int, .field .char] (packed := true)
  let rules (ts : List CType) := (classify ⟨none, ts, false⟩).gccRules
  check "gccRules: packed array" (rules [Layout.struct .amd64 [.field (.array pk 2 0)]] == [.arrayElementAlignment])
  check "gccRules: one packed element" (rules [Layout.struct .amd64 [.field (.array pk 1 0)]] == [])
  check "gccRules: plain" (rules [Layout.struct .amd64 [.field (.array .int 3 0), .field .double], .long] == []
    && !(classify ⟨none, [.long], false⟩).gccOnly)
  check "gccRules: zero-length, zero-width, union bit-field, empty, no duplicates"
    (rules [Layout.struct .amd64 [.field .float, .field (.array .int 0 0), .bitfield .b4 true 0 false],
      Layout.union .amd64 [.bitfield .b4 true 3], Layout.struct .amd64 [], Layout.struct .amd64 []] ==
      [.zeroLengthArray, .zeroWidthBitfield, .unionBitfield, .emptyAggregate])
  check "gccRules: return type" ((classify ⟨some (Layout.struct .amd64 []), [], false⟩).gccOnly)
  let a8 := Layout.struct .amd64 [.field (.array .char 8 0)] (minAlign := 8)
  check "gccRules: misaligned aggregate"
    (rules [Layout.struct .amd64 [.field .char, .field a8] (packed := true)] == [.misalignedAggregate])
  check "gccRules: aligned nested aggregate" (rules [Layout.struct .amd64 [.field .char, .field a8]] == [])
  -- `struct A { float x; } __attribute__((aligned(8)))`, `typedef struct A A4
  -- __attribute__((aligned(4)))`: `struct { float f; A4 a; }` has `a` at 4, aligned for its
  -- declared type; it is 12/4, and GCC 14 passes it in `%xmm0` (SSE, then a NO_CLASS
  -- eightbyte of padding).
  let a4 := Layout.struct .amd64 [.field .float, .field (Layout.struct .amd64 [.field .float]
    (minAlign := 8)) (typeAlign := 4)]
  -- `typedef struct { float f[4]; } F4; typedef F4 A16 __attribute__((aligned(16)));`:
  -- `union { A16 a; float p[3]; }` is 16/16 and GCC 14 passes it in `%xmm0`, `%xmm1`; the
  -- member is over-aligned by its typedef.
  let f4 := Layout.struct .amd64 [.field (.array .float 4 0)]
  let ua := Layout.union .amd64 [.field f4 (typeAlign := 16), .field (.array .float 3 0)]
  -- `struct { int i; la4 a[1]; }` is 12/4 with `a[0]` at 4, misaligned for a `long`: GCC 14
  -- passes it in memory, as for a `la4` field.
  let ia := Layout.struct .amd64 [.field .int, .field (.array .long 1 4)]
  check "classify: array of a lowered scalar typedef"
    (ia.size == 12 && ia.align == 4 && classifyType ia == [.memory, .memory])
  check "gccRules: union member over-aligned by its typedef"
    (ua.size == 16 && ua.align == 16 && classifyType ua == [.sse, .sse] &&
      rules [ua] == [.unionOverAlignedMember])
  -- `union { _Alignas(16) float a[4]; float p[3]; }` is 16/16 and GCC 14 passes it in `%xmm0`,
  -- `%xmm1`; the member is over-aligned by its `_Alignas`.
  let uas := Layout.union .amd64 [.field (.array .float 4 0) 16, .field (.array .float 3 0)]
  check "gccRules: union member over-aligned by _Alignas"
    (uas.size == 16 && uas.align == 16 && classifyType uas == [.sse, .sse] &&
      rules [uas] == [.unionOverAlignedMember])
  -- `union { struct { double d; _Alignas(8) float f; } s; float p[3]; }` is 16/8, `f` at 8, and
  -- GCC 14 passes it in `%xmm0`, `%xmm1`; `s` is 8-aligned by its `double`, so only the nested
  -- `_Alignas` makes the member over-aligned.
  let udf := Layout.union .amd64 [.field (Layout.struct .amd64 [.field .double, .field .float 8]),
    .field (.array .float 3 0)]
  check "gccRules: union member with a nested _Alignas"
    (udf.size == 16 && udf.align == 8 && classifyType udf == [.sse, .sse] &&
      rules [udf] == [.unionOverAlignedMember])
  check "gccRules: aggregate aligned for its typedef"
    (a4.size == 12 && a4.align == 4 && rules [a4] == [] && classifyType a4 == [.sse, .noClass])
  check "gccRules: unnamed bit-field"
    (rules [Layout.struct .amd64 [.field .float, .bitfield .b4 true 1 false]] == [.unnamedBitfield])
  check "gccRules: named bit-field" (rules [Layout.struct .amd64 [.field .float, .bitfield .b4 true 1]] == [])
  check "gccRules: flexible array member"
    (rules [Layout.struct .amd64 [.field .int, .flexible .double]] == [.flexibleArrayMember])
  let a16 := Layout.struct .amd64 [.field .float] (minAlign := 16)
  check "gccRules: union with an over-aligned member"
    (rules [Layout.union .amd64 [.field a16, .field (.array .float 3 0)]] ==
      [.unionOverAlignedMember, .unionPaddingOverlap])
  check "gccRules: union of plain members"
    (rules [Layout.union .amd64 [.field .float, .field (.array .float 3 0)]] == [])
  -- Padding of one union member under data of another (each loses bytes with Clang 15).
  let fd := Layout.struct .amd64 [.field .float, .field .double]
  let df := Layout.struct .amd64 [.field .double, .field .float]
  let f4 := CType.array .float 4 0
  let pad (t : CType) := rules [t] == [.unionPaddingOverlap]
  check "gccRules: union padding overlap" <|
    pad (Layout.union .amd64 [.field fd, .field f4]) && pad (Layout.union .amd64 [.field f4, .field fd]) &&
    pad (Layout.union .amd64 [.field df, .field f4]) &&
    pad (Layout.union .amd64 [.field fd, .field (Layout.struct .amd64 [.field .float, .field .float])]) &&
    pad (Layout.union .amd64 [.field fd, .field (.array (Layout.struct .amd64 [.field .double]) 2 0)]) &&
    pad (Layout.union .amd64 [.field (Layout.struct .amd64 [.field (Layout.struct .amd64 [.field .float]),
      .field .double]), .field f4]) &&
    pad (Layout.union .amd64 [.field (Layout.union .amd64 [.field fd]), .field f4]) &&
    pad (Layout.struct .amd64 [.field (Layout.union .amd64 [.field fd, .field f4])]) &&
    pad (Layout.union .amd64 [.field (.array fd 1 0), .field f4])
  -- No padding under data: members without padding, or smaller than the union.
  check "gccRules: union without padding overlap" <|
    rules [Layout.union .amd64 [.field (Layout.struct .amd64 [.field .float]), .field .double]] == [] &&
    rules [Layout.union .amd64 [.field .float, .field (.array .float 2 0)]] == [] &&
    rules [Layout.union .amd64 [.field (Layout.struct .amd64 [.field .complexFloat, .field .float]),
      .field f4]] == [] &&
    rules [Layout.union .amd64 [.field fd]] == []
  -- Only overlaps in SSE eightbytes passed or returned in registers count: Clang passes
  -- INTEGER eightbytes whole, and both compilers copy a union passed in memory.
  let il := Layout.union .amd64 [.field (Layout.struct .amd64 [.field .int, .field .long]),
    .field (.array .long 2 0)]
  let ufd := Layout.union .amd64 [.field fd, .field f4]
  check "gccRules: union padding overlap outside SSE registers" <|
    rules [il] == [] && (classify ⟨some il, [], false⟩).gccRules == [] &&
      rules (List.replicate 8 .double ++ [ufd]) == [] &&
      rules (List.replicate 7 .double ++ [ufd]) == [] &&
      rules (List.replicate 6 .double ++ [ufd]) == [.unionPaddingOverlap] &&
      (classify ⟨some ufd, [], false⟩).gccRules == [.unionPaddingOverlap] &&
      -- An overlap in the INTEGER eightbyte of an INTEGER/SSE union doesn't count; one in
      -- its SSE eightbyte does.
      rules [Layout.union .amd64 [.field (Layout.struct .amd64 [.field .char, .field .int, .field .double]),
        .field (Layout.struct .amd64 [.field .long, .field .double])]] == [] &&
      rules [Layout.union .amd64 [.field (Layout.struct .amd64 [.field .long, .field .float]),
        .field (Layout.struct .amd64 [.field .long, .field (.array .float 2 0)])]] ==
        [.unionPaddingOverlap]
  -- A zero-length array contributes no bytes: its element's mask is never built. The union is
  -- SSE, so `unionPaddingInSse` reaches `dataMask`; a 2^24-byte element would make the mask
  -- far too big to build if the `n = 0` guard were missing.
  -- The element size is read at run time so the compiler can't evaluate the check early, and
  -- the check runs in a task with a 10 s budget so a missing guard fails promptly.
  let bigN := 16777216 + (← IO.monoMsNow) % 1
  let cheap := Task.spawn fun _ =>
    CType.dataMask (.array (.array .char bigN 0) 0 0) == 0 &&
      rules [Layout.union .amd64 [.field (.array (.array .char bigN 0) 0 0), .field .float]] ==
        [.zeroLengthArray]
  let budget ← IO.asTask (IO.sleep 10000)
  match ← IO.waitAny [cheap.map Sum.inl, budget.map Sum.inr] with
  | .inl ok => check "gccRules: zero-length array of a huge element is cheap" ok
  | .inr _ =>
    IO.eprintln "FAIL: gccRules: zero-length array of a huge element is cheap (over 10 s)"
    IO.Process.exit 1
  check "gccRules: _Float128 before an SSE fit decision" <|
    let dd := Layout.struct .amd64 [.field .double, .field .double]
    rules ([.float128] ++ List.replicate 6 .double ++ [dd, .double]) == [.float128SseCount] &&
      -- With room for the struct either way, no difference.
      rules ([.float128] ++ List.replicate 4 .double ++ [dd, .double]) == [] &&
      -- Without the _Float128, nothing to tag.
      rules (List.replicate 7 .double ++ [dd, .double]) == [] &&
      -- Other two-register arguments: a mixed INTEGER/SSE struct and `_Complex double`.
      rules ([.float128] ++ List.replicate 7 .double ++
        [Layout.struct .amd64 [.field .long, .field .double], .double]) == [.float128SseCount] &&
      rules ([.float128] ++ List.replicate 6 .double ++ [.complexDouble, .double]) ==
        [.float128SseCount] &&
      -- Single-register arguments spill alike under both compilers (probed).
      rules ([.float128] ++ List.replicate 8 .double) == [] &&
      rules ([.float128] ++ List.replicate 7 .double ++
        [Layout.struct .amd64 [.field .double], .double]) == [] &&
      rules ([.float128] ++ List.replicate 7 .double ++ [.float128, .double]) == []
  check "gccRules: _Float128 in an aggregate"
    (rules [Layout.struct .amd64 [.field .float128], .float128] == [.float128InAggregate])
  check "gccRules: unnamed _Float128 in a register" <|
    (classify ⟨none, [.int], true⟩ [.int, .float128]).gccRules == [.float128VarArg] &&
      -- On the stack (all eight SSE registers taken), both compilers read the overflow area.
      (classify ⟨none, [.int], true⟩ (List.replicate 8 .double ++ [.float128])).gccRules == [] &&
      -- Named: not affected.
      (classify ⟨none, [.int, .float128], true⟩ []).gccRules == []
  check "gccRules: __int128 on the stack"
    (rules (List.replicate 5 .long ++ [.int128, .long]) == [.int128OnStack] &&
      rules (List.replicate 4 .long ++ [.int128, .long]) == [] &&
      -- No INTEGER register left and no padding: GCC and Clang agree.
      rules (List.replicate 6 .long ++ [.int128, .long]) == [] &&
      -- Padded to 16 (Clang 15 aligns it to 8).
      rules (List.replicate 6 .long ++ [.int, .int128]) == [.int128OnStack] &&
      -- The hidden return pointer counts.
      (classify ⟨some big, List.replicate 4 .long ++ [.int128, .long], false⟩).gccRules ==
        [.int128OnStack])
  -- The size cutoff comes before the scan: a 64 KiB buffer member is classified at once.
  let buf := Layout.struct .amd64 [.field (.array .char 65536 0), .field .long]
  check "large buffer" ((classifyType buf).length == 8193 && (classifyType buf).all (· == .memory))

end CallTests
