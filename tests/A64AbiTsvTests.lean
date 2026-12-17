/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import VerifiedAsm.Call.Types

/-!
# The AAPCS64 probe tables as test assertions

`tests/aarch64/abi/<compiler>/results.tsv` are the results of the GCC black-box probes of
milestone 17 (step 17.0): for every probed C type, its `sizeof`, `_Alignof`, member offsets and
bit-field bit masks (the `layout` rows), and where GCC passes and returns it (the other rows).
They are the specification of the AAPCS64 layout and classification rules
(`docs/CALLS.md`, "AAPCS64 layout"): where a rule and a row disagree, the row wins.

`layoutTable` gives each probed type, by its case name, as declarations for
`Layout.struct`/`Layout.union` under `.aapcs64`, translated by `tests/aarch64/abi/c2lean.py`
from the C declaration of the probe generator (`tests/aarch64/abi/gen.py`, quoted in each
entry). `layoutFailures` reads every TSV and checks
every `layout` row against that layout; a row whose case has no entry, or whose item it does
not know, fails. The probe prints `sizeof`, `alignof` and every named member's offset or
bit mask, and `scripts/check-abi-tsv.py` checks that each TSV has exactly the rows the generator
expects, so no assertion can be lost by a missing row. The passing half (the `arg`, `ret` and `va` rows, against the AAPCS64
classifier) is milestone 17's step 17.6. `scripts/check-abi-tsv.py` also checks that the
TSVs of different GCC versions agree.

The `#guard`s at the end are the fixed layout cases of the plan's step 17.2, each against both
rule sets where they differ.
-/

namespace A64AbiTsvTests

open VerifiedAsm.Call

/-- Scalars `CType` has no abbreviation for (on AArch64 `char` is unsigned). -/
abbrev uchar : CType := .scalar (.int .b1 false)
abbrev ushort : CType := .scalar (.int .b2 false)
abbrev uint : CType := .scalar (.int .b4 false)
abbrev uint128 : CType := .scalar (.int128 false)

/-- A named field, with its `alignAs` (`_Alignas`, or an `aligned` attribute on the member) and
its `typeAlign` (the alignment an `aligned` typedef of its type sets). -/
def F (n : String) (t : CType) (alignAs : Nat := 0) (typeAlign : Nat := 0) : String × Decl :=
  (n, .field t alignAs typeAlign)
/-- A bit-field; `""` is an unnamed one. -/
def B (n : String) (u : BitUnit) (signed : Bool) (w : Nat) (typeAlign : Nat := 0) :
    String × Decl :=
  (n, .bitfield u signed w (n != "") typeAlign)
/-- A flexible array member, with its `alignAs` and `typeAlign` as for `F`. -/
def X (n : String) (t : CType) (alignAs : Nat := 0) (typeAlign : Nat := 0) : String × Decl :=
  (n, .flexible t alignAs typeAlign)

/-- A nested structure or union, laid out under AAPCS64. -/
def st (ms : List (String × Decl)) (packed : Bool := false) (minAlign : Nat := 1) : CType :=
  Layout.struct .aapcs64 (ms.map (·.2)) packed minAlign
def un (ms : List (String × Decl)) (packed : Bool := false) (minAlign : Nat := 1) : CType :=
  Layout.union .aapcs64 (ms.map (·.2)) packed minAlign

/-- A probed type: a scalar (with the alignment of an `aligned` typedef, if any, which sets the
alignment, lowering it too: `__int128 __attribute__((aligned(8)))` is 16/8), or an aggregate
with named member declarations. -/
inductive Entry where
  | scalar (t : CType) (alignAs : Nat := 0)
  | struct (ms : List (String × Decl)) (packed : Bool := false) (minAlign : Nat := 1)
  | union (ms : List (String × Decl)) (packed : Bool := false) (minAlign : Nat := 1)

def Entry.ctype : Entry → CType
  | .scalar t _ => t
  | .struct ms p a => st ms p a
  | .union ms p a => un ms p a

def Entry.size (e : Entry) : Nat := e.ctype.size

def Entry.align : Entry → Nat
  | .scalar t a => if a = 0 then t.align else a
  | e => e.ctype.align

/-- The member declared with name `n`, as laid out. -/
def Entry.member (e : Entry) (n : String) : Option Member :=
  let names : List String := match e with
    | .scalar .. => [] | .struct ms .. | .union ms .. => ms.map (·.1)
  let members := match e.ctype with | .agg _ _ _ ms _ => ms | _ => []
  match names.findIdx? (· == n) with
  | some i => members[i]?
  | none => none

/-- The bytes of a `size`-byte object with bits `[bo, bo + w)` set, as lowercase hex (byte 0
first), as the probe prints a bit-field's mask. -/
def maskHex (size bo w : Nat) : String := Id.run do
  let mut s := ""
  for k in [0:size] do
    let mut b := 0
    for j in [0:8] do
      if bo ≤ 8 * k + j && 8 * k + j < bo + w then b := b ||| (1 <<< j)
    let h := Nat.toDigits 16 b
    s := s ++ String.ofList (if h.length < 2 then '0' :: h else h)
  return s

/-- The probed types, `(case, C declaration in gen.py, entry)`, generated from `gen.py`'s
declarations by `tests/aarch64/abi/c2lean.py` (`scripts/check-abi-tsv.py` checks that they
agree, and `--write` regenerates them). `long_a16` is the generator's
`typedef long long_a16 __attribute__((aligned(16)))`; `va_list` is AAPCS64's (its appendix
"Variable argument lists"). -/
def layoutTable : List (String × String × Entry) := [
-- BEGIN GENERATED by tests/aarch64/abi/c2lean.py (scripts/check-abi-tsv.py --write)
  ("schar", "signed char",
    .scalar .char),
  ("uchar", "unsigned char",
    .scalar uchar),
  ("char", "char",
    .scalar uchar),
  ("short", "short",
    .scalar .short),
  ("ushort", "unsigned short",
    .scalar ushort),
  ("int", "int",
    .scalar .int),
  ("uint", "unsigned int",
    .scalar uint),
  ("long", "long",
    .scalar .long),
  ("ulong", "unsigned long",
    .scalar .ulong),
  ("bool", "_Bool",
    .scalar .bool),
  ("i128", "__int128",
    .scalar .int128),
  ("u128", "unsigned __int128",
    .scalar uint128),
  ("ptr", "void *",
    .scalar .ptr),
  ("float", "float",
    .scalar .float),
  ("double", "double",
    .scalar .double),
  ("ldouble", "long double",
    .scalar .float128),
  ("long_a16", "long __attribute__((aligned(16)))",
    .scalar .long 16),
  ("long_a32", "long __attribute__((aligned(32)))",
    .scalar .long 32),
  ("i128_a8", "__int128 __attribute__((aligned(8)))",
    .scalar .int128 8),
  ("long_a4", "long __attribute__((aligned(4)))",
    .scalar .long 4),
  ("s_l2", "struct { long a, b; }",
    .struct [F "a" .long, F "b" .long]),
  ("s_w16", "struct { long a, b; } __attribute__((aligned(16)))",
    .struct [F "a" .long, F "b" .long] (minAlign := 16)),
  ("s_m16", "struct { _Alignas(16) long a; long b; }",
    .struct [F "a" .long 16, F "b" .long]),
  ("s_w16_1", "struct { long a; } __attribute__((aligned(16)))",
    .struct [F "a" .long] (minAlign := 16)),
  ("s_m16_c", "struct { _Alignas(16) char c; }",
    .struct [F "c" uchar 16]),
  ("s_ma16_l", "struct { long_a16 a; }",
    .struct [F "a" .long (typeAlign := 16)]),
  ("s_i128", "struct { __int128 a; }",
    .struct [F "a" .int128]),
  ("s_i128_pa16", "struct __attribute__((packed, aligned(16))) { __int128 a; }",
    .struct [F "a" .int128] (packed := true) (minAlign := 16)),
  ("s_i128_p", "struct __attribute__((packed)) { __int128 a; }",
    .struct [F "a" .int128] (packed := true)),
  ("s_i128_pa8", "struct __attribute__((packed, aligned(8))) { __int128 a; }",
    .struct [F "a" .int128] (packed := true) (minAlign := 8)),
  ("s_l2_p", "struct __attribute__((packed)) { long a, b; }",
    .struct [F "a" .long, F "b" .long] (packed := true)),
  ("s_cl", "struct { char c; long l; }",
    .struct [F "c" uchar, F "l" .long]),
  ("s_cl_p", "struct __attribute__((packed)) { char c; long l; }",
    .struct [F "c" uchar, F "l" .long] (packed := true)),
  ("s_cl_pa16", "struct __attribute__((packed, aligned(16))) { char c; long l; }",
    .struct [F "c" uchar, F "l" .long] (packed := true) (minAlign := 16)),
  ("s_m16_p", "struct __attribute__((packed)) { _Alignas(16) long a; long b; }",
    .struct [F "a" .long 16, F "b" .long] (packed := true)),
  ("s_i128m_p", "struct __attribute__((packed)) { __int128 a __attribute__((aligned(16))); }",
    .struct [F "a" .int128 16] (packed := true)),
  ("s_w32", "struct { long a; } __attribute__((aligned(32)))",
    .struct [F "a" .long] (minAlign := 32)),
  ("s_m32", "struct { _Alignas(32) long a; }",
    .struct [F "a" .long 32]),
  ("s_li", "struct { long a; int b; }",
    .struct [F "a" .long, F "b" .int]),
  ("s_3i", "struct { int a, b, c; }",
    .struct [F "a" .int, F "b" .int, F "c" .int]),
  ("s_c9", "struct { char c[9]; }",
    .struct [F "c" (.array uchar 9 0)]),
  ("s_c16", "struct { char c[16]; }",
    .struct [F "c" (.array uchar 16 0)]),
  ("s_l3", "struct { long a, b, c; }",
    .struct [F "a" .long, F "b" .long, F "c" .long]),
  ("s_c17", "struct { char c[17]; }",
    .struct [F "c" (.array uchar 17 0)]),
  ("s_empty", "struct { }",
    .struct []),
  ("s_empty_a16", "struct { } __attribute__((aligned(16)))",
    .struct [] (minAlign := 16)),
  ("s_zarr", "struct { int a[0]; }",
    .struct [F "a" (.array .int 0 0)]),
  ("s_flex", "struct { long a; char b[]; }",
    .struct [F "a" .long, X "b" uchar]),
  ("s_zl", "struct { long a; int z[0]; }",
    .struct [F "a" .long, F "z" (.array .int 0 0)]),
  ("s_e_l", "struct { struct { } e; long a; }",
    .struct [F "e" (st []), F "a" .long]),
  ("s_l_z128", "struct { long a; __int128 z[0]; }",
    .struct [F "a" .long, F "z" (.array .int128 0 0)]),
  ("s_c16_f128", "struct { char x[16]; __int128 tail[]; }",
    .struct [F "x" (.array uchar 16 0), X "tail" .int128]),
  ("s_c16_f128_pa16", "struct __attribute__((packed, aligned(16))) { char x[16]; __int128 tail[]; }",
    .struct [F "x" (.array uchar 16 0), X "tail" .int128] (packed := true) (minAlign := 16)),
  ("u_lc12", "union { long a; char c[12]; }",
    .union [F "a" .long, F "c" (.array uchar 12 0)]),
  ("u_i128c", "union { __int128 a; char c; }",
    .union [F "a" .int128, F "c" uchar]),
  ("u_fi", "union { float f; int i; }",
    .union [F "f" .float, F "i" .int]),
  ("u_fd", "union { float f; double d; }",
    .union [F "f" .float, F "d" .double]),
  ("u_ff", "union { float a; float b; }",
    .union [F "a" .float, F "b" .float]),
  ("u_sf2", "union { struct { float a, b; } s; float c[2]; }",
    .union [F "s" (st [F "a" .float, F "b" .float]), F "c" (.array .float 2 0)]),
  ("u_df2", "union { double d; float f[2]; }",
    .union [F "d" .double, F "f" (.array .float 2 0)]),
  ("u_lc_p", "union __attribute__((packed)) { long a; char c; }",
    .union [F "a" .long, F "c" uchar] (packed := true)),
  ("s_fi", "struct { float a; int b; }",
    .struct [F "a" .float, F "b" .int]),
  ("s_dl", "struct { double a; long b; }",
    .struct [F "a" .double, F "b" .long]),
  ("s_f5", "struct { float a, b, c, d, e; }",
    .struct [F "a" .float, F "b" .float, F "c" .float, F "d" .float, F "e" .float]),
  ("s_fd", "struct { float a; double b; }",
    .struct [F "a" .float, F "b" .double]),
  ("s_f3c", "struct { float a[3]; char c; }",
    .struct [F "a" (.array .float 3 0), F "c" uchar]),
  ("s_ff_a16", "struct { float a, b; } __attribute__((aligned(16)))",
    .struct [F "a" .float, F "b" .float] (minAlign := 16)),
  ("s_f_bf0_f", "struct { float a; int : 0; float b; }",
    .struct [F "a" .float, B "" .b4 true 0, F "b" .float]),
  ("s_f_e_f", "struct { float a; struct { } e; float b; }",
    .struct [F "a" .float, F "e" (st []), F "b" .float]),
  ("s_d_a16", "struct { double a; } __attribute__((aligned(16)))",
    .struct [F "a" .double] (minAlign := 16)),
  ("s_ldl", "struct { long double a; long b; }",
    .struct [F "a" .float128, F "b" .long]),
  ("s_ff", "struct { float a, b; }",
    .struct [F "a" .float, F "b" .float]),
  ("s_d4", "struct { double a[4]; }",
    .struct [F "a" (.array .double 4 0)]),
  ("s_d5", "struct { double a[5]; }",
    .struct [F "a" (.array .double 5 0)]),
  ("s_ld", "struct { long double a; }",
    .struct [F "a" .float128]),
  ("b_c_ul1_c", "struct { char a; unsigned long : 1; char b; }",
    .struct [F "a" uchar, B "" .b8 false 1, F "b" uchar]),
  ("b_l3", "struct { long a : 3; }",
    .struct [B "a" .b8 true 3]),
  ("b_i128_3", "struct { __int128 a : 3; }",
    .struct [B "a" .b16 true 3]),
  ("b_la16_3", "struct { long_a16 a : 3; }",
    .struct [B "a" .b8 true 3 (typeAlign := 16)]),
  ("b_i128_64_l", "struct { __int128 a : 64; long b; }",
    .struct [B "a" .b16 true 64, F "b" .long]),
  ("b_c_l0_c", "struct { char a; long : 0; char b; }",
    .struct [F "a" uchar, B "" .b8 true 0, F "b" uchar]),
  ("b_c_ul1", "struct { char a; unsigned long : 1; }",
    .struct [F "a" uchar, B "" .b8 false 1]),
  ("b_c_i128_1u", "struct { char a; __int128 : 1; }",
    .struct [F "a" uchar, B "" .b16 true 1]),
  ("s_l_ea16", "struct { long a; struct { } __attribute__((aligned(16))) e; }",
    .struct [F "a" .long, F "e" (st [] (minAlign := 16))]),
  ("s_c_ea16", "struct { char a; struct { } __attribute__((aligned(16))) e; }",
    .struct [F "a" uchar, F "e" (st [] (minAlign := 16))]),
  ("bx_u_named_char", "struct { char a; char b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b1 false 3, F "c" uchar]),
  ("bx_u_named_short", "struct { char a; short b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b2 true 3, F "c" uchar]),
  ("bx_u_named_int", "struct { char a; int b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b4 true 3, F "c" uchar]),
  ("bx_u_named_long", "struct { char a; long b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b8 true 3, F "c" uchar]),
  ("bx_u_named_i128", "struct { char a; __int128 b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b16 true 3, F "c" uchar]),
  ("bx_u_named_la16", "struct { char a; long_a16 b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b8 true 3 (typeAlign := 16), F "c" uchar]),
  ("bx_u_unnamed_char", "struct { char a; char : 3; char c; }",
    .struct [F "a" uchar, B "" .b1 false 3, F "c" uchar]),
  ("bx_u_unnamed_short", "struct { char a; short : 3; char c; }",
    .struct [F "a" uchar, B "" .b2 true 3, F "c" uchar]),
  ("bx_u_unnamed_int", "struct { char a; int : 3; char c; }",
    .struct [F "a" uchar, B "" .b4 true 3, F "c" uchar]),
  ("bx_u_unnamed_long", "struct { char a; long : 3; char c; }",
    .struct [F "a" uchar, B "" .b8 true 3, F "c" uchar]),
  ("bx_u_unnamed_i128", "struct { char a; __int128 : 3; char c; }",
    .struct [F "a" uchar, B "" .b16 true 3, F "c" uchar]),
  ("bx_u_unnamed_la16", "struct { char a; long_a16 : 3; char c; }",
    .struct [F "a" uchar, B "" .b8 true 3 (typeAlign := 16), F "c" uchar]),
  ("bx_u_zero_char", "struct { char a; char : 0; char c; }",
    .struct [F "a" uchar, B "" .b1 false 0, F "c" uchar]),
  ("bx_u_zero_short", "struct { char a; short : 0; char c; }",
    .struct [F "a" uchar, B "" .b2 true 0, F "c" uchar]),
  ("bx_u_zero_int", "struct { char a; int : 0; char c; }",
    .struct [F "a" uchar, B "" .b4 true 0, F "c" uchar]),
  ("bx_u_zero_long", "struct { char a; long : 0; char c; }",
    .struct [F "a" uchar, B "" .b8 true 0, F "c" uchar]),
  ("bx_u_zero_i128", "struct { char a; __int128 : 0; char c; }",
    .struct [F "a" uchar, B "" .b16 true 0, F "c" uchar]),
  ("bx_u_zero_la16", "struct { char a; long_a16 : 0; char c; }",
    .struct [F "a" uchar, B "" .b8 true 0 (typeAlign := 16), F "c" uchar]),
  ("bx_p_named_char", "struct __attribute__((packed)) { char a; char b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b1 false 3, F "c" uchar] (packed := true)),
  ("bx_p_named_short", "struct __attribute__((packed)) { char a; short b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b2 true 3, F "c" uchar] (packed := true)),
  ("bx_p_named_int", "struct __attribute__((packed)) { char a; int b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b4 true 3, F "c" uchar] (packed := true)),
  ("bx_p_named_long", "struct __attribute__((packed)) { char a; long b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b8 true 3, F "c" uchar] (packed := true)),
  ("bx_p_named_i128", "struct __attribute__((packed)) { char a; __int128 b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b16 true 3, F "c" uchar] (packed := true)),
  ("bx_p_named_la16", "struct __attribute__((packed)) { char a; long_a16 b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b8 true 3 (typeAlign := 16), F "c" uchar] (packed := true)),
  ("bx_p_unnamed_char", "struct __attribute__((packed)) { char a; char : 3; char c; }",
    .struct [F "a" uchar, B "" .b1 false 3, F "c" uchar] (packed := true)),
  ("bx_p_unnamed_short", "struct __attribute__((packed)) { char a; short : 3; char c; }",
    .struct [F "a" uchar, B "" .b2 true 3, F "c" uchar] (packed := true)),
  ("bx_p_unnamed_int", "struct __attribute__((packed)) { char a; int : 3; char c; }",
    .struct [F "a" uchar, B "" .b4 true 3, F "c" uchar] (packed := true)),
  ("bx_p_unnamed_long", "struct __attribute__((packed)) { char a; long : 3; char c; }",
    .struct [F "a" uchar, B "" .b8 true 3, F "c" uchar] (packed := true)),
  ("bx_p_unnamed_i128", "struct __attribute__((packed)) { char a; __int128 : 3; char c; }",
    .struct [F "a" uchar, B "" .b16 true 3, F "c" uchar] (packed := true)),
  ("bx_p_unnamed_la16", "struct __attribute__((packed)) { char a; long_a16 : 3; char c; }",
    .struct [F "a" uchar, B "" .b8 true 3 (typeAlign := 16), F "c" uchar] (packed := true)),
  ("bx_p_zero_char", "struct __attribute__((packed)) { char a; char : 0; char c; }",
    .struct [F "a" uchar, B "" .b1 false 0, F "c" uchar] (packed := true)),
  ("bx_p_zero_short", "struct __attribute__((packed)) { char a; short : 0; char c; }",
    .struct [F "a" uchar, B "" .b2 true 0, F "c" uchar] (packed := true)),
  ("bx_p_zero_int", "struct __attribute__((packed)) { char a; int : 0; char c; }",
    .struct [F "a" uchar, B "" .b4 true 0, F "c" uchar] (packed := true)),
  ("bx_p_zero_long", "struct __attribute__((packed)) { char a; long : 0; char c; }",
    .struct [F "a" uchar, B "" .b8 true 0, F "c" uchar] (packed := true)),
  ("bx_p_zero_i128", "struct __attribute__((packed)) { char a; __int128 : 0; char c; }",
    .struct [F "a" uchar, B "" .b16 true 0, F "c" uchar] (packed := true)),
  ("bx_p_zero_la16", "struct __attribute__((packed)) { char a; long_a16 : 0; char c; }",
    .struct [F "a" uchar, B "" .b8 true 0 (typeAlign := 16), F "c" uchar] (packed := true)),
  ("bx_p_named_c_m16", "struct __attribute__((packed)) { char a; int b : 3; _Alignas(16) char c; }",
    .struct [F "a" uchar, B "b" .b4 true 3, F "c" uchar 16] (packed := true)),
  ("bx_p_named_ul1", "struct __attribute__((packed)) { char a; unsigned long b : 1; char c; }",
    .struct [F "a" uchar, B "b" .b8 false 1, F "c" uchar] (packed := true)),
  ("bx_p_zero_ul", "struct __attribute__((packed)) { char a; unsigned long : 0; char c; }",
    .struct [F "a" uchar, B "" .b8 false 0, F "c" uchar] (packed := true)),
  ("bx_p_la16_alone", "struct __attribute__((packed)) { long_a16 b : 3; }",
    .struct [B "b" .b8 true 3 (typeAlign := 16)] (packed := true)),
  ("bx_p_la16_c", "struct __attribute__((packed)) { char a; long_a16 b : 3; }",
    .struct [F "a" uchar, B "b" .b8 true 3 (typeAlign := 16)] (packed := true)),
  ("h_f1", "struct { float a; }",
    .struct [F "a" .float]),
  ("h_f1_a8", "struct { float a; } __attribute__((aligned(8)))",
    .struct [F "a" .float] (minAlign := 8)),
  ("h_f1_a16", "struct { float a; } __attribute__((aligned(16)))",
    .struct [F "a" .float] (minAlign := 16)),
  ("h_f2", "struct { float a, b; }",
    .struct [F "a" .float, F "b" .float]),
  ("h_f2_a8", "struct { float a, b; } __attribute__((aligned(8)))",
    .struct [F "a" .float, F "b" .float] (minAlign := 8)),
  ("h_f2_a16", "struct { float a, b; } __attribute__((aligned(16)))",
    .struct [F "a" .float, F "b" .float] (minAlign := 16)),
  ("h_f3", "struct { float a, b, c; }",
    .struct [F "a" .float, F "b" .float, F "c" .float]),
  ("h_f3_a8", "struct { float a, b, c; } __attribute__((aligned(8)))",
    .struct [F "a" .float, F "b" .float, F "c" .float] (minAlign := 8)),
  ("h_f3_a16", "struct { float a, b, c; } __attribute__((aligned(16)))",
    .struct [F "a" .float, F "b" .float, F "c" .float] (minAlign := 16)),
  ("h_f4", "struct { float a, b, c, d; }",
    .struct [F "a" .float, F "b" .float, F "c" .float, F "d" .float]),
  ("h_f4_a8", "struct { float a, b, c, d; } __attribute__((aligned(8)))",
    .struct [F "a" .float, F "b" .float, F "c" .float, F "d" .float] (minAlign := 8)),
  ("h_f4_a16", "struct { float a, b, c, d; } __attribute__((aligned(16)))",
    .struct [F "a" .float, F "b" .float, F "c" .float, F "d" .float] (minAlign := 16)),
  ("h_d1", "struct { double a; }",
    .struct [F "a" .double]),
  ("h_d1_a8", "struct { double a; } __attribute__((aligned(8)))",
    .struct [F "a" .double] (minAlign := 8)),
  ("h_d1_a16", "struct { double a; } __attribute__((aligned(16)))",
    .struct [F "a" .double] (minAlign := 16)),
  ("h_d2", "struct { double a, b; }",
    .struct [F "a" .double, F "b" .double]),
  ("h_d2_a8", "struct { double a, b; } __attribute__((aligned(8)))",
    .struct [F "a" .double, F "b" .double] (minAlign := 8)),
  ("h_d2_a16", "struct { double a, b; } __attribute__((aligned(16)))",
    .struct [F "a" .double, F "b" .double] (minAlign := 16)),
  ("h_d3", "struct { double a, b, c; }",
    .struct [F "a" .double, F "b" .double, F "c" .double]),
  ("h_d3_a8", "struct { double a, b, c; } __attribute__((aligned(8)))",
    .struct [F "a" .double, F "b" .double, F "c" .double] (minAlign := 8)),
  ("h_d3_a16", "struct { double a, b, c; } __attribute__((aligned(16)))",
    .struct [F "a" .double, F "b" .double, F "c" .double] (minAlign := 16)),
  ("h_d4", "struct { double a, b, c, d; }",
    .struct [F "a" .double, F "b" .double, F "c" .double, F "d" .double]),
  ("h_d4_a8", "struct { double a, b, c, d; } __attribute__((aligned(8)))",
    .struct [F "a" .double, F "b" .double, F "c" .double, F "d" .double] (minAlign := 8)),
  ("h_d4_a16", "struct { double a, b, c, d; } __attribute__((aligned(16)))",
    .struct [F "a" .double, F "b" .double, F "c" .double, F "d" .double] (minAlign := 16)),
  ("hu_sf2", "union { struct { float a, b; } s; float c[2]; }",
    .union [F "s" (st [F "a" .float, F "b" .float]), F "c" (.array .float 2 0)]),
  ("hu_f_f2", "union { float a; float b[2]; }",
    .union [F "a" .float, F "b" (.array .float 2 0)]),
  ("hu_d_f2", "union { double d; float f[2]; }",
    .union [F "d" .double, F "f" (.array .float 2 0)]),
  ("hu_sf2_a8", "union { struct { float a, b; } s; float c[2]; } __attribute__((aligned(8)))",
    .union [F "s" (st [F "a" .float, F "b" .float]), F "c" (.array .float 2 0)] (minAlign := 8)),
  ("hu_f_f2_a8", "union { float a; float b[2]; } __attribute__((aligned(8)))",
    .union [F "a" .float, F "b" (.array .float 2 0)] (minAlign := 8)),
  ("hu_d_f2_a8", "union { double d; float f[2]; } __attribute__((aligned(8)))",
    .union [F "d" .double, F "f" (.array .float 2 0)] (minAlign := 8)),
  ("hu_sf2_a16", "union { struct { float a, b; } s; float c[2]; } __attribute__((aligned(16)))",
    .union [F "s" (st [F "a" .float, F "b" .float]), F "c" (.array .float 2 0)] (minAlign := 16)),
  ("hu_f_f2_a16", "union { float a; float b[2]; } __attribute__((aligned(16)))",
    .union [F "a" .float, F "b" (.array .float 2 0)] (minAlign := 16)),
  ("hu_d_f2_a16", "union { double d; float f[2]; } __attribute__((aligned(16)))",
    .union [F "d" .double, F "f" (.array .float 2 0)] (minAlign := 16)),
  ("h_f_z0", "struct { float f; float z[0]; }",
    .struct [F "f" .float, F "z" (.array .float 0 0)]),
  ("h_f_flex", "struct { float f; float z[]; }",
    .struct [F "f" .float, X "z" .float]),
  ("h_d_z0", "struct { double d; double z[0]; }",
    .struct [F "d" .double, F "z" (.array .double 0 0)]),
  ("h_f_bf0_d", "struct { float a; long : 0; float b; }",
    .struct [F "a" .float, B "" .b8 true 0, F "b" .float]),
  ("h_f_e16_f", "struct { float a; struct { } __attribute__((aligned(16))) e; float b; }",
    .struct [F "a" .float, F "e" (st [] (minAlign := 16)), F "b" .float]),
  ("z_bf0", "struct { int : 0; }",
    .struct [B "" .b4 true 0]),
  ("z_lbf0", "struct { long : 0; }",
    .struct [B "" .b8 true 0]),
  ("z_bf0_flex", "struct { int : 0; char t[]; }",
    .struct [B "" .b4 true 0, X "t" uchar]),
  ("z_bf0_flex16", "struct { int : 0; _Alignas(16) char t[]; }",
    .struct [B "" .b4 true 0, X "t" uchar 16]),
  ("z_e_e", "struct { struct { } a; struct { } __attribute__((aligned(16))) b; }",
    .struct [F "a" (st []), F "b" (st [] (minAlign := 16))]),
  ("s_fx", "struct { char n; _Alignas(16) char tail[]; }",
    .struct [F "n" uchar, X "tail" uchar 16]),
  ("s_fx_w16", "struct { char n; char tail[]; } __attribute__((aligned(16)))",
    .struct [F "n" uchar, X "tail" uchar] (minAlign := 16)),
  ("s_l_fx16", "struct { long a; _Alignas(16) char tail[]; }",
    .struct [F "a" .long, X "tail" uchar 16]),
  ("bi_named", "struct { __int128 a : 3; }",
    .struct [B "a" .b16 true 3]),
  ("bi_unnamed", "struct { __int128 : 3; }",
    .struct [B "" .b16 true 3]),
  ("bi_c_named", "struct { char c; __int128 a : 3; }",
    .struct [F "c" uchar, B "a" .b16 true 3]),
  ("bi_c_unnamed", "struct { char c; __int128 : 3; }",
    .struct [F "c" uchar, B "" .b16 true 3]),
  ("bi_named_65", "struct { __int128 a : 65; }",
    .struct [B "a" .b16 true 65]),
  ("bi_c_named_p", "struct __attribute__((packed)) { char c; __int128 a : 3; }",
    .struct [F "c" uchar, B "a" .b16 true 3] (packed := true)),
  ("s_c_i128a8", "struct { char c; t_i128_a8 v; }",
    .struct [F "c" uchar, F "v" .int128 (typeAlign := 8)]),
  ("s_i128a8_1", "struct { t_i128_a8 v; }",
    .struct [F "v" .int128 (typeAlign := 8)]),
  ("s_c_la16t", "struct { char c; t_long_a16 v; }",
    .struct [F "c" uchar, F "v" .long (typeAlign := 16)]),
  ("s_c_la16t_p", "struct __attribute__((packed)) { char c; t_long_a16 v; }",
    .struct [F "c" uchar, F "v" .long (typeAlign := 16)] (packed := true)),
  ("s_c_i128a8_p", "struct __attribute__((packed)) { char c; t_i128_a8 v; }",
    .struct [F "c" uchar, F "v" .int128 (typeAlign := 8)] (packed := true)),
  ("s_c_i128a8_fx", "struct { char c; t_i128_a8 tail[]; }",
    .struct [F "c" uchar, X "tail" .int128 (typeAlign := 8)]),
  ("bt_c_i128a8_65", "struct { char c; t_i128_a8 v : 65; }",
    .struct [F "c" uchar, B "v" .b16 true 65 (typeAlign := 8)]),
  ("bt_c_i128a8_3", "struct { char c; t_i128_a8 v : 3; }",
    .struct [F "c" uchar, B "v" .b16 true 3 (typeAlign := 8)]),
  ("bt_lc_i128a8_100", "struct { long a; char c; t_i128_a8 v : 100; }",
    .struct [F "a" .long, F "c" uchar, B "v" .b16 true 100 (typeAlign := 8)]),
  ("bt_i_la4_40", "struct { int i; t_long_a4 v : 40; }",
    .struct [F "i" .int, B "v" .b8 true 40 (typeAlign := 4)]),
  ("bt_c_la4_3", "struct { char c; t_long_a4 v : 3; }",
    .struct [F "c" uchar, B "v" .b8 true 3 (typeAlign := 4)]),
  ("bt_c_la4_62", "struct { char c; t_long_a4 v : 62; }",
    .struct [F "c" uchar, B "v" .b8 true 62 (typeAlign := 4)]),
  ("bt_c_i128a8_0", "struct { char c; t_i128_a8 : 0; char d; }",
    .struct [F "c" uchar, B "" .b16 true 0 (typeAlign := 8), F "d" uchar]),
  ("bt_c_la4_0", "struct { char c; t_long_a4 : 0; char d; }",
    .struct [F "c" uchar, B "" .b8 true 0 (typeAlign := 4), F "d" uchar]),
  ("bt_c_la4_u7", "struct { char c; t_long_a4 : 7; char d; }",
    .struct [F "c" uchar, B "" .b8 true 7 (typeAlign := 4), F "d" uchar]),
  ("bt_p_c_i128a8_65", "struct __attribute__((packed)) { char c; t_i128_a8 v : 65; }",
    .struct [F "c" uchar, B "v" .b16 true 65 (typeAlign := 8)] (packed := true)),
  ("bt_p_c_la4_0", "struct __attribute__((packed)) { char c; t_long_a4 : 0; char d; }",
    .struct [F "c" uchar, B "" .b8 true 0 (typeAlign := 4), F "d" uchar] (packed := true)),
  ("bu_i128a8_65", "union { t_i128_a8 v : 65; }",
    .union [B "v" .b16 true 65 (typeAlign := 8)]),
  ("bu_c_la4_40", "union { char c; t_long_a4 v : 40; }",
    .union [F "c" uchar, B "v" .b8 true 40 (typeAlign := 4)]),
  ("s_c_i128a8_arr2", "struct { char c; t_i128_a8 a[2]; }",
    .struct [F "c" uchar, F "a" (.array .int128 2 8)]),
  ("s_c_la4_arr3", "struct { char c; t_long_a4 a[3]; }",
    .struct [F "c" uchar, F "a" (.array .long 3 4)]),
  ("s_arr_w16", "struct { struct { long a; } __attribute__((aligned(16))) e[1]; }",
    .struct [F "e" (.array (st [F "a" .long] (minAlign := 16)) 1 0)]),
  ("lb_c_i20", "struct { char a; int b : 20; }",
    .struct [F "a" uchar, B "b" .b4 true 20]),
  ("lb_i3_i30", "struct { int a : 3; int b : 30; }",
    .struct [B "a" .b4 true 3, B "b" .b4 true 30]),
  ("lb_c4_s10", "struct { char a : 4; short b : 10; }",
    .struct [B "a" .b1 false 4, B "b" .b2 true 10]),
  ("lb_c_i0_c", "struct { char a; int : 0; char b; }",
    .struct [F "a" uchar, B "" .b4 true 0, F "b" uchar]),
  ("lb_c_i128_0_c", "struct { char a; __int128 : 0; char b; }",
    .struct [F "a" uchar, B "" .b16 true 0, F "b" uchar]),
  ("lb_p_c_i20", "struct __attribute__((packed)) { char a; int b : 20; }",
    .struct [F "a" uchar, B "b" .b4 true 20] (packed := true)),
  ("lb_c_l7_c", "struct { char a; long b : 7; char c; }",
    .struct [F "a" uchar, B "b" .b8 true 7, F "c" uchar]),
  ("lb_u_c_l5u", "union { char a; long : 5; }",
    .union [F "a" uchar, B "" .b8 true 5]),
  ("lb_u_c_l5", "union { char a; long b : 5; }",
    .union [F "a" uchar, B "b" .b8 true 5]),
  ("lb_s_l63u", "struct { short a; long : 63; }",
    .struct [F "a" .short, B "" .b8 true 63]),
  ("lb_c_i1u_c", "struct { char a; int : 1; char b; }",
    .struct [F "a" uchar, B "" .b4 true 1, F "b" uchar]),
  ("lb_l33_l33", "struct { long a : 33; long b : 33; }",
    .struct [B "a" .b8 true 33, B "b" .b8 true 33]),
  ("lb_c3_i9", "struct { char a[3]; int b : 9; }",
    .struct [F "a" (.array uchar 3 0), B "b" .b4 true 9]),
  ("lb_c_i128_1u", "struct { char a; __int128 : 1; }",
    .struct [F "a" uchar, B "" .b16 true 1]),
  ("lb_c_la16_1u", "struct { char a; long_a16 : 1; }",
    .struct [F "a" uchar, B "" .b8 true 1 (typeAlign := 16)]),
  ("lb_c_s1u", "struct { char a; short : 1; }",
    .struct [F "a" uchar, B "" .b2 true 1]),
  ("lb_c_ul1u_p", "struct __attribute__((packed)) { char a; unsigned long : 1; char b; }",
    .struct [F "a" uchar, B "" .b8 false 1, F "b" uchar] (packed := true)),
  ("lb_i_c9", "struct { int a : 9; char b; }",
    .struct [B "a" .b4 true 9, F "b" uchar]),
-- END GENERATED
  ("va_list", "__builtin_va_list",
    .struct [F "__stack" .ptr, F "__gr_top" .ptr, F "__vr_top" .ptr, F "__gr_offs" .int,
      F "__vr_offs" .int])
]

/-- The value `item` of a `layout` row predicts for `e`, or an error. -/
def predict (e : Entry) (item : String) : Except String String :=
  if item == "sizeof" then .ok (toString e.size)
  else if item == "alignof" then .ok (toString e.align)
  else if item.startsWith "offsetof." then
    match e.member (item.drop 9).toString with
    | some (.field off _ _ _) | some (.flexible off ..) => .ok (toString off)
    | _ => .error "no such field"
  else if item.startsWith "bits." then
    match e.member (item.drop 5).toString with
    | some (.bitfield _ _ bo w _) => .ok (maskHex e.size bo w)
    | _ => .error "no such bit-field"
  else .error "unknown item"

/-- The directory of the committed probe results. -/
def abiDir : System.FilePath := "tests" / "aarch64" / "abi"

/-- The `results.tsv` of every probed compiler. -/
def tsvFiles : IO (Array System.FilePath) := do
  let mut fs := #[]
  for d in ← abiDir.readDir do
    let f := d.path / "results.tsv"
    if ← f.pathExists then fs := fs.push f
  return fs.qsort (·.toString < ·.toString)

/-- Every `layout` row of every TSV against `layoutTable` (run from the repository root, as
`lake test` does). -/
def layoutFailures : IO (List String) := do
  let files ← tsvFiles
  if files.isEmpty then return [s!"no {abiDir}/*/results.tsv"]
  let mut fails := #[]
  let mut rows := 0
  for f in files do
    for line in (← IO.FS.readFile f).splitOn "\n" do
      match line.splitOn "\t" with
      | [_, "layout", case, item, value] =>
          rows := rows + 1
          match layoutTable.find? (·.1 == case) with
          | none => fails := fails.push s!"{f}: {case}: no layout table entry"
          | some (_, _, e) =>
              match predict e item with
              | .error m => fails := fails.push s!"{f}: {case} {item}: {m}"
              | .ok v =>
                  unless v == value do
                    fails := fails.push s!"{f}: {case} {item}: GCC {value}, Layout {v}"
      | _ => pure ()
  if rows == 0 then fails := fails.push "no layout rows"
  return fails.toList

def run : StateT (Array String) IO Unit := do
  for m in ← layoutFailures do modify (·.push s!"aapcs64 layout: {m}")

/-! ## Fixed cases (plan step 17.2) -/

/-- Size, alignment and natural alignment. -/
def san (t : CType) : Nat × Nat × Nat := (t.size, t.align, t.naturalAlign)

def members : CType → List Member
  | .agg _ _ _ ms _ => ms
  | _ => []

/-- Equal apart from the natural alignment. -/
def sameButNatural (a b : CType) : Bool :=
  a.size == b.size && a.align == b.align && members a == members b

-- Findings 5 and 6: `{__int128 a}` and `{char x[16]; __int128 tail[]}` against their
-- `packed, aligned(16)` forms: the same layout, a different natural alignment.
#guard
  let a := Layout.struct .aapcs64 [.field .int128]
  let b := Layout.struct .aapcs64 [.field .int128] (packed := true) (minAlign := 16)
  sameButNatural a b && a.naturalAlign == 16 && b.naturalAlign == 1
#guard
  let ds := [.field (.array .char 16 0), .flexible .int128]
  let a := Layout.struct .aapcs64 ds
  let b := Layout.struct .aapcs64 ds (packed := true) (minAlign := 16)
  sameButNatural a b && san a == (16, 16, 16) && b.naturalAlign == 1

-- A whole-aggregate modifier against a member modifier: `{long a, b} aligned(16)` and
-- `{_Alignas(16) long a; long b}`.
#guard san (Layout.struct .aapcs64 [.field .long, .field .long] (minAlign := 16)) == (16, 16, 8)
#guard san (Layout.struct .aapcs64 [.field .long 16, .field .long]) == (16, 16, 16)

-- `struct FX { char n; _Alignas(16) char tail[]; }` against
-- `struct { char n; char tail[]; } __attribute__((aligned(16)))`.
#guard san (Layout.struct .aapcs64 [.field .char, .flexible .char 16]) == (16, 16, 16)
#guard san (Layout.struct .aapcs64 [.field .char, .flexible .char] (minAlign := 16)) == (16, 16, 1)

-- A flexible array member of an `aligned` typedef element type takes the typedef's alignment:
-- `struct { char c; i128_a8 tail[]; }` (with `typedef __int128 i128_a8 aligned(8)`) puts `tail`
-- at 8 and is 8/8, natural alignment 8.
#guard
  let t := Layout.struct .aapcs64 [.field .char, .flexible .int128 (typeAlign := 8)]
  san t == (8, 8, 8) && (match t with
    | .agg _ _ _ [_, .flexible off ..] _ => off == 8
    | _ => false)

/-- Size and alignment of a structure under both rules. -/
def both (ds : List Decl) : (Nat × Nat) × (Nat × Nat) :=
  let a := Layout.struct .aapcs64 ds
  let x := Layout.struct .amd64 ds
  ((a.size, a.align), (x.size, x.align))

-- Finding 7, `{char a; unsigned long : 1; char b}`, and the rest of the bit-field table.
#guard both [.field .char, .bitfield .b8 false 1 false, .field .char] == ((8, 8), (3, 1))
#guard both [.field .char, .bitfield .b4 true 0 false, .field .char] == ((8, 4), (5, 1))
#guard both [.field .char, .bitfield .b8 true 0 false, .field .char] == ((16, 8), (9, 1))
#guard both [.field .char, .bitfield .b4 true 1 false, .field .char] == ((4, 4), (3, 1))
#guard both [.field .short, .bitfield .b8 true 63 false] == ((16, 8), (16, 2))
#guard
  let ds := [.field .char, .bitfield .b8 true 5 false]
  let a := Layout.union .aapcs64 ds
  let x := Layout.union .amd64 ds
  (a.size, a.align, x.size, x.align) == (8, 8, 1, 1)
-- `{char; long_a16 : 1}`: the over-aligned typedef places the bit-field at byte 16.
#guard (both [.field .char, .bitfield .b8 true 1 false (typeAlign := 16)]).1 == (32, 16)
-- `{char a; long_a16 b : 3; char c}`: b at bit 128, c at 17.
#guard
  let t := Layout.struct .aapcs64 [.field .char, .bitfield .b8 true 3 true (typeAlign := 16), .field .char]
  san t == (32, 16, 16) && members t == [.field 0 .char 1 0, .bitfield .b8 true 128 3 true, .field 17 .char 1 0]

-- Natural alignment 16 from a zero-length array and from an aligned empty member.
#guard san (Layout.struct .aapcs64 [.field .long, .field (.array .int128 0 0)]) == (16, 16, 16)
#guard san (Layout.struct .aapcs64
  [.field .long, .field (Layout.struct .aapcs64 [] (minAlign := 16))]) == (16, 16, 16)

-- Packed bit-fields: named and unnamed add no alignment (an over-aligned typedef included),
-- a zero-width one still aligns to its unit.
#guard
  let t := Layout.struct .aapcs64 [.field .char, .bitfield .b8 false 1 false, .field .char]
    (packed := true)
  san t == (3, 1, 1) && (members t).getLast? == some (Member.field 2 .char 1 0)
#guard
  let t := Layout.struct .aapcs64 [.field .char, .bitfield .b8 false 1, .field .char]
    (packed := true)
  san t == (3, 1, 1) && (members t).getLast? == some (Member.field 2 .char 1 0)
#guard san (Layout.struct .aapcs64 [.field .char, .bitfield .b8 false 0 false, .field .char]
  (packed := true)) == (16, 8, 8)
#guard san (Layout.struct .aapcs64 [.field .char, .bitfield .b8 true 3 true (typeAlign := 16), .field .char]
  (packed := true)) == (3, 1, 1)

-- A typedef's alignment on a field replaces the type's, lowering it too:
-- `{char c; i128_a8 v}` (`typedef __int128 i128_a8 __attribute__((aligned(8)))`) has `v` at 8.
#guard
  let t := Layout.struct .aapcs64 [.field .char, .field .int128 (typeAlign := 8)]
  san t == (24, 8, 8) && (members t).getLast? == some (Member.field 8 .int128 8 0)
-- A bit-field of a typedef that lowers the alignment: a 16-byte container at a multiple of 8
-- (`{long a; char c; i128_a8 v : 100}` has `v` at bit 72, 24/8) and the typedef's alignment for
-- the aggregate, natural alignment included.
#guard
  let t := Layout.struct .aapcs64 [.field .long, .field .char, .bitfield .b16 true 100 (typeAlign := 8)]
  san t == (24, 8, 8) && (members t).getLast? == some (Member.bitfield .b16 true 72 100 true)
#guard san (Layout.struct .aapcs64 [.field .char, .bitfield .b16 true 65 (typeAlign := 8)]) == (16, 8, 8)
#guard san (Layout.struct .aapcs64 [.field .int, .bitfield .b8 true 40 (typeAlign := 4)]) == (12, 4, 4)
-- An aggregate whose `aligned` typedef lowers its alignment below its natural one is well
-- formed: `typedef struct { __int128 x; } S16; typedef S16 A8 __attribute__((aligned(8)));` is
-- 16/8 with natural alignment 16, and `struct { char c; A8 v; }` has `v` at 8 and is 24/8 (GCC
-- 15.2 on AArch64 and GCC 14 on x86-64).
#guard
  let s16 := Layout.struct .aapcs64 [.field .int128]
  let a8 : CType := .agg .struct 16 8 (members s16) 16
  let t := Layout.struct .aapcs64 [.field .char, .field s16 (typeAlign := 8)]
  a8.wf && san a8 == (16, 8, 16) && t.wf && san t == (24, 8, 8) &&
    (members t).getLast? == some (Member.field 8 s16 8 0)
-- An array of a scalar typedef carries the typedef's alignment: `i128_a8 a[2]` is 32/8, so
-- `{char c; i128_a8 a[2]}` has `a` at 8 and is 40/8 (GCC 15.2 probe `s_c_i128a8_arr2`).
#guard
  let a := CType.array .int128 2 8
  a.wf && san a == (32, 8, 8) &&
    san (Layout.struct .aapcs64 [.field .char, .field a]) == (40, 8, 8)
-- The field keeps its declared (typedef) alignment, which packing does not reduce.
#guard members (Layout.struct .aapcs64 [.field .char, .field .int128 (typeAlign := 8)] (packed := true))
  == [.field 0 .char 1 0, .field 1 .int128 8 0]
-- while `_Alignas` only raises it, and is kept apart from the type's alignment, packed or not.
#guard san (Layout.struct .aapcs64 [.field .char, .field .int128 8]) == (32, 16, 16)
#guard members (Layout.struct .aapcs64 [.field .char, .field .int 16] (packed := true))
  == [.field 0 .char 1 0, .field 16 .int 4 16]
#guard members (Layout.union .aapcs64 [.field (.array .float 4 0) 16, .field (.array .float 3 0)])
  == [.field 0 (.array .float 4 0) 4 16, .field 0 (.array .float 3 0) 4 0]
-- An array's natural alignment counts its element type's modifiers.
#guard (CType.array (Layout.struct .aapcs64 [.field .long] (minAlign := 16)) 1 0).naturalAlign == 16
#guard san (Layout.struct .aapcs64
  [.field (.array (Layout.struct .aapcs64 [.field .long] (minAlign := 16)) 1 0)]) == (16, 16, 16)

-- `__int128` bit-fields (`BitUnit.b16`).
#guard san (Layout.struct .aapcs64 [.bitfield .b16 true 3]) == (16, 16, 16)
#guard san (Layout.struct .aapcs64 [.field .char, .bitfield .b16 true 1 false]) == (16, 16, 16)

end A64AbiTsvTests
