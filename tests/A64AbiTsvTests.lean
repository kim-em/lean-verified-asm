/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import VerifiedAsm.Call.Types
import AArch64Asm.Call.Classify
import AArch64Asm.Call.Varargs
import Std.Data.HashMap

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
expects, so no assertion can be lost by a missing row. `passingFailures`, the passing half
(step 17.6), checks every `arg`, `ret`, `callee`, `retcaller`, `psabi` and `asm` row against
the AAPCS64 classifier, `AArch64Asm.Call.classify` (below, "The passing half"), and every
`va` row against `va_start`'s model, `AArch64Asm.Varargs` (step 17.7, "The `va_list` after
`va_start`"). `scripts/check-abi-tsv.py` also checks that the TSVs of different GCC versions
agree.

The `#guard`s at the end are the fixed layout cases of the plan's step 17.2, each against both
rule sets where they differ; the classifier's fixed cases are in `tests/A64CallTests.lean`.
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

/-- The probed types, `(case, C declaration in gen.py, entry, mask)`, generated from `gen.py`'s
declarations and mask fields by `tests/aarch64/abi/c2lean.py` (`scripts/check-abi-tsv.py`
checks that they agree, and `--write` regenerates them). The mask is the parts of the type that
the probe's values set (`gen.py`'s mask fields, `dataMask`), each a path of member and array
element indices, `[]` being the whole object; `none` for a type the probes only lay out. `long_a16` is the generator's
`typedef long long_a16 __attribute__((aligned(16)))`; `va_list` is AAPCS64's (its appendix
"Variable argument lists"). -/
def layoutTable : List (String × String × Entry × Option (List (List Nat))) := [
-- BEGIN GENERATED by tests/aarch64/abi/c2lean.py (scripts/check-abi-tsv.py --write)
  ("schar", "signed char",
    .scalar .char,
    some [[]]),
  ("uchar", "unsigned char",
    .scalar uchar,
    some [[]]),
  ("char", "char",
    .scalar uchar,
    some [[]]),
  ("short", "short",
    .scalar .short,
    some [[]]),
  ("ushort", "unsigned short",
    .scalar ushort,
    some [[]]),
  ("int", "int",
    .scalar .int,
    some [[]]),
  ("uint", "unsigned int",
    .scalar uint,
    some [[]]),
  ("long", "long",
    .scalar .long,
    some [[]]),
  ("ulong", "unsigned long",
    .scalar .ulong,
    some [[]]),
  ("bool", "_Bool",
    .scalar .bool,
    some [[]]),
  ("i128", "__int128",
    .scalar .int128,
    some [[]]),
  ("u128", "unsigned __int128",
    .scalar uint128,
    some [[]]),
  ("ptr", "void *",
    .scalar .ptr,
    some [[]]),
  ("float", "float",
    .scalar .float,
    some [[]]),
  ("double", "double",
    .scalar .double,
    some [[]]),
  ("ldouble", "long double",
    .scalar .float128,
    some [[]]),
  ("long_a16", "long __attribute__((aligned(16)))",
    .scalar .long 16,
    some [[]]),
  ("long_a32", "long __attribute__((aligned(32)))",
    .scalar .long 32,
    some [[]]),
  ("i128_a8", "__int128 __attribute__((aligned(8)))",
    .scalar .int128 8,
    some [[]]),
  ("long_a4", "long __attribute__((aligned(4)))",
    .scalar .long 4,
    some [[]]),
  ("s_l2", "struct { long a, b; }",
    .struct [F "a" .long, F "b" .long],
    some [[0], [1]]),
  ("s_w16", "struct { long a, b; } __attribute__((aligned(16)))",
    .struct [F "a" .long, F "b" .long] (minAlign := 16),
    some [[0], [1]]),
  ("s_m16", "struct { _Alignas(16) long a; long b; }",
    .struct [F "a" .long 16, F "b" .long],
    some [[0], [1]]),
  ("s_w16_1", "struct { long a; } __attribute__((aligned(16)))",
    .struct [F "a" .long] (minAlign := 16),
    some [[0]]),
  ("s_m16_c", "struct { _Alignas(16) char c; }",
    .struct [F "c" uchar 16],
    some [[0]]),
  ("s_ma16_l", "struct { long_a16 a; }",
    .struct [F "a" .long (typeAlign := 16)],
    some [[0]]),
  ("s_i128", "struct { __int128 a; }",
    .struct [F "a" .int128],
    some [[0]]),
  ("s_i128_pa16", "struct __attribute__((packed, aligned(16))) { __int128 a; }",
    .struct [F "a" .int128] (packed := true) (minAlign := 16),
    some [[0]]),
  ("s_i128_p", "struct __attribute__((packed)) { __int128 a; }",
    .struct [F "a" .int128] (packed := true),
    some [[0]]),
  ("s_i128_pa8", "struct __attribute__((packed, aligned(8))) { __int128 a; }",
    .struct [F "a" .int128] (packed := true) (minAlign := 8),
    some [[0]]),
  ("s_l2_p", "struct __attribute__((packed)) { long a, b; }",
    .struct [F "a" .long, F "b" .long] (packed := true),
    some [[0], [1]]),
  ("s_cl", "struct { char c; long l; }",
    .struct [F "c" uchar, F "l" .long],
    some [[0], [1]]),
  ("s_cl_p", "struct __attribute__((packed)) { char c; long l; }",
    .struct [F "c" uchar, F "l" .long] (packed := true),
    some [[0], [1]]),
  ("s_cl_pa16", "struct __attribute__((packed, aligned(16))) { char c; long l; }",
    .struct [F "c" uchar, F "l" .long] (packed := true) (minAlign := 16),
    some [[0], [1]]),
  ("s_m16_p", "struct __attribute__((packed)) { _Alignas(16) long a; long b; }",
    .struct [F "a" .long 16, F "b" .long] (packed := true),
    some [[0], [1]]),
  ("s_i128m_p", "struct __attribute__((packed)) { __int128 a __attribute__((aligned(16))); }",
    .struct [F "a" .int128 16] (packed := true),
    some [[0]]),
  ("s_w32", "struct { long a; } __attribute__((aligned(32)))",
    .struct [F "a" .long] (minAlign := 32),
    some [[0]]),
  ("s_m32", "struct { _Alignas(32) long a; }",
    .struct [F "a" .long 32],
    some [[0]]),
  ("s_li", "struct { long a; int b; }",
    .struct [F "a" .long, F "b" .int],
    some [[0], [1]]),
  ("s_3i", "struct { int a, b, c; }",
    .struct [F "a" .int, F "b" .int, F "c" .int],
    some [[0], [1], [2]]),
  ("s_c9", "struct { char c[9]; }",
    .struct [F "c" (.array uchar 9 0)],
    some [[0]]),
  ("s_c16", "struct { char c[16]; }",
    .struct [F "c" (.array uchar 16 0)],
    some [[0]]),
  ("s_l3", "struct { long a, b, c; }",
    .struct [F "a" .long, F "b" .long, F "c" .long],
    some [[0], [1], [2]]),
  ("s_c17", "struct { char c[17]; }",
    .struct [F "c" (.array uchar 17 0)],
    some [[0]]),
  ("s_empty", "struct { }",
    .struct [],
    some []),
  ("s_empty_a16", "struct { } __attribute__((aligned(16)))",
    .struct [] (minAlign := 16),
    some []),
  ("s_zarr", "struct { int a[0]; }",
    .struct [F "a" (.array .int 0 0)],
    some []),
  ("s_flex", "struct { long a; char b[]; }",
    .struct [F "a" .long, X "b" uchar],
    some [[0]]),
  ("s_zl", "struct { long a; int z[0]; }",
    .struct [F "a" .long, F "z" (.array .int 0 0)],
    some [[0]]),
  ("s_e_l", "struct { struct { } e; long a; }",
    .struct [F "e" (st []), F "a" .long],
    some [[1]]),
  ("s_l_z128", "struct { long a; __int128 z[0]; }",
    .struct [F "a" .long, F "z" (.array .int128 0 0)],
    some [[0]]),
  ("s_c16_f128", "struct { char x[16]; __int128 tail[]; }",
    .struct [F "x" (.array uchar 16 0), X "tail" .int128],
    some [[0]]),
  ("s_c16_f128_pa16", "struct __attribute__((packed, aligned(16))) { char x[16]; __int128 tail[]; }",
    .struct [F "x" (.array uchar 16 0), X "tail" .int128] (packed := true) (minAlign := 16),
    some [[0]]),
  ("u_lc12", "union { long a; char c[12]; }",
    .union [F "a" .long, F "c" (.array uchar 12 0)],
    some [[1]]),
  ("u_i128c", "union { __int128 a; char c; }",
    .union [F "a" .int128, F "c" uchar],
    some [[0]]),
  ("u_fi", "union { float f; int i; }",
    .union [F "f" .float, F "i" .int],
    some [[0], [1]]),
  ("u_fd", "union { float f; double d; }",
    .union [F "f" .float, F "d" .double],
    some [[0], [1]]),
  ("u_ff", "union { float a; float b; }",
    .union [F "a" .float, F "b" .float],
    some [[0], [1]]),
  ("u_sf2", "union { struct { float a, b; } s; float c[2]; }",
    .union [F "s" (st [F "a" .float, F "b" .float]), F "c" (.array .float 2 0)],
    some [[0, 0], [0, 1], [1]]),
  ("u_df2", "union { double d; float f[2]; }",
    .union [F "d" .double, F "f" (.array .float 2 0)],
    some [[0], [1]]),
  ("u_lc_p", "union __attribute__((packed)) { long a; char c; }",
    .union [F "a" .long, F "c" uchar] (packed := true),
    some [[0], [1]]),
  ("s_fi", "struct { float a; int b; }",
    .struct [F "a" .float, F "b" .int],
    some [[0], [1]]),
  ("s_dl", "struct { double a; long b; }",
    .struct [F "a" .double, F "b" .long],
    some [[0], [1]]),
  ("s_f5", "struct { float a, b, c, d, e; }",
    .struct [F "a" .float, F "b" .float, F "c" .float, F "d" .float, F "e" .float],
    some [[0], [1], [2], [3], [4]]),
  ("s_fd", "struct { float a; double b; }",
    .struct [F "a" .float, F "b" .double],
    some [[0], [1]]),
  ("s_f3c", "struct { float a[3]; char c; }",
    .struct [F "a" (.array .float 3 0), F "c" uchar],
    some [[0], [1]]),
  ("s_ff_a16", "struct { float a, b; } __attribute__((aligned(16)))",
    .struct [F "a" .float, F "b" .float] (minAlign := 16),
    some [[0], [1]]),
  ("s_f_bf0_f", "struct { float a; int : 0; float b; }",
    .struct [F "a" .float, B "" .b4 true 0, F "b" .float],
    some [[0], [2]]),
  ("s_f_e_f", "struct { float a; struct { } e; float b; }",
    .struct [F "a" .float, F "e" (st []), F "b" .float],
    some [[0], [2]]),
  ("s_d_a16", "struct { double a; } __attribute__((aligned(16)))",
    .struct [F "a" .double] (minAlign := 16),
    some [[0]]),
  ("s_ldl", "struct { long double a; long b; }",
    .struct [F "a" .float128, F "b" .long],
    some [[0], [1]]),
  ("s_ff", "struct { float a, b; }",
    .struct [F "a" .float, F "b" .float],
    some [[0], [1]]),
  ("s_d4", "struct { double a[4]; }",
    .struct [F "a" (.array .double 4 0)],
    some [[0]]),
  ("s_d5", "struct { double a[5]; }",
    .struct [F "a" (.array .double 5 0)],
    some [[0]]),
  ("s_ld", "struct { long double a; }",
    .struct [F "a" .float128],
    some [[0]]),
  ("b_c_ul1_c", "struct { char a; unsigned long : 1; char b; }",
    .struct [F "a" uchar, B "" .b8 false 1, F "b" uchar],
    some [[0], [2]]),
  ("b_l3", "struct { long a : 3; }",
    .struct [B "a" .b8 true 3],
    some [[0]]),
  ("b_i128_3", "struct { __int128 a : 3; }",
    .struct [B "a" .b16 true 3],
    some [[0]]),
  ("b_la16_3", "struct { long_a16 a : 3; }",
    .struct [B "a" .b8 true 3 (typeAlign := 16)],
    some [[0]]),
  ("b_i128_64_l", "struct { __int128 a : 64; long b; }",
    .struct [B "a" .b16 true 64, F "b" .long],
    some [[0], [1]]),
  ("b_c_l0_c", "struct { char a; long : 0; char b; }",
    .struct [F "a" uchar, B "" .b8 true 0, F "b" uchar],
    some [[0], [2]]),
  ("b_c_ul1", "struct { char a; unsigned long : 1; }",
    .struct [F "a" uchar, B "" .b8 false 1],
    some [[0]]),
  ("b_c_i128_1u", "struct { char a; __int128 : 1; }",
    .struct [F "a" uchar, B "" .b16 true 1],
    some [[0]]),
  ("s_l_ea16", "struct { long a; struct { } __attribute__((aligned(16))) e; }",
    .struct [F "a" .long, F "e" (st [] (minAlign := 16))],
    some [[0]]),
  ("s_c_ea16", "struct { char a; struct { } __attribute__((aligned(16))) e; }",
    .struct [F "a" uchar, F "e" (st [] (minAlign := 16))],
    some [[0]]),
  ("bx_u_named_char", "struct { char a; char b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b1 false 3, F "c" uchar],
    some [[0], [1], [2]]),
  ("bx_u_named_short", "struct { char a; short b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b2 true 3, F "c" uchar],
    some [[0], [1], [2]]),
  ("bx_u_named_int", "struct { char a; int b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b4 true 3, F "c" uchar],
    some [[0], [1], [2]]),
  ("bx_u_named_long", "struct { char a; long b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b8 true 3, F "c" uchar],
    some [[0], [1], [2]]),
  ("bx_u_named_i128", "struct { char a; __int128 b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b16 true 3, F "c" uchar],
    some [[0], [1], [2]]),
  ("bx_u_named_la16", "struct { char a; long_a16 b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b8 true 3 (typeAlign := 16), F "c" uchar],
    some [[0], [1], [2]]),
  ("bx_u_unnamed_char", "struct { char a; char : 3; char c; }",
    .struct [F "a" uchar, B "" .b1 false 3, F "c" uchar],
    some [[0], [2]]),
  ("bx_u_unnamed_short", "struct { char a; short : 3; char c; }",
    .struct [F "a" uchar, B "" .b2 true 3, F "c" uchar],
    some [[0], [2]]),
  ("bx_u_unnamed_int", "struct { char a; int : 3; char c; }",
    .struct [F "a" uchar, B "" .b4 true 3, F "c" uchar],
    some [[0], [2]]),
  ("bx_u_unnamed_long", "struct { char a; long : 3; char c; }",
    .struct [F "a" uchar, B "" .b8 true 3, F "c" uchar],
    some [[0], [2]]),
  ("bx_u_unnamed_i128", "struct { char a; __int128 : 3; char c; }",
    .struct [F "a" uchar, B "" .b16 true 3, F "c" uchar],
    some [[0], [2]]),
  ("bx_u_unnamed_la16", "struct { char a; long_a16 : 3; char c; }",
    .struct [F "a" uchar, B "" .b8 true 3 (typeAlign := 16), F "c" uchar],
    some [[0], [2]]),
  ("bx_u_zero_char", "struct { char a; char : 0; char c; }",
    .struct [F "a" uchar, B "" .b1 false 0, F "c" uchar],
    some [[0], [2]]),
  ("bx_u_zero_short", "struct { char a; short : 0; char c; }",
    .struct [F "a" uchar, B "" .b2 true 0, F "c" uchar],
    some [[0], [2]]),
  ("bx_u_zero_int", "struct { char a; int : 0; char c; }",
    .struct [F "a" uchar, B "" .b4 true 0, F "c" uchar],
    some [[0], [2]]),
  ("bx_u_zero_long", "struct { char a; long : 0; char c; }",
    .struct [F "a" uchar, B "" .b8 true 0, F "c" uchar],
    some [[0], [2]]),
  ("bx_u_zero_i128", "struct { char a; __int128 : 0; char c; }",
    .struct [F "a" uchar, B "" .b16 true 0, F "c" uchar],
    some [[0], [2]]),
  ("bx_u_zero_la16", "struct { char a; long_a16 : 0; char c; }",
    .struct [F "a" uchar, B "" .b8 true 0 (typeAlign := 16), F "c" uchar],
    some [[0], [2]]),
  ("bx_p_named_char", "struct __attribute__((packed)) { char a; char b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b1 false 3, F "c" uchar] (packed := true),
    some [[0], [1], [2]]),
  ("bx_p_named_short", "struct __attribute__((packed)) { char a; short b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b2 true 3, F "c" uchar] (packed := true),
    some [[0], [1], [2]]),
  ("bx_p_named_int", "struct __attribute__((packed)) { char a; int b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b4 true 3, F "c" uchar] (packed := true),
    some [[0], [1], [2]]),
  ("bx_p_named_long", "struct __attribute__((packed)) { char a; long b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b8 true 3, F "c" uchar] (packed := true),
    some [[0], [1], [2]]),
  ("bx_p_named_i128", "struct __attribute__((packed)) { char a; __int128 b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b16 true 3, F "c" uchar] (packed := true),
    some [[0], [1], [2]]),
  ("bx_p_named_la16", "struct __attribute__((packed)) { char a; long_a16 b : 3; char c; }",
    .struct [F "a" uchar, B "b" .b8 true 3 (typeAlign := 16), F "c" uchar] (packed := true),
    some [[0], [1], [2]]),
  ("bx_p_unnamed_char", "struct __attribute__((packed)) { char a; char : 3; char c; }",
    .struct [F "a" uchar, B "" .b1 false 3, F "c" uchar] (packed := true),
    some [[0], [2]]),
  ("bx_p_unnamed_short", "struct __attribute__((packed)) { char a; short : 3; char c; }",
    .struct [F "a" uchar, B "" .b2 true 3, F "c" uchar] (packed := true),
    some [[0], [2]]),
  ("bx_p_unnamed_int", "struct __attribute__((packed)) { char a; int : 3; char c; }",
    .struct [F "a" uchar, B "" .b4 true 3, F "c" uchar] (packed := true),
    some [[0], [2]]),
  ("bx_p_unnamed_long", "struct __attribute__((packed)) { char a; long : 3; char c; }",
    .struct [F "a" uchar, B "" .b8 true 3, F "c" uchar] (packed := true),
    some [[0], [2]]),
  ("bx_p_unnamed_i128", "struct __attribute__((packed)) { char a; __int128 : 3; char c; }",
    .struct [F "a" uchar, B "" .b16 true 3, F "c" uchar] (packed := true),
    some [[0], [2]]),
  ("bx_p_unnamed_la16", "struct __attribute__((packed)) { char a; long_a16 : 3; char c; }",
    .struct [F "a" uchar, B "" .b8 true 3 (typeAlign := 16), F "c" uchar] (packed := true),
    some [[0], [2]]),
  ("bx_p_zero_char", "struct __attribute__((packed)) { char a; char : 0; char c; }",
    .struct [F "a" uchar, B "" .b1 false 0, F "c" uchar] (packed := true),
    some [[0], [2]]),
  ("bx_p_zero_short", "struct __attribute__((packed)) { char a; short : 0; char c; }",
    .struct [F "a" uchar, B "" .b2 true 0, F "c" uchar] (packed := true),
    some [[0], [2]]),
  ("bx_p_zero_int", "struct __attribute__((packed)) { char a; int : 0; char c; }",
    .struct [F "a" uchar, B "" .b4 true 0, F "c" uchar] (packed := true),
    some [[0], [2]]),
  ("bx_p_zero_long", "struct __attribute__((packed)) { char a; long : 0; char c; }",
    .struct [F "a" uchar, B "" .b8 true 0, F "c" uchar] (packed := true),
    some [[0], [2]]),
  ("bx_p_zero_i128", "struct __attribute__((packed)) { char a; __int128 : 0; char c; }",
    .struct [F "a" uchar, B "" .b16 true 0, F "c" uchar] (packed := true),
    some [[0], [2]]),
  ("bx_p_zero_la16", "struct __attribute__((packed)) { char a; long_a16 : 0; char c; }",
    .struct [F "a" uchar, B "" .b8 true 0 (typeAlign := 16), F "c" uchar] (packed := true),
    some [[0], [2]]),
  ("bx_p_named_c_m16", "struct __attribute__((packed)) { char a; int b : 3; _Alignas(16) char c; }",
    .struct [F "a" uchar, B "b" .b4 true 3, F "c" uchar 16] (packed := true),
    some [[0], [1], [2]]),
  ("bx_p_named_ul1", "struct __attribute__((packed)) { char a; unsigned long b : 1; char c; }",
    .struct [F "a" uchar, B "b" .b8 false 1, F "c" uchar] (packed := true),
    some [[0], [1], [2]]),
  ("bx_p_zero_ul", "struct __attribute__((packed)) { char a; unsigned long : 0; char c; }",
    .struct [F "a" uchar, B "" .b8 false 0, F "c" uchar] (packed := true),
    some [[0], [2]]),
  ("bx_p_la16_alone", "struct __attribute__((packed)) { long_a16 b : 3; }",
    .struct [B "b" .b8 true 3 (typeAlign := 16)] (packed := true),
    some [[0]]),
  ("bx_p_la16_c", "struct __attribute__((packed)) { char a; long_a16 b : 3; }",
    .struct [F "a" uchar, B "b" .b8 true 3 (typeAlign := 16)] (packed := true),
    some [[0], [1]]),
  ("h_f1", "struct { float a; }",
    .struct [F "a" .float],
    some [[0]]),
  ("h_f1_a8", "struct { float a; } __attribute__((aligned(8)))",
    .struct [F "a" .float] (minAlign := 8),
    some [[0]]),
  ("h_f1_a16", "struct { float a; } __attribute__((aligned(16)))",
    .struct [F "a" .float] (minAlign := 16),
    some [[0]]),
  ("h_f2", "struct { float a, b; }",
    .struct [F "a" .float, F "b" .float],
    some [[0], [1]]),
  ("h_f2_a8", "struct { float a, b; } __attribute__((aligned(8)))",
    .struct [F "a" .float, F "b" .float] (minAlign := 8),
    some [[0], [1]]),
  ("h_f2_a16", "struct { float a, b; } __attribute__((aligned(16)))",
    .struct [F "a" .float, F "b" .float] (minAlign := 16),
    some [[0], [1]]),
  ("h_f3", "struct { float a, b, c; }",
    .struct [F "a" .float, F "b" .float, F "c" .float],
    some [[0], [1], [2]]),
  ("h_f3_a8", "struct { float a, b, c; } __attribute__((aligned(8)))",
    .struct [F "a" .float, F "b" .float, F "c" .float] (minAlign := 8),
    some [[0], [1], [2]]),
  ("h_f3_a16", "struct { float a, b, c; } __attribute__((aligned(16)))",
    .struct [F "a" .float, F "b" .float, F "c" .float] (minAlign := 16),
    some [[0], [1], [2]]),
  ("h_f4", "struct { float a, b, c, d; }",
    .struct [F "a" .float, F "b" .float, F "c" .float, F "d" .float],
    some [[0], [1], [2], [3]]),
  ("h_f4_a8", "struct { float a, b, c, d; } __attribute__((aligned(8)))",
    .struct [F "a" .float, F "b" .float, F "c" .float, F "d" .float] (minAlign := 8),
    some [[0], [1], [2], [3]]),
  ("h_f4_a16", "struct { float a, b, c, d; } __attribute__((aligned(16)))",
    .struct [F "a" .float, F "b" .float, F "c" .float, F "d" .float] (minAlign := 16),
    some [[0], [1], [2], [3]]),
  ("h_d1", "struct { double a; }",
    .struct [F "a" .double],
    some [[0]]),
  ("h_d1_a8", "struct { double a; } __attribute__((aligned(8)))",
    .struct [F "a" .double] (minAlign := 8),
    some [[0]]),
  ("h_d1_a16", "struct { double a; } __attribute__((aligned(16)))",
    .struct [F "a" .double] (minAlign := 16),
    some [[0]]),
  ("h_d2", "struct { double a, b; }",
    .struct [F "a" .double, F "b" .double],
    some [[0], [1]]),
  ("h_d2_a8", "struct { double a, b; } __attribute__((aligned(8)))",
    .struct [F "a" .double, F "b" .double] (minAlign := 8),
    some [[0], [1]]),
  ("h_d2_a16", "struct { double a, b; } __attribute__((aligned(16)))",
    .struct [F "a" .double, F "b" .double] (minAlign := 16),
    some [[0], [1]]),
  ("h_d3", "struct { double a, b, c; }",
    .struct [F "a" .double, F "b" .double, F "c" .double],
    some [[0], [1], [2]]),
  ("h_d3_a8", "struct { double a, b, c; } __attribute__((aligned(8)))",
    .struct [F "a" .double, F "b" .double, F "c" .double] (minAlign := 8),
    some [[0], [1], [2]]),
  ("h_d3_a16", "struct { double a, b, c; } __attribute__((aligned(16)))",
    .struct [F "a" .double, F "b" .double, F "c" .double] (minAlign := 16),
    some [[0], [1], [2]]),
  ("h_d4", "struct { double a, b, c, d; }",
    .struct [F "a" .double, F "b" .double, F "c" .double, F "d" .double],
    some [[0], [1], [2], [3]]),
  ("h_d4_a8", "struct { double a, b, c, d; } __attribute__((aligned(8)))",
    .struct [F "a" .double, F "b" .double, F "c" .double, F "d" .double] (minAlign := 8),
    some [[0], [1], [2], [3]]),
  ("h_d4_a16", "struct { double a, b, c, d; } __attribute__((aligned(16)))",
    .struct [F "a" .double, F "b" .double, F "c" .double, F "d" .double] (minAlign := 16),
    some [[0], [1], [2], [3]]),
  ("hu_sf2", "union { struct { float a, b; } s; float c[2]; }",
    .union [F "s" (st [F "a" .float, F "b" .float]), F "c" (.array .float 2 0)],
    some [[0, 0], [0, 1], [1]]),
  ("hu_f_f2", "union { float a; float b[2]; }",
    .union [F "a" .float, F "b" (.array .float 2 0)],
    some [[1]]),
  ("hu_d_f2", "union { double d; float f[2]; }",
    .union [F "d" .double, F "f" (.array .float 2 0)],
    some [[0], [1]]),
  ("hu_sf2_a8", "union { struct { float a, b; } s; float c[2]; } __attribute__((aligned(8)))",
    .union [F "s" (st [F "a" .float, F "b" .float]), F "c" (.array .float 2 0)] (minAlign := 8),
    some [[0, 0], [0, 1], [1]]),
  ("hu_f_f2_a8", "union { float a; float b[2]; } __attribute__((aligned(8)))",
    .union [F "a" .float, F "b" (.array .float 2 0)] (minAlign := 8),
    some [[1]]),
  ("hu_d_f2_a8", "union { double d; float f[2]; } __attribute__((aligned(8)))",
    .union [F "d" .double, F "f" (.array .float 2 0)] (minAlign := 8),
    some [[0], [1]]),
  ("hu_sf2_a16", "union { struct { float a, b; } s; float c[2]; } __attribute__((aligned(16)))",
    .union [F "s" (st [F "a" .float, F "b" .float]), F "c" (.array .float 2 0)] (minAlign := 16),
    some [[0, 0], [0, 1], [1]]),
  ("hu_f_f2_a16", "union { float a; float b[2]; } __attribute__((aligned(16)))",
    .union [F "a" .float, F "b" (.array .float 2 0)] (minAlign := 16),
    some [[1]]),
  ("hu_d_f2_a16", "union { double d; float f[2]; } __attribute__((aligned(16)))",
    .union [F "d" .double, F "f" (.array .float 2 0)] (minAlign := 16),
    some [[0], [1]]),
  ("h_f_z0", "struct { float f; float z[0]; }",
    .struct [F "f" .float, F "z" (.array .float 0 0)],
    some [[0]]),
  ("h_f_flex", "struct { float f; float z[]; }",
    .struct [F "f" .float, X "z" .float],
    some [[0]]),
  ("h_d_z0", "struct { double d; double z[0]; }",
    .struct [F "d" .double, F "z" (.array .double 0 0)],
    some [[0]]),
  ("h_f_bf0_d", "struct { float a; long : 0; float b; }",
    .struct [F "a" .float, B "" .b8 true 0, F "b" .float],
    some [[0], [2]]),
  ("h_f_e16_f", "struct { float a; struct { } __attribute__((aligned(16))) e; float b; }",
    .struct [F "a" .float, F "e" (st [] (minAlign := 16)), F "b" .float],
    some [[0], [2]]),
  ("z_bf0", "struct { int : 0; }",
    .struct [B "" .b4 true 0],
    some []),
  ("z_lbf0", "struct { long : 0; }",
    .struct [B "" .b8 true 0],
    some []),
  ("z_bf0_flex", "struct { int : 0; char t[]; }",
    .struct [B "" .b4 true 0, X "t" uchar],
    some []),
  ("z_bf0_flex16", "struct { int : 0; _Alignas(16) char t[]; }",
    .struct [B "" .b4 true 0, X "t" uchar 16],
    some []),
  ("z_e_e", "struct { struct { } a; struct { } __attribute__((aligned(16))) b; }",
    .struct [F "a" (st []), F "b" (st [] (minAlign := 16))],
    some []),
  ("s_fx", "struct { char n; _Alignas(16) char tail[]; }",
    .struct [F "n" uchar, X "tail" uchar 16],
    some [[0]]),
  ("s_fx_w16", "struct { char n; char tail[]; } __attribute__((aligned(16)))",
    .struct [F "n" uchar, X "tail" uchar] (minAlign := 16),
    some [[0]]),
  ("s_l_fx16", "struct { long a; _Alignas(16) char tail[]; }",
    .struct [F "a" .long, X "tail" uchar 16],
    some [[0]]),
  ("bi_named", "struct { __int128 a : 3; }",
    .struct [B "a" .b16 true 3],
    some [[0]]),
  ("bi_unnamed", "struct { __int128 : 3; }",
    .struct [B "" .b16 true 3],
    some []),
  ("bi_c_named", "struct { char c; __int128 a : 3; }",
    .struct [F "c" uchar, B "a" .b16 true 3],
    some [[0], [1]]),
  ("bi_c_unnamed", "struct { char c; __int128 : 3; }",
    .struct [F "c" uchar, B "" .b16 true 3],
    some [[0]]),
  ("bi_named_65", "struct { __int128 a : 65; }",
    .struct [B "a" .b16 true 65],
    some [[0]]),
  ("bi_c_named_p", "struct __attribute__((packed)) { char c; __int128 a : 3; }",
    .struct [F "c" uchar, B "a" .b16 true 3] (packed := true),
    some [[0], [1]]),
  ("s_c_i128a8", "struct { char c; t_i128_a8 v; }",
    .struct [F "c" uchar, F "v" .int128 (typeAlign := 8)],
    some [[0], [1]]),
  ("s_i128a8_1", "struct { t_i128_a8 v; }",
    .struct [F "v" .int128 (typeAlign := 8)],
    some [[0]]),
  ("s_c_la16t", "struct { char c; t_long_a16 v; }",
    .struct [F "c" uchar, F "v" .long (typeAlign := 16)],
    some [[0], [1]]),
  ("s_c_la16t_p", "struct __attribute__((packed)) { char c; t_long_a16 v; }",
    .struct [F "c" uchar, F "v" .long (typeAlign := 16)] (packed := true),
    some [[0], [1]]),
  ("s_c_i128a8_p", "struct __attribute__((packed)) { char c; t_i128_a8 v; }",
    .struct [F "c" uchar, F "v" .int128 (typeAlign := 8)] (packed := true),
    some [[0], [1]]),
  ("s_c_i128a8_fx", "struct { char c; t_i128_a8 tail[]; }",
    .struct [F "c" uchar, X "tail" .int128 (typeAlign := 8)],
    some [[0]]),
  ("bt_c_i128a8_65", "struct { char c; t_i128_a8 v : 65; }",
    .struct [F "c" uchar, B "v" .b16 true 65 (typeAlign := 8)],
    some [[0], [1]]),
  ("bt_c_i128a8_3", "struct { char c; t_i128_a8 v : 3; }",
    .struct [F "c" uchar, B "v" .b16 true 3 (typeAlign := 8)],
    some [[0], [1]]),
  ("bt_lc_i128a8_100", "struct { long a; char c; t_i128_a8 v : 100; }",
    .struct [F "a" .long, F "c" uchar, B "v" .b16 true 100 (typeAlign := 8)],
    some [[0], [1], [2]]),
  ("bt_i_la4_40", "struct { int i; t_long_a4 v : 40; }",
    .struct [F "i" .int, B "v" .b8 true 40 (typeAlign := 4)],
    some [[0], [1]]),
  ("bt_c_la4_3", "struct { char c; t_long_a4 v : 3; }",
    .struct [F "c" uchar, B "v" .b8 true 3 (typeAlign := 4)],
    some [[0], [1]]),
  ("bt_c_la4_62", "struct { char c; t_long_a4 v : 62; }",
    .struct [F "c" uchar, B "v" .b8 true 62 (typeAlign := 4)],
    some [[0], [1]]),
  ("bt_c_i128a8_0", "struct { char c; t_i128_a8 : 0; char d; }",
    .struct [F "c" uchar, B "" .b16 true 0 (typeAlign := 8), F "d" uchar],
    some [[0], [2]]),
  ("bt_c_la4_0", "struct { char c; t_long_a4 : 0; char d; }",
    .struct [F "c" uchar, B "" .b8 true 0 (typeAlign := 4), F "d" uchar],
    some [[0], [2]]),
  ("bt_c_la4_u7", "struct { char c; t_long_a4 : 7; char d; }",
    .struct [F "c" uchar, B "" .b8 true 7 (typeAlign := 4), F "d" uchar],
    some [[0], [2]]),
  ("bt_p_c_i128a8_65", "struct __attribute__((packed)) { char c; t_i128_a8 v : 65; }",
    .struct [F "c" uchar, B "v" .b16 true 65 (typeAlign := 8)] (packed := true),
    some [[0], [1]]),
  ("bt_p_c_la4_0", "struct __attribute__((packed)) { char c; t_long_a4 : 0; char d; }",
    .struct [F "c" uchar, B "" .b8 true 0 (typeAlign := 4), F "d" uchar] (packed := true),
    some [[0], [2]]),
  ("bu_i128a8_65", "union { t_i128_a8 v : 65; }",
    .union [B "v" .b16 true 65 (typeAlign := 8)],
    some [[0]]),
  ("bu_c_la4_40", "union { char c; t_long_a4 v : 40; }",
    .union [F "c" uchar, B "v" .b8 true 40 (typeAlign := 4)],
    some [[0], [1]]),
  ("s_c_i128a8_arr2", "struct { char c; t_i128_a8 a[2]; }",
    .struct [F "c" uchar, F "a" (.array .int128 2 8)],
    some [[0], [1]]),
  ("s_c_la4_arr3", "struct { char c; t_long_a4 a[3]; }",
    .struct [F "c" uchar, F "a" (.array .long 3 4)],
    some [[0], [1]]),
  ("s_arr_w16", "struct { struct { long a; } __attribute__((aligned(16))) e[1]; }",
    .struct [F "e" (.array (st [F "a" .long] (minAlign := 16)) 1 0)],
    some [[0, 0, 0]]),
  ("lb_c_i20", "struct { char a; int b : 20; }",
    .struct [F "a" uchar, B "b" .b4 true 20],
    none),
  ("lb_i3_i30", "struct { int a : 3; int b : 30; }",
    .struct [B "a" .b4 true 3, B "b" .b4 true 30],
    none),
  ("lb_c4_s10", "struct { char a : 4; short b : 10; }",
    .struct [B "a" .b1 false 4, B "b" .b2 true 10],
    none),
  ("lb_c_i0_c", "struct { char a; int : 0; char b; }",
    .struct [F "a" uchar, B "" .b4 true 0, F "b" uchar],
    none),
  ("lb_c_i128_0_c", "struct { char a; __int128 : 0; char b; }",
    .struct [F "a" uchar, B "" .b16 true 0, F "b" uchar],
    none),
  ("lb_p_c_i20", "struct __attribute__((packed)) { char a; int b : 20; }",
    .struct [F "a" uchar, B "b" .b4 true 20] (packed := true),
    none),
  ("lb_c_l7_c", "struct { char a; long b : 7; char c; }",
    .struct [F "a" uchar, B "b" .b8 true 7, F "c" uchar],
    none),
  ("lb_u_c_l5u", "union { char a; long : 5; }",
    .union [F "a" uchar, B "" .b8 true 5],
    none),
  ("lb_u_c_l5", "union { char a; long b : 5; }",
    .union [F "a" uchar, B "b" .b8 true 5],
    none),
  ("lb_s_l63u", "struct { short a; long : 63; }",
    .struct [F "a" .short, B "" .b8 true 63],
    none),
  ("lb_c_i1u_c", "struct { char a; int : 1; char b; }",
    .struct [F "a" uchar, B "" .b4 true 1, F "b" uchar],
    none),
  ("lb_l33_l33", "struct { long a : 33; long b : 33; }",
    .struct [B "a" .b8 true 33, B "b" .b8 true 33],
    none),
  ("lb_c3_i9", "struct { char a[3]; int b : 9; }",
    .struct [F "a" (.array uchar 3 0), B "b" .b4 true 9],
    none),
  ("lb_c_i128_1u", "struct { char a; __int128 : 1; }",
    .struct [F "a" uchar, B "" .b16 true 1],
    none),
  ("lb_c_la16_1u", "struct { char a; long_a16 : 1; }",
    .struct [F "a" uchar, B "" .b8 true 1 (typeAlign := 16)],
    none),
  ("lb_c_s1u", "struct { char a; short : 1; }",
    .struct [F "a" uchar, B "" .b2 true 1],
    none),
  ("lb_c_ul1u_p", "struct __attribute__((packed)) { char a; unsigned long : 1; char b; }",
    .struct [F "a" uchar, B "" .b8 false 1, F "b" uchar] (packed := true),
    none),
  ("lb_i_c9", "struct { int a : 9; char b; }",
    .struct [B "a" .b4 true 9, F "b" uchar],
    none),
-- END GENERATED
  ("va_list", "__builtin_va_list",
    .struct [F "__stack" .ptr, F "__gr_top" .ptr, F "__vr_top" .ptr, F "__gr_offs" .int,
      F "__vr_offs" .int],
    none)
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
    | some (.bitfield _ _ bo w _ _) => .ok (maskHex e.size bo w)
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
          | some (_, _, e, _) =>
              match predict e item with
              | .error m => fails := fails.push s!"{f}: {case} {item}: {m}"
              | .ok v =>
                  unless v == value do
                    fails := fails.push s!"{f}: {case} {item}: GCC {value}, Layout {v}"
      | _ => pure ()
  if rows == 0 then fails := fails.push "no layout rows"
  return fails.toList

/-! ## The passing half (plan step 17.6)

Every `arg`, `ret`, `callee`, `retcaller`, `psabi` and `asm` row is checked against the
AAPCS64 classifier, `AArch64Asm.Call.classify`. (The `va` rows, the `va_list` after
`va_start`, are checked against `AArch64Asm.Varargs`, step 17.7: "The `va_list` after
`va_start`", below.)

* An `arg` row's item is `INDEX:TYPE`, or `INDEX:TYPE:unnamed` for an unnamed argument, as the
  generator writes it (`scripts/check-abi-tsv.py` checks that each TSV has exactly the
  generator's rows), so the rows of a case give its signature: the named parameters, then the
  unnamed arguments, every type from `layoutTable`. Each row's value is the location `classify`
  gives that argument, in the probe's notation (`predictArg`). A case that `classify` refuses
  (`.error .fp`) is checked argument by argument: an argument whose stage B is `.error .fp` must
  have a row entirely in FP registers (`isFpRow`), and the others must be where `classify` puts them
  in the signature without those arguments. AAPCS64 assigns FP registers with NSRN, apart from
  NGRN and NSAA, and in the probes every FP argument is in a register, as its row shows.
* A `ret` row is the location of the result of `T f(void)`, or a refusal (`.error .fp`) with a
  row in FP registers.
* A `callee` or `retcaller` row is `ok` (or listed in `tests/aarch64/abi/unresolved.tsv`): GCC's
  compiled callee read the arguments, or its compiled caller the result, from the locations its
  rows give, which are `classify`'s. So `classify`'s locations are where GCC's code reads, not
  only where GCC's calls put them.
* A `psabi` row, a note that GCC printed for a translation unit of a case, is a
  parameter-passing note (`noteRule`) of one of the three kinds the probes give, each a GCC-compatibility rule that `gccRulesOf` reports for the type it
  names (or, for an anonymous type, for a type of the case): `bitfieldAlign` (GCC 9.1),
  `hfaZeroWidth` (12.1) and `packedBitfield` (13.1).
* An `asm` row is a function of `tests/aarch64/abi/narrowcall.c` (`narrowTable`), and its
  instructions agree with where `classify` passes each narrow integer and with `valueBits`:
  callers neither extend a narrow argument in its register (`producerRev`: the instruction
  that produced its value, through register copies, a `w` copy of an `x`-width value being a
  zero-extension) nor store other than its size on the stack (the last store into its slot
  after the last write to `sp`, writebacks included, with no store elsewhere than `[sp, N]`); callees extend it from exactly its
  value bits (`_Bool`'s 8 included) to 64 bits, first, and return that extension when they
  return the argument, or load exactly its size; callees do not extend a narrow result. A
  value whose producer is not recognised (`Producer.unknown`) fails.
-/

open AArch64Asm.Call

/-- The bytes (bit `i` for byte `i`) that `gen.py`'s mask field at `path` sets in a `t`: the
path's steps are indices into an aggregate's members as laid out and into an array's elements,
and lead to a field, set whole (`memset`, any padding inside it included), or to a bit-field,
which sets the bytes its bits touch. `[]` is the whole object. `none` if the path leads to no
member. -/
def pathMask : CType → List Nat → Option Nat
  | t, [] => some ((1 <<< t.size) - 1)
  | .array e n _, k :: p => if k < n then (pathMask e p).map (· <<< (k * e.size)) else none
  | .agg _ _ _ ms _, i :: p =>
      match ms[i]?, p with
      | some (.field o t _ _), p => (pathMask t p).map (· <<< o)
      | some (.bitfield _ _ bo w _ _), [] =>
          some (((1 <<< ((bo + w + 7) / 8 - bo / 8)) - 1) <<< (bo / 8))
      | _, _ => none
  | .scalar _, _ :: _ => none

/-- The bytes of a `t` that the probe's values set, those of the mask fields `sels` (the
`layoutTable` mask), as a bit mask: the rest, padding and the parts no field selects (such as
the union alternatives a probe leaves out), the probe prints as `pad`. -/
def dataMask (t : CType) (sels : List (List Nat)) : Option Nat :=
  sels.foldlM (fun acc p => (pathMask t p).map (acc ||| ·)) 0

/-- A probed type, as an argument or result: its type and its `dataMask`. -/
structure Probed where
  ty : CType
  mask : Nat
  deriving Inhabited

/-- Whether the probe's values set a byte of doubleword `j` (otherwise it prints `pad`). -/
def sigChunk (mask j : Nat) : Bool := (mask >>> (8 * j)) &&& 0xff != 0

/-- How many of the chunk addresses `cs` continue a run from `a`, 8 bytes apart. -/
def runLen (a : Nat) : List (Option Nat) → Nat
  | some b :: cs => if b = a + 8 then runLen b cs + 1 else 0
  | _ => 0

theorem runLen_le (a : Nat) (cs : List (Option Nat)) : runLen a cs ≤ cs.length := by
  induction cs generalizing a with
  | nil => simp [runLen]
  | cons c cs ih =>
    cases c with
    | none => simp [runLen]
    | some b =>
      simp only [runLen, List.length_cons]
      split
      · have := ih b; omega
      · omega

/-- The probe's notation for chunks at the addresses `cs` (`none` for one with no named data,
`pad`): a run of consecutive chunks from `a` is `PRE a..END`, `END` being `last` of the run's
last chunk address. -/
def fmtRuns (pre : String) (last : Nat → Nat) : List (Option Nat) → List String
  | [] => []
  | none :: cs => "pad" :: fmtRuns pre last cs
  | some a :: cs =>
      let n := runLen a cs
      (s!"{pre}{a}" ++ (if n = 0 then "" else s!"..{last (a + 8 * n)}")) ::
        fmtRuns pre last (cs.drop n)
termination_by cs => cs.length
decreasing_by all_goals simp_wf; all_goals (try have := runLen_le a cs); all_goals omega

/-- The probe's notation for registers `rs` holding a value of mask `mask`. -/
def fmtRegs (mask : Nat) (rs : List Nat) : String :=
  ",".intercalate (rs.zipIdx.map fun (r, j) => if sigChunk mask j then s!"x{r}" else "pad")

/-- What the probe prints for an argument `a` at `loc`. -/
def predictArg (a : Probed) (loc : ArgLoc) : String :=
  let t := a.ty
  -- a size-0 argument must be passed nowhere; `nosig` (no value bytes) shows no location
  if t.size = 0 then (if loc == .regs [] then "none" else s!"size 0 at {repr loc}") else
  if a.mask = 0 then "nosig" else
  match loc with
  | .regs rs => fmtRegs a.mask rs
  | .stack off => ",".intercalate <| fmtRuns "sp+" (· + 7) <|
      (List.range ((t.size + 7) / 8)).map fun j =>
        if sigChunk a.mask j then some (off + 8 * j) else none
  | .ref (.reg r) => s!"ref(x{r})"
  | .ref (.stack off) => s!"ref(sp+{off})"

/-- What the probe prints for a result `a` at `loc`; a run in the `x8` buffer ends at the
result's last byte. -/
def predictRet (a : Probed) (loc : RetLoc) : String :=
  let t := a.ty
  if t.size = 0 then (if loc == .regs [] then "none" else s!"size 0 at {repr loc}") else
  if a.mask = 0 then "nosig" else
  match loc with
  | .void => "none"
  | .regs rs => fmtRegs a.mask rs
  | .indirect => ",".intercalate <| fmtRuns "mem(x8)+" (fun e => e + min 8 (t.size - e) - 1) <|
      (List.range ((t.size + 7) / 8)).map fun j => if sigChunk a.mask j then some (8 * j) else none

/-- `qN`, with `N` a register number. -/
def isQReg (s : String) : Bool := s.startsWith "q" && (s.drop 1).toString.toNat?.isSome

/-- A location entirely in the SIMD and FP registers, as the probe prints it: `fp(qN:K,…)`, or
`qN,…` with every chunk in a `q` register (not a mixed one such as `q0,x1` or `q0,sp+8`). -/
def isFpRow (v : String) : Bool :=
  if v.startsWith "fp(" && v.endsWith ")" then
    let inner := ((v.drop 3).dropEnd 1).toString
    inner != "" && (inner.splitOn ",").all fun c => match c.splitOn ":" with
      | [q, k] => isQReg q && k.toNat?.isSome
      | _ => false
  else v != "" && (v.splitOn ",").all isQReg

/-- The type of a probed type name, as an argument or result (an `aligned` typedef of a scalar
passes as the scalar). -/
def typeOf (n : String) : Option CType := (layoutTable.find? (·.1 == n)).map (·.2.2.1.ctype)

/-- A probed type name as an argument or result, with its mask: `none` if it has no
`layoutTable` entry, no mask, or a mask field that is not one of its members. -/
def probedOf (n : String) : Option Probed := do
  let (_, _, e, sels) ← layoutTable.find? (·.1 == n)
  let m ← dataMask e.ctype (← sels)
  return ⟨e.ctype, m⟩

/-- Whether stage B refuses `t` as floating point. -/
def refusedFp (t : CType) : Bool := match marshal t with | .error .fp => true | _ => false

/-- An argument row: its index, type name, whether it is unnamed, and its value. -/
structure ArgRow where
  idx : Nat
  ty : String
  unnamed : Bool
  value : String
  deriving Inhabited

def parseArgItem (item value : String) : Option ArgRow :=
  match item.splitOn ":" with
  | [i, t] => i.toNat?.map fun n => ⟨n, t, false, value⟩
  | [i, t, "unnamed"] => i.toNat?.map fun n => ⟨n, t, true, value⟩
  | _ => none

/-- The failures of the `arg` rows of one case, against `classify`. -/
def argCaseFailures (case : String) (rows : Array ArgRow) : List String :=
  let rows := (rows.qsort (·.idx < ·.idx)).toList
  if rows.map (·.idx) != List.range rows.length then [s!"{case}: argument rows not numbered 0..n-1"]
  else if (rows.dropWhile (!·.unnamed)).any (!·.unnamed) then [s!"{case}: a named argument after an unnamed one"]
  else match rows.mapM (fun r => (probedOf r.ty).map (r, ·)) with
  | none => [s!"{case}: an argument type has no layoutTable entry or mask"]
  | some rs =>
    let classifyRows (rs : List (ArgRow × Probed)) :=
      classify { ret := none, params := (rs.filter (!·.1.unnamed)).map (·.2.ty),
                 variadic := case.startsWith "va." } ((rs.filter (·.1.unnamed)).map (·.2.ty))
    let compare (rs : List (ArgRow × Probed)) (l : CallLayout) : List String :=
      if l.args.length != rs.length then [s!"{case}: {l.args.length} arguments placed, {rs.length} rows"]
      else (rs.zip l.args).filterMap fun ((r, t), a) =>
        let v := predictArg t a.loc
        if v == r.value then none else some s!"{case} {r.idx}:{r.ty}: GCC {r.value}, classify {v}"
    match classifyRows rs with
    | .ok l => compare rs l
    | .error e =>
      let (fp, gp) := rs.partition (refusedFp ·.2.ty)
      if e != .fp || fp.isEmpty then [s!"{case}: classify refuses it ({repr e}) with no FP argument"]
      else
        (fp.filterMap fun (r, _) =>
          if isFpRow r.value then none
          else some s!"{case} {r.idx}:{r.ty}: GCC {r.value}, classify refuses it as FP") ++
        match classifyRows gp with
        | .ok l => compare gp l
        | .error e => [s!"{case}: classify refuses it ({repr e}) without its FP arguments"]

/-- The failures of a `ret` row: the result of `t f(void)`. -/
def retFailure (case tn value : String) : Option String :=
  match probedOf tn with
  | none => some s!"{case}: {tn} has no layoutTable entry or mask"
  | some t =>
    match classify { ret := some t.ty, params := [] } with
    | .ok l =>
        let v := predictRet t l.ret
        if v == value then none else some s!"{case}: GCC {value}, classify {v}"
    | .error .fp =>
        if isFpRow value then none else some s!"{case}: GCC {value}, classify refuses it as FP"
    | .error e => some s!"{case}: classify refuses it ({repr e})"

/-- A `-Wpsabi` note of a `psabi` row, `note: parameter passing for argument of type ‘T’ changed
in GCC V`, as the probed type it names (`T` is `t_NAME`) or `none` for an anonymous one (`T` is
`struct <anonymous>` or `union <anonymous>`), and the rule of its release `V` (9.1, 12.1 or
13.1). Any other note is not one (`none`). -/
def noteRule (note : String) : Option (Option String × A64GccRule) := do
  let pre := "note: parameter passing for argument of type ‘"
  guard (note.startsWith pre)
  let [ty, v] := ((note.drop pre.length).toString.splitOn "’ changed in GCC ") | none
  let rule ← match v with
    | "9.1" => some A64GccRule.bitfieldAlign
    | "12.1" => some .hfaZeroWidth
    | "13.1" => some .packedBitfield
    | _ => none
  if ty == "struct <anonymous>" || ty == "union <anonymous>" then return (none, rule)
  let n := (ty.drop 2).toString
  guard (ty.startsWith "t_" && n != "" && n.all fun c => c.isAlphanum || c == '_')
  return (some n, rule)

/-! ### Narrow arguments and results in GCC's code (`narrowcall.c`) -/

/-- What a function of `narrowcall.c` does with narrow integers. -/
inductive NarrowFn where
  /-- It calls `callee` with arguments of the types `args`. -/
  | caller (callee : String) (args : List CType)
  /-- It receives parameters of the types `params`, and returns parameter `returns` (if given)
  as a `long`. -/
  | callee (params : List CType) (returns : Option Nat := none)
  /-- It returns a `ret` (taking two `long`s). -/
  | result (ret : CType)

/-- The functions of `tests/aarch64/abi/narrowcall.c`, with their C text
(`scripts/check-abi-tsv.py` checks that they are exactly its functions). -/
def narrowTable : List (String × String × NarrowFn) := [
  ("c_s8", "void c_s8(long x, long y) { k_s8((signed char)(x + y)); }", .caller "k_s8" [.char]),
  ("c_u8", "void c_u8(long x, long y) { k_u8((unsigned char)(x + y)); }", .caller "k_u8" [uchar]),
  ("c_s16", "void c_s16(long x, long y) { k_s16((short)(x + y)); }", .caller "k_s16" [.short]),
  ("c_u16", "void c_u16(long x, long y) { k_u16((unsigned short)(x + y)); }",
    .caller "k_u16" [ushort]),
  ("c_s32", "void c_s32(long x, long y) { k_s32((int)(x + y)); }", .caller "k_s32" [.int]),
  ("c_u32", "void c_u32(long x, long y) { k_u32((unsigned)(x + y)); }", .caller "k_u32" [uint]),
  ("c_b", "void c_b(long x, long y) { k_b((_Bool)(x & y)); }", .caller "k_b" [.bool]),
  ("c_stack", "void c_stack(long x, long y) { k_stack(0, 0, 0, 0, 0, 0, 0, 0, (signed char)(x + y), (short)(x - y), (int)(x * y)); }",
    .caller "k_stack" (List.replicate 8 .long ++ [.char, .short, .int])),
  ("e_s8", "long e_s8(signed char a) { return a; }", .callee [.char] (returns := some 0)),
  ("e_u8", "long e_u8(unsigned char a) { return a; }", .callee [uchar] (returns := some 0)),
  ("e_s16", "long e_s16(short a) { return a; }", .callee [.short] (returns := some 0)),
  ("e_s32", "long e_s32(int a) { return a; }", .callee [.int] (returns := some 0)),
  ("e_u32", "long e_u32(unsigned a) { return a; }", .callee [uint] (returns := some 0)),
  ("e_b", "long e_b(_Bool a) { return a; }", .callee [.bool] (returns := some 0)),
  ("e_stack", "long e_stack(long a, long b, long c, long d, long e, long f, long g, long h, signed char i, short j, int k) { return i + j + k; }",
    .callee (List.replicate 8 .long ++ [.char, .short, .int])),
  ("r_s8", "signed char r_s8(long x, long y) { return x + y; }", .result .char),
  ("r_u8", "unsigned char r_u8(long x, long y) { return x + y; }", .result uchar),
  ("r_s16", "short r_s16(long x, long y) { return x + y; }", .result .short),
  ("r_s32", "int r_s32(long x, long y) { return x + y; }", .result .int),
  ("r_b", "_Bool r_b(long x, long y) { return x & y; }", .result .bool)
]

/-- An instruction of an `asm` row: its mnemonic and operands (a memory operand `[…]` whole). -/
structure Insn where
  mn : String
  ops : List String
  deriving Inhabited, BEq, Repr

def joinMem : List String → List String
  | [] => []
  | o :: os =>
      if o.startsWith "[" && !o.endsWith "]" then
        match os with
        | p :: ps => joinMem ((o ++ ", " ++ p) :: ps)
        | [] => [o]
      else o :: joinMem os
termination_by os => (os.length, os.headD "" |>.length)
decreasing_by all_goals simp_wf; all_goals omega

def parseInsn (s : String) : Insn :=
  match s.splitOn " " with
  | [] => ⟨"", []⟩
  | mn :: rest => ⟨mn, joinMem ((" ".intercalate rest).splitOn ", " |>.filter (· != ""))⟩

/-- The number of a register operand `wN` or `xN`. -/
def regNum (o : String) : Option Nat :=
  if o.startsWith "w" || o.startsWith "x" then (o.drop 1).toString.toNat? else none

/-- Whether the instruction writes its first operand: not a store (other than the
store-exclusives, which write their status register), a comparison, a branch or a prefetch. -/
def Insn.writes (i : Insn) : Bool :=
  if i.mn.startsWith "st" then ["stxr", "stlxr", "stxp", "stlxp", "stxrb", "stlxrb", "stxrh",
    "stlxrh"].contains i.mn
  else !(i.mn.startsWith "b." || ["tst", "cmp", "cmn", "ccmp", "ccmn", "fcmp", "fcmpe", "fccmp",
    "fccmpe", "b", "bl", "br", "blr", "ret", "cbz", "cbnz", "tbz", "tbnz", "prfm", "nop"].contains i.mn)

/-- The base register of a memory operand `[base]` or `[base, …]`. -/
def memBase (o : String) : Option String :=
  if o.startsWith "[" then some (((o.drop 1).toString.splitOn ",").head!.replace "]" "" |>.replace "!" "")
  else none

/-- The base register an instruction writes back: pre-indexed (`[sp, #-16]!`) or post-indexed
(`[sp], #16`, a memory operand followed by another operand). -/
def Insn.writeback (i : Insn) : Option String :=
  match i.ops.findIdx? (·.startsWith "[") with
  | some k =>
      let m := i.ops[k]!
      if m.endsWith "]!" || k + 1 < i.ops.length then memBase m else none
  | none => none

/-- The register operands an instruction writes: its first operand (`Insn.writes`), the second
of a load pair, a written-back base register, and, for a call, the registers it may clobber
(`x0`–`x18`, `x30`, given as `x`). -/
def Insn.written (i : Insn) : List String :=
  (if i.writes then i.ops.take 1 else []) ++
  (if ["ldp", "ldnp", "ldpsw", "ldxp", "ldaxp"].contains i.mn then (i.ops.drop 1).take 1 else []) ++
  i.writeback.toList ++
  (if i.mn == "bl" || i.mn == "blr" then (List.range 19 ++ [30]).map (s!"x{·}") else [])

/-- The operand of `i` that writes register `r`, if any. -/
def Insn.writesRegOp (i : Insn) (r : Nat) : Option String :=
  i.written.find? (regNum · == some r)

def Insn.writesReg (i : Insn) (r : Nat) : Bool := (i.writesRegOp r).isSome

def Insn.readsReg (i : Insn) (r : Nat) : Bool :=
  ((if i.writes then i.ops.drop 1 else i.ops).any fun o => regNum o == some r) ||
    (i.ops.any fun o => (memBase o >>= regNum) == some r)

/-- Whether the instruction writes `sp`: as its destination, or by a pre- or post-indexed
writeback. -/
def Insn.writesSp (i : Insn) : Bool := i.written.contains "sp"

/-- The `[sp]` or `[sp, N]` offset of a memory operand. -/
def spOffset (o : String) : Option Nat :=
  if o == "[sp]" then some 0
  else if o.startsWith "[sp, " && o.endsWith "]" then
    ((o.drop 5).dropEnd 1).toString.replace "#" "" |>.toNat?
  else none

def immediate (o : String) : Option Nat :=
  let o := o.replace "#" ""
  if o.startsWith "0x" then
    (o.drop 2).toString.toList.foldl (fun acc c => acc.bind fun n =>
      if c.isDigit then some (16 * n + (c.toNat - '0'.toNat))
      else if 'a' ≤ c && c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10)) else none) (some 0)
  else o.toNat?

/-- The value bits and signedness an extension instruction extends from, if it is one. -/
def Insn.extension (i : Insn) : Option (Nat × Bool) :=
  match i.mn with
  | "sxtb" => some (8, true) | "sxth" => some (16, true) | "sxtw" => some (32, true)
  | "uxtb" => some (8, false) | "uxth" => some (16, false) | "uxtw" => some (32, false)
  | "and" =>
      match i.ops.getLast? >>= immediate with
      | some 255 => some (8, false) | some 65535 => some (16, false)
      | some 4294967295 => some (32, false) | _ => none
  | "sbfx" | "ubfx" | "sbfiz" | "ubfiz" => some (0, i.mn.startsWith "s")
  | "mov" => if i.ops.length == 2 && (i.ops.head?.map (·.startsWith "w")) == some true &&
      i.ops.head? == i.ops[1]? then some (32, false) else none
  | _ => none

/-- Whether a scalar type is signed. -/
def signedTy : CType → Bool
  | .scalar (.int _ s) | .scalar (.int128 s) => s
  | _ => false

def valueBitsOf : CType → Nat
  | .scalar s => valueBits s
  | t => 8 * t.size

/-- The load or store mnemonics that move exactly `n` bytes (`w`-register forms for 4). -/
def widthMn (store signed : Bool) (n : Nat) : List String :=
  match store, n, signed with
  | true, 1, _ => ["strb"] | true, 2, _ => ["strh"] | true, 4, _ => ["str"] | true, _, _ => ["str"]
  | false, 1, true => ["ldrsb"] | false, 1, false => ["ldrb"]
  | false, 2, true => ["ldrsh"] | false, 2, false => ["ldrh"]
  | false, 4, _ => ["ldr", "ldrsw"] | false, _, _ => ["ldr"]

/-- Whether `i` moves exactly `n` bytes between a register and `[sp, off]`. -/
def Insn.movesAt (i : Insn) (store signed : Bool) (n off : Nat) : Bool :=
  (widthMn store signed n).contains i.mn && (i.ops[1]? >>= spOffset) == some off &&
    (if n = 4 then i.ops.head?.map (·.startsWith (if i.mn == "ldrsw" then "x" else "w")) == some true
     else if n = 8 then i.ops.head?.map (·.startsWith "x") == some true else true)

/-- The source register of a register copy `mov xD, xS` or `mov wD, wS` (`S ≠ D`; `mov wN, wN`
zero-extends, `Insn.extension`). -/
def Insn.copySource (i : Insn) : Option Nat :=
  match i.mn, i.ops with
  | "mov", [d, src] =>
      if (src.startsWith "w" || src.startsWith "x") && regNum src != regNum d then regNum src
      else none
  | _, _ => none

/-- What produced the value of a register: an instruction that computes or loads it without
extending it (`plain`), one that extends it from its low `bits` (`ext`: an `Insn.extension`,
an extending load, or a `w` copy of an `x`-width value), or one this does not recognise
(`unknown`: an unlisted mnemonic, a call's clobber, a base writeback), which fails the
assertion rather than counting as either. -/
inductive Producer where
  | plain (i : Insn)
  | ext (i : Insn) (bits : Nat) (signed : Bool)
  | unknown (i : Insn)
  deriving BEq, Repr

def Producer.insn : Producer → Insn
  | .plain i | .ext i .. | .unknown i => i

/-- The mnemonics that compute or load a register's whole value without extending a narrower
one (an `and` with a mask, a `mov wN, wN` and the bit-field extracts are `Insn.extension`s). -/
def plainMn : List String :=
  ["add", "adds", "sub", "subs", "adc", "sbc", "mul", "madd", "msub", "mneg", "neg", "negs",
   "smulh", "umulh", "udiv", "sdiv", "and", "ands", "orr", "orn", "eor", "eon", "bic", "bics",
   "lsl", "lsr", "asr", "ror", "lslv", "lsrv", "asrv", "rorv", "clz", "cls", "rbit", "rev",
   "rev16", "rev32", "cset", "csetm", "csel", "csinc", "csinv", "csneg", "cinc", "cinv", "cneg",
   "mov", "movz", "movn", "movk", "ldr", "ldur", "ldp", "ldnp", "adr", "adrp"]

/-- What `i`, an instruction writing register `r`, makes of it (`Producer`). -/
def Insn.producer (i : Insn) (r : Nat) : Producer :=
  let dest := (i.writes && (i.ops.head? >>= regNum) == some r) ||
    (["ldp", "ldnp", "ldpsw"].contains i.mn && (i.ops[1]? >>= regNum) == some r)
  if !dest then .unknown i else
  match i.extension with
  | some (b, sg) => .ext i b sg
  | none =>
    match i.mn with
    | "ldrsb" => .ext i 8 true | "ldrsh" => .ext i 16 true
    | "ldrsw" | "ldpsw" => .ext i 32 true
    | "ldrb" => .ext i 8 false | "ldrh" => .ext i 16 false
    | mn => if plainMn.contains mn && i.writeback.isNone then .plain i else .unknown i

/-- What produced the value in register `r` at the end of the instructions `rev`, given last
first: the last one writing `r` (`Insn.producer`), followed back through register copies
(`Insn.copySource`) to the instruction that wrote the register copied. A `w` copy of a value
produced at `x` width (or of a register nothing before writes, an incoming argument)
zero-extends its low 32 bits, so it is the producer, as `ext _ 32 false`; an `x` copy, or a
`w` copy of a value produced at `w` width, is transparent. An `x` copy of a register nothing
before writes is that copy, `plain`. `none` if nothing writes `r`. -/
def producerRev : List Insn → Nat → Option Producer
  | [], _ => none
  | i :: is, r =>
      if i.writesReg r then
        match i.copySource with
        | some src =>
            let w := (i.writesRegOp r).any (·.startsWith "w")
            match producerRev is src with
            | some (.unknown j) => some (.unknown j)
            | some p =>
                if w && !(p.insn.writesRegOp src).any (·.startsWith "w") then some (.ext i 32 false)
                else some p
            | none => some (if w then .ext i 32 false else .plain i)
        | none => some (i.producer r)
      else producerRev is r

/-- The bytes a register operand holds. -/
def regBytes (o : String) : Option Nat :=
  if o.startsWith "x" || o.startsWith "d" then some 8
  else if o.startsWith "w" || o.startsWith "s" then some 4
  else if o.startsWith "q" then some 16
  else if o.startsWith "h" then some 2
  else if o.startsWith "b" then some 1
  else none

/-- The `[sp, …]` bytes `[off, off + n)` a store writes, as `(off, n)`. -/
def Insn.storeRange (i : Insn) : Option (Nat × Nat) :=
  match i.mn with
  | "strb" | "sturb" => (i.ops[1]? >>= spOffset).map (·, 1)
  | "strh" | "sturh" => (i.ops[1]? >>= spOffset).map (·, 2)
  | "str" | "stur" => do return (← i.ops[1]? >>= spOffset, ← i.ops.head? >>= regBytes)
  | "stp" | "stnp" => do return (← i.ops[2]? >>= spOffset, 2 * (← i.ops.head? >>= regBytes))
  | _ => none

/-- Whether `i` stores to a byte of `[sp, off]`…`[sp, off + n - 1]`. -/
def Insn.storesInto (i : Insn) (off n : Nat) : Bool :=
  match i.storeRange with
  | some (o, m) => o < off + n && off < o + m
  | none => false

/-- The failures of an `asm` row. -/
def asmFailures (fn text : String) (f : NarrowFn) : List String :=
  let insns := (text.splitOn "; ").map parseInsn
  match f with
  | .caller callee args =>
    match classify { ret := none, params := args } with
    | .error e => [s!"{fn}: classify refuses it ({repr e})"]
    | .ok l =>
      match insns.findIdx? (fun i => (i.mn == "b" || i.mn == "bl") && i.ops == [callee]) with
      | none => [s!"{fn}: no call to {callee}"]
      | some k =>
        let pre := insns.take k
        -- the stores that the call sees: after the last write to sp
        let tail := (pre.reverse.takeWhile (!·.writesSp)).reverse
        l.args.filterMap fun a =>
          let n := a.ty.size
          match a.loc with
          | .regs [r] =>
              match producerRev pre.reverse r with
              | none => some s!"{fn}: x{r} is not set"
              | some (.unknown i) => some s!"{fn}: x{r} is set by an instruction not recognised ({i.mn})"
              | some (.ext i ..) => if n < 8
                  then some s!"{fn}: the caller extends x{r} ({i.mn})" else none
              | some (.plain _) => none
          | .stack off =>
              -- the last store into the slot's bytes is the one the call sees; a store this
              -- does not locate (not at `[sp, N]`) could be into the slot
              match tail.find? (fun i => i.mn.startsWith "st" && i.storeRange.isNone) with
              | some i => some s!"{fn}: a store not at [sp, N] before the call ({i.mn} {i.ops})"
              | none =>
              match tail.reverse.find? (·.storesInto off n) with
              | some i => if i.movesAt true false n off then none
                  else some s!"{fn}: the last store into [sp, {off}] is not {n} bytes ({i.mn})"
              | none => some s!"{fn}: no {n}-byte store to [sp, {off}]"
          | _ => some s!"{fn}: an argument not in one register or a stack slot"
  | .callee params returns =>
    match classify { ret := none, params } with
    | .error e => [s!"{fn}: classify refuses it ({repr e})"]
    | .ok l =>
      let head := insns.takeWhile (!·.writesSp)
      let body := insns.takeWhile (·.mn != "ret")
      l.args.zipIdx.filterMap fun (a, k) =>
        let n := a.ty.size
        if n ≥ 8 then none else
        let (bits, sg) := (valueBitsOf a.ty, signedTy a.ty)
        match a.loc with
        | .regs [r] =>
            -- the first instruction to touch the register reads the incoming value, and
            -- extends it from exactly its value bits to the 64 bits of a `long` (a `w` write
            -- zero-extends, so a signed extension must write an `x` register)
            match insns.find? (fun i => i.readsReg r || i.writesReg r) with
            | none => some s!"{fn}: x{r} is not read"
            | some i =>
                if i.extension != some (bits, sg) || !i.readsReg r then
                  some s!"{fn}: the callee does not extend x{r} from {bits} bits first ({i.mn})"
                else if sg && !(i.ops.head?.any (·.startsWith "x")) then
                  some s!"{fn}: the callee's extension of x{r} is not to 64 bits ({i.mn} {i.ops})"
                else if returns == some k && (producerRev body.reverse 0).map (·.insn) != some i then
                  some s!"{fn}: the callee does not return its extension of x{r}"
                else none
        | .stack off =>
            if head.any (·.movesAt false (signedTy a.ty) n off) then none
            else some s!"{fn}: no {n}-byte load from [sp, {off}]"
        | _ => some s!"{fn}: an argument not in one register or a stack slot"
  | .result t =>
    match classify { ret := some t, params := [.long, .long] } with
    | .error e => [s!"{fn}: classify refuses it ({repr e})"]
    | .ok l =>
      if l.ret != .regs [0] then [s!"{fn}: the result is not in x0"] else
      match producerRev insns.reverse 0 with
      | none => [s!"{fn}: x0 is not set"]
      | some (.unknown i) => [s!"{fn}: x0 is set by an instruction not recognised ({i.mn})"]
      | some (.ext i ..) => [s!"{fn}: the callee extends its result ({i.mn})"]
      | some (.plain _) => []

/-! ### The `va_list` after `va_start` (plan step 17.7)

A `va` row is a fact about the `va_list` that GCC's callee's `va_start` made, for a case
`va.TYPE.nK` (or `va.none.nK`, `va.named_TYPE.n9`, `va.gro.nK`) whose named parameters are
those of its `arg` rows: `__stack-E` (`__stack` minus the entry `sp`), `__gr_offs`,
`__vr_offs`, `__gr_top%16` and `__vr_top%16`. Each is checked against the model:
`FrameConfig.ofSignature` of the named parameters (in argument order) over each frame of
`vaFrames` (every shape but `empty`), checked, and its geometry's `vaOps` for a `va_list` in
its slot 0 (`Geometry.slotAddr`), and
the `VaStart`'s `vaList` fields evaluated in the body (`Geometry.bodyRegs`) for two entry `sp`s
(which move the realigned frame's gap). The model has no FP/SIMD save area, as GCC's callee
with `-mgeneral-regs-only` (the `va.gro` cases), whose `__vr_offs` is the model's 0; the other
callees save `q0`–`q7`, and their `__vr_offs` is −16 × 8, milestone 18's value, checked as
such. Where GCC put its save areas (`vaaddr`) is the callee's choice, not checked. -/

/-- The frames `va_start` is modelled in, each with a 32-byte `va_list` in slot 0: `noRecord`,
`onePush` (with a frame pointer), `twoStep` (a non-leaf with an outgoing area, so with a record
and no frame pointer) and `realigned`. -/
def vaFrames : List AArch64Asm.Frame.FrameConfig :=
  [{ leaf := true, slots := [{ size := 32 }] },
   { framePointer := true, slots := [{ size := 32 }] },
   { slots := [{ size := 32 }, { size := 8, purpose := .outgoingArgs }] },
   { leaf := true, slots := [{ size := 32, log2Align := 6 }] }]

/-- `va_start`'s `va_list` layout (`AArch64Asm.Varargs.VaList`: its size, alignment and field
offsets), by the probe's `layout va_list` items. Every one of these rows must match, and must
be present, so that changing a constant fails (`layoutTable`'s `va_list` entry checks a separate
declaration). -/
def vaListLayout : List (String × Nat) :=
  open AArch64Asm.Varargs in
  [("sizeof", VaList.size), ("alignof", VaList.align),
   ("offsetof.__stack", VaList.stackField), ("offsetof.__gr_top", VaList.grTopField),
   ("offsetof.__vr_top", VaList.vrTopField), ("offsetof.__gr_offs", VaList.grOffsField),
   ("offsetof.__vr_offs", VaList.vrOffsField)]

/-- The failures of a TSV's `layout va_list` rows `items` against `vaListLayout`: a value that
differs, an item it does not know, or an item missing. -/
def vaListFailures (items : List (String × String)) : List String :=
  (items.filterMap fun (i, v) => match vaListLayout.lookup i with
    | none => some s!"va_list {i}: not a VaList item"
    | some n => if v.toNat? == some n then none else some s!"va_list {i}: GCC {v}, VaList {n}") ++
  (vaListLayout.filterMap fun (i, _) =>
    if items.any (·.1 == i) then none else some s!"va_list {i}: no layout row")

/-- The `va` items of the model, for a variadic function with the named parameters `named` and
the frame `base`, entered with `sp = E`. -/
def vaModel (named : List CType) (base : AArch64Asm.Frame.FrameConfig) (E : Nat) :
    Except String (List (String × Int)) := do
  let cfg ← AArch64Asm.Frame.FrameConfig.ofSignature
    { ret := none, params := named, variadic := true } base
  let _ ← cfg.checked
  let g := AArch64Asm.Frame.geometry cfg
  let fv ← g.vaOps (g.slotAddr 0) ⟨.X9, .X10⟩
  let v := fv.vaList
  let regs := g.bodyRegs E
  let some st := v.stack.value regs | throw "__stack has no value in the body"
  let some gt := v.grTop.value regs | throw "__gr_top has no value in the body"
  let some vt := v.vrTop.value regs | throw "__vr_top has no value in the body"
  return [("__stack-E", st - E), ("__gr_offs", v.grOffs), ("__vr_offs", v.vrOffs),
          ("__gr_top%16", gt % 16), ("__vr_top%16", vt % 16)]

/-- The failures of the `va` rows `items` of one case, whose `arg` rows are `rows` (in any order:
the named parameters are taken in argument order, as in `argCaseFailures`), against the model in
every frame of `vaFrames`. -/
def vaFailures (case : String) (rows : Array ArgRow) (items : List (String × String)) :
    List String :=
  match ((rows.qsort (·.idx < ·.idx)).toList.filter (!·.unnamed)).mapM (typeOf ·.ty) with
  | none => [s!"{case}: a named parameter has no layoutTable entry"]
  | some named =>
    let gro := case.startsWith "va.gro."
    vaFrames.zipIdx.flatMap fun (base, i) => [1 <<< 20, (1 <<< 20) + 16].flatMap fun E =>
      match vaModel named base E with
      | .error e => [s!"{case}: the model refuses it in vaFrames[{i}]: {e}"]
      | .ok model => items.filterMap fun (item, value) =>
        match model.lookup item, value.toInt? with
        | none, _ => some s!"{case}: an unexpected item {item}"
        | _, none => some s!"{case} {item}: {value} is not an integer"
        | some m, some g =>
          -- Without `-mgeneral-regs-only`, GCC saves the FP/SIMD argument registers too.
          let want := if item == "__vr_offs" && !gro then -16 * 8 else m
          if g == want then none
          else some s!"{case} {item}: GCC {g}, expected {want} (vaFrames[{i}], E = {E})"

/-! ### Reading the tables -/

/-- The `(probe, case, item)` keys of `tests/aarch64/abi/unresolved.tsv`. -/
def unresolved : IO (List (String × String × String)) := do
  let mut out := []
  for line in (← IO.FS.readFile (abiDir / "unresolved.tsv")).splitOn "\n" do
    if line.startsWith "#" then continue
    match line.splitOn "\t" with
    | [p, c, i, _] => out := (p, c, i) :: out
    | _ => pure ()
  return out

/-- The case column a translation unit of the probe is named by (`a_CASE_caller`,
`r_ret_TYPE_callee`, with `.` as `_`). -/
def cid (case : String) : String := case.replace "." "_"

def bump (m : Std.HashMap String Nat) (p : String) (k : Nat) : Std.HashMap String Nat :=
  m.insert p (m.getD p 0 + k)

/-- Every passing row of every TSV against `classify` (the `va` rows against `vaModel`), and how
many rows of each probe were checked. -/
def passingFailures : IO (List String × List (String × Nat)) := do
  let files ← tsvFiles
  if files.isEmpty then return ([s!"no {abiDir}/*/results.tsv"], [])
  let unres ← unresolved
  let mut fails := #[]
  let mut counts : Std.HashMap String Nat := {}
  for f in files do
    let rows := ((← IO.FS.readFile f).splitOn "\n").filterMap fun line =>
      match line.splitOn "\t" with
      | [_, p, c, i, v] => some (p, c, i, v)
      | _ => none
    -- arg rows, by case
    let mut cases : Std.HashMap String (Array ArgRow) := {}
    for (p, c, i, v) in rows do
      if p == "arg" then
        match parseArgItem i v with
        | some r => cases := cases.insert c ((cases.getD c #[]).push r)
        | none => fails := fails.push s!"{f}: arg {c} {i}: not INDEX:TYPE[:unnamed]"
    for (c, rs) in cases.toList do
      for m in argCaseFailures c rs do fails := fails.push s!"{f}: arg {m}"
      counts := bump counts "arg" rs.size
    -- va rows, by case, against the model
    let mut vas : Std.HashMap String (Array (String × String)) := {}
    for (p, c, i, v) in rows do
      if p == "va" then vas := vas.insert c ((vas.getD c #[]).push (i, v))
    for (c, vs) in vas.toList do
      counts := bump counts "va" vs.size
      match cases.get? c with
      | none => fails := fails.push s!"{f}: va {c}: no arg rows"
      | some rs => for m in vaFailures c rs vs.toList do fails := fails.push s!"{f}: va {m}"
    -- the va_list layout rows, against `VaList`
    let vl := rows.filterMap fun (p, c, i, v) => if p == "layout" && c == "va_list" then some (i, v) else none
    for m in vaListFailures vl do fails := fails.push s!"{f}: {m}"
    -- ret rows
    let mut rets : Std.HashMap String String := {}
    for (p, c, i, v) in rows do
      if p == "ret" then
        rets := rets.insert c i
        if let some m := retFailure c i v then fails := fails.push s!"{f}: ret {m}"
        counts := bump counts "ret" 1
    -- the replays
    for (p, c, i, v) in rows do
      if p == "callee" || p == "retcaller" then
        let known := if p == "callee" then cases.contains c else rets.contains c
        if !known then fails := fails.push s!"{f}: {p} {c}: no {if p == "callee" then "arg" else "ret"} rows"
        else if v != "ok" && !unres.contains (p, c, i) then
          fails := fails.push s!"{f}: {p} {c}: the replay into GCC's code says {v}"
        counts := bump counts p 1
    -- the notes: the cases and results by translation-unit name, with their types
    let mut tus : Std.HashMap String (List String) := {}
    for (c, rs) in cases.toList do tus := tus.insert ("a_" ++ cid c) (rs.toList.map (·.ty))
    for (c, t) in rets.toList do tus := tus.insert ("r_" ++ cid c) [t]
    for (p, c, i, _) in rows do
      if p == "psabi" then
        counts := bump counts "psabi" 1
        let tu := if c.endsWith "_caller" || c.endsWith "_callee" then (c.dropEnd 7).toString else c
        match tus.get? tu, noteRule i with
        | none, _ => fails := fails.push s!"{f}: psabi {c}: no such case"
        | _, none => fails := fails.push s!"{f}: psabi {c}: an unexpected note: {i}"
        | some tys, some (ty, rule) =>
          let has (n : String) := match typeOf n with
            | some t => (gccRulesOf t).contains rule | none => false
          let ok := match ty with
            | some n => tys.contains n && has n
            | none => tys.any has
          unless ok do fails := fails.push s!"{f}: psabi {c}: GCC notes {i}, classify has no {repr rule}"
    -- the assembly of narrowcall.c
    for (p, c, i, v) in rows do
      if p == "asm" then
        counts := bump counts "asm" 1
        match narrowTable.find? (·.1 == i) with
        | none => fails := fails.push s!"{f}: asm {c} {i}: not in narrowTable"
        | some (_, _, fn) => for m in asmFailures i v fn do fails := fails.push s!"{f}: asm {m}"
  for p in ["arg", "ret", "callee", "retcaller", "psabi", "asm", "va"] do
    if counts.getD p 0 == 0 then fails := fails.push s!"no {p} rows"
  return (fails.toList, counts.toList)

def run : StateT (Array String) IO Unit := do
  for m in ← layoutFailures do modify (·.push s!"aapcs64 layout: {m}")
  for m in (← passingFailures).1 do modify (·.push s!"aapcs64 passing: {m}")

/-! ## The checker's own cases (Codex round 2) -/

-- A probe that sets only some union alternatives: `union { long a; char b[16]; }` with mask
-- field `*a` is `x0,pad` in `x0`, `x1`; with `*a *b` it is `x0,x1`. A path that leads to no
-- member is no mask.
#guard
  let t := un [F "a" .long, F "b" (.array uchar 16 0)]
  let p (sels : List (List Nat)) := (dataMask t sels).map fun m => predictArg ⟨t, m⟩ (.regs [0, 1])
  p [[0]] == some "x0,pad" && p [[0], [1]] == some "x0,x1" && p [[]] == some "x0,x1" &&
    p [[1, 9]] == some "pad,x1" && p [[1, 16]] == none && p [[2]] == none

-- A narrow argument or result is followed back through register copies.
#guard asmFailures "c_s8" "sxtb x1, w0; mov x0, x1; b k_s8" (.caller "k_s8" [.char]) != []
#guard asmFailures "c_s8" "add w1, w1, w0; mov w0, w1; b k_s8" (.caller "k_s8" [.char]) == []
#guard asmFailures "r_s8" "sxtb w1, w0; mov w0, w1; ret" (.result .char) != []
#guard asmFailures "r_s8" "add w1, w1, w0; mov w0, w1; ret" (.result .char) == []

-- The store the call sees: a later overlapping store replaces the byte store (`c_stack`, its
-- register arguments set to 0).
#guard
  let fn := NarrowFn.caller "k_stack" (List.replicate 8 .long ++ [.char, .short, .int])
  let text (extra : String) :=
    "sub sp, sp, #48; " ++ String.join ((List.range 8).map (s!"mov x{·}, 0; ")) ++
      s!"str w2, [sp, 16]; {extra}strh w2, [sp, 8]; bl k_stack"
  asmFailures "c_stack" (text "strb w1, [sp]; ") fn == [] &&
    asmFailures "c_stack" (text "str x3, [sp]; strb w1, [sp]; ") fn == [] &&
    asmFailures "c_stack" (text "strb w1, [sp]; str x3, [sp]; ") fn != [] &&
    asmFailures "c_stack" (text "strb w1, [sp]; stp x3, x4, [sp]; ") fn != []

/-! ## The checker's own cases (Codex round 3) -/

-- An `sp` writeback ends the stores the call sees, and a store not at `[sp, N]` is rejected
-- (`c_stack`, its register arguments set to 0).
#guard
  let fn := NarrowFn.caller "k_stack" (List.replicate 8 .long ++ [.char, .short, .int])
  let text (extra : String) :=
    "sub sp, sp, #48; " ++ String.join ((List.range 8).map (s!"mov x{·}, 0; ")) ++
      s!"str w2, [sp, 16]; strb w1, [sp]; strh w2, [sp, 8]; {extra}bl k_stack"
  asmFailures "c_stack" (text "") fn == [] &&
    asmFailures "c_stack" (text "stp x29, x30, [sp, #-16]!; ") fn != [] &&
    asmFailures "c_stack" (text "str x3, [sp], #16; ") fn != [] &&
    asmFailures "c_stack" (text "str x3, [x29, -32]; ") fn != [] &&
    asmFailures "c_stack" (text "stp x29, x30, [sp, 32]; ") fn == []
#guard (parseInsn "stp x29, x30, [sp, #-16]!").writesSp && (parseInsn "ldp x29, x30, [sp], 16").writesSp &&
  !(parseInsn "stp x29, x30, [sp, 32]").writesSp && (parseInsn "add sp, sp, 48").writesSp

-- A `w` copy of a value produced at `x` width zero-extends it; of one produced at `w` width it
-- is a copy. The second register of a load pair, a call and a written-back base are writes
-- (the last two unrecognised producers, round 4); a test-and-branch is not.
#guard asmFailures "c_u32" "add x1, x0, x1; mov w0, w1; b k_u32" (.caller "k_u32" [uint]) != []
#guard asmFailures "c_u32" "add w1, w0, w1; mov w0, w1; b k_u32" (.caller "k_u32" [uint]) == []
#guard asmFailures "c_u32" "mov w0, w1; b k_u32" (.caller "k_u32" [uint]) != []
#guard asmFailures "c_u32" "mov x0, x1; b k_u32" (.caller "k_u32" [uint]) == []
#guard asmFailures "r_s32" "add x1, x0, x1; mov w0, w1; ret" (.result .int) != []
#guard asmFailures "r_s32" "add w1, w0, w1; mov w0, w1; ret" (.result .int) == []
#guard asmFailures "c_s8" "sxtb x0, w1; ldp x2, x0, [x3]; b k_s8" (.caller "k_s8" [.char]) == []
#guard asmFailures "c_s8" "sxtb x0, w1; bl g; b k_s8" (.caller "k_s8" [.char]) != []
#guard asmFailures "c_s8" "sxtb x0, w1; ldr x2, [x0], 8; b k_s8" (.caller "k_s8" [.char]) != []
#guard asmFailures "c_s8" "sxtb x0, w1; tbz w0, 3, .L1; b k_s8" (.caller "k_s8" [.char]) != []

-- `CType.wf` checks a bit-field's declared alignment; every probed type is well formed.
#guard
  let t (a : Nat) : CType := .agg .struct 16 1 [.bitfield .b16 true 0 3 true a] 1
  !(t 0).wf && !(t 3).wf && (t 8).wf && (t 16).wf
#guard layoutTable.all (·.2.2.1.ctype.wf)

-- A mask field that selects an array element (`*a[1]` of `struct { float a[2]; }`).
#guard pathMask (st [F "a" (.array .float 2 0)]) [0, 1] == some 0xf0

/-! ## The checker's own cases (Codex round 4) -/

-- A callee extends the incoming register first, to the 64 bits of its `long` result, and
-- returns that extension.
#guard
  let e (fn text : String) (t : CType) := asmFailures fn text (.callee [t] (returns := some 0))
  e "e_s8" "sxtb x0, w0; ret" .char == [] &&
    e "e_s8" "sxtb w0, w0; ret" .char != [] &&
    e "e_s8" "mov w0, 5; sxtb x0, w0; ret" .char != [] &&
    e "e_s8" "cmp w0, 0; sxtb x0, w0; ret" .char != [] &&
    e "e_s8" "sxtb x1, w0; mov x0, x1; ret" .char == [] &&
    e "e_s8" "sxtb x1, w0; ret" .char != [] &&
    e "e_s8" "sxtb x0, w0; add x0, x0, 1; ret" .char != [] &&
    e "e_s8" "sxth x0, w0; ret" .char != [] &&
    e "e_u8" "and w0, w0, 255; ret" uchar == [] &&
    e "e_u8" "and x0, x0, 255; ret" uchar == [] &&
    e "e_u8" "sxtb x0, w0; ret" uchar != [] &&
    e "e_u32" "mov w0, w0; ret" uint == [] &&
    e "e_s32" "sxtw x0, w0; ret" .int == [] &&
    e "e_s32" "mov w0, w0; ret" .int != []

-- An extending load extends; an unrecognised producer fails.
#guard asmFailures "r_s8" "ldrsb x0, [sp]; ret" (.result .char) != []
#guard asmFailures "r_s8" "ldrsb w0, [sp]; ret" (.result .char) != []
#guard asmFailures "r_u8" "ldrb w0, [sp]; ret" (.result uchar) != []
#guard asmFailures "r_s16" "ldrh w0, [sp]; ret" (.result .short) != []
#guard asmFailures "r_s32" "ldrsw x0, [sp]; ret" (.result .int) != []
#guard asmFailures "r_s32" "ldr w0, [sp]; ret" (.result .int) == []
#guard asmFailures "r_s8" "bl g; ret" (.result .char) != []
#guard asmFailures "r_s8" "fmov w0, s0; ret" (.result .char) != []
#guard asmFailures "c_s8" "ldrsb w0, [x1]; b k_s8" (.caller "k_s8" [.char]) != []
#guard asmFailures "c_s8" "ldr w0, [x1]; b k_s8" (.caller "k_s8" [.char]) == []
#guard asmFailures "c_s8" "frob w0, w1; b k_s8" (.caller "k_s8" [.char]) != []

-- Only the parameter-passing note is one, and only an explicit anonymous type is anonymous.
#guard noteRule "note: parameter passing for argument of type ‘t_b_l3’ changed in GCC 9.1" ==
  some (some "b_l3", .bitfieldAlign)
#guard noteRule "note: parameter passing for argument of type ‘struct <anonymous>’ changed in GCC 12.1" ==
  some (none, .hfaZeroWidth)
#guard noteRule "note: parameter passing for argument of type ‘union <anonymous>’ changed in GCC 13.1" ==
  some (none, .packedBitfield)
#guard noteRule "warning: something unrelated changed in GCC 9.1" == none
#guard noteRule "note: parameter passing for argument of type ‘long’ changed in GCC 9.1" == none
#guard noteRule "note: parameter passing for argument of type ‘t_x’ changed in GCC 10.1" == none
#guard noteRule "note: parameter passing for argument of type ‘t_x y’ changed in GCC 9.1" == none
#guard noteRule "note: parameter passing for argument of type ‘t_x’ changed in GCC 9.1 extra" == none

/-! ## The `va` check's own cases (Codex round 1 of step 17.7) -/

-- `va.named_i128.n9`'s rows: eight named `long`s, a named `__int128` on the stack, an unnamed
-- `long`; `__stack-E` is 16. The rows may come in any order: with `8:i128` before `7:long`,
-- taking the named parameters in row order would round NGRN 7 up to 8 for the `__int128`, put
-- it on the stack and the last `long` after it (`__stack-E` 24), so they are taken in argument
-- order. The second permutation reverses the rows.
def namedI128Rows : Array ArgRow :=
  ((List.range 8).map fun i => ⟨i, "long", false, s!"x{i}"⟩).toArray ++
    #[⟨8, "i128", false, "sp+0..15"⟩, ⟨9, "long", true, "sp+16"⟩]
def namedI128Items : List (String × String) :=
  [("__stack-E", "16"), ("__gr_offs", "0"), ("__vr_offs", "-128"), ("__gr_top%16", "0"),
   ("__vr_top%16", "0")]

#guard vaFailures "va.named_i128.n9" namedI128Rows namedI128Items == []
#guard vaFailures "va.named_i128.n9"
  (namedI128Rows.extract 0 7 ++ #[namedI128Rows[8]!, namedI128Rows[7]!, namedI128Rows[9]!])
  namedI128Items == []
#guard vaFailures "va.named_i128.n9" namedI128Rows.reverse namedI128Items == []
-- The check is not vacuous: a wrong `__stack-E` fails, in every frame and entry `sp`.
#guard (vaFailures "va.named_i128.n9" namedI128Rows
  (namedI128Items.map fun (k, v) => if k == "__stack-E" then (k, "8") else (k, v))).length ==
    vaFrames.length * 2

-- The `va_list` layout check: the probe's values pass; a wrong size, a wrong offset, a missing
-- row and an unknown item fail.
def vaListRows : List (String × String) :=
  [("sizeof", "32"), ("alignof", "8"), ("offsetof.__stack", "0"), ("offsetof.__gr_top", "8"),
   ("offsetof.__vr_top", "16"), ("offsetof.__gr_offs", "24"), ("offsetof.__vr_offs", "28")]
#guard vaListFailures vaListRows == []
#guard vaListFailures ((vaListRows.drop 1) ++ [("sizeof", "24")]) != []
#guard vaListFailures (vaListRows.map fun (i, v) => if i == "offsetof.__vr_offs" then (i, "24") else (i, v)) != []
#guard vaListFailures vaListRows.tail != []
#guard vaListFailures (vaListRows ++ [("offsetof.__x", "0")]) != []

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
  san t == (32, 16, 16) && members t == [.field 0 .char 1 0, .bitfield .b8 true 128 3 true 16, .field 17 .char 1 0]
-- A bit-field whose width is an integer mode's, at a multiple of it, is an ordinary field
-- (GCC's `layout_decl`; the calls harness's GCC 15.2 probes): `{char c[2]; long_a16 b : 16;
-- char d}` keeps `b` at byte 2 (but `b : 15` goes to byte 16), `{float a; int b : 5; float c;
-- long_a16 d : 16; char e[1]}` (the harness's `t239`) has `e` at 14, `{i128_a8 a : 128}` is
-- 16/16/16 where `{i128_a8 a : 120}` is 16/8/8, and `{char c[8]; long_a4 : 64}` is 16/8.
#guard
  let t := Layout.struct .aapcs64 [.field (.array .char 2 0), .bitfield .b8 true 16 true (typeAlign := 16), .field .char]
  san t == (16, 16, 16) && members t == [.field 0 (.array .char 2 0) 1 0, .bitfield .b8 true 16 16 true 16, .field 4 .char 1 0]
#guard
  let t := Layout.struct .aapcs64 [.field (.array .char 2 0), .bitfield .b8 true 15 true (typeAlign := 16), .field .char]
  san t == (32, 16, 16) && (members t).getLast? == some (Member.field 18 .char 1 0)
#guard
  let s := Layout.struct .aapcs64 [.field .float, .bitfield .b4 true 5, .field .float]
  let t := Layout.struct .aapcs64 [.field s, .bitfield .b8 false 16 true (typeAlign := 16),
    .field (.array .char 1 0)] (minAlign := 32)
  (t.size, t.align) == (32, 32) && (members t).getLast? == some (Member.field 14 (.array .char 1 0) 1 0)
#guard san (Layout.struct .aapcs64 [.bitfield .b16 true 128 true (typeAlign := 8)]) == (16, 16, 16)
#guard san (Layout.struct .aapcs64 [.bitfield .b16 true 120 true (typeAlign := 8)]) == (16, 8, 8)
#guard san (Layout.struct .aapcs64 [.field (.array .char 8 0), .bitfield .b8 true 64 false (typeAlign := 4)])
  == (16, 8, 8)
#guard san (Layout.struct .amd64 [.field (.array .char 8 0), .bitfield .b8 true 64 false (typeAlign := 4)])
  == (16, 1, 1)
-- The same on x86-64 for named bit-fields (GCC 11 x86-64): `{char a[2]; long_a16 b : 16; char d}`
-- is 16/16 with `b` at byte 2 (`b : 15` at byte 16, for 32/16), `{char c[8]; long_a4 x : 64}`
-- 16/8, and `{i128_a8 a : 128}` 16/16.
#guard
  let t := Layout.struct .amd64 [.field (.array .char 2 0), .bitfield .b8 true 16 true (typeAlign := 16), .field .char]
  (t.size, t.align) == (16, 16) && members t == [.field 0 (.array .char 2 0) 1 0, .bitfield .b8 true 16 16 true 16, .field 4 .char 1 0]
#guard
  let t := Layout.struct .amd64 [.field (.array .char 2 0), .bitfield .b8 true 15 true (typeAlign := 16), .field .char]
  (t.size, t.align) == (32, 16) && (members t).getLast? == some (Member.field 18 .char 1 0)
#guard
  let t := Layout.struct .amd64 [.field (.array .char 8 0), .bitfield .b8 true 64 true (typeAlign := 4)]
  (t.size, t.align) == (16, 8)
#guard
  let t := Layout.struct .amd64 [.bitfield .b16 true 128 true (typeAlign := 8)]
  (t.size, t.align) == (16, 16)
#guard san (Layout.union .aapcs64 [.bitfield .b16 true 128 false (typeAlign := 8)]) == (16, 16, 16)
-- Not under `packed`: `packed {char c[8]; i128_a8 b : 64; char d}` has `d` at 16, for 17/1.
#guard san (Layout.struct .aapcs64 [.field (.array .char 8 0), .bitfield .b16 true 64 true (typeAlign := 8), .field .char]
  (packed := true)) == (17, 1, 1)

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
  san t == (24, 8, 8) && (members t).getLast? == some (Member.bitfield .b16 true 72 100 true 8)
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
