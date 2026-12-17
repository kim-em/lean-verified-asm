/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Call.Properties

/-!
# Fixed cases of the AAPCS64 classifier (milestone 17, step 17.6)

`#guard`s on `AArch64Asm.Call.classify`, with the locations hard-coded from GCC's probe results
(`tests/aarch64/abi/`, `docs/CALLS.md`, "AAPCS64 calls"): PLAN's HFA examples, the plan's fixed
HFA cases (refused or passed in `x` registers, as GCC classifies them, not as `isHomogeneous`
says), natural against whole-aggregate alignment (findings 5 and 6), the zero-size rule for
both cursors (finding 11), C.13, `__int128`, finding 7's bit-field struct, results, and the
GCC-compatibility rules. Every row of the probe tables is checked by `A64AbiTsvTests`.
-/

namespace A64CallTests

open VerifiedAsm.Call AArch64Asm.Call

instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

def st (ms : List Decl) (packed : Bool := false) (minAlign : Nat := 1) : CType :=
  Layout.struct .aapcs64 ms packed minAlign
def un (ms : List Decl) (packed : Bool := false) (minAlign : Nat := 1) : CType :=
  Layout.union .aapcs64 ms packed minAlign

/-- The argument locations of a call with these arguments, or the refusal. -/
def locs (args : List CType) (varArgs : List CType := []) : Except Unsupported (List ArgLoc) :=
  (classify { ret := none, params := args } varArgs).map (·.args.map (·.loc))

def r (n : Nat) : ArgLoc := .regs [n]
def longs (n : Nat) : List CType := List.replicate n .long
/-- The positions of the probes: after one `long` (p1), and after eight `long`s and an `int`
on the stack (p8), each followed by a `long`. -/
def p1 (t : CType) := locs [.long, t, .long]
def p7 (t : CType) := locs (longs 7 ++ [t, .long])
def p8 (t : CType) := locs (longs 8 ++ [.int, t, .long])
def regs8 : List ArgLoc := (List.range 8).map r

/-! ## HFAs -/

-- PLAN's examples: a union of two `float[3]` is an HFA of three `float`s, not when aligned to
-- 16 as a whole (16 bytes); a union of `double[2]` and `{double a; _Alignas(16) double b;
-- double c;}` is not (the second alternative has a hole); a struct of three `double`s is.
#guard isHomogeneous (un [.field (.array .float 3 0), .field (.array .float 3 0)])
#guard !isHomogeneous (un [.field (.array .float 3 0), .field (.array .float 3 0)] (minAlign := 16))
#guard !isHomogeneous (un [.field (.array .double 2 0),
  .field (st [.field .double, .field .double 16, .field .double])])
#guard isHomogeneous (st [.field .double, .field .double, .field .double])
#guard !isHomogeneous (st (List.replicate 5 (.field .float)))
#guard isHomogeneous (st [.field (.array .double 4 0)])
#guard !isHomogeneous .float
-- HFA detection is bounded: a large `float` array is passed by reference, and a large array of
-- empty structs adds no members, without building their offsets.
#guard locs [st [.field (.array .float 100000 0)]] == .ok [.ref (.reg 0)]
#guard !isHomogeneous (st [.field (.array .float 5 0)])
#guard p1 (st [.field (.array (st []) 1000000 0), .field .float]) == .error .fp
#guard p1 (st [.field (.array (st []) 1000000 0), .field .int]) == .ok [r 0, r 1, r 2]
#guard isHomogeneous (un (List.replicate 1000 (.field .float)))

-- The plan's fixed cases, refused as HFAs: `{float f;}`, `aligned(8) {float a, b;}`,
-- `{float a; int : 0; float b;}`, `{float a; struct {} e; float b;}`, `union {float; float}`
-- and `union {struct {float, float}; float[2]}` (GCC passes them in `s0`, `s1`).
#guard p1 (st [.field .float]) == .error .fp
#guard p1 (st [.field .float, .field .float] (minAlign := 8)) == .error .fp
#guard p1 (st [.field .float, .bitfield .b4 true 0 false, .field .float]) == .error .fp
#guard p1 (st [.field .float, .field (st []), .field .float]) == .error .fp
#guard p1 (un [.field .float, .field .float]) == .error .fp
#guard p1 (un [.field (st [.field .float, .field .float]), .field (.array .float 2 0)]) == .error .fp
-- and FP scalars
#guard p1 .float == .error .fp
#guard p1 .double == .error .fp
#guard p1 .float128 == .error .fp
#guard p1 .complexDouble == .error .fp
#guard p1 .longDouble == .error .x87
#guard (classify { ret := some .double, params := [] }).toOption.isNone

-- Passed in `x` registers, where probe 2 put them (p1, p7, p8): `{float f; float z[0];}` and
-- `{float f; float z[];}` (size-0 members break an HFA),
#guard p1 (st [.field .float, .field (.array .float 0 0)]) == .ok [r 0, r 1, r 2]
#guard p7 (st [.field .float, .field (.array .float 0 0)]) == .ok (regs8 ++ [.stack 0])
#guard p8 (st [.field .float, .field (.array .float 0 0)]) ==
  .ok (regs8 ++ [.stack 0, .stack 8, .stack 16])
#guard p1 (st [.field .float, .flexible .float]) == .ok [r 0, r 1, r 2]
#guard p8 (st [.field .float, .flexible .float]) == .ok (regs8 ++ [.stack 0, .stack 8, .stack 16])
-- `{float, float} aligned(16)` and `{double} aligned(16)` (16 bytes, natural alignment 4 or 8:
-- an odd register, an 8-aligned slot),
#guard p1 (st [.field .float, .field .float] (minAlign := 16)) == .ok [r 0, .regs [1, 2], r 3]
#guard p7 (st [.field .float, .field .float] (minAlign := 16)) ==
  .ok ((longs 7).zipIdx.map (r ·.2) ++ [.stack 0, .stack 16])
#guard p8 (st [.field .float, .field .float] (minAlign := 16)) ==
  .ok (regs8 ++ [.stack 0, .stack 8, .stack 24])
#guard p1 (st [.field .double] (minAlign := 16)) == .ok [r 0, .regs [1, 2], r 3]
#guard p8 (st [.field .double] (minAlign := 16)) == .ok (regs8 ++ [.stack 0, .stack 8, .stack 24])
-- `union {double; float[2]}`, `{float; int}` and `{float a; long : 0; float b;}` (16/8: the
-- zero-width `long` adds padding).
#guard p1 (un [.field .double, .field (.array .float 2 0)]) == .ok [r 0, r 1, r 2]
#guard p1 (st [.field .float, .field .int]) == .ok [r 0, r 1, r 2]
#guard p8 (st [.field .float, .field .int]) == .ok (regs8 ++ [.stack 0, .stack 8, .stack 16])
#guard p1 (st [.field .float, .bitfield .b8 true 0 false, .field .float]) ==
  .ok [r 0, .regs [1, 2], r 3]
#guard p7 (st [.field .float, .bitfield .b8 true 0 false, .field .float]) ==
  .ok ((longs 7).zipIdx.map (r ·.2) ++ [.stack 0, .stack 16])
-- In a union a zero-width bit-field breaks an HFA, where a structure skips it (found by the
-- calls harness's GCC oracle, step 17.9: GCC 15.2 passes `union { unsigned : 0; double f; }`,
-- `union { double f; int : 0; }` and `union { float a; float b; int : 0; }` in `x0`); an empty
-- member does not (`union { struct {} e; float f; }` in `s0`).
#guard p1 (un [.bitfield .b4 false 0 false, .field .double]) == .ok [r 0, r 1, r 2]
#guard p1 (un [.field .double, .bitfield .b4 true 0 false]) == .ok [r 0, r 1, r 2]
#guard p1 (un [.field .float, .field .float, .bitfield .b4 true 0 false]) == .ok [r 0, r 1, r 2]
#guard p1 (st [.bitfield .b4 true 0 false, .field .double]) == .error .fp
#guard p1 (un [.field (st []), .field .float]) == .error .fp

/-! ## Natural alignment against alignment (findings 5 and 6) -/

-- `{__int128 a}` at an even register and a 16-aligned slot; its `packed, aligned(16)` form,
-- the same size and alignment, at the next register and an 8-aligned slot.
#guard p1 (st [.field .int128]) == .ok [r 0, .regs [2, 3], r 4]
#guard p8 (st [.field .int128]) == .ok (regs8 ++ [.stack 0, .stack 16, .stack 32])
#guard p1 (st [.field .int128] (packed := true) (minAlign := 16)) == .ok [r 0, .regs [1, 2], r 3]
#guard p8 (st [.field .int128] (packed := true) (minAlign := 16)) ==
  .ok (regs8 ++ [.stack 0, .stack 8, .stack 24])
-- `{char x[16]; __int128 tail[];}` against its `packed, aligned(16)` form.
#guard p1 (st [.field (.array .char 16 0), .flexible .int128]) == .ok [r 0, .regs [2, 3], r 4]
#guard p1 (st [.field (.array .char 16 0), .flexible .int128] (packed := true) (minAlign := 16)) ==
  .ok [r 0, .regs [1, 2], r 3]
#guard p8 (st [.field (.array .char 16 0), .flexible .int128]) ==
  .ok (regs8 ++ [.stack 0, .stack 16, .stack 32])
#guard p8 (st [.field (.array .char 16 0), .flexible .int128] (packed := true) (minAlign := 16)) ==
  .ok (regs8 ++ [.stack 0, .stack 8, .stack 24])
-- Whole-aggregate against member alignment: `{long a, b} aligned(16)` and
-- `{_Alignas(16) long a; long b}`, in registers and on the stack.
#guard p1 (st [.field .long, .field .long] (minAlign := 16)) == .ok [r 0, .regs [1, 2], r 3]
#guard p1 (st [.field .long 16, .field .long]) == .ok [r 0, .regs [2, 3], r 4]
#guard p8 (st [.field .long, .field .long] (minAlign := 16)) ==
  .ok (regs8 ++ [.stack 0, .stack 8, .stack 24])
#guard p8 (st [.field .long 16, .field .long]) == .ok (regs8 ++ [.stack 0, .stack 16, .stack 32])
-- A typedef's alignment on a scalar argument is dropped: `long aligned(16)` passes as `long`.
#guard p1 .long == .ok [r 0, r 1, r 2]

/-! ## Size 0 (finding 11), C.13 and `__int128` -/

-- A 16-aligned empty struct takes nothing and rounds neither cursor: after eight `long`s and a
-- stacked `int` the next `long` is at `sp+8`; after seven, the next `long` is in `x7`; after one,
-- in `x1`.
#guard p8 (st [] (minAlign := 16)) == .ok (regs8 ++ [.stack 0, .regs [], .stack 8])
#guard locs (longs 7 ++ [st [] (minAlign := 16), .long, .long]) ==
  .ok ((longs 7).zipIdx.map (r ·.2) ++ [.regs [], r 7, .stack 0])
#guard p1 (st [] (minAlign := 16)) == .ok [r 0, .regs [], r 1]
#guard p1 (st [.field (.array .int 0 0)]) == .ok [r 0, .regs [], r 1]
#guard p1 (st [.bitfield .b4 true 0 false, .flexible .char 16]) == .ok [r 0, .regs [], r 1]
#guard (classify { ret := some (st []), params := [] }).map (·.ret) == .ok (.regs [])
-- C.13: a two-register composite with one register left goes on the stack, and so does every
-- later argument.
#guard p7 (st [.field .long, .field .int]) == .ok ((longs 7).zipIdx.map (r ·.2) ++ [.stack 0, .stack 16])
#guard ((classify { ret := none, params := longs 7 ++ [st [.field .long, .field .int], .long] }).map
  (·.ngrn)) == .ok 8
-- `__int128`: an even pair, then the stack, 16-aligned.
#guard p1 .int128 == .ok [r 0, .regs [2, 3], r 4]
#guard p7 .int128 == .ok ((longs 7).zipIdx.map (r ·.2) ++ [.stack 0, .stack 16])
#guard p8 .int128 == .ok (regs8 ++ [.stack 0, .stack 16, .stack 32])
#guard locs (longs 6 ++ [.int128, .long]) == .ok ((longs 6).zipIdx.map (r ·.2) ++ [.regs [6, 7], .stack 0])

/-! ## Finding 7, by reference, results -/

-- `{char a; unsigned long : 1; char b;}` is 8/8 on AAPCS64: one register, an 8-byte slot.
#guard p1 (st [.field .char, .bitfield .b8 false 1 false, .field .char]) == .ok [r 0, r 1, r 2]
#guard p8 (st [.field .char, .bitfield .b8 false 1 false, .field .char]) ==
  .ok (regs8 ++ [.stack 0, .stack 8, .stack 16])
-- Over 16 bytes: by reference, in a register or a stack slot, with the copy listed.
#guard p1 (st [.field (.array .char 17 0)]) == .ok [r 0, .ref (.reg 1), r 2]
#guard p8 (st [.field (.array .char 17 0)]) == .ok (regs8 ++ [.stack 0, .ref (.stack 8), .stack 16])
#guard ((classify { ret := none, params := [.long, st [.field (.array .char 17 0)]] }).map
  fun l => l.byRefCopies.map (·.index)) == .ok [1]
-- Results: `x0`–`x1`, through `x8` over 16 bytes (taking no argument register), nowhere when
-- empty.
#guard (classify { ret := some (st [.field .long, .field .long]), params := [] }).map (·.ret) ==
  .ok (.regs [0, 1])
#guard (classify { ret := some (st [.field (.array .char 17 0)]), params := [.long] }).map
  (fun l => (l.ret, l.args.map (·.loc))) == .ok (.indirect, [r 0])
#guard (classify { ret := some .int128, params := [] }).map (·.ret) == .ok (.regs [0, 1])
-- Unnamed arguments are placed as named ones.
#guard locs [.int] [st [.field .int128], .long] == locs [.int, st [.field .int128], .long]

/-! ## GCC-compatibility rules -/

#guard gccRulesOf (st []) == [.emptyNoSlot]
#guard gccRulesOf (st [.bitfield .b16 true 3]) == [.bitfieldAlign]
#guard gccRulesOf (st [.field .char, .bitfield .b16 true 1 false]) == [.bitfieldAlign]
#guard gccRulesOf (st [.field .char, .bitfield .b16 true 3, .field .char] (packed := true)) ==
  [.packedBitfield]
#guard gccRulesOf (st [.field .float, .bitfield .b4 true 0 false, .field .float]) == [.hfaZeroWidth]
-- The bit-field's declared alignment, not its unit's size: `packed {_Alignas(8) long a;
-- long_a16 b : 3;}` has natural alignment 8 and a bit-field declared with alignment 16
-- (Codex round 2); with `long b : 3` it lacks nothing.
#guard gccRulesOf (st [.field .long 8, .bitfield .b8 true 3 true 16] (packed := true)) ==
  [.packedBitfield]
#guard gccRulesOf (st [.field .long 8, .bitfield .b8 true 3] (packed := true)) == []
#guard gccRulesOf (st [.field .long, .field .long]) == []
#guard gccRulesOf (st [.bitfield .b8 true 3]) == []
#guard ((classify { ret := none, params := [.long, st [], st [.bitfield .b16 true 3]] }).map
  (·.gccRules)) == .ok [.emptyNoSlot, .bitfieldAlign]
-- `_Bool` has 8 value bits.
#guard valueBits .bool == 8

end A64CallTests
