/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

/-!
# C types for argument classification

`CType` describes a C object type in exactly the detail a calling convention's argument
classification needs: the size and alignment of every object and the offset and kind of
every scalar inside an aggregate. It is architecture-neutral: the System V x86-64 psABI
classifier (`X86Asm.Call.Classify`) reads it, and AAPCS64's (homogeneous floating-point
aggregates included) needs the same information. Layout is *explicit*: an aggregate carries
its size, alignment and member offsets, so a front end with its own layout algorithm
(packing, `aligned` attributes, bit-fields) states the result and the classifier never
recomputes it.
`Layout.struct` and `Layout.union` compute the psABI layout of ordinary declarations for
callers that want it (and for the test harnesses).

This module depends only on Lean core, so the compiler core can import it as the one
shared description of C types for classification. The notes below are about the x86-64
classes:

* Integer types, `_Bool` and pointers are INTEGER; signedness is kept but does not affect
  classification.
* `float`, `double`, `_Complex float`, `_Complex double` are SSE; `_Float128` is SSE+SSEUP.
* `long double` is X87+X87UP and `_Complex long double` is COMPLEX_X87. The classifier
  handles them per the psABI (in memory as arguments, `%st0`/`%st1` as return values), even
  though the rest of this library does not operate on x87 values.
* `__int128` is two INTEGER eightbytes with 16-byte alignment.
* Bit-fields are members with a bit offset and width (`Member.bitfield`); they occupy the
  bytes their bits touch. GNU zero-length arrays are arrays of count `0`. Flexible array
  members are `Member.flexible`: GCC ignores them in classification, so they matter only
  through the aggregate's size and alignment (`Decl.flexible` lays one out), but they are
  kept so that `Call.CallLayout.gccRules` can report them. GNU empty structs have size `0`.
-/

@[expose] public section

namespace VerifiedAsm.Call

/-- The size of an integer type of at most 8 bytes. -/
inductive IntSize where
  | b1 | b2 | b4 | b8
  deriving Repr, DecidableEq, Inhabited, Hashable

/-- The size (and alignment) in bytes. -/
def IntSize.bytes : IntSize → Nat
  | .b1 => 1 | .b2 => 2 | .b4 => 4 | .b8 => 8

/-- Scalar C types. -/
inductive Scalar where
  | bool
  /-- `char`, `short`, `int`, `long`/`long long`, by size. -/
  | int (size : IntSize) (signed : Bool)
  | int128 (signed : Bool)
  | ptr
  | float
  | double
  /-- The 80-bit x87 extended type, stored in 16 bytes. -/
  | longDouble
  /-- `_Float128` (GCC's `__float128`). -/
  | float128
  | complexFloat
  | complexDouble
  | complexLongDouble
  deriving Repr, DecidableEq, Inhabited, Hashable

namespace Scalar

def size : Scalar → Nat
  | .bool => 1 | .int s _ => s.bytes | .int128 _ => 16 | .ptr => 8 | .float => 4 | .double => 8
  | .longDouble => 16 | .float128 => 16 | .complexFloat => 8 | .complexDouble => 16
  | .complexLongDouble => 32

def align : Scalar → Nat
  | .bool => 1 | .int s _ => s.bytes | .int128 _ => 16 | .ptr => 8 | .float => 4 | .double => 8
  | .longDouble => 16 | .float128 => 16 | .complexFloat => 4 | .complexDouble => 8
  | .complexLongDouble => 16

end Scalar

/-- Structures and unions classify alike; the kind is kept for consumers. -/
inductive AggKind where
  | struct | union
  deriving Repr, DecidableEq, Inhabited, Hashable

mutual

/-- A C object type with explicit layout. -/
inductive CType where
  | scalar (s : Scalar)
  /-- `count` elements of `elem`, at stride `elem.size`. Count `0` is a flexible array member
  or a GNU zero-length array. -/
  | array (elem : CType) (count : Nat)
  /-- A structure or union of the given size and alignment. Members may overlap (unions) and
  need not be aligned (packed structures); `size` must be a multiple of `align`. -/
  | agg (kind : AggKind) (size align : Nat) (members : List Member)
  deriving Repr, BEq, Inhabited

/-- A member of an aggregate, at an offset from the start of the aggregate. -/
inductive Member where
  | field (offset : Nat) (ty : CType)
  /-- A bit-field of declared type `unit`, occupying bits
  `[bitOffset, bitOffset + width)` of the aggregate (bit `8 * k + j` is bit `j` of byte `k`).
  Unnamed bit-fields are padding in C; they are kept because they still occupy bytes. -/
  | bitfield (unit : IntSize) (signed : Bool) (bitOffset width : Nat) (named : Bool)
  /-- A flexible array member `elem name[]` at `offset`, last in a structure. It occupies no
  bytes and does not take part in classification. -/
  | flexible (offset : Nat) (elem : CType)
  deriving Repr, BEq, Inhabited

end

namespace CType

def size : CType → Nat
  | .scalar s => s.size
  | .array e n => size e * n
  | .agg _ sz _ _ => sz

def align : CType → Nat
  | .scalar s => s.align
  | .array e _ => align e
  | .agg _ _ a _ => a

/-- Common scalar types. -/
abbrev bool : CType := .scalar .bool
abbrev char : CType := .scalar (.int .b1 true)
abbrev short : CType := .scalar (.int .b2 true)
abbrev int : CType := .scalar (.int .b4 true)
abbrev long : CType := .scalar (.int .b8 true)
abbrev ulong : CType := .scalar (.int .b8 false)
abbrev int128 : CType := .scalar (.int128 true)
abbrev ptr : CType := .scalar .ptr
abbrev float : CType := .scalar .float
abbrev double : CType := .scalar .double
abbrev longDouble : CType := .scalar .longDouble
abbrev float128 : CType := .scalar .float128
abbrev complexFloat : CType := .scalar .complexFloat
abbrev complexDouble : CType := .scalar .complexDouble
abbrev complexLongDouble : CType := .scalar .complexLongDouble

def isPow2 (n : Nat) : Bool := n > 0 && n &&& (n - 1) == 0

mutual
/-- Structural well-formedness: alignments are powers of two, aggregate sizes are multiples
of their alignment, and every member lies inside its aggregate. The classifier is total, but
its result is only meaningful for well-formed types. -/
def wf : CType → Bool
  | .scalar _ => true
  | .array e _ => wf e
  | .agg _ sz a ms => isPow2 a && sz % a == 0 && wfMembers sz ms

def wfMembers (sz : Nat) : List Member → Bool
  | [] => true
  | .field off t :: ms => wf t && off + t.size ≤ sz && wfMembers sz ms
  | .bitfield u _ bo w _ :: ms =>
      w ≤ 8 * u.bytes && bo + w ≤ 8 * sz && wfMembers sz ms
  | .flexible off e :: ms => wf e && off ≤ sz && wfMembers sz ms
end

end CType

/-! ## Layout of declarations -/

/-- A member declaration, before layout. -/
inductive Decl where
  | field (ty : CType)
  /-- A bit-field `unit name : width`. Width `0` (always unnamed) closes the current
  storage unit. -/
  | bitfield (unit : IntSize) (signed : Bool) (width : Nat) (named : Bool := true)
  /-- A flexible array member `elem name[]`, last. It affects the layout (alignment, and the
  size through padding) but is not a member for classification. -/
  | flexible (elem : CType)
  deriving Repr, BEq, Inhabited

namespace Layout

/-- `n` rounded up to a multiple of `a` (`n` itself when `a = 0`). -/
def alignUp (n a : Nat) : Nat := if a = 0 then n else (n + a - 1) / a * a

/-- One step of structure layout: the bit position after the members laid out so far, the
alignment so far, and the members. -/
structure State where
  bit : Nat := 0
  align : Nat := 1
  members : List Member := []

/-- Place one declaration in a structure, following the psABI rules: ordinary members at
the next offset that is a multiple of their alignment; a bit-field at the next bit if it then
stays within one storage unit of its declared type (a `unit`-aligned, `unit`-sized block),
otherwise at the start of the next unit; a zero-width bit-field moves to the next unit
boundary (even in a packed structure, as GCC does); unnamed bit-fields don't affect the
structure's alignment. `packed` makes every member's alignment 1 and places bit-fields at the
next bit. Every declaration yields one
member, in order (a zero-width bit-field yields a width-0 member). -/
def placeStruct (packed : Bool) (st : State) : Decl → State
  | .field t =>
      let a := if packed then 1 else t.align
      let off := alignUp ((st.bit + 7) / 8) a
      { bit := 8 * (off + t.size), align := max st.align a,
        members := st.members ++ [.field off t] }
  | .flexible e =>
      let a := if packed then 1 else e.align
      let off := alignUp ((st.bit + 7) / 8) a
      { bit := 8 * off, align := max st.align a, members := st.members ++ [.flexible off e] }
  | .bitfield u s w named =>
      let ub := 8 * u.bytes
      if w = 0 then
        let pos := alignUp st.bit ub
        { st with bit := pos, members := st.members ++ [.bitfield u s pos 0 false] }
      else
        let pos :=
          if packed || st.bit / ub = (st.bit + w - 1) / ub then st.bit else alignUp st.bit ub
        { bit := pos + w,
          align := if named && !packed then max st.align u.bytes else st.align,
          members := st.members ++ [.bitfield u s pos w named] }

/-- The psABI layout of a structure. `minAlign` is an `aligned` attribute on the structure. -/
def struct (decls : List Decl) (packed : Bool := false) (minAlign : Nat := 1) : CType :=
  let st := decls.foldl (placeStruct packed) {}
  let a := max st.align minAlign
  .agg .struct (alignUp ((st.bit + 7) / 8) a) a st.members

/-- The layout of a union: every member at offset 0. -/
def union (decls : List Decl) (packed : Bool := false) (minAlign : Nat := 1) : CType :=
  let step (st : Nat × Nat × List Member) : Decl → Nat × Nat × List Member
    | .field t => (max st.1 t.size, (if packed then st.2.1 else max st.2.1 t.align),
        st.2.2 ++ [.field 0 t])
    | .flexible _ => st
    | .bitfield u s w named =>
        if w = 0 then (st.1, st.2.1, st.2.2 ++ [.bitfield u s 0 0 false]) else
        ((max st.1 ((w + 7) / 8)),
         (if named && !packed then max st.2.1 u.bytes else st.2.1),
         st.2.2 ++ [.bitfield u s 0 w named])
  let (sz, al, ms) := decls.foldl step (0, 1, [])
  let a := max al minAlign
  .agg .union (alignUp sz a) a ms

end Layout

end VerifiedAsm.Call
