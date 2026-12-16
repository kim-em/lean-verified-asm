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
`Layout.struct` and `Layout.union` compute the layout of ordinary declarations for callers
that want it (and for the test harnesses), under the rules of either ABI (`LayoutRules`: the
System V x86-64 psABI's, or AAPCS64's, which differ for bit-fields).

An aggregate also carries its *natural* alignment (`CType.naturalAlign`): the largest alignment
of its members after packing and member alignment modifiers, before any `aligned` attribute on
the aggregate as a whole. AAPCS64 marshals a composite by that alignment, not by its alignment
(rule B.6: a struct with a 16-aligned `__int128` member starts at an even register, while its
`packed, aligned(16)` form, of the same size and alignment, does not), and it cannot be
recovered from the members alone. The x86-64 classifier ignores it.

`Signature`, a function type, is shared by both architectures' classifiers.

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
* Bit-fields are members with a declared type (`BitUnit`, `char` to `__int128`), a bit offset
  and a width (`Member.bitfield`); they occupy the bytes their bits touch. GNU zero-length arrays are arrays of count `0`. Flexible array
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

/-- The declared type of a bit-field, by size: `char`, `short`, `int`, `long` or `__int128`.
A bit-field is placed within one storage unit of this size, and its alignment may count towards
the aggregate's (`LayoutRules`). -/
inductive BitUnit where
  | b1 | b2 | b4 | b8 | b16
  deriving Repr, DecidableEq, Inhabited, Hashable

/-- The size (and alignment) in bytes. -/
def BitUnit.bytes : BitUnit → Nat
  | .b1 => 1 | .b2 => 2 | .b4 => 4 | .b8 => 8 | .b16 => 16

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
  need not be aligned (packed structures); `size` must be a multiple of `align`. `natural` is
  the natural alignment: the largest alignment of the members (flexible and zero-length array
  members, empty members and, on AAPCS64, every bit-field included) after packing and member
  modifiers (`_Alignas`, an `aligned` attribute on a member or on its typedef), before an
  `aligned` attribute on the aggregate as a whole. It divides `align`. -/
  | agg (kind : AggKind) (size align : Nat) (members : List Member) (natural : Nat)
  deriving Repr, BEq, Inhabited

/-- A member of an aggregate, at an offset from the start of the aggregate. -/
inductive Member where
  | field (offset : Nat) (ty : CType)
  /-- A bit-field of declared type `unit`, occupying bits
  `[bitOffset, bitOffset + width)` of the aggregate (bit `8 * k + j` is bit `j` of byte `k`).
  Unnamed bit-fields are padding in C; they are kept because they still occupy bytes. -/
  | bitfield (unit : BitUnit) (signed : Bool) (bitOffset width : Nat) (named : Bool)
  /-- A flexible array member `elem name[]` at `offset`, last in a structure. It occupies no
  bytes and does not take part in classification. -/
  | flexible (offset : Nat) (elem : CType)
  deriving Repr, BEq, Inhabited

end

namespace CType

def size : CType → Nat
  | .scalar s => s.size
  | .array e n => size e * n
  | .agg _ sz _ _ _ => sz

def align : CType → Nat
  | .scalar s => s.align
  | .array e _ => align e
  | .agg _ _ a _ _ => a

/-- The natural alignment (AAPCS64's, for rule B.6): an aggregate's `natural`, a scalar's
alignment, and an array's element alignment. An array's members are its elements, so the
element type's own modifiers count (an array of `struct { long x; } __attribute__((aligned(16)))`
has natural alignment 16). A scalar has no alignment override: an argument of an `aligned`
typedef of a fundamental type is passed as the fundamental type. -/
def naturalAlign : CType → Nat
  | .scalar s => s.align
  | .array e _ => e.align
  | .agg _ _ _ _ n => n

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
of their alignment, the natural alignment divides the alignment, and every member lies inside
its aggregate. The classifier is total, but
its result is only meaningful for well-formed types. -/
def wf : CType → Bool
  | .scalar _ => true
  | .array e _ => wf e
  | .agg _ sz a ms n => isPow2 a && sz % a == 0 && isPow2 n && a % n == 0 && wfMembers sz ms

def wfMembers (sz : Nat) : List Member → Bool
  | [] => true
  | .field off t :: ms => wf t && off + t.size ≤ sz && wfMembers sz ms
  | .bitfield u _ bo w _ :: ms =>
      w ≤ 8 * u.bytes && bo + w ≤ 8 * sz && wfMembers sz ms
  | .flexible off e :: ms => wf e && off ≤ sz && wfMembers sz ms
end

end CType

/-! ## Layout of declarations -/

/-- A member declaration, before layout. `alignAs` is a member alignment modifier: `_Alignas(n)`
or `__attribute__((aligned(n)))` on a field or a flexible array member, which can only raise the
alignment and survives `packed`; or, on a bit-field, the over-alignment of its declared type (a
typedef such as `typedef long long_a16 __attribute__((aligned(16)))`), which `packed` drops.
`0` means none. -/
inductive Decl where
  /-- A field. `typeAlign` is the alignment of its type when an `aligned` typedef sets it, in
  place of `ty.align`, lowering it as well as raising it
  (`typedef __int128 i128_a8 __attribute__((aligned(8)))` is 16/8); `0` means `ty.align`.
  `alignAs` then raises the result. -/
  | field (ty : CType) (alignAs : Nat := 0) (typeAlign : Nat := 0)
  /-- A bit-field `unit name : width`. Width `0` (always unnamed) closes the current
  storage unit. -/
  | bitfield (unit : BitUnit) (signed : Bool) (width : Nat) (named : Bool := true)
      (alignAs : Nat := 0)
  /-- A flexible array member `elem name[]`, last. It affects the layout (alignment, and the
  size through padding) but is not a member for classification. `typeAlign` and `alignAs` are
  as for `field`, `typeAlign` being the alignment of an `aligned` typedef element type. -/
  | flexible (elem : CType) (alignAs : Nat := 0) (typeAlign : Nat := 0)
  deriving Repr, BEq, Inhabited

/-- The ABI whose layout rules `Layout.struct` and `Layout.union` follow. They agree on ordinary
members (each at the next multiple of its alignment; `packed` makes that 1, a member's `alignAs`
raises it, and survives `packed`) and on where a bit-field goes (at the next bit if it then stays
within one `unit`-aligned, `unit`-sized storage unit, otherwise at the start of the next unit; a
zero-width bit-field moves to the next unit boundary, even in a packed aggregate; an unpacked
bit-field of an over-aligned declared type starts at a multiple of `alignAs`). They differ in
what a bit-field adds to the aggregate's alignment. -/
inductive LayoutRules where
  /-- The System V x86-64 psABI, as GCC implements it: a named bit-field adds its unit's
  alignment (and its `alignAs`) unless the aggregate is packed; unnamed and zero-width bit-fields
  add nothing. -/
  | amd64
  /-- AAPCS64 ("Bit-fields"), as GCC implements it (the GCC 15.2 probes of
  `tests/aarch64/abi/`): in an unpacked aggregate every bit-field, named, unnamed or zero-width,
  adds `max unit alignAs`, to the alignment and to the natural alignment alike. Under `packed`,
  a named or unnamed bit-field of nonzero width adds nothing, its `alignAs` included, and is
  placed at the next bit; a zero-width one still adds `max unit alignAs`. -/
  | aapcs64
  deriving Repr, DecidableEq, Inhabited

namespace Layout

/-- `n` rounded up to a multiple of `a` (`n` itself when `a = 0`). -/
def alignUp (n a : Nat) : Nat := if a = 0 then n else (n + a - 1) / a * a

/-- The alignment of a field or flexible array member of type alignment `align`: `align`, or 1
in a packed aggregate, raised to the member's `alignAs`. -/
def memberAlign (packed : Bool) (align alignAs : Nat) : Nat :=
  if packed then max 1 alignAs else max align alignAs

/-- A field's type alignment: `typeAlign` when a typedef sets it, else the type's. -/
def typeAlignOr (t : CType) (typeAlign : Nat) : Nat := if typeAlign = 0 then t.align else typeAlign

/-- The alignment a bit-field adds to its aggregate (`LayoutRules`). -/
def bitfieldAlign (rules : LayoutRules) (packed : Bool) (u : BitUnit) (width : Nat)
    (named : Bool) (alignAs : Nat) : Nat :=
  match rules with
  | .amd64 => if named && !packed && width != 0 then max u.bytes alignAs else 1
  | .aapcs64 => if packed && width != 0 then 1 else max u.bytes alignAs

/-- The first bit of a bit-field laid out at bit `bit` (`LayoutRules`). -/
def bitfieldPos (packed : Bool) (bit : Nat) (u : BitUnit) (width alignAs : Nat) : Nat :=
  let ub := 8 * u.bytes
  if width = 0 then alignUp bit (8 * max u.bytes alignAs)
  else if packed then bit
  else
    let start := alignUp bit (8 * alignAs)
    if start / ub = (start + width - 1) / ub then start else alignUp start ub

/-- One step of structure layout: the bit position after the members laid out so far, the
alignment so far, and the members. -/
structure State where
  bit : Nat := 0
  align : Nat := 1
  members : List Member := []

/-- Place one declaration in a structure, under `rules` (`LayoutRules`). Every declaration
yields one member, in order (a zero-width bit-field yields a width-0 member). -/
def placeStruct (rules : LayoutRules) (packed : Bool) (st : State) : Decl → State
  | .field t aa ta =>
      let a := memberAlign packed (typeAlignOr t ta) aa
      let off := alignUp ((st.bit + 7) / 8) a
      { bit := 8 * (off + t.size), align := max st.align a,
        members := st.members ++ [.field off t] }
  | .flexible e aa ta =>
      let a := memberAlign packed (typeAlignOr e ta) aa
      let off := alignUp ((st.bit + 7) / 8) a
      { bit := 8 * off, align := max st.align a, members := st.members ++ [.flexible off e] }
  | .bitfield u s w named aa =>
      let pos := bitfieldPos packed st.bit u w aa
      { bit := pos + w, align := max st.align (bitfieldAlign rules packed u w named aa),
        members := st.members ++ [.bitfield u s pos w (named && w != 0)] }

/-- The layout of a structure under `rules`. `minAlign` is an `aligned` attribute on the
structure as a whole: it raises the alignment but not the natural alignment. -/
def struct (rules : LayoutRules) (decls : List Decl) (packed : Bool := false)
    (minAlign : Nat := 1) : CType :=
  let st := decls.foldl (placeStruct rules packed) {}
  let a := max st.align minAlign
  .agg .struct (alignUp ((st.bit + 7) / 8) a) a st.members st.align

/-- The layout of a union under `rules`: every member at offset 0. -/
def union (rules : LayoutRules) (decls : List Decl) (packed : Bool := false)
    (minAlign : Nat := 1) : CType :=
  let step (st : Nat × Nat × List Member) : Decl → Nat × Nat × List Member
    | .field t aa ta => (max st.1 t.size, max st.2.1 (memberAlign packed (typeAlignOr t ta) aa),
        st.2.2 ++ [.field 0 t])
    | .flexible _ _ _ => st
    | .bitfield u s w named aa =>
        (max st.1 ((w + 7) / 8), max st.2.1 (bitfieldAlign rules packed u w named aa),
         st.2.2 ++ [.bitfield u s 0 w (named && w != 0)])
  let (sz, al, ms) := decls.foldl step (0, 1, [])
  let a := max al minAlign
  .agg .union (alignUp sz a) a ms al

end Layout

/-! ## Signatures -/

/-- A function type. `ret = none` is `void`. Parameter types are after the default argument
promotions the caller applies (for unnamed arguments, `float` is already `double`). -/
structure Signature where
  ret : Option CType
  params : List CType
  variadic : Bool := false
  deriving Repr, BEq, Inhabited

end VerifiedAsm.Call
