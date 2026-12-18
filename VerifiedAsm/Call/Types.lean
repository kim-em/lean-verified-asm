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
  or a GNU zero-length array. `elemAlign` is the alignment the element type is declared with
  when an `aligned` typedef of a scalar sets it (`i128_a8 a[2]`, with `typedef __int128 i128_a8
  __attribute__((aligned(8)))`, is `.array .int128 2 8`, alignment 8), and `0` otherwise: a
  scalar cannot carry such an alignment itself, while an aggregate element carries its own in
  its `align`. When nonzero it is the array's alignment and natural alignment. -/
  | array (elem : CType) (count : Nat) (elemAlign : Nat)
  /-- A structure or union of the given size and alignment. Members may overlap (unions) and
  need not be aligned (packed structures); `size` must be a multiple of `align`. `natural` is
  the natural alignment: the largest alignment of the members (flexible and zero-length array
  members, empty members and, on AAPCS64, every bit-field included) after packing and member
  modifiers (`_Alignas`, an `aligned` attribute on a member or on its typedef), before an
  `aligned` attribute on the aggregate as a whole. The two are independent: an `aligned` typedef
  can lower `align` below `natural` (`typedef struct { __int128 x; } A8
  __attribute__((aligned(8)))` is size 16, alignment 8, natural alignment 16), and an `aligned`
  attribute raises `align` above it; `size` is a multiple of both. -/
  | agg (kind : AggKind) (size align : Nat) (members : List Member) (natural : Nat)
  deriving Repr, BEq, Inhabited

/-- A member of an aggregate, at an offset from the start of the aggregate. -/
inductive Member where
  /-- A field of type `ty` at `offset`. `align` is the alignment the field's type is declared
  with: `ty.align`, or that of an `aligned` typedef of it, which can be lower
  (`typedef struct A A4 __attribute__((aligned(4)))`) or higher. Packing does not reduce it; it
  is what "the field is aligned" means for the x86-64 GCC-compatibility rules
  (`GccRule.misalignedAggregate`). `alignAs` is the member's own `_Alignas` or `aligned`
  attribute, `0` if it has none, kept apart from `align` because it is not the type's: it
  survives packing, and the x86-64 GCC-compatibility rules see it
  (`GccRule.unionOverAlignedMember`). `Layout.struct` and `Layout.union` set both. -/
  | field (offset : Nat) (ty : CType) (align alignAs : Nat)
  /-- A bit-field of declared type `unit`, occupying bits
  `[bitOffset, bitOffset + width)` of the aggregate (bit `8 * k + j` is bit `j` of byte `k`).
  Unnamed bit-fields are padding in C; they are kept because they still occupy bytes. `align` is
  the alignment the declared type has, `unit`'s or that of an `aligned` typedef of it
  (`Layout.bitfieldTypeAlign`), as for `field`: packing does not reduce it, and the AAPCS64
  GCC-compatibility rules see it (`A64GccRule.packedBitfield`). -/
  | bitfield (unit : BitUnit) (signed : Bool) (bitOffset width : Nat) (named : Bool) (align : Nat)
  /-- A flexible array member `elem name[]` at `offset`, last in a structure. It occupies no
  bytes and does not take part in classification. `align` and `alignAs` are as for `field`: the
  alignment its element type is declared with (`elem.align`, or an `aligned` typedef's) and its
  own `_Alignas` (`0` if none). -/
  | flexible (offset : Nat) (elem : CType) (align alignAs : Nat)
  deriving Repr, BEq, Inhabited

end

namespace CType

def size : CType → Nat
  | .scalar s => s.size
  | .array e n _ => size e * n
  | .agg _ sz _ _ _ => sz

def align : CType → Nat
  | .scalar s => s.align
  | .array e _ ea => if ea = 0 then align e else ea
  | .agg _ _ a _ _ => a

/-- The natural alignment (AAPCS64's, for rule B.6): an aggregate's `natural`, a scalar's
alignment, and an array's element alignment. An array's members are its elements, so the
element type's own modifiers count (an array of `struct { long x; } __attribute__((aligned(16)))`
has natural alignment 16, an array of `i128_a8` 8). A scalar has no alignment override: an argument of an `aligned`
typedef of a fundamental type is passed as the fundamental type. -/
def naturalAlign : CType → Nat
  | .scalar s => s.align
  | .array e _ ea => if ea = 0 then e.align else ea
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
/-- Structural well-formedness: alignments and natural alignments, members' declared alignments
(`Member.field`'s, `Member.bitfield`'s and `Member.flexible`'s `align`) included, are powers of two, aggregate
sizes are multiples of both (which need not divide each other: an `aligned` typedef lowers the
alignment, an `aligned` attribute raises it), and every member lies inside its aggregate. The
classifier is total, but its result is only meaningful for well-formed types. -/
def wf : CType → Bool
  | .scalar _ => true
  | .array e _ ea => wf e && (ea == 0 || isPow2 ea && e.size % ea == 0)
  | .agg _ sz a ms n => isPow2 a && sz % a == 0 && isPow2 n && sz % n == 0 && wfMembers sz ms

def wfMembers (sz : Nat) : List Member → Bool
  | [] => true
  | .field off t a aa :: ms =>
      wf t && isPow2 a && (aa == 0 || isPow2 aa) && off + t.size ≤ sz && wfMembers sz ms
  | .bitfield u _ bo w _ a :: ms =>
      isPow2 a && w ≤ 8 * u.bytes && bo + w ≤ 8 * sz && wfMembers sz ms
  | .flexible off e a aa :: ms =>
      wf e && isPow2 a && (aa == 0 || isPow2 aa) && off ≤ sz && wfMembers sz ms
end

end CType

/-! ## Layout of declarations -/

/-- A member declaration, before layout. `alignAs` is a member alignment modifier: `_Alignas(n)`
or `__attribute__((aligned(n)))` on a field or a flexible array member, which can only raise the
alignment and survives `packed`; `0` means none. `typeAlign` is the alignment of the member's
declared type when an `aligned` typedef sets it (`typedef long long_a16
__attribute__((aligned(16)))`, `typedef __int128 i128_a8 __attribute__((aligned(8)))`), in
place of the type's own, lowering it as well as raising it; `packed` drops it. `0` means the
type's own. -/
inductive Decl where
  /-- A field (`typedef __int128 i128_a8 __attribute__((aligned(8)))` is 16/8, so
  `{char c; i128_a8 v;}` is 24/8). `alignAs` raises the result. -/
  | field (ty : CType) (alignAs : Nat := 0) (typeAlign : Nat := 0)
  /-- A bit-field `unit name : width`. Width `0` (always unnamed) closes the current
  storage unit. Its declared type has `unit`'s size, the container's, and the alignment
  `typeAlign`, `unit`'s when `0`: `i128_a8 v : 65` is a 16-byte container with 8-byte
  alignment (`Layout.bitfieldPos`). -/
  | bitfield (unit : BitUnit) (signed : Bool) (width : Nat) (named : Bool := true)
      (typeAlign : Nat := 0)
  /-- A flexible array member `elem name[]`, last. It affects the layout (alignment, and the
  size through padding) but is not a member for classification. `typeAlign` and `alignAs` are
  as for `field`, `typeAlign` being the alignment of an `aligned` typedef element type. -/
  | flexible (elem : CType) (alignAs : Nat := 0) (typeAlign : Nat := 0)
  deriving Repr, BEq, Inhabited

/-- The ABI whose layout rules `Layout.struct` and `Layout.union` follow. They agree on ordinary
members (each at the next multiple of its alignment; `packed` makes that 1, a member's `alignAs`
raises it, and survives `packed`) and on where a bit-field goes (`Layout.bitfieldPos`: at the
next bit if it then stays within a container of its declared type's size starting at a multiple
of that type's alignment, otherwise at the next multiple of the alignment; a zero-width
bit-field moves to the next multiple of the alignment, even in a packed aggregate; an unpacked
bit-field of an over-aligned declared type starts at a multiple of its alignment, unless GCC lays
it out as an ordinary field, `Layout.bitfieldAsField`). They differ
in what a bit-field adds to the aggregate's alignment. Here a bit-field's alignment is its
declared type's (`Decl.bitfield`'s `typeAlign`, else `unit`'s). -/
inductive LayoutRules where
  /-- The System V x86-64 psABI, as GCC implements it: a named bit-field adds its alignment
  unless the aggregate is packed; unnamed and zero-width bit-fields add nothing. -/
  | amd64
  /-- AAPCS64 ("Bit-fields"), as GCC implements it (the GCC 15.2 probes of
  `tests/aarch64/abi/`): in an unpacked aggregate every bit-field, named, unnamed or zero-width,
  adds its alignment, to the alignment and to the natural alignment alike. Under `packed`,
  a named or unnamed bit-field of nonzero width adds nothing and is placed at the next bit; a
  zero-width one still adds its alignment. -/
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

/-- A bit-field's alignment: its declared type's, `typeAlign` when an `aligned` typedef sets it,
else `u`'s. -/
def bitfieldTypeAlign (u : BitUnit) (typeAlign : Nat) : Nat :=
  if typeAlign = 0 then u.bytes else typeAlign

/-- Whether an unpacked bit-field at bit `bit` is laid out as an ordinary integer field, as GCC
does (`layout_decl`) when its width is an integer mode's (8, 16, 32, 64 or 128 bits) and `bit`
is a multiple of it: it then stays at `bit` whatever its declared type's alignment
(`long_a16 a : 16` after 2 bytes is at byte 2, not 16), and its alignment is at least the
mode's (`{i128_a8 a : 128}` has alignment 16, and natural alignment 16; `{i128_a8 a : 120}` 8).
The GCC 15.2 AArch64 and GCC 11 x86-64 probes of the calls harness (milestone 17, step 17.9),
named and unnamed alike. This is GCC's behaviour, not a rule of AAPCS64 or of the System V
psABI, which say nothing about bit-fields of over- or under-aligned typedefs (a GNU extension);
another compiler may lay these out differently. -/
def bitfieldAsField (packed : Bool) (bit width : Nat) : Bool :=
  !packed && (width == 8 || width == 16 || width == 32 || width == 64 || width == 128) &&
    bit % width == 0

/-- The alignment a bit-field at bit `bit` adds to its aggregate (`LayoutRules`): its declared
type's, raised to its mode's when it is laid out as an ordinary field (`bitfieldAsField`). -/
def bitfieldAlign (rules : LayoutRules) (packed : Bool) (bit : Nat) (u : BitUnit) (width : Nat)
    (named : Bool) (typeAlign : Nat) : Nat :=
  let a := max (bitfieldTypeAlign u typeAlign)
    (if bitfieldAsField packed bit width then width / 8 else 0)
  match rules with
  | .amd64 => if named && !packed && width != 0 then a else 1
  | .aapcs64 => if packed && width != 0 then 1 else a

/-- The first bit of a bit-field laid out at bit `bit`, under both `LayoutRules` (the GCC 15.2
probes for AAPCS64, GCC 11 and 14 for x86-64). With `a` the bit-field's alignment in bits: a
zero-width bit-field goes to the next multiple of `a`, packed or not; a packed one at `bit`.
One laid out as an ordinary field (`bitfieldAsField`) stays at `bit`. Otherwise it starts at
`bit`, or at the next multiple of `a` if its type is over-aligned (`a` above the unit's size),
and moves to the next multiple of `a` if it would not fit in a container of the unit's size
starting at a multiple of `a`. So `i128_a8 v : 100` after 72 bits stays at bit 72
(72 mod 64 + 100 ≤ 128), `long_a4 v : 40` after 32 bits at bit 32, `long_a16 v : 16` after
96 bits at bit 96, and `long_a16 v : 15` after 96 bits at bit 128. A declared type aligned
above 16 bytes is not modelled: GCC then rounds relative to the last 16-byte boundary
(`long_a32 v : 1` after 136 bits is at bit 384). -/
def bitfieldPos (packed : Bool) (bit : Nat) (u : BitUnit) (width typeAlign : Nat) : Nat :=
  let ub := 8 * u.bytes
  let a := 8 * bitfieldTypeAlign u typeAlign
  if width = 0 then alignUp bit a
  else if packed || bitfieldAsField packed bit width then bit
  else
    let start := if a > ub then alignUp bit a else bit
    if start % a + width ≤ ub then start else alignUp start a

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
        members := st.members ++ [.field off t (typeAlignOr t ta) aa] }
  | .flexible e aa ta =>
      let a := memberAlign packed (typeAlignOr e ta) aa
      let off := alignUp ((st.bit + 7) / 8) a
      { bit := 8 * off, align := max st.align a, members := st.members ++ [.flexible off e (typeAlignOr e ta) aa] }
  | .bitfield u s w named ta =>
      let pos := bitfieldPos packed st.bit u w ta
      { bit := pos + w, align := max st.align (bitfieldAlign rules packed st.bit u w named ta),
        members := st.members ++ [.bitfield u s pos w (named && w != 0) (bitfieldTypeAlign u ta)] }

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
        st.2.2 ++ [.field 0 t (typeAlignOr t ta) aa])
    | .flexible .. => st
    | .bitfield u s w named ta =>
        (max st.1 ((w + 7) / 8), max st.2.1 (bitfieldAlign rules packed 0 u w named ta),
         st.2.2 ++ [.bitfield u s 0 w (named && w != 0) (bitfieldTypeAlign u ta)])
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
