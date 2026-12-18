/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Call.Types

/-!
# AAPCS64 argument classification and register assignment

`Call.classify` applies the AAPCS64 parameter-passing rules ("Parameter passing rules", stages
B and C, and "Result return"), as GCC implements them on Linux, to a whole signature, for
integer, pointer and non-HFA composite arguments and results. It returns a `CallLayout`: the
general-purpose registers or stack slot of every argument, the copies passed by reference, the
result's registers or the `x8` buffer, and the final NGRN and NSAA. Milestone 17 has no
floating point: a floating-point scalar and a homogeneous floating-point aggregate (HFA) are
detected and refused, `.error .fp`, until milestone 18 (`Unsupported`). The rules are fixed by
GCC's probe results (`tests/aarch64/abi/`, `docs/CALLS.md`, "AAPCS64 calls"): where AAPCS64
and GCC differ, the rule is GCC's and is listed with its `A64GccRule`.

* **Zero size first,** after the refusal of a type containing an x87 type. A type of size 0 (a
  GNU empty struct, `struct {} aligned(16)`, a zero-length array, a struct of only zero-width
  bit-fields and a flexible member) is passed nowhere and moves neither NGRN nor NSAA
  (`A64GccRule.emptyNoSlot`: size-0 types are GNU extensions in C, and this is GCC's rule).
* **Stage B** (`marshal`). An FP scalar or an HFA (`isHomogeneous`) is refused. A composite
  over 16 bytes is passed by reference (B.4), as a pointer to a copy the caller makes
  (`CallLayout.byRefCopies`). Other composites are rounded up to a multiple of 8 bytes (B.5)
  and marshalled at alignment 16 if their *natural* alignment (`CType.naturalAlign`) is above
  8, else 8 (B.6). A scalar is marshalled at its own alignment (16 only for `__int128`): a
  scalar has no alignment override, so an `aligned` typedef of a fundamental type passes as the
  type itself.
* **Stage C** (`placeArg`). An argument of `n` doublewords at alignment 16 first rounds NGRN up
  to even (C.10); it then takes `x[NGRN]`…`x[NGRN+n-1]` if they all exist (C.9, C.11, C.12),
  and otherwise goes whole on the stack, setting NGRN to 8 (C.13), at NSAA rounded up to its
  alignment (C.14), taking `8n` bytes (C.15–C.17). A by-reference pointer is an 8-byte
  integral argument. Unnamed arguments follow the same rules.
* **Results.** A result that would be passed in registers as a first argument is returned in
  those registers (`x0`, or `x0`–`x1`); any other (a composite over 16 bytes) is returned in a
  buffer the caller provides, whose address it passes in `x8` (not an argument register: it
  takes no NGRN). A size-0 result is returned nowhere.
* **Extension.** Bits of a register above a narrow integer's value bits (`valueBits`;
  `_Bool` has 8) are unspecified: callers do not extend arguments, callees extend them, callees
  do not extend results, and callers extend them. A stack slot's bytes past the value are
  unspecified as well.
-/

@[expose] public section
open VerifiedAsm VerifiedAsm.Call

namespace AArch64Asm.Call

/-- Why `classify` refuses a signature. -/
inductive Unsupported where
  /-- A floating-point scalar (`float`, `double`, `long double`, which is `.float128` on
  AArch64, or a complex type) or a homogeneous floating-point aggregate: AAPCS64 passes them in
  the SIMD and FP registers, milestone 18. -/
  | fp
  /-- A type containing the x87 `long double` (`.longDouble`, `.complexLongDouble`), which
  AAPCS64 does not have. -/
  | x87
  deriving Repr, DecidableEq, Inhabited

/-! ## Homogeneous floating-point aggregates -/

/-- The floating-point base types of an HFA: `float`, `double` and `long double` (128 bits). -/
inductive FpBase where
  | s | d | q
  deriving Repr, DecidableEq, Inhabited

def FpBase.size : FpBase → Nat
  | .s => 4 | .d => 8 | .q => 16

/-- The floating-point members of an object, for HFA detection: their base type (`none` when
there are none) and their distinct offsets, a union's alternatives that occupy the same bytes
counting once. `typeHom` keeps at most four (`Hom.maxMembers`), giving up on a candidate with
more, so the work is bounded whatever the size of the type. -/
structure Hom where
  base : Option FpBase := none
  offs : List Nat := []
  deriving Repr, Inhabited

namespace Hom

def shift (h : Hom) (o : Nat) : Hom := { h with offs := h.offs.map (· + o) }

/-- The most members an HFA has. -/
def maxMembers : Nat := 4

/-- The distinct offsets of two lists of at most `maxMembers` each, if there are at most
`maxMembers` (so the work is bounded). -/
def mergeOffs (a b : List Nat) : Option (List Nat) :=
  let m := b.foldl (fun acc o => if acc.contains o then acc else acc ++ [o]) a
  if m.length ≤ maxMembers then some m else none

/-- The members of two parts of one object, if they have the same base type and at most
`maxMembers` distinct offsets. -/
def join (a b : Hom) : Option Hom :=
  match a.base, b.base with
  | some x, some y => if x = y then (mergeOffs a.offs b.offs).map (⟨some x, ·⟩) else none
  | some x, none => (mergeOffs a.offs b.offs).map (⟨some x, ·⟩)
  | none, y => (mergeOffs a.offs b.offs).map (⟨y, ·⟩)

/-- The number of uniquely addressable members (the offsets are kept distinct). -/
def count (h : Hom) : Nat := h.offs.length

/-- Whether an object of `size` bytes with these members has no padding: its members are at
`0`, `b`, …, `(k - 1) b` for `k` members of base size `b`, and `size = k b`. An object with no
members must have size 0. -/
def tight (h : Hom) (size : Nat) : Bool :=
  match h.base with
  | none => size == 0
  | some b =>
      let k := Hom.count h
      size == k * b.size && (List.range k).all (fun i => h.offs.contains (i * b.size)) &&
        h.offs.all (fun o => o % b.size == 0 && o < k * b.size)

end Hom

/-- The members of a scalar: one of an FP type, two of a complex one. -/
def scalarHom : Scalar → Option Hom
  | .float => some ⟨some .s, [0]⟩
  | .double => some ⟨some .d, [0]⟩
  | .float128 => some ⟨some .q, [0]⟩
  | .complexFloat => some ⟨some .s, [0, 4]⟩
  | .complexDouble => some ⟨some .d, [0, 8]⟩
  | _ => none

mutual
/-- The floating-point members of a `t`, or `none` if `t` has a part that cannot be in an HFA:
an integer, pointer or x87 scalar, a bit-field of nonzero width, a zero-length array or a
flexible array member (both break an HFA, though they add no bytes: GCC passes
`{float f; float z[0];}` and `{float f; float z[];}` in `x0`), members of two base types, or a
union alternative with padding. An empty member is skipped, and so is a zero-width bit-field
of a structure (`{float a; struct {} e; float b;}` and `{float a; int : 0; float b;}` are HFAs;
for the latter GCC notes a GCC 12.1 change, `A64GccRule.hfaZeroWidth`), but in a union any
bit-field breaks an HFA, a zero-width one included (GCC passes `union { int : 0; double d; }` in
`x0`, and `union { struct {} e; float f; }` in `s0`). Each union alternative must
itself have no padding (`Hom.tight`) before the alternatives' members are combined: the union of
`double[2]` and `struct { double a; _Alignas(16) double b; double c; }` has four distinct
`double` offsets in 32 bytes, but its second alternative has a hole, so it is not an HFA. -/
def typeHom : CType → Option Hom
  | .scalar s => scalarHom s
  | .array _ 0 _ => none
  | .array e (n + 1) _ =>
      match typeHom e with
      | none => none
      | some h =>
          -- Elements without members (empty structs) add none, however many there are; with
          -- members, each element adds at least one distinct offset, so more than
          -- `maxMembers` elements cannot be an HFA, and the copies are not built.
          if h.offs.isEmpty then some h
          else if n + 1 > Hom.maxMembers then none
          else (List.range n).foldl (fun acc i => acc.bind fun a => a.join (h.shift ((i + 1) * e.size)))
            (some h)
  | .agg .struct _ _ ms _ => structHom ms
  | .agg .union _ _ ms _ => unionHom ms
def structHom : List Member → Option Hom
  | [] => some {}
  | .field o t _ _ :: ms =>
      match typeHom t, structHom ms with
      | some h, some r => (h.shift o).join r
      | _, _ => none
  | .bitfield _ _ _ w _ _ :: ms => if w = 0 then structHom ms else none
  | .flexible .. :: _ => none
def unionHom : List Member → Option Hom
  | [] => some {}
  | .field _ t _ _ :: ms =>
      match typeHom t, unionHom ms with
      | some h, some r => if Hom.tight h t.size then h.join r else none
      | _, _ => none
  | .bitfield .. :: _ => none
  | .flexible .. :: _ => none
end

/-- Whether `t` is a composite type (an aggregate or an array). -/
def isComposite : CType → Bool
  | .scalar _ => false
  | _ => true

/-- Whether `t` is a homogeneous floating-point aggregate (AAPCS64, "Homogeneous aggregates"):
a composite of one to four uniquely addressable members of one floating-point base type
(`typeHom`), whose size is the member count times the base type's size, so that it has no
padding. An `aligned` attribute on the aggregate as a whole keeps it an HFA only if it adds no
padding: `struct __attribute__((aligned(8))) { float a, b; }` (8 bytes) is one, while
`{float a, b;} aligned(16)` and `{double a;} aligned(16)` (16 bytes) are not. For a union the
count is that of its distinct member offsets, so `union { float a; float b[2]; }` has two. There
are no short vector types in `CType`, so no homogeneous short-vector aggregate arises. -/
def isHomogeneous (t : CType) : Bool :=
  -- at most four members of at most 16 bytes, so at most 64 bytes, before looking at members
  isComposite t && t.size ≤ 4 * 16 && match typeHom t with
    | some h => h.base.isSome && 1 ≤ Hom.count h && Hom.count h ≤ 4 && Hom.tight h t.size
    | none => false

/-! ## The parts of a type -/

/-- A scalar or a bit-field (declared type, width, and the declared type's alignment,
`Member.bitfield`'s `align`) somewhere in a type. -/
inductive Part where
  | scalar (s : Scalar)
  | bitfield (unit : BitUnit) (width align : Nat)
  deriving Repr, DecidableEq, Inhabited

mutual
/-- Every scalar and bit-field of a `t`, at any depth, zero-length arrays' and flexible array
members' element types included. -/
def typeParts : CType → List Part
  | .scalar s => [.scalar s]
  | .array e _ _ => typeParts e
  | .agg _ _ _ ms _ => memberParts ms
def memberParts : List Member → List Part
  | [] => []
  | .field _ t _ _ :: ms => typeParts t ++ memberParts ms
  | .bitfield u _ _ w _ a :: ms => .bitfield u w a :: memberParts ms
  | .flexible _ e _ _ :: ms => typeParts e ++ memberParts ms
end

/-- Whether `t` contains an x87 `long double`, which AAPCS64 does not have. -/
def hasX87 (t : CType) : Bool :=
  (typeParts t).any fun
    | .scalar .longDouble | .scalar .complexLongDouble => true
    | _ => false

/-- The floating-point scalars, which AAPCS64 passes in SIMD and FP registers. -/
def isFpScalar : Scalar → Bool
  | .float | .double | .float128 | .complexFloat | .complexDouble
  | .longDouble | .complexLongDouble => true
  | _ => false

/-- The bits of an integer or pointer scalar that hold its value in a register or a stack slot;
the bits above are unspecified (callers do not extend arguments, callees do; callees do not
extend results, callers do). `_Bool` has 8: GCC's callee reads the whole low byte
(`and x0, x0, 255`), so a caller must pass 0 or 1 there. -/
def valueBits (s : Scalar) : Nat := 8 * s.size

/-! ## Stage B -/

/-- What stage B makes of an argument type. -/
inductive Marshalled where
  /-- Size 0: passed nowhere, with no register and no stack (`A64GccRule.emptyNoSlot`). -/
  | none
  /-- `words` doublewords in general-purpose registers or on the stack, at alignment 16
  (`align16`; C.10 and C.14) or 8. -/
  | gp (words : Nat) (align16 : Bool)
  /-- A composite of more than 16 bytes, passed as the address of a copy (B.4). -/
  | byRef
  deriving Repr, DecidableEq, Inhabited

namespace Marshalled

/-- The doublewords the argument itself occupies (a by-reference pointer's 1). -/
def words : Marshalled → Nat
  | .none => 0
  | .gp n _ => n
  | .byRef => 1

/-- Its alignment on the stack (C.14). -/
def stackAlign : Marshalled → Nat
  | .gp _ true => 16
  | _ => 8

end Marshalled

/-- Stage B for an argument or result type: refused (`Unsupported`), or how it is marshalled.
Zero size comes first, then FP scalars and HFAs (refused), then the size and alignment rules
(B.4–B.6). The marshalled alignment of a composite is 16 when its natural alignment is above 8
(B.6), not its alignment: `struct { __int128 a; }` starts at an even register, while its
`packed, aligned(16)` form, of the same size and alignment but natural alignment 1, does not. -/
def marshal (t : CType) : Except Unsupported Marshalled :=
  if hasX87 t then .error .x87
  else if t.size = 0 then .ok .none
  else match t with
    | .scalar s =>
        if isFpScalar s then .error .fp else .ok (.gp ((s.size + 7) / 8) (s.align == 16))
    | _ =>
        if isHomogeneous t then .error .fp
        else if 16 < t.size then .ok .byRef
        else .ok (.gp ((t.size + 7) / 8) (8 < t.naturalAlign))

/-! ## GCC-compatibility rules -/

/-- Where the classification follows GCC rather than (or more precisely than) AAPCS64: GCC's
rule for size-0 types, and constructs for which GCC prints a `-Wpsabi` note that their passing
changed in a GCC release (all before GCC 13, the oldest GCC supported, which follows the rule
here). Code compiled by an older GCC, or by another compiler, may disagree there. -/
inductive A64GccRule where
  /-- A size-0 type is passed and returned nowhere, taking no register and no stack slot, and
  moving neither NGRN nor NSAA: GCC's rule for size-0 types, which are GNU extensions in C
  (AAPCS64's B.5 rounds a composite's size up to a multiple of 8, which leaves 0 at 0). -/
  | emptyNoSlot
  /-- A composite of at most 16 bytes with a bit-field and natural alignment 16, which may come
  from the bit-field's declared type (`{__int128 a : 3}`, `{char a; __int128 : 1}`,
  `{long_a16 a : 3}`): it starts at an even register and a 16-aligned stack slot, as GCC does
  since 9.1 ("parameter passing … changed in GCC 9.1"). -/
  | bitfieldAlign
  /-- A composite of at most 16 bytes with natural alignment at most 8 and a nonzero-width
  bit-field of an 8- or 16-byte declared type whose declared alignment (`Member.bitfield`'s
  `align`, an `aligned` typedef's included) it lacks, as only a packed aggregate can
  (`packed {char a; __int128 b : 3; char c;}`, `packed {_Alignas(8) long a; long_a16 b : 3;}`):
  it is marshalled at alignment 8, as GCC does since 13.1 ("changed in GCC 13.1"; before, the
  bit-field's type aligned its stack slot). It is also reported where the slot would be the
  same either way (`packed {char a; long b : 3;}`). -/
  | packedBitfield
  /-- An HFA with a zero-width bit-field (`{float a; int : 0; float b;}`), which the bit-field
  does not break, as in GCC since 12.1 ("changed in GCC 12.1"). Milestone 17 refuses HFAs, so a
  `CallLayout` never reports it; `gccRulesOf` does. -/
  | hfaZeroWidth
  deriving Repr, DecidableEq, Inhabited

/-- The GCC-compatibility rules that may apply to an argument or result of type `t`. They
over-approximate: a rule is reported when its construct is present. -/
def gccRulesOf (t : CType) : List A64GccRule :=
  let byValue := isComposite t && 0 < t.size && t.size ≤ 16 && !isHomogeneous t
  (if t.size = 0 then [.emptyNoSlot] else []) ++
  (if byValue && 8 < t.naturalAlign &&
      (typeParts t).any (fun | .bitfield .. => true | _ => false)
    then [.bitfieldAlign] else []) ++
  (if byValue && t.naturalAlign ≤ 8 &&
      (typeParts t).any (fun
        | .bitfield u w a => w != 0 && 8 ≤ u.bytes && t.naturalAlign < a
        | _ => false)
    then [.packedBitfield] else []) ++
  (if isHomogeneous t && (typeParts t).any (fun | .bitfield _ 0 _ => true | _ => false)
    then [.hfaZeroWidth] else [])

/-! ## Stage C -/

/-- A general-purpose register (`reg n` is `x<n>`) or a stack slot (`[sp, #offset]` at the
call). -/
inductive Slot where
  | reg (n : Nat)
  | stack (offset : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Where an argument is passed. -/
inductive ArgLoc where
  /-- In the consecutive registers `x<r>` of `rs`, its doublewords in order (the last holding
  the last bytes, and padding when the size is not a multiple of 8). `regs []` is a size-0
  argument, passed nowhere. -/
  | regs (rs : List Nat)
  /-- At `[sp, #offset]` when the call executes, which is `CFA + offset` in the callee. -/
  | stack (offset : Nat)
  /-- The address of a copy the caller makes (`CallLayout.byRefCopies`), in a register or a
  stack slot. -/
  | ref (ptr : Slot)
  deriving Repr, DecidableEq, Inhabited

structure ArgInfo where
  ty : CType
  marshalled : Marshalled
  loc : ArgLoc
  deriving Repr, Inhabited

namespace ArgInfo

/-- The general-purpose registers an argument takes (its own, or its pointer's). -/
def gpRegs (a : ArgInfo) : List Nat :=
  match a.loc with
  | .regs rs => rs
  | .ref (.reg r) => [r]
  | _ => []

/-- Its stack slot `(offset, size)`, if it is on the stack (its own, or its pointer's): the
size is the slot's, a multiple of 8 (C.15–C.17). -/
def stackSlot (a : ArgInfo) : Option (Nat × Nat) :=
  match a.loc with
  | .stack off => some (off, 8 * a.marshalled.words)
  | .ref (.stack off) => some (off, 8)
  | _ => none

def onStack (a : ArgInfo) : Bool := a.stackSlot.isSome

end ArgInfo

/-- Where the result is. -/
inductive RetLoc where
  | void
  /-- In `x0`, or `x0`–`x1`; `regs []` is a size-0 result. -/
  | regs (rs : List Nat)
  /-- In the caller's buffer, whose address the caller passes in `x8`. -/
  | indirect
  deriving Repr, DecidableEq, Inhabited

/-- A copy the caller makes of a by-reference argument (B.4), of the argument's type, so its
size and (at least) its alignment, passing its address: the `index`-th argument. -/
structure ByRefCopy where
  index : Nat
  ty : CType
  deriving Repr, Inhabited

/-- The classification of a call. -/
structure CallLayout where
  ret : RetLoc
  /-- Named arguments, then unnamed ones, in order. -/
  args : List ArgInfo
  /-- NGRN after the last argument: `x0`–`x<ngrn - 1>` are the argument registers that are
  used or skipped (C.10). -/
  ngrn : Nat
  /-- NSRN after the last argument: 0, as milestone 17 has no FP arguments. -/
  nsrn : Nat := 0
  /-- NSAA after the last argument, a multiple of 8: every stack slot lies in
  `[CFA, CFA + stackSize)`. -/
  stackSize : Nat
  /-- The copies of the by-reference arguments, in argument order. -/
  byRefCopies : List ByRefCopy
  /-- The GCC-compatibility rules (`A64GccRule`) the result or an argument type may hit,
  without duplicates. -/
  gccRules : List A64GccRule := []
  deriving Repr, Inhabited

/-- Assignment state: NGRN and NSAA. -/
structure PlaceState where
  ngrn : Nat
  nsaa : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The register an argument at alignment 16 (`a16`) or 8 starts at, NGRN being `ngrn`:
`ngrn` rounded up to even for alignment 16 (C.10). -/
def startReg (ngrn : Nat) (a16 : Bool) : Nat := if a16 then Layout.alignUp ngrn 2 else ngrn

/-- Stage C for one argument of type `t`, marshalled as `m`. -/
def placeArg (st : PlaceState) (t : CType) (m : Marshalled) : ArgInfo × PlaceState :=
  match m with
  | .none => (⟨t, m, .regs []⟩, st)
  | .gp n a16 =>
      let g := startReg st.ngrn a16
      if g + n ≤ 8 then (⟨t, m, .regs (List.range' g n)⟩, { st with ngrn := g + n })
      else
        let off := Layout.alignUp st.nsaa m.stackAlign
        (⟨t, m, .stack off⟩, ⟨8, off + 8 * n⟩)
  | .byRef =>
      if st.ngrn < 8 then (⟨t, m, .ref (.reg st.ngrn)⟩, { st with ngrn := st.ngrn + 1 })
      else (⟨t, m, .ref (.stack st.nsaa)⟩, ⟨8, st.nsaa + 8⟩)

/-- Stage C, left to right. -/
def placeArgs : PlaceState → List (CType × Marshalled) → List ArgInfo × PlaceState
  | st, [] => ([], st)
  | st, (t, m) :: ts =>
      let (a, st') := placeArg st t m
      let (as, st'') := placeArgs st' ts
      (a :: as, st'')

/-- Stage B for every argument, refusing the first unsupported one. -/
def marshalAll : List CType → Except Unsupported (List (CType × Marshalled))
  | [] => .ok []
  | t :: ts =>
      match marshal t, marshalAll ts with
      | .ok m, .ok ms => .ok ((t, m) :: ms)
      | .error e, _ => .error e
      | _, .error e => .error e

/-- Where a result of type `t` is returned. -/
def retLoc (t : CType) : Except Unsupported RetLoc :=
  match marshal t with
  | .ok .none => .ok (.regs [])
  | .ok (.gp n _) => .ok (.regs (List.range n))
  | .ok .byRef => .ok .indirect
  | .error e => .error e

def retLocOf : Option CType → Except Unsupported RetLoc
  | none => .ok .void
  | some t => retLoc t

/-- The by-reference copies of placed arguments, numbered from `i`. -/
def byRefCopiesOf (i : Nat) : List ArgInfo → List ByRefCopy
  | [] => []
  | a :: as =>
      (if a.marshalled = .byRef then [⟨i, a.ty⟩] else []) ++ byRefCopiesOf (i + 1) as

/-- Classify a call to a function of signature `sig`, passing the unnamed arguments `varArgs`
after the named ones, or refuse it. For the callee side of a variadic function, pass no
unnamed arguments: the layout of the named parameters gives `va_start`'s NGRN and NSAA. -/
def classify (sig : Signature) (varArgs : List CType := []) : Except Unsupported CallLayout :=
  match retLocOf sig.ret, marshalAll (sig.params ++ varArgs) with
  | .ok ret, .ok ms =>
      let r := placeArgs ⟨0, 0⟩ ms
      .ok { ret, args := r.1, ngrn := r.2.ngrn, stackSize := r.2.nsaa,
            byRefCopies := byRefCopiesOf 0 r.1,
            gccRules := ((sig.ret.toList ++ sig.params ++ varArgs).flatMap gccRulesOf).eraseDups }
  | .error e, _ => .error e
  | _, .error e => .error e

/-! ## Views of a layout -/

namespace CallLayout

/-- Every general-purpose argument register the call uses, in argument order (by-reference
pointers included). -/
def gpRegs (l : CallLayout) : List Nat := l.args.flatMap ArgInfo.gpRegs

/-- The stack slots `(offset, size)`, in argument order. -/
def stackSlots (l : CallLayout) : List (Nat × Nat) := l.args.filterMap ArgInfo.stackSlot

/-- Whether the result is returned through `x8`. -/
def indirect (l : CallLayout) : Bool := l.ret = .indirect

end CallLayout

end AArch64Asm.Call
