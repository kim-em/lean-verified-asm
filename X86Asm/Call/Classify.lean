/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Call.Types

/-!
# System V argument classification and register assignment

`Call.classify` applies the System V x86-64 psABI parameter-passing rules (section 3.2.3) to a
whole signature and returns a `CallLayout`: the class of every eightbyte of every argument and
of the return value, the registers and stack slots they are passed in, the hidden
struct-return pointer, and the `%al` value of a variadic call.

* **Classification** (`classifyType`). Every member of an aggregate contributes classes to
  the eightbytes it overlaps, merged in member order with the psABI rules; a nested aggregate
  is classified on its own first (`CType.contribs`). Then the post-merger cleanup
  (`cleanup`): more than eight eightbytes, a misaligned scalar, a MEMORY eightbyte, an X87UP
  not preceded by X87, or more than two eightbytes that aren't SSE followed by SSEUPs make the
  whole aggregate MEMORY, and an SSEUP not preceded by SSE or SSEUP becomes SSE. Where the
  psABI is silent (bit-fields, zero-length arrays, zero-width bit-fields, array elements) the
  rules are GCC's, observed by the harness (`docs/CALLS.md`); one of them, for misaligned
  later elements of arrays, contradicts the psABI. These are the `GccRule`s, and
  `CallLayout.gccRules` lists those a signature may hit. Size-0 aggregates have no
  eightbytes and take neither registers nor stack.
* **Assignment** (`placeArgs`). Arguments are assigned left to right. An argument whose
  eightbytes are all INTEGER, SSE, SSEUP or NO_CLASS goes in registers if enough remain for
  *all* of its eightbytes; otherwise the whole argument goes on the stack and the registers
  stay available for later arguments (the psABI's rollback). INTEGER eightbytes take the next
  of `%rdi, %rsi, %rdx, %rcx, %r8, %r9`; SSE eightbytes the next of `%xmm0`–`%xmm7`, with the
  SSEUP eightbytes that follow in the same register; NO_CLASS eightbytes take nothing.
  MEMORY, X87, X87UP and COMPLEX_X87 arguments are passed on the stack.
* **Stack slots** are at offsets from `%rsp` at the `call` instruction (equivalently, from the
  callee's CFA), each aligned to the larger of 8 and the argument's alignment, and each
  occupying the argument's size rounded up to 8.
* **Return values**. MEMORY: the caller passes the address of the result in `%rdi` as a
  hidden first argument and the callee returns it in `%rax`. Otherwise INTEGER eightbytes come
  back in `%rax` then `%rdx`, SSE in `%xmm0` then `%xmm1`, X87 (with its X87UP) in `%st0`, and
  COMPLEX_X87 in `%st0` (real part) and `%st1` (imaginary part).
* **Variadic calls** set `%al` to an upper bound on the number of vector registers used; the
  layout gives the exact number.
-/

@[expose] public section
open VerifiedAsm VerifiedAsm.Call

namespace X86Asm.Call

/-- The psABI classes of an eightbyte. -/
inductive ArgClass where
  | noClass | integer | sse | sseUp | x87 | x87Up | complexX87 | memory
  deriving Repr, DecidableEq, Inhabited, Hashable

namespace ArgClass

def isX87Family : ArgClass → Bool
  | .x87 | .x87Up | .complexX87 => true
  | _ => false

/-- The psABI merge of the classes of two fields sharing an eightbyte. -/
def merge (a b : ArgClass) : ArgClass :=
  if a = b then a
  else if a = .noClass then b
  else if b = .noClass then a
  else if a = .memory || b = .memory then .memory
  else if a = .integer || b = .integer then .integer
  else if a.isX87Family || b.isX87Family then .memory
  else .sse

/-- Whether an eightbyte of this class can be passed in a register. -/
def regPassable : ArgClass → Bool
  | .noClass | .integer | .sse | .sseUp => true
  | _ => false

end ArgClass

/-- A contribution to the classification of an aggregate: bytes `[offset, offset + size)`
(relative to the aggregate) have class `cls`. It comes from a scalar, a bit-field, or an
eightbyte of a nested aggregate; `aligned` is false for a misaligned scalar. -/
structure Leaf where
  offset : Nat
  size : Nat
  cls : ArgClass
  aligned : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The leaves of a scalar at offset `off` within its aggregate and `abs` within the whole
argument. Two-part types are split into their eightbytes. Alignment is judged on the
absolute offset (a packed structure may hold an over-aligned structure of `char`s at an odd
offset, and its `char`s are still aligned). -/
def Scalar.leaves (s : Scalar) (off abs : Nat) : List Leaf :=
  let al := abs % s.align == 0
  match s with
  | .bool | .int _ _ | .ptr => [⟨off, s.size, .integer, al⟩]
  | .int128 _ => [⟨off, 8, .integer, al⟩, ⟨off + 8, 8, .integer, al⟩]
  | .float | .double => [⟨off, s.size, .sse, al⟩]
  | .complexFloat => [⟨off, 4, .sse, al⟩, ⟨off + 4, 4, .sse, al⟩]
  | .complexDouble => [⟨off, 8, .sse, al⟩, ⟨off + 8, 8, .sse, al⟩]
  | .float128 => [⟨off, 8, .sse, al⟩, ⟨off + 8, 8, .sseUp, al⟩]
  | .longDouble => [⟨off, 8, .x87, al⟩, ⟨off + 8, 8, .x87Up, al⟩]
  | .complexLongDouble => [⟨off, 32, .complexX87, al⟩]

/-- The smallest power of two that is at least `n`. -/
def pow2Ceil (n : Nat) : Nat := if n ≤ 1 then 1 else if n ≤ 2 then 2 else if n ≤ 4 then 4 else 8

/-- Whether a bit-field of a union occupying `n` bytes from absolute byte `first` counts as
aligned. The psABI doesn't say; this is GCC's behaviour, measured for every width and offset
within an eightbyte: the bytes must not cross an eightbyte boundary, and must start at a
multiple of `pow2Ceil n` or end at the eightbyte boundary. A bit-field of more than 8 bytes (an
`__int128` one) is aligned when it starts an eightbyte: GCC passes
`union { unsigned __int128 a : 65; }` in two INTEGER registers. Bit-fields of structures are
always aligned. -/
def unionBitfieldAligned (first n : Nat) : Bool :=
  let o := first % 8
  if n > 8 then o == 0 else
  o + n ≤ 8 && (o % pow2Ceil n == 0 || o + n == 8)

/-- The number of eightbytes of an object of `size` bytes. -/
def numEightbytes (size : Nat) : Nat := (size + 7) / 8

/-- Whether a leaf contributes to eightbyte `i`: it overlaps it, or it has size 0 and lies
strictly inside it. (Size-0 leaves come from zero-length arrays and zero-width bit-fields; GCC
classifies them with the eightbyte they fall in unless they are on an eightbyte boundary.) -/
def Leaf.touches (l : Leaf) (i : Nat) : Bool :=
  if l.size = 0 then l.offset % 8 != 0 && l.offset / 8 == i
  else l.offset < 8 * i + 8 && 8 * i < l.offset + l.size

/-- The merged class of eightbyte `i`, merging the leaves touching it in order. -/
def eightbyteClass (ls : List Leaf) (i : Nat) : ArgClass :=
  ls.foldl (fun c l => if l.touches i then c.merge l.cls else c) .noClass

/-- Post-merger cleanup rule (d): SSEUP not preceded by SSE or SSEUP becomes SSE. -/
def fixSseUp : List ArgClass → (prev : ArgClass) → List ArgClass
  | [], _ => []
  | c :: cs, prev =>
      let c' := if c = .sseUp && !(prev = .sse || prev = .sseUp) then .sse else c
      c' :: fixSseUp cs c'

/-- X87UP not preceded by X87 (rule (b)). -/
def orphanX87Up : List ArgClass → (prev : ArgClass) → Bool
  | [], _ => false
  | c :: cs, prev => (c = .x87Up && prev ≠ .x87) || orphanX87Up cs c

/-- The post-merger cleanup of the classes `cs` of an aggregate whose leaves are `ls`:
MEMORY throughout if it spans more than eight eightbytes, has a misaligned scalar, has a
MEMORY eightbyte or an X87UP not preceded by X87, or spans more than two eightbytes without
being SSE followed by SSEUPs; otherwise SSEUPs not preceded by SSE or SSEUP become SSE.

The eightbytes counted are those of the whole argument that the aggregate overlaps. At top
level that is the psABI's "size larger than eight (two) eightbytes"; for a nested aggregate at
an offset that is not a multiple of 8 it can be one more. (This is what GCC does: a 16-byte
element of a zero-length array at offset 4 makes its structure MEMORY.) -/
def cleanup (ls : List Leaf) (cs : List ArgClass) : List ArgClass :=
  let mem := List.replicate cs.length ArgClass.memory
  if cs.length > 8 || ls.any (!·.aligned) then mem
  else if cs.contains .memory || orphanX87Up cs .noClass then mem
  else if cs.length > 2 && !(cs.head? = some .sse && cs.tail.all (· = .sseUp)) then mem
  else fixSseUp cs .noClass

/-- The classes of an aggregate of `size` bytes at absolute offset `abs` whose leaves (at
absolute offsets) are `ls`: one per eightbyte of the *whole argument* that the aggregate
overlaps, after cleanup. A nested aggregate at an offset that is not a multiple of 8 is thus
classified on its parent's eightbyte grid. -/
def classifyAt (size abs : Nat) (ls : List Leaf) : List ArgClass :=
  let base := abs / 8
  let n := numEightbytes (abs % 8 + size)
  cleanup ls ((List.range n).map fun j => eightbyteClass ls (base + j))

/-- The number of eightbytes of the whole argument that an object of `size` bytes at absolute
offset `abs` overlaps. -/
def spanAt (size abs : Nat) : Nat := numEightbytes (abs % 8 + size)

/-- `classifyAt size abs (leaves ())`, except that an object spanning more than eight
eightbytes is MEMORY without computing its leaves: the cutoff comes before the scan, so a
large buffer member costs nothing. -/
def classifyCut (size abs : Nat) (leaves : Unit → List Leaf) : List ArgClass :=
  if spanAt size abs > 8 then List.replicate (spanAt size abs) .memory
  else classifyAt size abs (leaves ())

mutual
/-- The leaves, at absolute offsets, of an object of type `t` at absolute offset `abs`.

* A scalar contributes its leaves.
* A nested aggregate is classified *on its own*, with its post-merger cleanup (as the psABI's
  "each field is classified recursively"), and contributes one leaf per eightbyte it
  overlaps, clipped to its bytes. So a nested aggregate that is MEMORY makes its parent
  MEMORY; merging is not associative, so this differs from merging the nested scalars
  directly.
* An array contributes its elements, each classified as the first one is: the element type
  is classified once, at the array's offset, and repeated at each element's offset. (GCC's
  behaviour, `GccRule.arrayElementAlignment`: it differs from classifying each element in
  place when the classification depends on the position, as for union bit-fields, and for
  later elements that are misaligned, which the psABI makes MEMORY.)
* A zero-length array on an eightbyte boundary contributes nothing. Elsewhere its element type
  is classified at the array's offset, on the argument's eightbyte grid and with its cleanup;
  the array contributes, as a size-0 leaf at its offset (see `Leaf.touches`), MEMORY if that
  is MEMORY (as when the element spans more than two eightbytes from that offset, even if it
  is itself an array), and otherwise the class of the element's first eightbyte, the one the
  array is in (unless NO_CLASS). The leaf is aligned if the offset is a multiple of the
  element's alignment. So for
  `struct E { float f[2]; int i; }`, a `struct E z[0]` at offset 4 contributes SSE only, not
  the INTEGER of `E`'s second eightbyte (GCC's behaviour). -/
def CType.contribs : CType → (abs : Nat) → List Leaf
  | .scalar s, abs => Scalar.leaves s abs abs
  | .array e 0 _, abs =>
      if abs % 8 = 0 then [] else
      let al := abs % e.align == 0
      let cs := classifyCut e.size abs fun _ => CType.contribs e abs
      if cs.contains .memory then [⟨abs, 0, .memory, al⟩] else
      match cs.head? with
      | some c => if c = .noClass then [] else [⟨abs, 0, c, al⟩]
      | none => []
  | .array e n _, abs =>
      let first := CType.contribs e abs
      -- Elements of size 0 are all at the same offset: one copy of their leaves is enough.
      if e.size = 0 then (if n = 0 then [] else first) else
      (List.range n).flatMap fun i => first.map fun l => { l with offset := l.offset + i * e.size }
  | .agg k sz _ ms _, abs =>
      (classifyCut sz abs fun _ => Member.contribsList k sz ms abs).zipIdx.map fun (c, j) =>
        let lo := max abs (8 * (abs / 8 + j))
        let hi := min (abs + sz) (8 * (abs / 8 + j + 1))
        ⟨lo, hi - lo, c, true⟩

/-- The leaves of the members of an aggregate of kind `k` and size `sz` at absolute offset
`abs`. A bit-field is INTEGER on the bytes its bits touch. A zero-width bit-field contributes
nothing in a structure, and an INTEGER leaf on the first byte of a union (GCC's behaviour
where the psABI is silent; GCC before 12 also counted zero-width bit-fields of structures). -/
def Member.contribsList (k : AggKind) (sz : Nat) : List Member → (abs : Nat) → List Leaf
  | [], _ => []
  | .field o t _ _ :: ms, abs => CType.contribs t (abs + o) ++ Member.contribsList k sz ms abs
  | .bitfield _ _ bo w _ _ :: ms, abs =>
      (if w = 0 then
        (match k with
         | .struct => []
         | .union => [⟨abs, min 1 sz, .integer, true⟩])
      else
        let first := abs + bo / 8
        let n := (bo + w + 7) / 8 - bo / 8
        [⟨first, n, .integer,
          match k with | .struct => true | .union => unionBitfieldAligned first n⟩]) ++
      Member.contribsList k sz ms abs
  | .flexible .. :: ms, abs => Member.contribsList k sz ms abs
end

/-- The psABI classification of an object of type `t`, one class per eightbyte. A scalar is
classified on its own (so `_Complex long double` is COMPLEX_X87 rather than an over-sized
aggregate); arrays and aggregates go through the aggregate rules. -/
def classifyType : CType → List ArgClass
  | .scalar .complexLongDouble => List.replicate 4 .complexX87
  | .scalar s => (List.range (numEightbytes s.size)).map (eightbyteClass (Scalar.leaves s 0 0))
  | .agg k sz _ ms _ => classifyCut sz 0 fun _ => Member.contribsList k sz ms 0
  | t => classifyCut t.size 0 fun _ => CType.contribs t 0

/-! ## GCC-compatibility rules -/

/-- Where the layout may depend on more than the psABI: rules of `classifyType` that come from
GCC because the psABI doesn't determine the result (or, for `arrayElementAlignment`,
contradicts it), and constructs that Clang passes differently from GCC (found by comparing
the two as black boxes, `tests/calls-harness.sh clang`). Where they apply, code compiled by
this library and by another compiler may disagree at the call boundary. -/
inductive GccRule where
  /-- The elements of an array are classified as its first element is, so a later element
  that is misaligned (an array of a packed structure whose size isn't a multiple of its
  members' alignment, such as `struct __attribute__((packed)) { int x; char c; } p[2]`, whose
  second `x` is at byte 5) does not make the aggregate MEMORY. This *contradicts* the psABI's
  rule for unaligned fields; Clang passes such aggregates in memory. -/
  | arrayElementAlignment
  /-- A zero-length array (a GNU extension) contributes the classes of its element inside the
  eightbyte it falls strictly inside. -/
  | zeroLengthArray
  /-- A zero-width bit-field is ignored in a structure (GCC 11 and earlier counted it) and
  makes the first eightbyte of a union INTEGER. -/
  | zeroWidthBitfield
  /-- The misalignment rule for the bit-fields of a union (`unionBitfieldAligned`). -/
  | unionBitfield
  /-- An aggregate of size 0 (a GNU extension) takes no register and no stack. -/
  | emptyAggregate
  /-- A nested aggregate at an offset that is not a multiple of its alignment (in a packed
  structure) is classified by its members, at their absolute offsets: a packed structure
  holding an `aligned(8)` structure of `char[8]` at byte 1 is INTEGER, INTEGER. Clang
  passes it in memory, the nested aggregate being an unaligned field. -/
  | misalignedAggregate
  /-- An unnamed bit-field of nonzero width counts as INTEGER on its bytes: `struct { float
  f; int : 1; }` is INTEGER. Clang ignores unnamed bit-fields (SSE). -/
  | unnamedBitfield
  /-- A flexible array member is ignored. Clang (18) passes some structures with one
  differently, for example `struct { int i; double d[]; }` (GCC: `%rdi`). -/
  | flexibleArrayMember
  /-- A union with a member whose alignment comes from an `aligned` attribute, an `aligned`
  typedef or the member's own `_Alignas` (higher than that of its scalars): GCC passes all the union's bytes, while Clang (18) passes only those
  of that member, losing the others' bytes; for `union { struct __attribute__((aligned(16)))
  { float f; } a; float p[3]; }` Clang returns only `p[0]` of the first eightbyte. -/
  | unionOverAlignedMember
  /-- A union with a member that has padding (a byte inside the member holding none of its
  data, at any depth) where another member has data. GCC passes all the union's bytes; Clang
  passes, in an SSE eightbyte, only the bytes of one member's data, losing the others': for
  `union { struct { float f; double d; } a; float p[4]; }` Clang (15) passes and returns
  only `p[0]` in `%xmm0`, not `p[1]`, which lies in the padding of `a`. Reported only when
  such a byte is in an SSE eightbyte of an argument or return value passed in registers
  (`unionPaddingInSse`). -/
  | unionPaddingOverlap
  /-- An `__int128` argument passed on the stack while one INTEGER register is left, or in a
  slot that needed padding to be 16-aligned. In the first case GCC still gives later INTEGER
  arguments that register (as the psABI says), Clang doesn't, for
  `f(5 × long, __int128, long)` passing the last `long` on the stack instead of in `%r9`
  (Clang 15 even passes the low half of the `__int128` in `%r9`). In the second, Clang 15
  aligns the slot to 8 only: `f(6 × long, int, __int128)` has the `__int128` at 16 for GCC,
  8 for Clang 15. Otherwise, as in `f(6 × long, __int128, long)`, the two agree. -/
  | int128OnStack
  /-- An aggregate containing a `_Float128`. Clang merges its SSEUP with the classes of
  other members differently: for a packed `union { __float128 q; struct { float f; double d;
  } s[1]; }`, SSE, SSE for GCC (two registers), one register for Clang 18. (Clang 15 also
  differs on plain `struct { __float128 q; }`.) -/
  | float128InAggregate
  /-- An unnamed `_Float128` argument passed in an SSE register (the psABI's SSE, SSEUP
  classes, which GCC follows). Clang 15's `va_arg(ap, __float128)` reads it from the
  overflow area instead, so a Clang-compiled variadic callee gets the wrong value: for
  `f(int, ...)` called with `(1, 7, (void *)p, q)`, GCC's `va_arg` returns `q` and Clang's
  doesn't. Clang's own calls still pass it in `%xmm`. -/
  | float128VarArg
  /-- A `_Float128` argument passed in an SSE register before an argument whose register-fit
  decision depends on it. Clang 15 doesn't count the `_Float128`'s register when deciding
  whether a later aggregate fits in the remaining SSE registers: for `f(__float128, 6 ×
  double, struct { double a, b; }, double)` GCC passes the struct on the stack and the last
  `double` in `%xmm7`, while Clang 15 splits them differently, so mixed-compiler calls read
  the wrong values. -/
  | float128SseCount
  deriving Repr, DecidableEq, Inhabited, Hashable

mutual
/-- The largest alignment that the classification of a `t` at some offset can depend on: the
alignment of its scalars and nested aggregates, or 8 for a union bit-field (judged within an
eightbyte). -/
def CType.posAlign : CType → Nat
  | .scalar s => s.align
  | .array e _ _ => CType.posAlign e
  | .agg k _ al ms _ => max al (Member.posAlignList k ms)

def Member.posAlignList (k : AggKind) : List Member → Nat
  | [] => 1
  | .field _ t _ _ :: ms => max (CType.posAlign t) (Member.posAlignList k ms)
  | .bitfield _ _ _ w _ _ :: ms =>
      max (if k = .union && w > 0 then 8 else 1) (Member.posAlignList k ms)
  | .flexible .. :: ms => Member.posAlignList k ms
end

mutual
/-- Whether `t` is or contains an aggregate whose alignment is above `posAlign` of its members
(from an `aligned` attribute, or the units of named bit-fields of a structure), an array whose
`elemAlign` is above its elements', or a member, at any depth, whose declared (typedef)
alignment or own `_Alignas` is above its type's `posAlign` (`Member.field`'s and
`Member.flexible`'s `align` and `alignAs`). -/
def CType.hasOverAligned : CType → Bool
  | .scalar _ => false
  | .array e _ ea => ea > CType.posAlign e || CType.hasOverAligned e
  | .agg k _ al ms _ => al > Member.posAlignList k ms || Member.anyOverAligned ms

def Member.anyOverAligned : List Member → Bool
  | [] => false
  | .field _ t a aa :: ms =>
      max a aa > CType.posAlign t || CType.hasOverAligned t || Member.anyOverAligned ms
  | .flexible _ e a aa :: ms =>
      max a aa > CType.posAlign e || CType.hasOverAligned e || Member.anyOverAligned ms
  | .bitfield .. :: ms => Member.anyOverAligned ms
end

/-- The bytes of a scalar that hold its value, as a bit mask (bit `i` for byte `i`): all of
them, except the 6 bytes of padding after the 10-byte value of `long double` and of each part
of `_Complex long double`. -/
def Scalar.dataMask : Scalar → Nat
  | .longDouble => 0x3ff
  | .complexLongDouble => 0x3ff ||| (0x3ff <<< 16)
  | s => (1 <<< s.size) - 1

mutual
/-- The bytes of a `t` that hold named data, as a bit mask (bit `i` for byte `i`): the value
bytes of its scalars and the bytes of its named bit-fields. Padding, unnamed bit-fields,
zero-length arrays and flexible array members hold none. -/
def CType.dataMask : CType → Nat
  | .scalar s => Scalar.dataMask s
  | .array e n _ =>
      if n = 0 || e.size = 0 then 0 else
      let m := CType.dataMask e
      (List.range n).foldl (fun acc i => acc ||| (m <<< (i * e.size))) 0
  | .agg _ _ _ ms _ => Member.dataMaskList ms

def Member.dataMaskList : List Member → Nat
  | [] => 0
  | .field o t _ _ :: ms => (CType.dataMask t <<< o) ||| Member.dataMaskList ms
  | .bitfield _ _ bo w named _ :: ms =>
      (if named && w > 0 then ((1 <<< ((bo + w + 7) / 8 - bo / 8)) - 1) <<< (bo / 8) else 0) |||
        Member.dataMaskList ms
  | .flexible .. :: ms => Member.dataMaskList ms
end

/-- The bytes (as a mask, relative to the union) where some member of a union with members
`ms` has padding (a byte inside the member that holds none of its data) and another member has
data. -/
def Member.paddingOverlap (ms : List Member) : Nat :=
  let all := Member.dataMaskList ms
  ms.foldl (fun acc m => match m with
    | .field o t _ _ =>
        let ext := ((1 <<< t.size) - 1) <<< o
        let pad := ext ^^^ (ext &&& (CType.dataMask t <<< o))
        acc ||| (pad &&& all)
    | _ => acc) 0

mutual
/-- The bytes of an argument (as a mask, bit `i` for byte `i` of the argument) where a union of
at most 16 bytes inside `t`, at any depth, has padding of one member under data of another, `t`
being at offset `abs` of the argument. A union of more than 16 bytes makes its argument MEMORY,
which both compilers copy whole (and its masks could be large). -/
def CType.paddingOverlapMask : CType → (abs : Nat) → Nat
  | .scalar _, _ => 0
  | .array _ 0 _, _ => 0
  | .array e n _, abs =>
      if e.size = 0 then 0 else
      (List.range n).foldl (fun acc i => acc ||| CType.paddingOverlapMask e (abs + i * e.size)) 0
  | .agg k sz _ ms _, abs =>
      (if k = .union && sz ≤ 16 then Member.paddingOverlap ms <<< abs else 0) |||
        Member.paddingOverlapMaskList ms abs

def Member.paddingOverlapMaskList : List Member → (abs : Nat) → Nat
  | [], _ => 0
  | .field o t _ _ :: ms, abs => CType.paddingOverlapMask t (abs + o) ||| Member.paddingOverlapMaskList ms abs
  | _ :: ms, abs => Member.paddingOverlapMaskList ms abs
end

/-- Whether a union inside an argument of type `t` with classes `cs`, passed or returned in
registers, has padding of one member under data of another in an SSE eightbyte. Clang drops
those bytes there; INTEGER eightbytes it passes whole, and in memory both compilers copy the
whole object. -/
def unionPaddingInSse (t : CType) (cs : List ArgClass) : Bool :=
  if t.size > 16 then false else
  let sse := (cs.zipIdx.filter fun (c, _) => c = .sse || c = .sseUp).foldl
    (fun acc (_, i) => acc ||| (0xff <<< (8 * i))) 0
  sse != 0 && CType.paddingOverlapMask t 0 &&& sse != 0

mutual
/-- The GCC-compatibility rules that may apply to the classification of a `t` at absolute
offset `abs`, as part of an aggregate (`CType.argGccRules` is for a whole argument), `al` being
the alignment `t` is declared with there (`Member.field`'s `align`: an `aligned` typedef's, not
reduced by packing). This over-approximates: a rule is reported when its construct is present,
even if the result would be the same under the psABI's reading. -/
def CType.gccRules : CType → (abs al : Nat) → List GccRule
  | .scalar .float128, _, _ => [.float128InAggregate]
  | .scalar _, _, _ => []
  | .array e 0 _, abs, _ => .zeroLengthArray :: CType.gccRules e abs e.align
  | .array e n _, abs, _ =>
      (if n ≥ 2 && e.size % CType.posAlign e != 0 then [.arrayElementAlignment] else []) ++
        CType.gccRules e abs e.align
  | .agg k sz _ ms _, abs, al =>
      (if sz = 0 then [.emptyAggregate] else []) ++
        (if abs % al != 0 then [.misalignedAggregate] else []) ++
        Member.gccRulesList k ms abs

def Member.gccRulesList (k : AggKind) : List Member → (abs : Nat) → List GccRule
  | [], _ => []
  | .field o t a aa :: ms, abs =>
      -- the member itself is over-aligned when its declared (typedef) alignment or its own
      -- `_Alignas` is above its scalars', and so is any aggregate inside it
      (if k = .union && (max a aa > CType.posAlign t || CType.hasOverAligned t) then [.unionOverAlignedMember]
        else []) ++
        CType.gccRules t (abs + o) a ++ Member.gccRulesList k ms abs
  | .bitfield _ _ _ w named _ :: ms, abs =>
      (if w = 0 then [.zeroWidthBitfield] else
        (if named then [] else [.unnamedBitfield]) ++ (if k = .union then [.unionBitfield] else [])) ++
        Member.gccRulesList k ms abs
  | .flexible _ e a _ :: ms, abs =>
      .flexibleArrayMember :: CType.gccRules e abs a ++ Member.gccRulesList k ms abs
end

/-! ## Locations -/

/-- The general-purpose registers that carry arguments and return values. -/
inductive Gpr where
  | rdi | rsi | rdx | rcx | r8 | r9 | rax
  deriving Repr, DecidableEq, Inhabited, Hashable

/-- The `i`-th INTEGER argument register: `%rdi, %rsi, %rdx, %rcx, %r8, %r9`. -/
def intArgReg : Nat → Gpr
  | 0 => .rdi | 1 => .rsi | 2 => .rdx | 3 => .rcx | 4 => .r8 | _ => .r9

def Gpr.name : Gpr → String
  | .rdi => "rdi" | .rsi => "rsi" | .rdx => "rdx" | .rcx => "rcx" | .r8 => "r8" | .r9 => "r9"
  | .rax => "rax"

/-- A register holding (part of) a value: `xmm i` is `%xmmi` and `st i` is `%st(i)`. -/
inductive Loc where
  | gpr (r : Gpr)
  | xmm (i : Nat)
  | st (i : Nat)
  deriving Repr, DecidableEq, Inhabited, Hashable

/-- Bytes `[offset, offset + size)` of a value are in the low bytes of register `loc`. For an
x87 register the bytes are the 10-byte extended-precision value. -/
structure Piece where
  loc : Loc
  offset : Nat
  size : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The length of the run of SSEUP classes at the start of the list. -/
def sseUpRun : List ArgClass → Nat
  | .sseUp :: cs => sseUpRun cs + 1
  | _ => 0

/-- The INTEGER and SSE eightbytes of a class list. -/
def numInt : List ArgClass → Nat
  | [] => 0
  | .integer :: cs => numInt cs + 1
  | _ :: cs => numInt cs

def numSse : List ArgClass → Nat
  | [] => 0
  | .sse :: cs => numSse cs + 1
  | _ :: cs => numSse cs

/-- The register pieces of an argument of `size` bytes with classes `cs` (from eightbyte `eb`
on), taking INTEGER registers from index `gp` and SSE registers from index `sse`. -/
def argPieces (size : Nat) : List ArgClass → (eb gp sse : Nat) → List Piece
  | [], _, _, _ => []
  | .integer :: cs, eb, gp, sse =>
      ⟨.gpr (intArgReg gp), 8 * eb, min 8 (size - 8 * eb)⟩ :: argPieces size cs (eb + 1) (gp + 1) sse
  | .sse :: cs, eb, gp, sse =>
      ⟨.xmm sse, 8 * eb, min (8 * (sseUpRun cs + 1)) (size - 8 * eb)⟩ ::
        argPieces size cs (eb + 1) gp (sse + 1)
  | _ :: cs, eb, gp, sse => argPieces size cs (eb + 1) gp sse

/-- Return-value registers for the `i`-th INTEGER and SSE eightbyte. -/
def intRetReg : Nat → Gpr
  | 0 => .rax | _ => .rdx

/-- The register pieces of a return value that is not MEMORY. -/
def retPieces (size : Nat) : List ArgClass → (eb gp sse : Nat) → List Piece
  | [], _, _, _ => []
  | .integer :: cs, eb, gp, sse =>
      ⟨.gpr (intRetReg gp), 8 * eb, min 8 (size - 8 * eb)⟩ :: retPieces size cs (eb + 1) (gp + 1) sse
  | .sse :: cs, eb, gp, sse =>
      ⟨.xmm sse, 8 * eb, min (8 * (sseUpRun cs + 1)) (size - 8 * eb)⟩ ::
        retPieces size cs (eb + 1) gp (sse + 1)
  | .x87 :: cs, eb, gp, sse => ⟨.st 0, 8 * eb, min 10 (size - 8 * eb)⟩ :: retPieces size cs (eb + 1) gp sse
  | _ :: cs, eb, gp, sse => retPieces size cs (eb + 1) gp sse

/-! ## Signatures and layouts -/

/-- Where an argument is passed. `stack off`: at `off(%rsp)` when the `call` executes, which is
`CFA + off` in the callee. `regs []` is a size-0 argument, passed nowhere. -/
inductive ArgLoc where
  | regs (pieces : List Piece)
  | stack (offset : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Where the return value is. `memory`: in caller-provided memory whose address the caller
passes in `%rdi` (the hidden first argument) and the callee returns in `%rax`. -/
inductive RetLoc where
  | void
  | regs (pieces : List Piece)
  | memory
  deriving Repr, DecidableEq, Inhabited

structure ArgInfo where
  ty : CType
  classes : List ArgClass
  loc : ArgLoc
  deriving Repr, Inhabited

/-- The classification of a call. -/
structure CallLayout where
  /-- The return value's classes (empty for `void`). -/
  retClasses : List ArgClass
  ret : RetLoc
  /-- Named arguments, then unnamed ones, in order. -/
  args : List ArgInfo
  /-- INTEGER argument registers used, including the hidden return pointer: they are the first
  `gpUsed` of `%rdi, %rsi, %rdx, %rcx, %r8, %r9`. -/
  gpUsed : Nat
  /-- SSE argument registers used: `%xmm0` to `%xmm(sseUsed - 1)`. -/
  sseUsed : Nat
  /-- Bytes of stack arguments (a multiple of 8): every stack slot lies in
  `[CFA, CFA + stackSize)`. -/
  stackSize : Nat
  /-- The alignment `%rsp` must have at the `call`: 16, or more for over-aligned stack
  arguments. -/
  stackAlign : Nat
  /-- For a variadic function, the value the caller puts in `%al`: the number of vector
  registers used, an upper bound in `[0, 8]` as the psABI requires. -/
  al : Option Nat
  /-- The GCC-compatibility rules (`GccRule`) the return type or an argument type may hit,
  without duplicates. Empty means the layout follows from the psABI alone. -/
  gccRules : List GccRule := []
  deriving Repr, Inhabited

/-- Assignment state: argument registers used, stack bytes used, largest stack alignment. -/
structure PlaceState where
  gp : Nat
  sse : Nat
  stack : Nat
  stackAlign : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The stack alignment of an argument: 8, or the type's alignment if larger (rounded up to a
multiple of 8, which a power of two above 8 already is). -/
def slotAlign (t : CType) : Nat := 8 * max 1 ((t.align + 7) / 8)

/-- Whether an argument with these classes goes in registers, given the registers used. -/
def fitsInRegs (cs : List ArgClass) (st : PlaceState) : Bool :=
  cs.all ArgClass.regPassable && st.gp + numInt cs ≤ 6 && st.sse + numSse cs ≤ 8

/-- Place one argument. -/
def placeArg (st : PlaceState) (t : CType) : ArgInfo × PlaceState :=
  let cs := classifyType t
  if fitsInRegs cs st then
    (⟨t, cs, .regs (argPieces t.size cs 0 st.gp st.sse)⟩,
      { st with gp := st.gp + numInt cs, sse := st.sse + numSse cs })
  else
    let off := Layout.alignUp st.stack (slotAlign t)
    (⟨t, cs, .stack off⟩,
      { st with stack := off + Layout.alignUp t.size 8, stackAlign := max st.stackAlign (slotAlign t) })

/-- Place arguments left to right. -/
def placeArgs : PlaceState → List CType → List ArgInfo × PlaceState
  | st, [] => ([], st)
  | st, t :: ts =>
      let (a, st') := placeArg st t
      let (as, st'') := placeArgs st' ts
      (a :: as, st'')

/-- The GCC-compatibility rules of an argument or return type: those of its parts if it is an
aggregate (a scalar on its own hits none). -/
def CType.argGccRules : CType → List GccRule
  | .scalar _ => []
  | t => CType.gccRules t 0 t.align

/-- Whether an `__int128` argument among `as` goes on the stack while one INTEGER register is
left, or at an offset past the end `se` of the stack arguments before it (after padding), `gp`
registers being taken before the first of `as` (`GccRule.int128OnStack`). -/
def int128Differs : (gp se : Nat) → List ArgInfo → Bool
  | _, _, [] => false
  | gp, se, a :: as =>
      match a.ty, a.loc with
      | .scalar (.int128 _), .stack off =>
          gp == 5 || off != se || int128Differs gp (off + Layout.alignUp a.ty.size 8) as
      | _, .regs _ => int128Differs (gp + numInt a.classes) se as
      | _, .stack off => int128Differs gp (off + Layout.alignUp a.ty.size 8) as

/-- Whether the register-fit decision of some argument in `as` that needs two or more
registers changes when the SSE registers taken by earlier `_Float128` arguments passed in
registers aren't counted. Arguments needing a single register (scalars, including
`_Float128`, and one-eightbyte aggregates) are placed alike by both compilers: probes of
`f(__float128, 7 × double, T, double)` agree for `T = double`, `struct { double }` and
`__float128`, and differ for `struct { double, double }`, `struct { long; double }`,
`struct { float × 4 }` and `_Complex double` (with 6 doubles where `T` needs two SSE
registers), `st` being the
state before the first of `as` and `q` the number of such registers so far
(`GccRule.float128SseCount`). -/
def float128FitDiffers : PlaceState → (q : Nat) → List ArgInfo → Bool
  | _, _, [] => false
  | st, q, a :: as =>
      (2 ≤ numInt a.classes + numSse a.classes &&
        fitsInRegs a.classes st != fitsInRegs a.classes { st with sse := st.sse - q }) ||
        match a.loc with
        | .regs _ =>
            let q' := match a.ty with | .scalar .float128 => q + numSse a.classes | _ => q
            float128FitDiffers
              { st with gp := st.gp + numInt a.classes, sse := st.sse + numSse a.classes } q' as
        | .stack _ => float128FitDiffers st q as

/-- The return location for the classes of a non-`void` return type of `size` bytes. -/
def retLoc (size : Nat) (cs : List ArgClass) : RetLoc :=
  if cs.contains .memory then .memory
  else if cs.head? = some .complexX87 then .regs [⟨.st 0, 0, 10⟩, ⟨.st 1, 16, 10⟩]
  else .regs (retPieces size cs 0 0 0)

def retClassesOf : Option CType → List ArgClass
  | none => []
  | some t => classifyType t

def retLocOf : Option CType → RetLoc
  | none => .void
  | some t => retLoc t.size (classifyType t)

/-- The assignment state before the first argument: `%rdi` is taken by a hidden return
pointer. -/
def initState (ret : RetLoc) : PlaceState := ⟨if ret = .memory then 1 else 0, 0, 0, 16⟩

/-- Classify a call to a function of signature `sig`, passing the extra (unnamed) arguments
`varArgs` after the named ones. For the callee side of a variadic function, pass no extra
arguments: the layout of the named parameters determines `va_start`'s state. -/
def classify (sig : Signature) (varArgs : List CType := []) : CallLayout :=
  let retClasses := retClassesOf sig.ret
  let ret := retLocOf sig.ret
  let r := placeArgs (initState ret) (sig.params ++ varArgs)
  { retClasses, ret, args := r.1, gpUsed := r.2.gp, sseUsed := r.2.sse, stackSize := r.2.stack,
    stackAlign := r.2.stackAlign, al := if sig.variadic then some r.2.sse else none,
    gccRules := ((sig.ret.toList ++ sig.params ++ varArgs).flatMap CType.argGccRules ++
      (if int128Differs (initState ret).gp 0 r.1 then [GccRule.int128OnStack] else []) ++
      (if float128FitDiffers (initState ret) 0 r.1 then [GccRule.float128SseCount] else []) ++
      (if (r.1.drop sig.params.length).any (fun a => match a.ty, a.loc with
            | .scalar .float128, .regs _ => true
            | _, _ => false)
        then [GccRule.float128VarArg] else []) ++
      (if (match sig.ret, ret with
            | some t, .regs _ => unionPaddingInSse t retClasses
            | _, _ => false) ||
          r.1.any (fun a => match a.loc with
            | .regs _ => unionPaddingInSse a.ty a.classes
            | _ => false)
        then [GccRule.unionPaddingOverlap] else [])).eraseDups }

/-! ## Views of a layout -/

namespace CallLayout

/-- Whether the layout depends on a GCC-compatibility rule (`gccRules`): a compiler that
follows only the psABI, or Clang, may disagree. A consumer that must interoperate with such
compilers can warn about or reject these signatures. -/
def gccOnly (l : CallLayout) : Bool := !l.gccRules.isEmpty

/-- Whether the return value is in memory (so `%rdi` carries the hidden pointer). -/
def sret (l : CallLayout) : Bool := l.ret = .memory

def gprOf (p : Piece) : Option Gpr := match p.loc with | .gpr r => some r | _ => none
def xmmOf (p : Piece) : Option Nat := match p.loc with | .xmm i => some i | _ => none

def argPiecesOf (a : ArgInfo) : List Piece := match a.loc with
  | .regs ps => ps
  | .stack _ => []

/-- Every INTEGER argument register the call uses, in order: the hidden return pointer's
`%rdi` first, then the arguments'. -/
def gpRegs (l : CallLayout) : List Gpr :=
  (if l.sret then [Gpr.rdi] else []) ++ l.args.flatMap fun a => (argPiecesOf a).filterMap gprOf

/-- Every SSE argument register the call uses, by number. -/
def xmmRegs (l : CallLayout) : List Nat := l.args.flatMap fun a => (argPiecesOf a).filterMap xmmOf

/-- The stack slot `(offset, size)` of an argument, if it is on the stack. -/
def slotOf (a : ArgInfo) : List (Nat × Nat) := match a.loc with
  | .stack off => [(off, a.ty.size)]
  | .regs _ => []

/-- The stack slots `(offset, size)` of the stack arguments, in argument order. -/
def stackSlots (l : CallLayout) : List (Nat × Nat) := l.args.flatMap slotOf

end CallLayout

end X86Asm.Call
