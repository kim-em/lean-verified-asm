/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Call.Varargs
import AArch64Asm.Interface
import AArch64Asm.Frame.Function

/-!
# AArch64 calls and varargs harness: generator

`a64-calls-harness [--mutate M] DIR SEED COUNT` writes to `DIR` the C sources (`calls*.c`,
`main.c`), the generated functions (`gen.s`), and, for `check_cfi.py`, the functions' names
(`gen.names`) and the writable ranges of their calls (`gen.cfi`); the driver
`tests/aarch64/calls-harness.sh` compiles them with GCC, links them with `tests/aarch64/calls/`,
runs them (under `${LXA_EXEC:-}`) and checks every unwind row (milestone 17, step 17.9).

**The types** are random `.aapcs64` layouts (`VerifiedAsm.Call.Layout`) of structures and unions
with integers, pointers, `_Bool`, `__int128`, bit-fields (of every unit, `__int128` and an
over-aligned `long` typedef included; named, unnamed and zero-width), zero-length arrays,
flexible array members, empty structures, `packed`, whole-aggregate and member alignment, and
`float` and `double` members; and the scalars. Every layout is asserted against GCC (`sizeof`,
`_Alignof`, `offsetof`, the bits of each named bit-field).

**The oracle.** Every generated composite with a floating-point member, at any depth (counted
from the type, not by the HFA detector), is a candidate. The C runtime (`a64_oracle`,
`tests/aarch64/calls/harness.c`) finds by replay which location a GCC callee `void f(T, long)`
consumes it from, and requires exactly one, and the classifier's prediction there: a refusal
exactly where GCC consumes FP lanes. For a candidate with no value byte (size 0, or all
padding) the sentinel alone decides, by how far GCC advances the GP cursor. Only the accepted
candidates go into signatures, where they run in every direction (the fixed ones in fixed
signatures, `cand<j>` and `cand<j>v`); the refusals are reported with GCC's location. The
classification is the public `classify` of the real signature and unnamed suffix (but under a
mutation that changes it).

**The directions,** for every signature (random ones, the boundary ones and the acceptance ones):
* **A**: GCC calls `gen_a<k>`, a `Frame.function` (from `FrameConfig.ofSignature`) whose body
  stores each argument from its predicted location (register, stack slot through the CFA, or a
  by-reference pointer's copy) to a buffer the C side checks, and builds the result (through
  `x8`, kept in `x19` across the helper call of a non-leaf); **R**, the prediction-only variant:
  GCC calls the recording stub `a64_rec`.
* **B**: `gen_b<k>`, a `Frame.function` with an outgoing area, a slot for each by-reference copy
  and one for the `x8` buffer, calls a GCC function through `a64_bstub` (which records the
  registers and stack area before any C runs). The GCC function checks every parameter, named
  ones directly and unnamed ones by `va_arg`, and, for each by-reference one, that the incoming
  pointer is not the original's address but its copy slot in `gen_b<k>`'s frame, holding the
  value; the original is checked unchanged afterwards.
* **C**: GCC calls `gen_c<k>`, a variadic `Frame.function` from `FrameConfig.ofSignature`, which
  runs `Varargs.start` (`Frame.vaStart`) twice and passes both lists to GCC code that reads every
  unnamed argument from each, and from a `va_copy` of the second; results go through `x8` (kept
  in `x19`), or through a slot for registers.

Narrow values have exactly their unspecified bits poisoned in B and in the oracle: the bytes of a
register or stack slot past the value's size (for `_Bool`, bits 8-63).

`--mutate M` predicts deliberately wrong (`Mutation`), for the harness's self-test.
-/

open VerifiedAsm VerifiedAsm.Call VerifiedAsm.Frame AArch64Asm AArch64Asm.Call AArch64Asm.Frame Kraken.AArch64

namespace A64CallsHarness

/-! ## Mutations -/

/-- A deliberately wrong prediction, to check that the harness catches it in every direction it
affects. -/
inductive Mutation where
  | none
  /-- `x6` and `x7` swapped. -/
  | swap67
  /-- Every stack slot (and the stack size) 8 bytes higher. -/
  | stackMove
  /-- No rounding of NGRN up to even for 16-aligned arguments (C.10). -/
  | noPair
  /-- `Varargs.start`'s `__gr_offs` 8 too large. -/
  | grOffs
  /-- The indirect result's pointer in `x0`, the arguments from `x1`. -/
  | x8ToX0
  /-- The natural alignment taken to be the alignment. -/
  | naturalAlign
  /-- An empty composite given a doubleword (a register or a stack slot). -/
  | emptySlot
  /-- The HFA detector dropping every size-0 member before counting. -/
  | hfaDropZero
  /-- The HFA detector counting zero-width bit-fields and empty members as components. -/
  | hfaCountZero
  /-- An aligned but unpadded HFA treated as not one. -/
  | hfaUnpadded
  /-- A by-reference argument passed as the original's address, with no copy. -/
  | noCopy
  /-- Every call from a generated function made with `sp` 8 bytes lower (not 16-aligned). -/
  | spSkew
  /-- The indirect result's pointer in `x7`, the arguments where they are. -/
  | resX7
  /-- `x7`'s word of the GP save area overwritten after the prologue saved it. -/
  | saveX7
  /-- The detector refusing every float composite of nonzero size with no value byte. -/
  | refusePadding
  /-- A union with a zero-width bit-field (not an HFA) predicted one doubleword too large. -/
  | zwUnionSkew
  deriving DecidableEq, Inhabited

def Mutation.ofString : String → Option Mutation
  | "swap67" => some .swap67 | "stackMove" => some .stackMove | "noPair" => some .noPair
  | "grOffs" => some .grOffs | "x8ToX0" => some .x8ToX0 | "naturalAlign" => some .naturalAlign
  | "emptySlot" => some .emptySlot | "hfaDropZero" => some .hfaDropZero
  | "hfaCountZero" => some .hfaCountZero | "hfaUnpadded" => some .hfaUnpadded
  | "noCopy" => some .noCopy | "spSkew" => some .spSkew | "resX7" => some .resX7
  | "saveX7" => some .saveX7 | "refusePadding" => some .refusePadding
  | "zwUnionSkew" => some .zwUnionSkew
  | _ => none

/-- Whether the mutation changes the classification (`classifyM`), rather than the code or the
checks built from it. -/
def Mutation.changesLayout : Mutation → Bool
  | .none | .grOffs | .noCopy | .spSkew | .saveX7 => false
  | _ => true

/-! ## Random numbers (xorshift64*) -/

structure GenState where
  rng : UInt64
  nextId : Nat := 0
  defs : Array String := #[]
  layoutChecks : Array String := #[]
  /-- The oracle's candidates (the C type's id and type). -/
  candidates : Array (String × CType) := #[]

abbrev GenM := StateM GenState

def next : GenM UInt64 := modifyGet fun s =>
  let x : UInt64 := s.rng
  let x := x ^^^ (x >>> 12)
  let x := x ^^^ (x <<< 25)
  let x := x ^^^ (x >>> 27)
  (x * (2685821657736338717 : UInt64), { s with rng := x })

def rand (n : Nat) : GenM Nat := do
  if n = 0 then return 0
  return ((← next).toNat >>> 11) % n

def chance (p : Nat) : GenM Bool := return (← rand 100) < p

def pick {α} [Inhabited α] (xs : List (Nat × α)) : GenM α := do
  let total := xs.foldl (· + ·.1) 0
  let mut r ← rand total
  for (w, x) in xs do
    if r < w then return x
    r := r - w
  return default

def freshId : GenM Nat := modifyGet fun s => (s.nextId, { s with nextId := s.nextId + 1 })

/-! ## Facts about types, from the types alone -/

/-- `m` with `n` or-ed in at `off`. -/
def orAt (m : Array Nat) (off : Nat) (n : Array Nat) : Array Nat := Id.run do
  let mut m := m
  for i in [0:n.size] do
    if off + i < m.size then m := m.modify (off + i) (· ||| n[i]!)
  return m

/-- The bytes of a `size`-byte object covered by bits `[bo, bo + w)`, as byte masks. -/
def bitMask (size bo w : Nat) : Array Nat := Id.run do
  let mut m := Array.replicate size 0
  for b in [bo:bo + w] do
    if b / 8 < size then m := m.modify (b / 8) (· ||| (1 <<< (b % 8)))
  return m

mutual
/-- The meaningful bits of each byte of an object. -/
def maskOf : CType → Array Nat
  | .scalar s => Array.replicate s.size 255
  | .array e n _ => Id.run do
      let me := maskOf e
      let mut m := #[]
      for _ in [0:n] do m := m ++ me
      return m
  | .agg _ sz _ ms _ => membersMask sz ms
def membersMask (sz : Nat) : List Member → Array Nat
  | [] => Array.replicate sz 0
  | .field off t _ _ :: ms => orAt (membersMask sz ms) off (maskOf t)
  | .bitfield _ _ bo w named _ :: ms =>
      if named then orAt (membersMask sz ms) 0 (bitMask sz bo w) else membersMask sz ms
  | .flexible .. :: ms => membersMask sz ms
end

mutual
/-- The byte offsets of the `_Bool` leaves (each must hold 0 or 1). -/
def boolOffs : CType → List Nat
  | .scalar .bool => [0]
  | .scalar _ => []
  | .array e n _ => (List.range n).flatMap fun i => (boolOffs e).map (· + i * e.size)
  | .agg _ _ _ ms _ => memberBools ms
def memberBools : List Member → List Nat
  | [] => []
  | .field off t _ _ :: ms => (boolOffs t).map (· + off) ++ memberBools ms
  | _ :: ms => memberBools ms
end

mutual
/-- A `float` or `double` anywhere in the type: a member, an element of an array of any length,
or a flexible array member's element. This decides the oracle's candidates, independently of the
HFA detector. -/
def hasFloat : CType → Bool
  | .scalar s => s == .float || s == .double
  | .array e _ _ => hasFloat e
  | .agg _ _ _ ms _ => membersFloat ms
def membersFloat : List Member → Bool
  | [] => false
  | .field _ t _ _ :: ms => hasFloat t || membersFloat ms
  | .flexible _ e _ _ :: ms => hasFloat e || membersFloat ms
  | .bitfield .. :: ms => membersFloat ms
end

mutual
/-- The type with `float` and `double` replaced by integers of the same size and alignment. -/
def intify : CType → CType
  | .scalar .float => .scalar (.int .b4 true)
  | .scalar .double => .scalar (.int .b8 true)
  | .scalar s => .scalar s
  | .array e n a => .array (intify e) n a
  | .agg k sz a ms n => .agg k sz a (intifyMembers ms) n
def intifyMembers : List Member → List Member
  | [] => []
  | .field o t a aa :: ms => .field o (intify t) a aa :: intifyMembers ms
  | .flexible o e a aa :: ms => .flexible o (intify e) a aa :: intifyMembers ms
  | m :: ms => m :: intifyMembers ms
end

mutual
/-- Mutation `hfaDropZero`'s view: every size-0 member dropped. -/
def dropZero : CType → CType
  | .array e n a => .array (dropZero e) n a
  | .agg k sz a ms n => .agg k sz a (dropZeroMembers ms) n
  | t => t
def dropZeroMembers : List Member → List Member
  | [] => []
  | .field o t a aa :: ms =>
      if t.size = 0 then dropZeroMembers ms else .field o (dropZero t) a aa :: dropZeroMembers ms
  | .flexible .. :: ms => dropZeroMembers ms
  | m@(.bitfield _ _ _ w _ _) :: ms => if w = 0 then dropZeroMembers ms else m :: dropZeroMembers ms
end

mutual
/-- Mutation `hfaCountZero`'s view: zero-width bit-fields and empty members as (integer)
components. -/
def countZero : CType → CType
  | .array e n a => .array (countZero e) n a
  | .agg k sz a ms n => .agg k sz a (countZeroMembers ms) n
  | t => t
def countZeroMembers : List Member → List Member
  | [] => []
  | .field o t a aa :: ms =>
      (if t.size = 0 && (t matches .agg ..) then .field o CType.char 1 0 else .field o (countZero t) a aa) ::
        countZeroMembers ms
  | .bitfield _ _ bo 0 _ _ :: ms => .field (bo / 8) CType.char 1 0 :: countZeroMembers ms
  | m :: ms => m :: countZeroMembers ms
end

/-- A union with a zero-width bit-field member (mutation `zwUnionSkew`). -/
def zwUnion : CType → Bool
  | .agg .union _ _ ms _ => ms.any fun | .bitfield _ _ _ 0 _ _ => true | _ => false
  | _ => false

/-- The classifier refuses `t` (floating point: an FP scalar or an HFA). -/
def realRefuses (t : CType) : Bool := !(marshal t).toBool

/-- The refusal under mutation `m`: the detector replaced as the mutation says. -/
def refuses (m : Mutation) (t : CType) : Bool :=
  let fpScalar := match t with | .scalar s => isFpScalar s | _ => false
  match m with
  | .hfaDropZero => fpScalar || (t.size > 0 && isHomogeneous (dropZero t))
  | .hfaCountZero => fpScalar || (t.size > 0 && isHomogeneous (countZero t))
  | .hfaUnpadded => fpScalar || (t.size > 0 && isHomogeneous t && t.align ≤ t.naturalAlign)
  | .refusePadding => realRefuses t || (t.size > 0 && hasFloat t && (maskOf t).all (· == 0))
  | _ => realRefuses t

/-- The type the (mutated) classifier sees: with `naturalAlign`, the natural alignment replaced
by the alignment; with a detector mutation that accepts an HFA, its floats as integers (so the
type is passed as a non-HFA would be). -/
def prep (m : Mutation) (t : CType) : CType :=
  match m, t with
  | .naturalAlign, .agg k sz a ms _ => .agg k sz a ms a
  | _, _ => if !refuses m t && realRefuses t then intify t else t

/-! ## The (possibly mutated) classification -/

/-- A classification and the register of an indirect result's pointer. -/
structure Lay where
  l : CallLayout
  resReg : Nat := 8

def swap67 : Nat → Nat | 6 => 7 | 7 => 6 | n => n

/-- `classify`'s layout of a call with the named parameters `named` and, for a variadic
function (`variadic`), the unnamed arguments `unnamed`, with the mutation applied. -/
def classifyM (m : Mutation) (ret : Option CType) (named : List CType) (variadic : Bool := false)
    (unnamed : List CType := []) : Except String Lay := do
  -- Unless the mutation changes the classification, the public classifier's own result for the
  -- real signature and unnamed suffix, as a consumer gets it (the reconstruction below is only
  -- for the mutations).
  if !m.changesLayout then
    match classify ⟨ret, named, variadic⟩ unnamed with
    | .ok l => return { l }
    | .error _ => throw "refused"
  let args := named ++ unnamed
  let ret := ret.map (prep m)
  let some r := (retLocOf ret).toOption | throw "the result is refused"
  let .ok ms := marshalAll (args.map (prep m)) | throw "an argument is refused"
  let ms := ms.map fun (t, mm) => match m, mm with
    | .noPair, .gp n _ => (t, .gp n false)
    | .emptySlot, .none => (t, .gp 1 false)
    | .zwUnionSkew, .gp n p => (t, if zwUnion t then .gp (n + 1) p else .gp n p)
    | _, mm => (t, mm)
  let x0 := m == .x8ToX0 && r == .indirect
  let (args, st) := placeArgs ⟨if x0 then 1 else 0, 0⟩ ms
  let anyStack := args.any (·.onStack)
  let args := args.map fun a => match m, a.loc with
    | .swap67, .regs rs => { a with loc := .regs (rs.map swap67) }
    | .swap67, .ref (.reg n) => { a with loc := .ref (.reg (swap67 n)) }
    | .stackMove, .stack o => { a with loc := .stack (o + 8) }
    | .stackMove, .ref (.stack o) => { a with loc := .ref (.stack (o + 8)) }
    | _, _ => a
  let stackSize := if m == .stackMove && anyStack then st.nsaa + 8 else st.nsaa
  return { l := { ret := r, args, ngrn := st.ngrn, stackSize, byRefCopies := byRefCopiesOf 0 args },
           resReg := if x0 then 0 else if m == .resX7 && r == .indirect then 7 else 8 }

/-! ## Generated C types -/

structure GType where
  ty : CType
  name : String
  /-- Can be an array element or a member (no flexible array member). -/
  nestable : Bool := true
  deriving Inhabited

def IntSize.cName : IntSize → Bool → String
  | .b1, true => "signed char" | .b1, false => "unsigned char"
  | .b2, true => "short" | .b2, false => "unsigned short"
  | .b4, true => "int" | .b4, false => "unsigned int"
  | .b8, true => "long" | .b8, false => "unsigned long"

def BitUnit.cName : BitUnit → Bool → String
  | .b1, s => IntSize.cName .b1 s | .b2, s => IntSize.cName .b2 s
  | .b4, s => IntSize.cName .b4 s | .b8, s => IntSize.cName .b8 s
  | .b16, true => "__int128" | .b16, false => "unsigned __int128"

def scalarG (s : Scalar) : GType :=
  let name := match s with
    | .bool => "_Bool" | .int sz sg => IntSize.cName sz sg
    | .int128 true => "__int128" | .int128 false => "unsigned __int128"
    | .ptr => "void *" | .float => "float" | .double => "double" | _ => "?"
  { ty := .scalar s, name }

inductive GField where
  | ty (t : GType) (alignAs : Nat := 0)
  | arr (t : GType) (n : Nat)
  | fam (t : GType)
  /-- A bit-field; `a16`: of the over-aligned `long_a16` (unit `.b8`, alignment 16). -/
  | bf (u : BitUnit) (signed : Bool) (width : Nat) (named : Bool) (a16 : Bool := false)
  deriving Inhabited

def GField.decl : GField → Decl
  | .ty t aa => .field t.ty aa
  | .arr t n => .field (.array t.ty n 0)
  | .fam t => .flexible t.ty
  | .bf u s w n a16 => .bitfield u s w n (if a16 then 16 else 0)

def cArray (xs : Array Nat) : String :=
  "{" ++ ", ".intercalate (xs.toList.map toString) ++ (if xs.isEmpty then "0" else "") ++ "}"

/-- Define an aggregate: its C definition and its layout checks. -/
def mkAgg (kind : AggKind) (fields : List GField) (packed : Bool) (minAlign : Nat) :
    GenM GType := do
  let id ← freshId
  let tag := s!"{if kind = .struct then "struct" else "union"} t{id}"
  let decls := fields.map GField.decl
  let ty := match kind with
    | .struct => VerifiedAsm.Call.Layout.struct .aapcs64 decls packed minAlign
    | .union => VerifiedAsm.Call.Layout.union .aapcs64 decls packed minAlign
  let attrs := (if packed then ["packed"] else []) ++
    (if minAlign > 1 then [s!"aligned({minAlign})"] else [])
  let attr := if attrs.isEmpty then "" else s!"__attribute__(({", ".intercalate attrs})) "
  let mut body := ""
  let mut checks := s!"  _Static_assert(sizeof({tag}) == {ty.size}, \"size t{id}\");\n" ++
    s!"  _Static_assert(_Alignof({tag}) == {ty.align}, \"align t{id}\");\n"
  let members := match ty with | .agg _ _ _ ms _ => ms | _ => []
  let mut i := 0
  let mut ms := members
  for f in fields do
    let fname := s!"f{i}"
    match f with
    | .fam t =>
      body := body ++ s!"  {t.name} {fname}[];\n"
      match ms with
      | .flexible off .. :: rest =>
        checks := checks ++ s!"  _Static_assert(offsetof({tag}, {fname}) == {off}, \"off t{id}.{fname}\");\n"
        ms := rest
      | _ => ms := ms.drop 1
    | .ty t aa =>
      let al := if aa > 0 then s!"_Alignas({aa}) " else ""
      body := body ++ s!"  {al}{t.name} {fname};\n"
      if let .field off .. :: _ := ms then
        checks := checks ++ s!"  _Static_assert(offsetof({tag}, {fname}) == {off}, \"off t{id}.{fname}\");\n"
      ms := ms.drop 1
    | .arr t n =>
      body := body ++ s!"  {t.name} {fname}[{n}];\n"
      if let .field off .. :: _ := ms then
        checks := checks ++ s!"  _Static_assert(offsetof({tag}, {fname}) == {off}, \"off t{id}.{fname}\");\n"
      ms := ms.drop 1
    | .bf u s w named a16 =>
      let tn := if a16 then (if s then "long_a16" else "ulong_a16") else BitUnit.cName u s
      if named then
        body := body ++ s!"  {tn} {fname} : {w};\n"
        if let .bitfield _ _ bo _ _ _ :: _ := ms then
          let m := bitMask ty.size bo w
          let ones := if s then "-1" else if u == .b16 then "~(unsigned __int128)0" else "~0ul"
          checks := checks ++
            s!"  \{ {tag} x; memset(&x, 0, sizeof x); x.{fname} = {ones}; " ++
            s!"static const unsigned char m[] = {cArray m}; " ++
            s!"CHECK(memcmp(&x, m, sizeof x) == 0, \"layout t{id}\", \"bit-field {fname}\"); }\n"
      else
        body := body ++ s!"  {tn} : {w};\n"
      ms := ms.drop 1
    i := i + 1
  modify fun s => { s with
    defs := s.defs.push s!"{if kind = .struct then "struct" else "union"} {attr}t{id} \{\n{body}};\n",
    layoutChecks := s.layoutChecks.push checks }
  let nestable := !fields.any fun | .fam _ => true | _ => false
  let g : GType := { ty, name := tag, nestable }
  -- Every composite with a floating-point member is an oracle candidate. For one with no value
  -- byte (size 0, `struct { float z[0]; }`, or all padding, `{float z[0]; unsigned : 1;}`), the
  -- sentinel after it alone tells where GCC takes it from: how far it advances the GP cursor.
  if hasFloat ty then
    modify fun s => { s with candidates := s.candidates.push (s!"t{id}", ty) }
  return g

/-! ## Random types -/

/-- Member scalars, floating point included. -/
def genMemberScalar : GenM Scalar :=
  pick [(3, .int .b1 true), (1, .int .b1 false), (2, .int .b2 true), (1, .int .b2 false),
    (3, .int .b4 true), (1, .int .b4 false), (3, .int .b8 true), (1, .int .b8 false), (2, .ptr),
    (1, .bool), (1, .int128 true), (1, .int128 false), (5, .float), (4, .double)]

/-- Argument scalars: integers and pointers (floating point waits for milestone 18). Unnamed
(`promoted`) ones are already promoted. -/
def genArgScalar (promoted : Bool) : GenM Scalar :=
  if promoted then
    pick [(4, .int .b4 true), (1, .int .b4 false), (4, .int .b8 true), (1, .int .b8 false),
      (2, .ptr), (2, .int128 true)]
  else
    pick [(2, .int .b1 true), (1, .int .b1 false), (2, .int .b2 true), (1, .int .b2 false),
      (3, .int .b4 true), (1, .int .b4 false), (4, .int .b8 true), (1, .int .b8 false),
      (2, .ptr), (2, .bool), (2, .int128 true), (1, .int128 false)]

/-- A random aggregate whose members come from `child`. -/
def genAggWith (child : GenM GType) (top : Bool) : GenM GType := do
  let kind ← pick [(3, AggKind.struct), (1, .union)]
  let n ← pick [(1, 0), (4, 1), (6, 2), (5, 3), (3, 4), (1, 5)]
  let mut fields : Array GField := #[]
  for _ in [0:n] do
    let r ← rand 100
    if r < 16 then
      let u ← pick [(1, BitUnit.b1), (1, .b2), (3, .b4), (2, .b8), (1, .b16)]
      let a16 := u == .b8 && (← chance 15)
      let w ← pick [(1, 0), (6, (← rand (8 * u.bytes)) + 1)]
      let named := w > 0 && !(← chance 15)
      fields := fields.push (.bf u (← chance 60) w named a16)
    else if r < 30 then
      let t ← child
      fields := fields.push (.arr t (← pick [(3, 0), (4, 1), (4, 2), (2, 3), (1, 4)]))
    else if r < 34 then
      -- An empty structure member.
      fields := fields.push (.ty (← mkAgg .struct [] false (← pick [(3, 1), (1, 16)])))
    else
      let aa ← pick [(12, 0), (1, 8), (1, 16)]
      -- `_Alignas` cannot lower an alignment.
      let t ← child
      fields := fields.push (.ty t (if aa > t.ty.align then aa else 0))
  -- C leaves an aggregate without named members undefined (C11 6.7.2.1p8); size-0 named
  -- members are kept (`{float z[0];}`, passed nowhere).
  let named := fields.any fun | .bf _ _ _ nm _ => nm | _ => true
  if n > 0 && !named then
    fields := fields.push (.ty (scalarG (← genMemberScalar)))
  -- A flexible array member, last, after a named member of nonzero size (GCC 13.3 rejects one
  -- in a structure with no other named member).
  let data := fields.any fun
    | .ty t _ => t.ty.size > 0 | .arr t k => t.ty.size * k > 0 | .bf _ _ w nm _ => nm && w > 0
    | .fam _ => false
  if top && kind = .struct && data && (← chance 8) then
    fields := fields.push (.fam (scalarG (← genMemberScalar)))
  let packed ← chance 10
  let minAlign ← pick [(30, 1), (2, 8), (3, 16), (1, 32)]
  mkAgg kind fields.toList packed minAlign

/-- A random member type, nested at most `depth` aggregates deep. -/
def genType : Nat → GenM GType
  | 0 => return scalarG (← genMemberScalar)
  | d + 1 => do
    if ← chance 55 then return scalarG (← genMemberScalar)
    let t ← genAggWith (genType d) false
    if t.nestable then return t else return scalarG (← genMemberScalar)

/-- A random argument or result type the (mutated) classifier accepts. Aggregates are drawn
until one is accepted; each refused one was an oracle candidate. -/
def genArg (m : Mutation) (promoted : Bool) : GenM GType := do
  if ← chance 35 then return scalarG (← genArgScalar promoted)
  for _ in [0:8] do
    let t ← genAggWith (genType 1) true
    if !refuses m t.ty then return t
  return scalarG (← genArgScalar promoted)

/-! ## Signatures -/

structure GSig where
  ret : Option GType
  params : List GType
  variadic : Bool
  unnamed : List GType
  deriving Inhabited

def GSig.sig (s : GSig) : Signature := ⟨s.ret.map (·.ty), s.params.map (·.ty), s.variadic⟩
def GSig.all (s : GSig) : List GType := s.params ++ s.unnamed

def L := scalarG (.int .b8 true)
def I := scalarG (.int .b4 true)
def I128 := scalarG (.int128 true)

def genSig (m : Mutation) : GenM GSig := do
  let ret ← if ← chance 15 then pure none else some <$> genArg m false
  let variadic ← chance 40
  let np ← rand (if variadic then 9 else 12)
  let np := if variadic then np + 1 else np
  let mut params := #[]
  -- The last named parameter of a variadic function, given to `va_start`, has a type its
  -- default promotion leaves unchanged (C11 7.16.1.4).
  for i in [0:np] do params := params.push (← genArg m (variadic && i + 1 == np))
  let mut unnamed := #[]
  if variadic then
    for _ in [0:← rand 9] do unnamed := unnamed.push (← genArg m true)
  -- A sentinel after the interesting arguments exposes a wrongly consumed register.
  if !variadic && (← chance 50) then params := params.push L
  return { ret, params := params.toList, variadic, unnamed := unnamed.toList }

def st (fs : List GField) (packed := false) (al := 1) : GenM GType := mkAgg .struct fs packed al
def un (fs : List GField) (al := 1) : GenM GType := mkAgg .union fs false al

/-- The milestone's acceptance cases (`acc`, `accV1`, `accV2`) and boundary cases. -/
def fixedSigs (m : Mutation) : GenM (List (String × GSig)) := do
  let F := scalarG .float
  let D := scalarG .double
  let C := scalarG (.int .b1 true)
  -- A non-HFA mixed integer/float composite, a 24-byte result, a by-reference composite.
  let mixed ← st [.ty F, .ty I]
  let r24 ← st [.ty L, .ty L, .ty L]
  let big ← st [.arr L 3, .ty C]
  let ls := List.replicate
  let sig (r : Option GType) (ps : List GType) (v := false) (un : List GType := []) : GSig :=
    { ret := r, params := ps, variadic := v, unnamed := un }
  -- Boundary types: whole-aggregate alignment (natural 8) against a 16-aligned member, an
  -- empty structure, a zero-length 16-aligned tail, packed bit-fields, `__int128` bit-fields.
  let w16 ← st [.ty L] (al := 16)
  let m16 ← st [.ty L 16]
  let empty ← st []
  let empty16 ← st [] (al := 16)
  let zl ← st [.ty L, .arr I128 0]
  let pk ← st [.ty C, .bf .b8 false 1 false, .ty C] (packed := true)
  let pk0 ← st [.ty C, .bf .b8 false 0 false, .ty C] (packed := true)
  let b128 ← st [.bf .b16 true 3 true]
  let la16 ← st [.bf .b8 true 3 true true]
  let fz ← st [.ty F, .arr F 0]
  -- `struct { float z[0]; }`: size 0, passed nowhere (the plan's example of the oracle's
  -- location none; the following argument takes the unchanged cursors).
  let fz0 ← st [.arr F 0]
  let flex ← st [.ty L, .ty F, .fam F]
  let ff8 ← st [.ty F, .ty F] (al := 16)
  let d16 ← st [.ty D] (al := 16)
  let ufi ← un [.ty F, .ty I]
  let fdl ← st [.ty F, .ty D, .ty L]
  -- Oracle candidates, the plan's fixed cases: HFAs (refused), but for `union {double; float[2]}`
  -- and the unions with a zero-width bit-field, which breaks a union's HFA (not a structure's;
  -- an empty member breaks neither).
  let cands := [← st [.ty F, .bf .b4 true 0 false, .ty F], ← st [.ty F, .ty (← st []), .ty F],
    ← st [.ty F, .ty F] (al := 8), ← un [.ty F, .ty F],
    ← un [.ty (← st [.ty F, .ty F]), .arr F 2], ← un [.ty D, .arr F 2],
    ← un [.bf .b4 false 0 false, .ty D], ← un [.ty F, .ty F, .bf .b4 true 0 false],
    ← un [.ty (← st []), .ty F], ← st [.bf .b4 true 0 false, .ty D],
    -- nonzero size, no value byte: GCC passes it in x0 (the zero-length array breaks an HFA)
    ← st [.arr F 0, .bf .b4 false 1 false]]
  -- Under a detector mutation, the HFAs it accepts, in signatures (so that GCC passing them in
  -- FP registers fails directions A, R and B too); none without one.
  let probes := (cands.filter fun t => realRefuses t.ty && !refuses m t.ty).zipIdx.map fun (t, j) =>
    (s!"hfa{j}", sig (some t) [t, L, t, I])
  -- The fixed candidates the classifier accepts (non-HFAs), in every direction: as the result
  -- and named parameters, and as unnamed arguments.
  let accepted := (cands.filter fun t => !realRefuses t.ty && !refuses m t.ty).zipIdx.flatMap
    fun (t, j) => [(s!"cand{j}", sig (some t) [t, L, t, I]), (s!"cand{j}v", sig none [L] true [t, L, t, I])]
  return probes ++ accepted ++ [
    -- The acceptance signature: `mixed` in x0, `__int128` at the odd NGRN 1 rounded up to
    -- x2-x3, `big` by reference in x4, three longs in x5-x7, a long on the stack, a result
    -- through x8.
    ("acc", sig (some r24) [mixed, I128, big, L, L, L, L]),
    -- V1: the named parameters take x0, x2-x3 and x4, so the GP save area holds x5-x7, and the
    -- unnamed suffix overflows onto the stack.
    ("accV1", sig (some r24) [mixed, I128, big] true [L, L, L, L, L, I128, big, mixed]),
    -- V2: the named parameters fill x0-x7 and put a long on the stack (stackOffset 8).
    ("accV2", sig (some r24) [mixed, I128, big, L, L, L, L] true [L, mixed, I128, big]),
    ("b0", sig (some w16) [I, w16, I, m16, I, zl]),
    ("b1", sig (some m16) [I, m16, w16, w16]),
    ("b2", sig (some empty) [I, empty, I, empty16, L, empty]),
    ("b3", sig none (ls 7 L ++ [empty, L, empty16, L])),
    ("b4", sig (some pk) [pk, pk0, b128, la16, b128]),
    ("b5", sig (some fz) [fz, flex, ff8, d16, ufi, fdl]),
    ("b6", sig none (ls 7 L ++ [I128, L, w16, m16])),
    ("b7", sig (some big) (ls 8 L ++ [big, I, I128, big])),
    ("b8", sig none [I] true [I128, w16, m16, empty, L, fz]),
    ("b9", sig (some r24) (ls 7 L) true [m16, L, I128, big]),
    ("b10", sig none (ls 8 L) true [L, big, mixed]),
    ("b11", sig (some mixed) [empty, w16] true [empty, L, w16, m16, empty]),
    ("b12", sig (some m16) [L, I128] true (ls 6 L ++ [I128, m16])),
    ("b13", sig none (ls 5 L) true [I128, L, I128]),
    ("b14", sig (some w16) [L] true [L, L, L, L, L, L, L, w16, L]),
    -- Natural alignment 8 against alignment 16 in the named parameters, so the save area and
    -- `__stack` depend on it: `w16` in x7 (not x8 rounded up), and at stack offset 8 (not 16).
    ("b15", sig none (ls 7 L ++ [w16]) true [L, L]),
    ("b16", sig none (ls 8 L ++ [L, w16]) true [L, L]),
    ("b17", sig (some fz0) [fz0, L, fz0, I, fz0]),
    ("b18", sig none (ls 7 L ++ [fz0, L, fz0]) true [fz0, L, fz0, I]) ]

/-- Whether the acceptance signature `nm` (`acc`, `accV1` or `accV2`) has, by `classify`, what
plan 17.9 asks of it, so that a change to a type or to the parameter order cannot silently drop
an ingredient: a result through `x8`, a composite with a float member in GP registers, a
by-reference composite, and a 16-aligned argument at an odd NGRN (rounded up to the next even
register) among the named parameters; and a named stack argument (`acc`), a nonempty GP save
area with unnamed stack arguments (`accV1`), or named parameters filling `x0`-`x7` with
`__stack` past a named stack argument and unnamed stack arguments (`accV2`). -/
def acceptanceCheck (nm : String) (g : GSig) : Except String Unit := do
  let need (b : Bool) (what : String) : Except String Unit :=
    if b then pure () else throw s!"acceptance signature {nm}: {what}"
  let .ok l := classify g.sig (g.unnamed.map (·.ty)) | throw s!"acceptance signature {nm}: refused"
  let named := l.args.take g.params.length
  let unnamed := l.args.drop g.params.length
  need (l.ret == .indirect) "no result through x8"
  need (named.any fun a => hasFloat a.ty && a.loc matches .regs (_ :: _))
    "no composite with a float member in GP registers"
  need (named.any fun a => a.loc matches .ref _) "no by-reference composite"
  need ((named.zip named.tail).any fun (a, b) => match a.gpRegs.getLast?, b.loc with
      | some p, .regs [q, _] => b.ty.naturalAlign == 16 && p % 2 == 0 && q == p + 2
      | _, _ => false)
    "no 16-aligned argument at an odd NGRN"
  let onStack (as : List ArgInfo) := as.any fun a => a.loc matches .stack _ | .ref (.stack _)
  let .ok s := Varargs.Start.ofSignature g.sig | throw s!"acceptance signature {nm}: no start"
  match nm with
  | "acc" => need (!g.variadic && onStack named) "no named stack argument"
  | "accV1" =>
      need (g.variadic && s.gpSize > 0 && !onStack named && onStack unnamed)
        "not a nonempty GP save area with an unnamed stack overflow"
  | "accV2" =>
      need (g.variadic && s.ngrn == 8 && s.stackOffset != 0 && onStack unnamed)
        "not named parameters filling x0-x7 and the stack, then unnamed stack arguments"
  | _ => throw s!"unknown acceptance signature {nm}"

/-! ## Instructions -/

def ins {w} (op : Operation w) : Kraken.AArch64.Directive := Emit.ins op
def XReg.ofNat (n : Nat) : XReg :=
  match n with
  | 0 => .X0 | 1 => .X1 | 2 => .X2 | 3 => .X3 | 4 => .X4 | 5 => .X5 | 6 => .X6 | 7 => .X7
  | 8 => .X8 | 9 => .X9 | 10 => .X10 | 11 => .X11 | 12 => .X12 | 13 => .X13 | 14 => .X14
  | 15 => .X15 | 16 => .X16 | 17 => .X17 | 19 => .X19 | _ => .X18
def xr (r : XReg) : RegOrZr .W64 := .low (.reg r) .W64
def wr (r : XReg) : RegOrZr .W32 := .low (.reg r) .W32
def xsp (r : XReg) : RegOrSp .W64 := .low (.reg r) .W64
def int (n : Int) : ConstExpr := .int64 (.ofInt n)

/-- A base register: `sp` or `x n`. -/
inductive Base where
  | sp
  | x (r : XReg)

def Base.reg : Base → RegOrSp .W64
  | .sp => Frame.spReg
  | .x r => xsp r

def mem (b : Base) (off : Nat) : AddrExpr := { base := b.reg, off := .imm { imm := int off, index := none } }

def ldrX (r : XReg) (b : Base) (off : Nat) : Kraken.AArch64.Directive := ins (.LDR (xr r) (.addr (mem b off)))
def strX (r : XReg) (b : Base) (off : Nat) : Kraken.AArch64.Directive := ins (.STR (xr r) (mem b off))
/-- `d := b + n`, `n < 4096`. -/
def addTo (d : XReg) (b : Base) (n : Nat) : Kraken.AArch64.Directive := ins (.ADD_e (xsp d) b.reg (Frame.imm12 n))

/-- A call from a generated function to the stub `target`, through `CodeModel.call`; under
mutation `spSkew`, through `a64_skew_<target>` (`stubs.S`), which calls `target` with `sp`
misaligned by 8 (`Frame.function` refuses a body that writes `sp`). -/
def callM (m : Mutation) (target skip : String) : Code :=
  CodeModel.call .pie false (skewM m target) skip
where
  skewM (m : Mutation) (t : String) : String :=
    if m == .spSkew then "a64_skew_" ++ (t.drop 4).toString else t

/-- Copy `n` bytes from `[s + so]` to `[d + dO]` through `x11` (8-byte words, then bytes). The
offsets stay below 4096. -/
def copyMem (d : Base) (dO : Nat) (s : Base) (so : Nat) (n : Nat) : Code :=
  let w := n / 8
  (List.range w).flatMap (fun j => [ldrX .X11 s (so + 8 * j), strX .X11 d (dO + 8 * j)]) ++
  (List.range (n - 8 * w)).flatMap fun j =>
    [ins (.LDRB (wr .X11) (mem s (so + 8 * w + j))), ins (.STRB (wr .X11) (mem d (dO + 8 * w + j)))]

/-- A poison value for register `r` (bits no argument has by chance). -/
def poison (r : Nat) : Nat := 0xdead0000beef0000 + 0x101 * r

/-! ## Per-test layout of buffers -/

def up (n a : Nat) : Nat := (n + a - 1) / a * a

/-- The bytes an argument takes in a buffer (A's and B's image): its predicted extent, rounded up
to 8, 16-aligned. -/
def regionSize (a : ArgInfo) : Nat :=
  match a.loc with
  | .regs rs => 8 * rs.length
  | .stack _ => 8 * a.marshalled.words
  | .ref _ => up a.ty.size 8

def offsets (as : List ArgInfo) : List Nat × Nat :=
  as.foldl (fun (os, cur) a => (os ++ [cur], up (cur + regionSize a) 16)) ([], 0)

def locName (a : ArgInfo) : String :=
  match a.loc with
  | .regs [] => "nowhere"
  | .regs rs => ",".intercalate (rs.map (s!"x{·}"))
  | .stack o => s!"stack {o}"
  | .ref (.reg r) => s!"by reference in x{r}"
  | .ref (.stack o) => s!"by reference at stack {o}"

/-! ## Frames -/

/-- The random parts of a generated function's frame. -/
structure Extra where
  saved : List CalleeSaved := []
  framePointer : Bool := false
  locals : List SlotSpec := []
  leaf : Bool := false
  deriving Inhabited

def genExtra : GenM Extra := do
  let mut saved : List CalleeSaved := []
  for r in [CalleeSaved.x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28] do
    if ← chance 20 then saved := saved ++ [r]
  let mut locals : List SlotSpec := []
  for _ in [0:← rand 3] do
    let size ← pick [(2, 8), (2, 16), (1, 40)]
    let log2Align ← pick [(6, 3), (2, 4), (1, 5), (1, 6)]
    locals := locals ++ [({ size, log2Align } : SlotSpec)]
  return { saved, framePointer := ← chance 30, locals, leaf := ← chance 50 }

/-- Overwrite the extra saved registers (the epilogue must restore them). -/
def clobberSaved (e : Extra) : Code :=
  e.saved.zipIdx.flatMap fun (r, k) => Frame.movInto r.xreg (0x5e00 + k)

def slotSp (g : Geometry) (i : Nat) : Nat := g.bodyBase + g.slotOff i

def throwE {α : Type} (what : String) : Except String α → Except String α
  | .ok a => .ok a
  | .error e => .error s!"{what}: {e}"

/-! ## A test -/

structure Test where
  name : String
  k : Nat
  g : GSig
  eA : Extra
  eB : Extra
  eC : Extra

/-- The text of the generated functions of a test, the `check_cfi.py` lines and the C code. -/
structure Out where
  asm : String := ""
  cfi : Array String := #[]
  names : Array String := #[]
  c : String := ""

/-- The meaningful bits of `ty`, as a C array. -/
def maskDef (v : String) (ty : CType) : String :=
  s!"static const unsigned char {v}[] = {cArray (maskOf ty)};\n"

def paramList (g : GSig) (named : Bool) : String :=
  let ps := g.params.zipIdx.map fun (t, i) => if named then s!"{t.name} p{i}" else t.name
  let ps := if g.variadic then ps ++ ["..."] else ps
  if ps.isEmpty then "void" else ", ".intercalate ps

def retName (g : GSig) : String := (g.ret.map (·.name)).getD "void"

/-- A program of one generated function `name` with its data buffers, printed. -/
def emitFunction (name : String) (cfg : FrameConfig) (body : List FnPart)
    (bufs : List (String × Nat)) (externs : List String) : Except String String := do
  let items ← throwE name (Frame.function cfg name body)
  let bss := bufs.flatMap fun (b, n) => [Item.align 4 .explicit, Item.label b, .zero (max 16 n)]
  let prog : AArch64Asm.Program :=
    { sections := [{ name := .text, items := items ++ [Item.label s!".Lend_{name}"] },
                   { name := .bss, items := bss }],
      symbols := [{ name, visibility := .hidden, type := .function,
                    definition := some (.atLabel (.untilLabel s!".Lend_{name}")) }] ++
        bufs.map (fun (b, n) => { name := b, visibility := .hidden, type := .object,
                                  definition := some (.atLabel (.bytes (max 16 n)) 4) }) ++
        externs.map fun e => { name := e, visibility := .hidden, type := .function } }
  match AArch64Asm.emit { codeModel := .pie } prog with
  | .ok s => return s
  | .error es => throw s!"{name}: check: {String.intercalate "; " (es.toList.take 5 |>.map toString)}"

/-- The C statics of a test: values, masks, the initialiser. -/
def emitValues (k : Nat) (g : GSig) : String := Id.run do
  let mut out := ""
  let mut init := ""
  for (t, i) in g.all.zipIdx do
    out := out ++ s!"static {t.name} v{k}_{i};\n" ++ maskDef s!"m{k}_{i}" t.ty
    init := init ++ s!"  fillpat(&v{k}_{i}, sizeof v{k}_{i}, {1000 * k + i}u);\n" ++
      String.join ((boolOffs t.ty).zipIdx.map fun (o, j) =>
        s!"  ((unsigned char *)&v{k}_{i})[{o}] = {(k + i + j) % 2};\n")
  if let some r := g.ret then
    out := out ++ s!"static {r.name} r{k};\n" ++ maskDef s!"mr{k}" r.ty
    init := init ++ s!"  fillpat(&r{k}, sizeof r{k}, {1000 * k + 999}u);\n" ++
      String.join ((boolOffs r.ty).zipIdx.map fun (o, j) =>
        s!"  ((unsigned char *)&r{k})[{o}] = {(k + j) % 2};\n")
  return out ++ s!"static void init{k}(void) \{\n{init}}\n"

/-- The value of argument `i` against `p` (bytes), as a check. -/
def checkArg (test what p : String) (k i : Nat) (n : Nat) : String :=
  if n = 0 then "" else
  s!"  CHECK(!cmpmask({p}, &v{k}_{i}, {n}, m{k}_{i}), \"{test}\", \"{what}\");\n"

def callArgs (k : Nat) (g : GSig) : String :=
  ", ".intercalate (g.all.zipIdx.map fun (_, i) => s!"v{k}_{i}")

/-- Direction A: the generated callee `gen_a<k>`. -/
def emitA (m : Mutation) (t : Test) (lay : Lay) : Except String Out := do
  let k := t.k
  let g := t.g
  let l := lay.l
  let e := t.eA
  let name := s!"gen_a{k}"
  let test := s!"A{k}"
  let indirect := l.ret == .indirect
  let need19 := indirect && !e.leaf
  let cfg ← throwE name (FrameConfig.ofSignature g.sig
    { saved := (if need19 then [.x19] else []) ++ e.saved, leaf := e.leaf,
      framePointer := e.framePointer, slots := e.locals })
  let geo := geometry cfg
  let (offs, ainSize) := offsets l.args
  let ain := s!"a64_ain{k}"
  let aret := s!"a64_aret{k}"
  let res := XReg.ofNat lay.resReg
  let mut code : Code := clobberSaved e
  if need19 then code := code ++ [addTo .X19 (.x res) 0]
  code := code ++ CodeModel.dataAddr .pie false ain .X9
  for (a, i) in l.args.zipIdx do
    let o := offs[i]!
    match a.loc with
    | .regs rs =>
      code := code ++ rs.zipIdx.map fun (r, j) => strX (XReg.ofNat r) (.x .X9) (o + 8 * j)
    | .stack so =>
      code := code ++ Varargs.addrInto .X10 (geo.cfaAddr.offset so) ++
        (List.range a.marshalled.words).flatMap fun j =>
          [ldrX .X11 (.x .X10) (8 * j), strX .X11 (.x .X9) (o + 8 * j)]
    | .ref (.reg r) => code := code ++ copyMem (.x .X9) o (.x (XReg.ofNat r)) 0 a.ty.size
    | .ref (.stack so) =>
      code := code ++ Varargs.addrInto .X10 (geo.cfaAddr.offset so) ++ [ldrX .X12 (.x .X10) 0] ++
        copyMem (.x .X9) o (.x .X12) 0 a.ty.size
  if !e.leaf then code := code ++ callM m "a64_helper" s!".Lskip_{name}"
  match l.ret, g.ret with
  | .regs rs, some _ =>
    code := code ++ CodeModel.dataAddr .pie false aret .X9 ++
      rs.zipIdx.map fun (r, j) => ldrX (XReg.ofNat r) (.x .X9) (8 * j)
  | .indirect, some r =>
    code := code ++ CodeModel.dataAddr .pie false aret .X9 ++
      copyMem (.x (if need19 then .X19 else res)) 0 (.x .X9) 0 r.ty.size
  | _, _ => pure ()
  let retSize := (g.ret.map (·.ty.size)).getD 0
  let asm ← emitFunction name cfg [.code { prog := code }] [(ain, ainSize), (aret, retSize)]
    (if e.leaf then [] else [callM.skewM m "a64_helper"])
  -- The C side.
  let mut c := s!"{retName g} {name}({paramList g false}) HIDDEN;\n" ++
    s!"extern unsigned char {ain}[] HIDDEN, {aret}[] HIDDEN;\n" ++
    s!"static void testA{k}(void) \{\n  init{k}();\n  memset({ain}, 0, {max 16 ainSize});\n"
  if g.ret.isSome then c := c ++ s!"  memcpy({aret}, &r{k}, sizeof r{k});\n"
  c := c ++ s!"  a64_gen = (void *){name};\n"
  c := c ++ (if g.ret.isSome then s!"  {retName g} got = " else "  ") ++ s!"{name}({callArgs k g});\n"
  for (a, i) in l.args.zipIdx do
    c := c ++ checkArg test s!"argument {i} ({locName a})" s!"{ain} + {offs[i]!}" k i a.ty.size
  if g.ret.isSome then
    c := c ++ s!"  CHECK(!cmpmask(&got, &r{k}, sizeof got, mr{k}), \"{test}\", \"result\");\n"
  c := c ++ "}\n"
  let results := if indirect && m != .x8ToX0 then #[s!"--result {name}={retSize}"] else #[]
  return { asm, c, names := #[name],
           cfi := results ++ (if e.leaf then #[] else #[s!"--callee {name}:a64_helper=0"]) }

/-- Direction A's prediction-only variant: GCC calls the recording stub `a64_rec`. -/
def emitR (t : Test) (lay : Lay) : String := Id.run do
  let k := t.k
  let g := t.g
  let l := lay.l
  let test := s!"R{k}"
  let mut chk := s!"static void recchk{k}(void) \{\n  struct a64_regs *c = &a64_cap;\n" ++
    s!"  CHECK(c->sp % 16 == 0, \"{test}\", \"sp not 16-byte aligned at the stub's entry\");\n"
  for (a, i) in l.args.zipIdx do
    let what := s!"argument {i} ({locName a})"
    match a.loc with
    | .regs rs =>
      for (r, j) in rs.zipIdx do
        let n := min 8 (a.ty.size - 8 * j)
        chk := chk ++ s!"  CHECK(!cmpmask(&c->x[{r}], (char *)&v{k}_{i} + {8 * j}, {n}, m{k}_{i} + {8 * j}), " ++
          s!"\"{test}\", \"{what}\");\n"
    | .stack o => chk := chk ++ checkArg test what s!"c->stk + {o}" k i a.ty.size
    | .ref s =>
      let p := match s with | .reg r => s!"c->x[{r}]" | .stack o => s!"*(uint64_t *)(c->stk + {o})"
      chk := chk ++ checkArg test what s!"(void *){p}" k i a.ty.size
  chk := chk ++ "}\n"
  let mut c := chk ++ s!"static void testR{k}(void) \{\n  init{k}();\n  a64_rec_check = recchk{k};\n" ++
    s!"  a64_rec_retsize = 0; a64_rec_resreg = {lay.resReg}; poisonfill(a64_rec_x, sizeof a64_rec_x, 9);\n"
  match l.ret with
  | .regs rs => if rs.length > 0 then c := c ++ s!"  memcpy(a64_rec_x, &r{k}, sizeof r{k});\n"
  | .indirect =>
    c := c ++ s!"  _Static_assert(sizeof r{k} <= sizeof a64_rec_retmem, \"result too large\");\n" ++
      s!"  a64_rec_retsize = sizeof r{k}; memcpy(a64_rec_retmem, &r{k}, sizeof r{k});\n"
  | .void => pure ()
  let fnTy := s!"{retName g} (*)({paramList g false})"
  c := c ++ (if g.ret.isSome then s!"  {retName g} got = " else "  ") ++
    s!"(({fnTy})a64_rec)({callArgs k g});\n"
  if g.ret.isSome then
    c := c ++ s!"  CHECK(!cmpmask(&got, &r{k}, sizeof got, mr{k}), \"{test}\", \"result\");\n"
  return c ++ "}\n"

/-- Direction B: the generated caller `gen_b<k>` calls the GCC function `fB<k>` through
`a64_bstub`. -/
def emitB (m : Mutation) (t : Test) (lay : Lay) : Except String Out := do
  let k := t.k
  let g := t.g
  let l := lay.l
  let e := t.eB
  let name := s!"gen_b{k}"
  let test := s!"B{k}"
  let img := s!"a64_bimg{k}"
  let bret := s!"a64_bret{k}"
  let log2 (n : Nat) : Nat := Nat.log2 n
  let retTy := g.ret.map (·.ty)
  let indirect := l.ret == .indirect
  -- Slots: the outgoing area, the copies, the x8 buffer, the extra locals.
  let outSlots : List SlotSpec := if l.stackSize > 0 then [{ size := l.stackSize, purpose := .outgoingArgs }] else []
  let copySlots : List SlotSpec := l.byRefCopies.map fun c =>
    { size := c.ty.size, log2Align := max 3 (log2 c.ty.align) }
  let bufSlots : List SlotSpec := match retTy, indirect with
    | some r, true => [{ size := r.size, log2Align := max 3 (log2 r.align) }]
    | _, _ => []
  let slots := outSlots ++ copySlots ++ bufSlots ++ e.locals
  let cfg : FrameConfig := { saved := e.saved, framePointer := e.framePointer, slots }
  let geo := geometry cfg
  let copyAt (i : Nat) : Option Nat := (l.byRefCopies.findIdx? (·.index == i)).map fun j =>
    slotSp geo (outSlots.length + j)
  let bufAt := slotSp geo (outSlots.length + copySlots.length)
  let (offs, imgSize) := offsets l.args
  -- The copies' and the buffer's addresses must be immediates.
  let maxOff := (List.range slots.length).foldl (fun a i => max a (slotSp geo i + 64)) 0
  if maxOff ≥ 4096 then throw s!"{name}: a slot beyond 4096 bytes"
  let mut code : Code := clobberSaved e ++ CodeModel.dataAddr .pie false img .X9
  let refPtr (i : Nat) (dst : XReg) : Code :=
    if m == .noCopy then [addTo dst (.x .X9) offs[i]!] else [addTo dst .sp ((copyAt i).getD 0)]
  for c in l.byRefCopies do
    code := code ++ copyMem .sp ((copyAt c.index).getD 0) (.x .X9) offs[c.index]! c.ty.size
  for (a, i) in l.args.zipIdx do
    match a.loc with
    | .stack so =>
      code := code ++ (List.range a.marshalled.words).flatMap fun j =>
        [ldrX .X11 (.x .X9) (offs[i]! + 8 * j), strX .X11 .sp (so + 8 * j)]
    | .ref (.stack so) => code := code ++ refPtr i .X11 ++ [strX .X11 .sp so]
    | _ => pure ()
  let mut used : List Nat := []
  for (a, i) in l.args.zipIdx do
    match a.loc with
    | .regs rs =>
      code := code ++ rs.zipIdx.map fun (r, j) => ldrX (XReg.ofNat r) (.x .X9) (offs[i]! + 8 * j)
      used := used ++ rs
    | .ref (.reg r) => code := code ++ refPtr i (XReg.ofNat r); used := used ++ [r]
    | _ => pure ()
  let resUsed := indirect && retTy.isSome
  for r in List.range 9 do
    if !used.contains r && !(resUsed && r == lay.resReg) then
      code := code ++ Frame.movInto (XReg.ofNat r) (poison r)
  if resUsed then code := code ++ [addTo (XReg.ofNat lay.resReg) .sp bufAt]
  code := code ++ callM m "a64_bstub" s!".Lskip_{name}" ++
    CodeModel.dataAddr .pie false bret .X9
  match l.ret, retTy with
  | .regs rs, some _ => code := code ++ rs.zipIdx.map fun (r, j) => strX (XReg.ofNat r) (.x .X9) (8 * j)
  | .indirect, some r => code := code ++ copyMem (.x .X9) 0 .sp bufAt r.size
  | _, _ => pure ()
  let retSize := (retTy.map (·.size)).getD 0
  let asm ← emitFunction name cfg [.code { prog := code }] [(img, imgSize), (bret, retSize)]
    [callM.skewM m "a64_bstub"]
  -- The writable ranges of the call, each bound to the argument location that points to it,
  -- of the size the callee may write through it: each copy (its argument's type) and the x8
  -- buffer (the result type). The outgoing area is the callee's stack arguments.
  let refLoc (i : Nat) : String := match (l.args[i]?.map (·.loc) : Option ArgLoc) with
    | some (.ref (.reg r)) => s!"x{r}"
    | some (.ref (.stack so)) => s!"s{so}"
    | _ => "?"
  let ranges := l.byRefCopies.map (fun c =>
      s!",{(copyAt c.index).getD 0}:{c.ty.size}@{refLoc c.index}") ++
    (match retTy, indirect with | some r, true => [s!",{bufAt}:{r.size}@x{lay.resReg}"] | _, _ => [])
  let cfi := #[s!"--callee {name}:a64_bstub={l.stackSize}{String.join ranges}"]
  -- The C side: the GCC callee, then the test.
  let nNamed := g.params.length
  let mut f := s!"void {name}(void) HIDDEN;\n" ++
    s!"extern unsigned char {img}[] HIDDEN, {bret}[] HIDDEN;\n" ++
    s!"__attribute__((noipa)) static {retName g} fB{k}({paramList g true}) \{\n" ++
    "  struct a64_regs *c = &a64_cap;\n" ++
    s!"  CHECK(c->sp % 16 == 0, \"{test}\", \"sp not 16-byte aligned at the callee's entry\");\n"
  -- By-reference arguments: the incoming pointer is the copy in the caller's frame, not the
  -- original, and holds the value.
  for (a, i) in l.args.zipIdx do
    if let .ref s := a.loc then
      let kind := if i < nNamed then "named" else "unnamed"
      let p := match s with | .reg r => s!"c->x[{r}]" | .stack o => s!"*(uint64_t *)(c->stk + {o})"
      f := f ++ s!"  \{ uint64_t p = {p};\n" ++
        s!"    CHECK(p != (uint64_t)({img} + {offs[i]!}), \"{test}\", \"by-reference {kind} argument {i}: the original's address\");\n" ++
        s!"    CHECK(p == c->sp + {(copyAt i).getD 0}, \"{test}\", \"by-reference {kind} argument {i}: not its copy slot\");\n" ++
        s!"    CHECK(!cmpmask((void *)p, &v{k}_{i}, {a.ty.size}, m{k}_{i}), \"{test}\", \"by-reference {kind} argument {i}: the copy's bytes\"); }\n"
  for (t', i) in g.params.zipIdx do
    if t'.ty.size > 0 then
      f := f ++ s!"  CHECK(!cmpmask(&p{i}, &v{k}_{i}, sizeof p{i}, m{k}_{i}), \"{test}\", \"named argument {i} ({locName l.args[i]!})\");\n"
  if g.variadic then
    f := f ++ s!"  va_list ap; va_start(ap, p{nNamed - 1});\n"
    for (t', j) in g.unnamed.zipIdx do
      let i := nNamed + j
      f := f ++ s!"  \{ {t'.name} x = va_arg(ap, {t'.name}); " ++
        (if t'.ty.size > 0 then s!"CHECK(!cmpmask(&x, &v{k}_{i}, sizeof x, m{k}_{i}), \"{test}\", \"unnamed argument {i} ({locName l.args[i]!})\"); " else "(void)x; ") ++ "}\n"
    f := f ++ "  va_end(ap);\n"
  -- A callee may write its by-reference copies.
  for (a, i) in l.args.zipIdx do
    if i < nNamed && a.loc matches .ref _ then f := f ++ s!"  memset(&p{i}, 0xee, sizeof p{i});\n"
  if g.ret.isSome then f := f ++ s!"  return r{k};\n"
  f := f ++ "}\n"
  f := f ++ s!"static void testB{k}(void) \{\n  init{k}();\n  poisonfill({img}, {max 16 imgSize}, {k});\n"
  for (a, i) in l.args.zipIdx do
    if a.ty.size > 0 then f := f ++ s!"  memcpy({img} + {offs[i]!}, &v{k}_{i}, {a.ty.size});\n"
  f := f ++ s!"  memset({bret}, 0, {max 16 retSize});\n  a64_btarget = (void *)fB{k};\n" ++
    s!"  a64_gen = (void *){name};\n  {name}();\n"
  if g.ret.isSome then
    f := f ++ s!"  CHECK(!cmpmask({bret}, &r{k}, sizeof r{k}, mr{k}), \"{test}\", \"result\");\n"
  for (a, i) in l.args.zipIdx do
    if a.loc matches .ref _ then
      f := f ++ checkArg test s!"by-reference argument {i}: the original changed" s!"{img} + {offs[i]!}" k i a.ty.size
  f := f ++ "}\n"
  return { asm, c := f, cfi, names := #[name] }

/-- Direction C: the generated variadic callee `gen_c<k>` runs `Varargs.start` twice and passes
both lists to `vcheck<k>` through `a64_bstub`. -/
def emitC (m : Mutation) (t : Test) (lay : Lay) (named : Lay) : Except String Out := do
  let k := t.k
  let g := t.g
  let e := t.eC
  let name := s!"gen_c{k}"
  let test := s!"C{k}"
  let indirect := lay.l.ret == .indirect
  let regsRet := match lay.l.ret with | .regs (_ :: _) => true | _ => false
  let retSlot : List SlotSpec := if regsRet then [{ size := 16 }] else []
  let base : FrameConfig :=
    { saved := (if indirect then [.x19] else []) ++ e.saved, framePointer := e.framePointer,
      slots := [{ size := 32 }, { size := 32 }] ++ retSlot ++ e.locals }
  let cfg ← throwE name (FrameConfig.ofSignature g.sig base)
  -- The start the harness's classification gives (which a mutation changes).
  let s : Varargs.Start := ⟨named.l.ngrn, named.l.stackSize⟩
  if m == .none && cfg.start != some s then
    throw s!"{name}: FrameConfig.ofSignature's start {repr cfg.start} is not the classification's {repr s}"
  let cfg := { cfg with start := some s }
  let geo := geometry cfg
  let sc : Varargs.Scratch := ⟨.X9, .X10⟩
  let v1 ← throwE name (geo.vaOps (geo.slotAddr 0) sc)
  let v2 ← throwE name (geo.vaOps (geo.slotAddr 1) sc)
  let grOffs (c : Code) : Code :=
    if m == .grOffs && s.gpSize ≥ 8 then
      c.map fun d => if d == Varargs.movNegW .X9 s.gpSize then Varargs.movNegW .X9 (s.gpSize - 8) else d
    else c
  let res := XReg.ofNat lay.resReg
  let mut code : Code := clobberSaved e
  if indirect then code := code ++ [addTo .X19 (.x res) 0]
  -- Mutation `saveX7`: the prologue's save of x7 lost (overwritten), for the entry-register check.
  if m == .saveX7 && s.gpSize ≥ 8 then
    code := code ++ Frame.movInto .X11 (poison 7) ++
      Varargs.addrInto .X10 (v1.ops.save.offset (s.gpSize - 8 : Nat)) ++ [strX .X11 (.x .X10) 0]
  code := code ++ grOffs (Frame.vaStart v1) ++ grOffs (Frame.vaStart v2) ++
    [addTo .X0 .sp (slotSp geo 0), addTo .X1 .sp (slotSp geo 1)] ++
    (if indirect then [addTo .X2 (.x .X19) 0]
     else if regsRet then [addTo .X2 .sp (slotSp geo 2)]
     else [ins (.MOVZ (xr .X2) (int 0) .LSL0)]) ++
    callM m "a64_bstub" s!".Lskip_{name}"
  if regsRet then code := code ++ [ldrX .X0 .sp (slotSp geo 2), ldrX .X1 .sp (slotSp geo 2 + 8)]
  let asm ← emitFunction name cfg [.code { prog := code }] [] [callM.skewM m "a64_bstub"]
  let ranges := s!",{slotSp geo 0}:32@x0,{slotSp geo 1}:32@x1" ++
    (if regsRet then s!",{slotSp geo 2}:16@x2" else "")
  let cfi := #[s!"--callee {name}:a64_bstub=0{ranges}"]
  -- The C side.
  let nNamed := g.params.length
  let reads (ap : String) (bit : Nat) : String := String.join <| g.unnamed.zipIdx.map fun (t', j) =>
    let i := nNamed + j
    s!"  \{ {t'.name} x = va_arg({ap}, {t'.name}); " ++
      (if t'.ty.size > 0 then
        s!"if (cmpmask(&x, &v{k}_{i}, sizeof x, m{k}_{i})) \{ bad |= {bit}; " ++
        s!"a64_fail(\"{test}\", \"unnamed argument {i} ({locName lay.l.args[i]!}) from {ap}\"); } "
       else "(void)x; ") ++ "}\n"
  -- Each list, before any `va_arg`, against the registers and `sp` at `gen_c<k>`'s entry (the
  -- capture of `a64_estub`): x<NGRN>-x7 in the GP save area below `__gr_top`, whether or not an
  -- unnamed argument reads them, `__stack` = entry sp + the named stack bytes, `__gr_offs` and
  -- `__vr_offs`.
  let entry (ap : String) : String :=
    s!"  \{ const struct a64_va *l = (const void *){ap};\n" ++
    String.join ((List.range 8).filter (· ≥ s.ngrn) |>.map fun r =>
      s!"    CHECK(((const uint64_t *)l->gr_top)[{r} - 8] == a64_ecap.x[{r}], \"{test}\", " ++
      s!"\"entry register x{r} not in the GP save area of {ap}\");\n") ++
    s!"    CHECK((uint64_t)l->stack == a64_ecap.sp + {s.stackOffset}, \"{test}\", \"__stack of {ap}\");\n" ++
    s!"    CHECK(l->gr_offs == -{s.gpSize} && l->vr_offs == 0, \"{test}\", \"__gr_offs or __vr_offs of {ap}\"); }\n"
  let retSize := (g.ret.map (·.ty.size)).getD 0
  let mut c := s!"{retName g} {name}({paramList g false}) HIDDEN;\n" ++
    s!"static int vbad{k};\n" ++
    s!"__attribute__((noipa)) static void vcheck{k}(va_list *a, va_list *b, void *ret) \{\n" ++
    s!"  int bad = 0;\n  CHECK(a64_cap.sp % 16 == 0, \"{test}\", \"sp not 16-byte aligned at vcheck's entry\");\n" ++
    s!"  CHECK(a64_ecap.sp % 16 == 0, \"{test}\", \"sp not 16-byte aligned at the generated callee's entry\");\n" ++
    entry "a" ++ entry "b" ++
    reads "*a" 1 ++ "  va_list cp; va_copy(cp, *b);\n" ++ reads "*b" 2 ++ reads "cp" 4 ++
    s!"  va_end(cp);\n  vbad{k} = bad;\n" ++
    -- No copy for a size-0 result, whose `ret` is null.
    (if retSize > 0 then s!"  memcpy(ret, &r{k}, sizeof r{k});\n" else "  (void)ret;\n") ++ "}\n"
  c := c ++ s!"static void testC{k}(void) \{\n  init{k}();\n  vbad{k} = -1;\n" ++
    s!"  a64_btarget = (void *)vcheck{k};\n  a64_etarget = (void *){name};\n  a64_gen = (void *){name};\n" ++
    (if g.ret.isSome then s!"  {retName g} got = " else "  ") ++
    s!"(({retName g} (*)({paramList g false})){callM.skewM m "a64_estub"})({callArgs k g});\n" ++
    s!"  CHECK(vbad{k} == 0, \"{test}\", \"va_arg values\");\n"
  if g.ret.isSome then
    c := c ++ s!"  CHECK(!cmpmask(&got, &r{k}, sizeof got, mr{k}), \"{test}\", \"result\");\n"
  c := c ++ "}\n"
  return { asm, c, cfi, names := #[name] }

/-- One test: its values, then each direction. -/
def emitTest (m : Mutation) (t : Test) : Except String Out := do
  let g := t.g
  let lay ← throwE t.name (classifyM m (g.ret.map (·.ty)) (g.params.map (·.ty)) g.variadic
    (g.unnamed.map (·.ty)))
  -- The stubs capture `A64_STK` (512) bytes of stack arguments.
  if lay.l.stackSize > 512 then throw s!"{t.name}: {lay.l.stackSize} bytes of stack arguments"
  let a ← emitA m t lay
  let b ← emitB m t lay
  let mut c := s!"/* test {t.k} ({t.name}): {String.intercalate "; " (lay.l.args.zipIdx.map fun (a, i) => s!"{i}: {locName a}")}; stack {lay.l.stackSize} */\n" ++
    emitValues t.k g ++ a.c ++ emitR t lay ++ b.c
  let mut runs := s!"  a64_run(\"A{t.k}\", testA{t.k});\n  a64_run(\"R{t.k}\", testR{t.k});\n" ++
    s!"  a64_run(\"B{t.k}\", testB{t.k});\n"
  let mut out : Out := { asm := a.asm ++ b.asm, cfi := a.cfi ++ b.cfi, names := a.names ++ b.names }
  if g.variadic then
    let named ← throwE t.name (classifyM m (g.ret.map (·.ty)) (g.params.map (·.ty)) true)
    let cc ← emitC m t lay named
    c := c ++ cc.c
    runs := runs ++ s!"  a64_run(\"C{t.k}\", testC{t.k});\n"
    out := { out with asm := out.asm ++ cc.asm, cfi := out.cfi ++ cc.cfi, names := out.names ++ cc.names }
  return { out with c := c ++ s!"static void run{t.k}(void) \{\n{runs}}\n" }

/-! ## The oracle's cases -/

def emitOracle (m : Mutation) (j : Nat) (id : String) (ty : CType) : String := Id.run do
  let tn := if ty matches .agg .union .. then s!"union {id}" else s!"struct {id}"
  -- The classifier's verdict, at the first position before a sentinel long.
  let verdict : String × Nat :=
    if refuses m ty then ("OC_FP", 0) else
    match classifyM m none [ty, .long] with
    | .ok lay => match lay.l.args with
      | a :: _ => match a.loc with
        | .regs [] => ("OC_NONE", 0)
        | .regs rs => ("OC_GP", rs.length)
        | _ => ("OC_REF", 0)
      | [] => ("OC_NONE", 0)
    | .error _ => ("OC_FP", 0)
  let mask := maskOf ty
  let xm := mask.mapIdx fun i b => if (boolOffs ty).contains i then 1 else b
  let bools := String.join ((boolOffs ty).map fun o => s!"  ((unsigned char *)&ov{j}_0)[{o}] &= 1;\n")
  return s!"static {tn} ov{j}_0, ov{j}_1;\n" ++ maskDef s!"om{j}" ty ++
    s!"static const unsigned char ox{j}[] = {cArray xm};\n" ++
    s!"_Static_assert(sizeof({tn}) <= A64_OC_MAX, \"{tn} is too large for the oracle\");\n" ++
    s!"__attribute__((noipa)) static void of{j}({tn} a, long s) \{ memcpy(a64_oc_got, &a, sizeof a); a64_oc_s = s; }\n" ++
    s!"static void oracle{j}(void) \{\n  fillpat(&ov{j}_0, sizeof ov{j}_0, {7000 + j}u);\n{bools}" ++
    s!"  for (size_t i = 0; i < sizeof ov{j}_0; i++) ((unsigned char *)&ov{j}_1)[i] = ((unsigned char *)&ov{j}_0)[i] ^ ox{j}[i];\n" ++
    s!"  static const struct oc_case c = \{\"{tn}\", (void (*)(void))of{j}, sizeof({tn}), om{j}, &ov{j}_0, &ov{j}_1, {verdict.1}, {verdict.2}};\n" ++
    "  a64_oracle(&c);\n}\n"

/-! ## Driver -/

def header : String :=
  "/* Generated by tests/A64CallsHarness.lean; do not edit. */\n#include \"harness.h\"\n\n"

def chunkSize : Nat := 40

def main (args : List String) : IO UInt32 := do
  let (mutation, args) ← match args with
    | "--mutate" :: mname :: rest => match Mutation.ofString mname with
      | some mu => pure (mu, rest)
      | none => do IO.eprintln s!"a64-calls-harness: unknown mutation {mname}"; return 2
    | _ => pure (Mutation.none, args)
  let [dir, seedS, countS] := args
    | IO.eprintln "usage: a64-calls-harness [--mutate M] DIR SEED COUNT"; return 2
  let (some seed, some count) := (seedS.toNat?, countS.toNat?)
    | IO.eprintln "a64-calls-harness: SEED and COUNT must be numbers"; return 2
  let gen : GenM (List Test) := do
    let fixed ← fixedSigs mutation
    let mut tests := #[]
    for (nm, g) in fixed do
      tests := tests.push { name := nm, k := tests.size, g, eA := ← genExtra, eB := ← genExtra,
                            eC := ← genExtra }
    for _ in [0:count] do
      let g ← genSig mutation
      tests := tests.push { name := s!"random", k := tests.size, g, eA := ← genExtra,
                            eB := ← genExtra, eC := ← genExtra }
    return tests.toList
  let st0 : GenState := { rng := (seed.toUInt64 * 0x9E3779B97F4A7C15) ||| 1 }
  let (tests, st) := gen.run st0
  for t in tests do
    if t.name.startsWith "acc" then
      if let .error e := acceptanceCheck t.name t.g then
        IO.eprintln s!"a64-calls-harness: {e}"; return 1
    -- `va_start`'s last named parameter must have a type its default promotion leaves
    -- unchanged (C11 7.16.1.4).
    if t.g.variadic then
      match (t.g.params.getLast?.map (·.ty) : Option CType) with
      | some (.scalar s) =>
        if s matches .bool | .int .b1 _ | .int .b2 _ | .float then
          IO.eprintln s!"a64-calls-harness: test {t.k} ({t.name}): the last named parameter of a variadic function is a promotable {t.g.params.getLast!.name}"
          return 1
      | _ => pure ()
  let defs := String.join st.defs.toList
  IO.FS.createDirAll dir
  let mut asm := ""
  let mut cfi : Array String := #[]
  let mut names : Array String := #[]
  let mut runs : Array String := #[]
  let mut file := 0
  let mut body := ""
  let mut inFile := 0
  let mut fileRuns := ""
  for t in tests do
    match emitTest mutation t with
    | .error e => IO.eprintln s!"a64-calls-harness: test {t.k}: {e}"; return 1
    | .ok o =>
      asm := asm ++ o.asm
      cfi := cfi ++ o.cfi
      names := names ++ o.names
      body := body ++ o.c
      fileRuns := fileRuns ++ s!"  run{t.k}();\n"
      inFile := inFile + 1
      if inFile = chunkSize then
        IO.FS.writeFile s!"{dir}/calls{file}.c" (header ++ defs ++ body ++
          s!"void run_calls{file}(void) \{\n{fileRuns}}\n")
        runs := runs.push s!"run_calls{file}"
        file := file + 1
        body := ""; fileRuns := ""; inFile := 0
  if inFile > 0 then
    IO.FS.writeFile s!"{dir}/calls{file}.c" (header ++ defs ++ body ++
      s!"void run_calls{file}(void) \{\n{fileRuns}}\n")
    runs := runs.push s!"run_calls{file}"
    file := file + 1
  -- The oracle's candidates.
  let mut oc := header ++ defs
  let mut ocRuns := ""
  for ((id, ty), j) in st.candidates.toList.zipIdx do
    oc := oc ++ emitOracle mutation j id ty
    ocRuns := ocRuns ++ s!"  a64_run(\"O\", oracle{j});\n"
  IO.FS.writeFile s!"{dir}/oracle.c" (oc ++ s!"void run_oracle(void) \{\n{ocRuns}}\n")
  runs := runs.push "run_oracle"
  let checks := String.join st.layoutChecks.toList
  IO.FS.writeFile s!"{dir}/main.c" (header ++ defs ++
    String.join (runs.toList.map fun r => s!"void {r}(void);\n") ++
    "static void layout(void) {\n" ++ checks ++ "}\n" ++
    s!"int run_all(void) \{\n  a64_replay_skew = {if mutation == .spSkew then 8 else 0};\n" ++
    "  a64_run(\"layout\", layout);\n" ++
    String.join (runs.toList.map fun r => s!"  {r}();\n") ++ "  return 0;\n}\n")
  IO.FS.writeFile s!"{dir}/gen.s" (asm ++ "\t.section .note.GNU-stack,\"\",@progbits\n")
  IO.FS.writeFile s!"{dir}/gen.cfi" (String.join (cfi.toList.map (· ++ "\n")))
  IO.FS.writeFile s!"{dir}/gen.names" (String.join (names.toList.map (· ++ "\n")))
  IO.println s!"a64-calls-harness: {tests.length} signatures ({(tests.filter (·.g.variadic)).length} variadic), {st.candidates.size} oracle candidates, {names.size} generated functions, {file} chunks"
  return 0

end A64CallsHarness

def main (args : List String) : IO UInt32 := A64CallsHarness.main args
