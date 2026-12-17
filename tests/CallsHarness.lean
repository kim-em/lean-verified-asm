/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Call.Varargs
import ElfOut
import Kraken.X64.PrintATT
import X86Asm.Interface

/-!
# Generator of the calls and varargs harnesses

`lake exe calls-harness [--mutate] DIR SEED COUNT VCOUNT` writes C and assembly files to
`DIR` (`--mutate` predicts deliberately wrong locations, to check the checks); the
driver `tests/calls-harness.sh` compiles them with GCC, links them with `tests/calls/` and
runs them. Every type is laid out with `Call.Layout` and the C code asserts that GCC agrees
(`sizeof`, `_Alignof`, `offsetof`, and the bytes of every named bit-field). Then, for every
signature, the classifier's prediction (`Call.classify`) is checked against GCC:

* **A (GCC calls the layout).** A C caller calls the recording stub through a pointer of the
  signature's type. Every argument eightbyte must be in the predicted register or stack slot,
  `%al` must be the predicted count, `%rsp` must have the predicted alignment, and the
  returned value, which the stub produces from the predicted locations, must arrive intact.
* **B (the layout calls GCC).** The trampoline loads the predicted registers and stack slots
  and calls a GCC-compiled function of the signature, which checks every parameter (and,
  for variadic signatures, reads the unnamed ones with `va_arg`); its result must be in the
  predicted locations.
* **C (varargs).** An assembly variadic function, printed from Kraken instructions, runs the
  save-area prologue (`Varargs.spill`), initialises two `va_list`s with `Varargs.start` and
  passes them to a GCC-compiled function that reads every unnamed argument with `va_arg` from
  the first, and from the second and a `va_copy` of it.

Comparisons are of the meaningful bits only: padding, unnamed bit-fields and the six padding
bytes of `long double` are masked out.
-/

open X86Asm.Call VerifiedAsm.Call X86Asm.Varargs

namespace CallsHarness

/-! ## Random numbers (xorshift64*) -/

structure GenState where
  rng : UInt64
  nextId : Nat := 0
  defs : Array String := #[]
  layoutChecks : Array String := #[]

abbrev GenM := StateM GenState

def next : GenM UInt64 := modifyGet fun s =>
  let x : UInt64 := s.rng
  let x := x ^^^ (x >>> 12)
  let x := x ^^^ (x <<< 25)
  let x := x ^^^ (x >>> 27)
  (x * (2685821657736338717 : UInt64), { s with rng := x })

/-- Uniform in `[0, n)` (`0` when `n = 0`). -/
def rand (n : Nat) : GenM Nat := do
  if n = 0 then return 0
  return ((← next).toNat >>> 11) % n

/-- True with probability `p / 100`. -/
def chance (p : Nat) : GenM Bool := return (← rand 100) < p

def pick {α} [Inhabited α] (xs : List (Nat × α)) : GenM α := do
  let total := xs.foldl (· + ·.1) 0
  let mut r ← rand total
  for (w, x) in xs do
    if r < w then return x
    r := r - w
  return default

def freshId : GenM Nat := modifyGet fun s => (s.nextId, { s with nextId := s.nextId + 1 })

/-! ## Generated C types -/

/-- Leaves that need a valid value rather than random bytes. -/
inductive Fix where
  | bool | ld | cld
  deriving Inhabited

/-- A C type with its layout, its C spelling and the paths of the leaves that need fixing. -/
structure GType where
  ty : CType
  name : String
  fixes : List (String × Fix) := []
  /-- Can be used as an array element or member (no flexible array member). -/
  nestable : Bool := true
  deriving Inhabited

def IntSize.cName : IntSize → Bool → String
  | .b1, true => "signed char" | .b1, false => "unsigned char"
  | .b2, true => "short" | .b2, false => "unsigned short"
  | .b4, true => "int" | .b4, false => "unsigned int"
  | .b8, true => "long" | .b8, false => "unsigned long"

/-- The C type of a bit-field's declared type. -/
def BitUnit.cName : BitUnit → Bool → String
  | .b1, s => IntSize.cName .b1 s | .b2, s => IntSize.cName .b2 s
  | .b4, s => IntSize.cName .b4 s | .b8, s => IntSize.cName .b8 s
  | .b16, true => "__int128" | .b16, false => "unsigned __int128"

def scalarG (s : Scalar) : GType :=
  let name := match s with
    | .bool => "_Bool" | .int sz sg => IntSize.cName sz sg
    | .int128 true => "__int128" | .int128 false => "unsigned __int128"
    | .ptr => "void *" | .float => "float" | .double => "double"
    | Scalar.longDouble => "long double" | .float128 => "__float128"
    | .complexFloat => "_Complex float" | .complexDouble => "_Complex double"
    | Scalar.complexLongDouble => "_Complex long double"
  let fixes := match s with
    | .bool => [("", Fix.bool)] | Scalar.longDouble => [("", .ld)] | Scalar.complexLongDouble => [("", .cld)]
    | _ => []
  { ty := .scalar s, name, fixes }

/-- Member declarations of generated aggregates. -/
inductive GField where
  | ty (t : GType)
  | arr (t : GType) (n : Nat)
  /-- A multidimensional array `t name[d₀][d₁]…`. -/
  | arrs (t : GType) (dims : List Nat)
  /-- `[]`: a flexible array member, last. -/
  | fam (t : GType)
  | bf (u : BitUnit) (signed : Bool) (width : Nat) (named : Bool)
  deriving Inhabited

def GField.decl : GField → Decl
  | .ty t => .field t.ty
  | .arr t n => .field (.array t.ty n 0)
  | .arrs t ds => .field (ds.foldr (fun n e => .array e n 0) t.ty)
  | .fam t => .flexible t.ty
  | .bf u s w n => .bitfield u s w n

/-- The bytes of a `size`-byte object covered by bits `[bo, bo + w)`, as byte masks. -/
def bitMask (size bo w : Nat) : Array Nat := Id.run do
  let mut m := Array.replicate size 0
  for b in [bo:bo + w] do
    if b / 8 < size then m := m.modify (b / 8) (· ||| (1 <<< (b % 8)))
  return m

def orAt (m : Array Nat) (off : Nat) (n : Array Nat) : Array Nat := Id.run do
  let mut m := m
  for i in [0:n.size] do
    if off + i < m.size then m := m.modify (off + i) (· ||| n[i]!)
  return m

mutual
/-- The meaningful bits of each byte of an object. -/
def maskOf : CType → Array Nat
  | .scalar Scalar.longDouble => (Array.replicate 10 255) ++ Array.replicate 6 0
  | .scalar Scalar.complexLongDouble =>
      (Array.replicate 10 255) ++ Array.replicate 6 0 ++ Array.replicate 10 255 ++ Array.replicate 6 0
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

def cArray (xs : Array Nat) : String :=
  "{" ++ ", ".intercalate (xs.toList.map toString) ++ (if xs.isEmpty then "0" else "") ++ "}"

/-- Define an aggregate: emit its C definition and the layout checks. -/
def mkAgg (kind : AggKind) (fields : List GField) (packed : Bool) (minAlign : Nat) :
    GenM GType := do
  let id ← freshId
  let tag := s!"{if kind = .struct then "struct" else "union"} t{id}"
  let decls := fields.map GField.decl
  let ty := match kind with
    | .struct => Layout.struct .amd64 decls packed minAlign
    | .union => Layout.union .amd64 decls packed minAlign
  let attrs := (if packed then ["packed"] else []) ++
    (if minAlign > 1 then [s!"aligned({minAlign})"] else [])
  let attr := if attrs.isEmpty then "" else s!"__attribute__(({", ".intercalate attrs})) "
  let mut body := ""
  let mut fixes : List (String × Fix) := []
  let mut checks := s!"  _Static_assert(sizeof({tag}) == {ty.size}, \"size t{id}\");\n" ++
    s!"  _Static_assert(_Alignof({tag}) == {ty.align}, \"align t{id}\");\n"
  let members := match ty with | .agg _ _ _ ms _ => ms | _ => []
  let mut i := 0
  for (f, m) in fields.zip members do
    let fname := s!"f{i}"
    match f, m with
    | .ty t, .field off _ _ _ =>
        body := body ++ s!"  {t.name} {fname};\n"
        fixes := fixes ++ t.fixes.map fun (p, k) => (s!".{fname}{p}", k)
        checks := checks ++ s!"  _Static_assert(offsetof({tag}, {fname}) == {off}, \"off t{id}.{fname}\");\n"
    | .arr t n, .field off _ _ _ =>
        body := body ++ s!"  {t.name} {fname}[{n}];\n"
        for j in [0:n] do
          fixes := fixes ++ t.fixes.map fun (p, k) => (s!".{fname}[{j}]{p}", k)
        checks := checks ++ s!"  _Static_assert(offsetof({tag}, {fname}) == {off}, \"off t{id}.{fname}\");\n"
    | .arrs t ds, .field off _ _ _ =>
        body := body ++ s!"  {t.name} {fname}{String.join (ds.map fun n => s!"[{n}]")};\n"
        let idx := ds.foldr (fun n acc => (List.range n).flatMap fun j => acc.map (s!"[{j}]" ++ ·))
          [""]
        for j in idx do
          fixes := fixes ++ t.fixes.map fun (p, k) => (s!".{fname}{j}{p}", k)
        checks := checks ++ s!"  _Static_assert(offsetof({tag}, {fname}) == {off}, \"off t{id}.{fname}\");\n"
    | .bf u s w named, .bitfield _ _ bo _ _ _ =>
        if named then
          body := body ++ s!"  {BitUnit.cName u s} {fname} : {w};\n"
          let m := bitMask ty.size bo w
          -- All ones: `~0ul` has only 64 bits, too few for an unsigned `__int128` bit-field.
          let ones := if s then "-1" else if u == .b16 then "~(unsigned __int128)0" else "~0ul"
          checks := checks ++
            s!"  \{ {tag} x; memset(&x, 0, sizeof x); x.{fname} = {ones}; " ++
            s!"static const unsigned char m[] = {cArray m}; " ++
            s!"CHECK(memcmp(&x, m, sizeof x) == 0, \"layout t{id}\", \"bit-field {fname}\"); }\n"
        else
          body := body ++ s!"  {BitUnit.cName u s} : {w};\n"
    | _, _ => pure ()
    i := i + 1
  -- A flexible array member is last and has no `Member`.
  if let some (.fam t) := fields.getLast? then
    body := body ++ s!"  {t.name} f{fields.length - 1}[];\n"
  modify fun s => { s with
    defs := s.defs.push s!"{if kind = .struct then "struct" else "union"} {attr}t{id} \{\n{body}};\n",
    layoutChecks := s.layoutChecks.push checks }
  let nestable := !fields.any fun | .fam _ => true | _ => false
  return { ty, name := tag, fixes, nestable }

/-! ## Random types -/

def genScalar (promoted : Bool) : GenM Scalar :=
  if promoted then
    pick [(4, .int .b4 true), (1, .int .b4 false), (4, .int .b8 true), (2, .ptr), (5, .double),
      (1, Scalar.longDouble), (1, .int128 true), (1, .float128), (1, .complexFloat),
      (1, .complexDouble), (1, Scalar.complexLongDouble)]
  else
    pick [(3, .int .b1 true), (1, .int .b1 false), (2, .int .b2 true), (4, .int .b4 true),
      (1, .int .b4 false), (4, .int .b8 true), (2, .ptr), (1, .bool), (5, .float), (5, .double),
      (1, Scalar.longDouble), (1, .int128 true), (1, .float128), (1, .complexFloat),
      (1, .complexDouble), (1, Scalar.complexLongDouble)]

/-- A random aggregate whose members come from `child`. -/
def genAggWith (child : GenM GType) (top : Bool) : GenM GType := do
  let kind ← pick [(3, AggKind.struct), (1, .union)]
  let n ← pick [(1, 0), (4, 1), (6, 2), (5, 3), (3, 4), (2, 5)]
  let mut fields : Array GField := #[]
  for _ in [0:n] do
    let r ← rand 100
    if r < 15 then
      let u ← pick [(1, BitUnit.b1), (1, .b2), (3, .b4), (2, .b8)]
      let w ← rand (8 * u.bytes + 1)
      let named := w > 0 && !(← chance 10)
      fields := fields.push (.bf u (← chance 70) w named)
    else if r < 27 then
      let t ← child
      let n ← pick [(2, 0), (4, 1), (4, 2), (2, 3), (1, 4)]
      -- Some arrays are two-dimensional (zero-length in either dimension).
      if ← chance 25 then
        fields := fields.push (.arrs t [n, ← pick [(2, 0), (3, 1), (3, 2), (1, 4)]])
      else
        fields := fields.push (.arr t n)
    else
      fields := fields.push (.ty (← child))
  -- C leaves aggregates without named members undefined (C11 6.7.2.1p8), and GCC treats
  -- those whose named members all have size 0 as empty, inconsistently between versions (and,
  -- in GCC 11, between registers and the stack). Only GNU empty structs are kept.
  let hasData := fields.any fun
    | .ty t => t.ty.size > 0 | .arr t n => t.ty.size * n > 0
    | .arrs t ds => t.ty.size * ds.foldl (· * ·) 1 > 0 | .bf _ _ w named => named && w > 0
    | .fam _ => false
  if n > 0 && !hasData then
    fields := fields.push (.ty (scalarG (.int .b4 true)))
  -- GCC 11 crashes (an internal compiler error) passing a size-0 structure with a flexible
  -- array member, so one is only added after some data.
  if top && kind = .struct && n > 0 && (← chance 6) then
    fields := fields.push (.fam (scalarG (← genScalar false)))
  let packed ← chance 10
  let minAlign ← pick [(40, 1), (2, 16), (1, 32)]
  mkAgg kind fields.toList packed minAlign

/-- A random member type, nested at most `depth` aggregates deep. -/
def genType : Nat → GenM GType
  | 0 => return scalarG (← genScalar false)
  | d + 1 => do
    if ← chance 45 then return scalarG (← genScalar false)
    genAggWith (genType d) false

/-- A random argument or return type: scalars and aggregates, never arrays. Unnamed
(`promoted`) arguments avoid aggregates that are 16-byte aligned and passed in registers:
GCC 11's `va_arg` for them at `-O2` copies the register save area with a misaligned
`movdqa` and faults, even with a GCC-compiled caller (reproducer in docs/CALLS.md). -/
def genArg (promoted : Bool) : GenM GType := do
  if ← chance 40 then return scalarG (← genScalar promoted)
  let t ← genAggWith (genType 1) true
  if promoted && t.ty.align ≥ 16 && (classifyType t.ty).all ArgClass.regPassable then
    return scalarG (.int .b8 true)
  return t

/-! ## Signatures -/

structure GSig where
  ret : Option GType
  params : List GType
  variadic : Bool
  unnamed : List GType
  /-- The call-site stack alignment, when known independently of the classifier. -/
  stackAlign : Option Nat := none
  deriving Inhabited

def GSig.sig (s : GSig) : Signature := ⟨s.ret.map (·.ty), s.params.map (·.ty), s.variadic⟩

def genSig : GenM GSig := do
  let ret ← if ← chance 15 then pure none else some <$> genArg false
  let variadic ← chance 25
  let np ← rand (if variadic then 9 else 12)
  let np := if variadic then np + 1 else np
  let mut params := #[]
  for _ in [0:np] do params := params.push (← genArg false)
  let mut unnamed := #[]
  if variadic then
    for _ in [0:← rand 8] do unnamed := unnamed.push (← genArg true)
  -- Sentinels after the interesting arguments expose a wrongly consumed register.
  if !variadic && (← chance 50) then
    params := params ++ #[scalarG (.int .b8 true), scalarG .double]
  return { ret, params := params.toList, variadic, unnamed := unnamed.toList }

def s (fs : List GField) (packed := false) (al := 1) : GenM GType := mkAgg .struct fs packed al
def u (fs : List GField) : GenM GType := mkAgg .union fs false 1
def sc := scalarG
def L := sc (.int .b8 true)
def I := sc (.int .b4 true)
def D := sc .double
def F := sc .float
def C := sc (.int .b1 true)

/-- Boundary cases, always included. -/
def boundary : GenM (List GSig) := do
  let dl ← s [.ty D, .ty L]
  let ld' ← s [.ty L, .ty D]
  let fid ← s [.ty F, .ty I, .ty D]
  let ffi ← s [.ty F, .ty F, .ty I]
  let c17 ← s [.arr C 17]
  let c16 ← s [.arr C 16]
  let uf ← u [.ty F, .ty I]
  let ud ← u [.ty D, .ty L]
  let uff ← u [.arr F 2, .ty D]
  let f3 ← s [.arr F 3]
  let f4 ← s [.arr F 4]
  let ff ← s [.ty F, .ty F]
  let nest ← s [.ty ff, .ty D]
  let ll ← s [.ty L, .ty L]
  let dd ← s [.ty D, .ty D]
  let lll ← s [.ty L, .ty L, .ty L]
  let a16 ← s [.ty L] (al := 16)
  let a32 ← s [.ty L] (al := 32)
  let a64 ← s [.ty D] (al := 64)
  -- Zero-length arrays of two-eightbyte elements, inside an eightbyte; packed arrays whose
  -- later elements are misaligned.
  let zl1 ← s [.ty F, .arr (← s [.arr F 2, .ty I]) 0, .ty F]
  let zl2 ← s [.ty F, .arr (← s [.ty F, .ty I]) 0, .ty F]
  let zl3 ← s [.ty F, .arr (← s [.ty I, .ty F]) 0, .ty F]
  -- A zero-length array of `float[4]` at byte 4 (MEMORY), and three zero-length arrays of
  -- `int` there (INTEGER).
  let zl4 ← s [.ty F, .arrs F [0, 4], .ty F]
  let zl5 ← s [.ty F, .arrs I [3, 0], .ty F]
  -- Padding of one union member under data of another (`GccRule.unionPaddingOverlap`).
  let fd ← s [.ty F, .ty D]
  let upad ← u [.ty fd, .arr F 4]
  let upad2 ← u [.ty (← s [.ty D, .ty F]), .arr F 4]
  let pkI ← s [.ty I, .ty C] (packed := true)
  let pkArr ← s [.arr pkI 2]
  let pkArr3 ← s [.arr (← s [.ty D, .ty C] (packed := true)) 3]
  let empty ← s []
  let fam ← s [.ty I, .fam D]
  let pk ← s [.ty C, .ty I] (packed := true)
  let pkb ← s [.ty C, .bf .b8 true 60 true] (packed := true)
  let ub ← s [.ty D, .bf .b4 true 32 false]
  let ldS ← s [.ty (sc Scalar.longDouble)]
  let uLdC ← u [.ty (sc Scalar.longDouble), .arr C 16]
  let q ← s [.ty (sc .float128)]
  let uq ← u [.ty (sc .float128), .ty L]
  let ls := List.replicate
  let sig (r : Option GType) (ps : List GType) (v := false) (un : List GType := []) : GSig :=
    { ret := r, params := ps, variadic := v, unnamed := un }
  return [
    sig (some dl) [dl, ld', fid, ffi], sig (some ld') [ld'], sig (some fid) [fid],
    sig (some ffi) [ffi], sig (some c17) [c17, L], sig (some c16) [c16, c16, c16, L],
    sig (some uf) [uf, ud, uff], sig (some ud) [ud], sig (some uff) [uff],
    sig (some f3) [f3, f4], sig (some f4) [f4], sig (some nest) [nest, nest],
    -- exhaustion and rollback
    sig none (ls 5 L ++ [ll, L]), sig none (ls 7 D ++ [dd, D]), sig none (ls 6 L ++ [dl, D]),
    sig none (ls 8 D ++ [dl, L]), sig none (ls 5 L ++ [sc (.int128 true), L]),
    sig none (ls 6 L ++ [I, sc (.int128 true)]), sig none (ls 6 L ++ [sc (.int128 true), L]), sig none (ls 5 L ++ [dl, ld', D]),
    sig (some lll) (ls 6 L), sig (some lll) (ls 5 L ++ [ll, L]),
    -- variadic
    sig none [I] true [D, D, L, dl], sig none (ls 7 L) true [L, D, dl],
    sig none (ls 8 L) true [L, D], sig none (ls 8 D) true [D, L, dd],
    sig (some lll) [D] true [D, lll, L], sig none [I] true (ls 10 D),
    sig none [I] true [sc Scalar.longDouble, D, sc (.int128 true), L, sc .float128],
    -- x87, __int128, _Float128
    sig (some (sc Scalar.longDouble)) [sc Scalar.longDouble, I, sc Scalar.longDouble],
    sig (some (sc Scalar.complexLongDouble)) [sc Scalar.complexLongDouble, D],
    sig (some ldS) [ldS], sig (some uLdC) [uLdC], sig (some (sc .float128)) [sc .float128, q, uq],
    sig (some q) [q], sig (some uq) [uq], sig (some (sc .complexFloat)) [sc .complexFloat],
    sig (some (sc .complexDouble)) [sc .complexDouble, sc .complexDouble],
    sig (some (sc (.int128 true))) [sc (.int128 true), I, sc (.int128 true)],
    -- alignment, empty, flexible, packed, unnamed bit-fields
    { sig (some a16) [a16, I, a32, I, a64] with stackAlign := some 64 },
    { sig none (ls 6 L ++ [I, a16, I, a32]) with stackAlign := some 32 },
    { sig none (ls 6 L ++ [I, a16]) with stackAlign := some 16 },
    { sig none (ls 6 L ++ [a32]) true [I] with stackAlign := some 32 },
    sig (some empty) [I, empty, I, empty], sig none [fam, fam], sig (some pk) [pk, pkb],
    sig (some pkb) [pkb], sig (some ub) [ub, ub],
    sig (some zl1) [zl1, zl2, zl3], sig (some zl2) [zl2], sig (some zl3) [zl3],
    sig (some zl4) [zl4, zl5], sig (some zl5) [zl5],
    sig (some upad) [upad, upad2], sig (some upad2) [upad2],
    sig (some pkArr) [pkArr, pkArr3, I], sig (some pkArr3) [pkArr3],
    -- Mixed classes, a hidden return pointer and a spilled argument together: `dl` takes
    -- %xmm0 and %rsi, the next `dl` finds no INTEGER register and goes on the stack, and the
    -- `double` after it still gets %xmm1.
    sig (some lll) [dl, L, L, L, L, dl, D], sig (some lll) [dl] true [L, L, L, L, dl, D] ]

/-! ## C code -/

/-- A statement storing a valid value of the leaf at `lv`. It copies only the value's
meaningful bytes: storing through a union member would make the other bytes unspecified. -/
def fixStmt (lv : String) (k : Fix) (seed : Nat) : String :=
  match k with
  | .bool => s!"  \{ _Bool t = 1; memcpy(&{lv}, &t, 1); }\n"
  | .ld => s!"  \{ long double t = (long double){seed}.25L; memcpy(&{lv}, &t, 10); }\n"
  | .cld =>
      s!"  \{ _Complex long double t = __builtin_complex((long double){seed}.5L, (long double)-{seed}.75L); " ++
      s!"memcpy(&{lv}, &t, 10); memcpy((char *)&{lv} + 16, (char *)&t + 16, 10); }\n"

/-- Statements initialising variable `v` of type `t` with seed `seed`. -/
def initVar (v : String) (t : GType) (seed : Nat) : String :=
  s!"  fillpat(&{v}, sizeof {v}, {seed}u);\n" ++
    String.join (t.fixes.map fun (p, k) => fixStmt s!"{v}{p}" k seed)

def maskName (k : Nat) (i : String) : String := s!"m{k}_{i}"

def maskDef (k : Nat) (i : String) (t : CType) : String :=
  s!"static const unsigned char {maskName k i}[] = {cArray (maskOf t)};\n"

def regExpr (base : String) (l : Loc) (forRet : Bool) : String :=
  match l with
  | .gpr r =>
      let idx := if forRet then (match r with | .rax => 0 | _ => 1) else
        match r with | .rdi => 0 | .rsi => 1 | .rdx => 2 | .rcx => 3 | .r8 => 4 | _ => 5
      s!"&{base}.gp[{idx}]"
  | .xmm i => s!"{base}.xmm[{i}]"
  | .st i => s!"{base}.st[{i}]"

def locName (l : Loc) (forRet : Bool) : String :=
  match l with
  | .gpr r => if forRet then (match r with | .rax => "rax" | _ => "rdx") else r.name
  | .xmm i => s!"xmm{i}"
  | .st i => s!"st{i}"

/-- Checks that the value `v` (mask `m`) is in pieces of `base`. -/
def checkPieces (test what base v m : String) (ps : List Piece) (forRet : Bool) : String :=
  String.join <| ps.map fun p =>
    s!"  CHECK(!cmpmask({regExpr base p.loc forRet}, (char *)&{v} + {p.offset}, {p.size}, {m} + {p.offset}), " ++
      s!"\"{test}\", \"{what} in {locName p.loc forRet}\");\n"

/-- Stores the pieces of `v` into the registers of `base`. -/
def loadPieces (base v : String) (ps : List Piece) (forRet : Bool) : String :=
  String.join <| ps.map fun p =>
    s!"  memcpy({regExpr base p.loc forRet}, (char *)&{v} + {p.offset}, {p.size});\n"

def paramList (sig : GSig) (named : Bool) : String :=
  let ps := sig.params.zipIdx.map fun (t, i) => if named then s!"{t.name} p{i}" else t.name
  let ps := if sig.variadic then ps ++ ["..."] else ps
  if ps.isEmpty then "void" else ", ".intercalate ps

def retName (sig : GSig) : String := (sig.ret.map (·.name)).getD "void"

def nx87 (ret : RetLoc) : Nat := match ret with
  | .regs ps => (ps.filter fun p => match p.loc with | .st _ => true | _ => false).length
  | _ => 0

def className : ArgClass → String
  | .noClass => "NO_CLASS" | .integer => "INTEGER" | .sse => "SSE" | .sseUp => "SSEUP"
  | .x87 => "X87" | .x87Up => "X87UP" | .complexX87 => "COMPLEX_X87" | .memory => "MEMORY"

def piecesName (ps : List Piece) : String :=
  " ".intercalate (ps.map fun p => s!"{locName p.loc false}[{p.offset},{p.size}]")

/-- The prediction, as a comment in the generated code. -/
def summary (l : CallLayout) : String :=
  let cls (cs : List ArgClass) := "(" ++ " ".intercalate (cs.map className) ++ ")"
  let ret := match l.ret with
    | .void => "void" | .memory => "memory" | .regs ps => piecesName ps
  let args := l.args.zipIdx.map fun (a, i) =>
    s!"{i}:{cls a.classes}" ++ match a.loc with
      | .regs ps => piecesName ps
      | .stack off => s!"stack {off}"
  s!"ret {cls l.retClasses} {ret}; " ++ "; ".intercalate args ++
    s!"; stack {l.stackSize} align {l.stackAlign} al {l.al}"

/-- A deliberately wrong layout, for checking that the harness detects errors: `%r8` and
`%r9` and the SSE registers are permuted, stack slots move by 8, and `%al` is off by one.
(`%rdi`, which may carry the hidden return pointer, is kept, so the run doesn't crash.) -/
def mutate (l : CallLayout) : CallLayout :=
  let loc : Loc → Loc
    | .gpr .r8 => .gpr .r9 | .gpr .r9 => .gpr .r8 | .xmm i => .xmm ((i + 1) % 8) | x => x
  let piece (p : Piece) : Piece := { p with loc := loc p.loc }
  { l with
    args := l.args.map fun a => { a with loc := match a.loc with
      | .regs ps => .regs (ps.map piece)
      | .stack off => .stack (off + 8) }
    al := l.al.map (· + 1) }

/-- Test `k`: values, masks, direction A and direction B. -/
def emitTest (mutated : Bool) (k : Nat) (g : GSig) : String := Id.run do
  let l := classify g.sig (g.unnamed.map (·.ty))
  let l := if mutated then mutate l else l
  let all := g.params ++ g.unnamed
  let test := s!"call{k}"
  let mut out := s!"/* {test}: {summary l} */\n"
  -- values and masks
  for (t, i) in all.zipIdx do
    out := out ++ s!"static {t.name} v{k}_{i};\n" ++ maskDef k (toString i) t.ty
  if let some r := g.ret then
    out := out ++ s!"static {r.name} r{k};\n" ++ maskDef k "r" r.ty
  let init := String.join (all.zipIdx.map fun (t, i) => initVar s!"v{k}_{i}" t (1000 * k + i)) ++
    (match g.ret with | some r => initVar s!"r{k}" r (1000 * k + 999) | none => "")
  let args := ", ".intercalate (all.zipIdx.map fun (_, i) => s!"v{k}_{i}")
  let fnTy := s!"{retName g} (*)({paramList g false})"
  -- Direction A: GCC calls the recording stub.
  out := out ++ s!"static void testA{k}(void) \{\n  TRACE(\"{test}A\");\n{init}" ++
    "  memset(&stub_out, 0, sizeof stub_out); stub_sret_size = 0;\n"
  match l.ret with
  | .memory => out := out ++ s!"  stub_sret_size = sizeof r{k}; memcpy(stub_retmem, &r{k}, sizeof r{k});\n"
  | .regs ps => out := out ++ loadPieces "stub_out" s!"r{k}" ps true ++ s!"  stub_out.nx87 = {nx87 l.ret};\n"
  | .void => pure ()
  let call := s!"(({fnTy})rec_stub)({args})"
  if g.ret.isSome then
    out := out ++ s!"  {retName g} got = {call};\n"
  else
    out := out ++ s!"  {call};\n"
  for (a, i) in l.args.zipIdx do
    match a.loc with
    | .regs ps => out := out ++ checkPieces s!"{test}A" s!"arg {i}" "stub_in" s!"v{k}_{i}" (maskName k (toString i)) ps false
    | .stack off =>
        out := out ++ s!"  CHECK(!cmpmask(stub_in.stack + {off}, &v{k}_{i}, sizeof v{k}_{i}, {maskName k (toString i)}), " ++
          s!"\"{test}A\", \"arg {i} at stack {off}\");\n"
  if let some al := l.al then
    out := out ++ s!"  CHECK((stub_in.rax & 0xff) == {al}, \"{test}A\", \"%al\");\n"
  out := out ++ s!"  CHECK((stub_in.rsp + 8) % {l.stackAlign} == 0, \"{test}A\", \"stack alignment\");\n"
  -- The reported alignment against GCC's alignment of the stack arguments, and against the
  -- known value of boundary cases.
  let stackAligns := (all.zip l.args).filterMap fun (t, a) => match a.loc with
    | .stack _ => some s!"_Alignof({t.name})" | .regs _ => none
  let want := stackAligns.foldl (fun e x => s!"AMAX({e}, {x})") "16"
  out := out ++ s!"  CHECK({l.stackAlign} == {want}, \"{test}A\", \"reported stack alignment\");\n"
  if let some a := g.stackAlign then
    out := out ++ s!"  CHECK({l.stackAlign} == {a}, \"{test}A\", \"known stack alignment\");\n"
  if g.ret.isSome then
    out := out ++ s!"  CHECK(!cmpmask(&got, &r{k}, sizeof got, {maskName k "r"}), \"{test}A\", \"return value\");\n"
  out := out ++ "}\n"
  -- Direction B: the trampoline calls a GCC-compiled function.
  out := out ++ s!"static int bad{k};\n__attribute__((noipa)) static {retName g} fB{k}({paramList g true}) \{\n"
  for (_, i) in g.params.zipIdx do
    out := out ++ s!"  if (cmpmask(&p{i}, &v{k}_{i}, sizeof p{i}, {maskName k (toString i)})) bad{k} |= 1 << {min i 30};\n"
  if g.variadic then
    out := out ++ s!"  va_list ap; va_start(ap, p{g.params.length - 1});\n"
    for (t, j) in g.unnamed.zipIdx do
      let i := g.params.length + j
      out := out ++ s!"  \{ {t.name} x = va_arg(ap, {t.name}); if (cmpmask(&x, &v{k}_{i}, sizeof x, {maskName k (toString i)})) bad{k} |= 1 << {min i 30}; }\n"
    out := out ++ "  va_end(ap);\n"
  if g.ret.isSome then out := out ++ s!"  return r{k};\n"
  out := out ++ "}\n"
  out := out ++ s!"static void testB{k}(void) \{\n  TRACE(\"{test}B\");\n{init}" ++
    "  static struct regs in, out; memset(&in, 0, sizeof in); memset(&out, 0, sizeof out);\n"
  if g.ret.isSome && l.ret == .memory then
    out := out ++ s!"  static {retName g} buf; memset(&buf, 0, sizeof buf); in.gp[0] = (uint64_t)&buf;\n"
  for (a, i) in l.args.zipIdx do
    match a.loc with
    | .regs ps => out := out ++ loadPieces "in" s!"v{k}_{i}" ps false
    | .stack off => out := out ++ s!"  memcpy(in.stack + {off}, &v{k}_{i}, sizeof v{k}_{i});\n"
  out := out ++ s!"  in.nstack = {l.stackSize}; in.rax = {l.al.getD 0}; in.nx87 = {nx87 l.ret}; " ++
    s!"in.rsp = {l.stackAlign};\n" ++
    s!"  bad{k} = 0;\n  tramp(&in, (void *)fB{k}, &out);\n" ++
    s!"  CHECK(bad{k} == 0, \"{test}B\", \"parameters\");\n" ++
    s!"  if (bad{k}) printf(\"  bad parameters mask %#x\\n\", bad{k});\n"
  match l.ret with
  | .memory =>
      out := out ++ s!"  CHECK(out.gp[0] == (uint64_t)&buf, \"{test}B\", \"returned sret pointer\");\n" ++
        s!"  CHECK(!cmpmask(&buf, &r{k}, sizeof buf, {maskName k "r"}), \"{test}B\", \"return value in memory\");\n"
  | .regs ps => out := out ++ checkPieces s!"{test}B" "return value" "out" s!"r{k}" (maskName k "r") ps true
  | .void => pure ()
  out := out ++ "}\n"
  return out

/-! ## Varargs (direction C) -/

def ins (i : Instr) : Directive := .instr i
def r64 (r : Reg64) : Reg .W64 := .low r .W64

/-- The assembly of variadic function `vfun{k}`: frame, save area at `-176(%rbp)`, two
`va_list`s at `-200(%rbp)` and `-224(%rbp)`, the hidden return pointer saved at `-232(%rbp)`. -/
def vfunItems (mutated : Bool) (k : Nat) (g : GSig) : List (X86Asm.Item) :=
  -- x86-64's `Start.ofSignature` never fails (`Start.ofSignature_ok`).
  let st := (Start.ofSignature g.sig).toOption.getD default
  let st := if mutated then { st with gpOffset := st.gpOffset + 8 } else st
  let sret := (classify g.sig).sret
  let rbp : Addr := ⟨.rbp, 0⟩
  let body : Program :=
    [.label s!"vfun{k}",
     ins (.regular .W64 .W64 (.push (.reg (r64 .rbp))) false),
     ins (.regular .W64 .W64 (.mov (.reg (r64 .rbp)) (.reg (r64 .rsp))) false),
     ins (.regular .W64 .W64 (.sub (.reg (r64 .rsp)) (.imm (.int64 240))) false)] ++
    spill st ⟨.rbp, -176⟩ s!".Lskip{k}" ++
    (if sret then [ins (storeQ .rdi (rbp.at (-232)))] else []) ++
    start st ⟨⟨.rbp, -200⟩, ⟨.rbp, -176⟩, ⟨.rbp, 16⟩, .r11, by decide, by decide, by decide⟩ ++
    start st ⟨⟨.rbp, -224⟩, ⟨.rbp, -176⟩, ⟨.rbp, 16⟩, .r10, by decide, by decide, by decide⟩ ++
    [ins (leaQ (rbp.at (-200)) .rdi), ins (leaQ (rbp.at (-224)) .rsi)] ++
    -- vcheck writes the result through the hidden return pointer, the third argument.
    (if sret then [ins (.regular .W64 .W64 (.mov (.reg (r64 .rdx)) (.mem (rbp.at (-232)))) false)]
      else [ins (.regular .W64 .W64 (.xor (.reg (r64 .rdx)) (.reg (r64 .rdx))) false)]) ++
    [
     ins (.regular .W64 .W64 (.call (.rel (.sub (.label s!"vcheck{k}") .after_current_instruction)) false) false)] ++
    -- With a hidden return pointer, %rax returns it.
    (if sret then [ins (.regular .W64 .W64 (.mov (.reg (r64 .rax)) (.mem (rbp.at (-232)))) false)]
      else []) ++
    [ins (.regular .W64 .W64 .leave false), ins (.regular .W64 .W64 .ret false)]
  body.map .kraken

def emitVarargs (k : Nat) (g : GSig) : String := Id.run do
  let test := s!"va{k}"
  let base := 1000000 + 1000 * k
  let mut out := ""
  for (t, i) in g.unnamed.zipIdx do
    out := out ++ s!"static {t.name} w{k}_{i};\n" ++ maskDef k s!"w{i}" t.ty
  let named := g.params.zipIdx.map fun (t, i) => (s!"n{k}_{i}", t)
  for (v, t) in named do out := out ++ s!"static {t.name} {v};\n"
  out := out ++ s!"{retName g} vfun{k}({paramList g false});\nstatic int vbad{k};\n"
  let reads (ap : String) (bit : Nat) : String := String.join <| g.unnamed.zipIdx.map fun (t, i) =>
    s!"  \{ {t.name} x = va_arg({ap}, {t.name}); if (cmpmask(&x, &w{k}_{i}, sizeof x, {maskName k s!"w{i}"})) " ++
      s!"\{ bad |= {bit}; printf(\"  {test}: unnamed argument {i} from {ap}\\n\"); } }\n"
  if let some r := g.ret then
    out := out ++ s!"static {r.name} vr{k};\n" ++ maskDef k "vr" r.ty
  out := out ++ s!"__attribute__((noipa)) void vcheck{k}(va_list a, va_list b, void *ret) \{\n  int bad = 0;\n" ++
    reads "a" 1 ++ "  va_list c; va_copy(c, b);\n" ++ reads "b" 2 ++ reads "c" 4 ++
    s!"  va_end(c);\n  vbad{k} = bad;\n" ++
    (if g.ret.isSome then s!"  memcpy(ret, &vr{k}, sizeof vr{k});\n" else "") ++ "}\n"
  out := out ++ s!"static void testC{k}(void) \{\n  TRACE(\"{test}\");\n" ++
    String.join (named.zipIdx.map fun ((v, t), i) => initVar v t (base + 500 + i)) ++
    String.join (g.unnamed.zipIdx.map fun (t, i) => initVar s!"w{k}_{i}" t (base + i)) ++
    (match g.ret with | some r => initVar s!"vr{k}" r (base + 999) | none => "") ++
    s!"  vbad{k} = -1;\n" ++
    -- `vcall` (stubs.S) records %rdi and %rax at the call boundary.
    s!"  vcall_target = (void *)vfun{k}; vcall_rdi = vcall_rax = 0;\n" ++
    (if g.ret.isSome then s!"  {retName g} got = " else "  ") ++
    s!"(({retName g} (*)({paramList g false}))vcall)" ++
    s!"({", ".intercalate (named.map (·.1) ++ g.unnamed.zipIdx.map fun (_, i) => s!"w{k}_{i}")});\n" ++
    (if g.ret.isSome then
      s!"  CHECK(vcall_rdi != 0 && vcall_rax == vcall_rdi, \"{test}\", \"sret pointer returned in %rax\");\n" ++
      s!"  CHECK(!cmpmask(&got, &vr{k}, sizeof got, {maskName k "vr"}), \"{test}\", \"struct return\");\n"
    else "") ++
    s!"  CHECK(vbad{k} == 0, \"{test}\", \"va_arg values\");\n" ++
    s!"  if (vbad{k}) printf(\"  vbad %d\\n\", vbad{k});\n}\n"
  return out

/-- A random variadic signature for direction C: `void` or a MEMORY return (the assembly
function returns nothing else). -/
def genVaSig : GenM GSig := do
  let mut ret := none
  if ← chance 15 then ret := some (← s [.ty L, .ty L, .ty L])
  let np := (← rand 11) + 1
  let mut params := #[]
  for _ in [0:np] do params := params.push (← genArg false)
  let mut unnamed := #[]
  for _ in [0:← rand 10] do unnamed := unnamed.push (← genArg true)
  return { ret, params := params.toList, variadic := true, unnamed := unnamed.toList }

def vaBoundary : GenM (List GSig) := do
  let dl ← s [.ty D, .ty L]
  let lll ← s [.ty L, .ty L, .ty L]
  let ls := List.replicate
  let sig (r : Option GType) (ps un : List GType) : GSig :=
    { ret := r, params := ps, variadic := true, unnamed := un }
  return [
    sig none [I] [I, L, D, dl, L, L, L, L, L, D], sig none (ls 6 L) [L, L, D],
    sig none (ls 7 L) [L, L, dl], sig none (ls 8 L) [L, D, dl], sig none (ls 8 D) [D, D, L],
    sig none (ls 9 D) [D, L], sig (some lll) [I] [L, D, lll], sig (some lll) (ls 5 L) [L, L],
    sig none [sc Scalar.longDouble] [sc Scalar.longDouble, D, sc (.int128 true)],
    sig none [I] [sc .float128, sc .complexDouble, sc .complexFloat, sc Scalar.complexLongDouble],
    sig none (ls 5 L ++ [sc (.int128 true)]) [L, sc (.int128 true), L],
    -- Mixed classes, a hidden return pointer and spilled arguments.
    sig (some lll) [dl, L] [L, L, L, dl, D, dl], sig (some lll) [dl, L, L, L, L, dl] [D, dl, L] ]

/-! ## Driver -/

def chunkSize : Nat := 50

def header : String :=
  "/* Generated by tests/CallsHarness.lean; do not edit. */\n#include \"harness.h\"\n\n"

/-- Options: `--mutate` emits a deliberately wrong layout (`mutate`); `--psabi-only` drops the
signatures whose layout depends on a GCC-compatibility rule (`CallLayout.gccOnly`), for
comparing with another compiler. -/
def main (args : List String) : IO UInt32 := do
  let mutated := args.contains "--mutate"
  let psabiOnly := args.contains "--psabi-only"
  let args := args.filter fun a => !a.startsWith "--"
  let [dir, seed, count, vcount] := args
    | IO.eprintln "usage: calls-harness [--mutate] [--psabi-only] DIR SEED COUNT VCOUNT"; return 2
  let (some seed, some count, some vcount) := (seed.toNat?, count.toNat?, vcount.toNat?)
    | IO.eprintln "calls-harness: SEED, COUNT and VCOUNT must be numbers"; return 2
  let gen : GenM (List GSig × List GSig) := do
    let b ← boundary
    let mut r := #[]
    for _ in [0:count] do r := r.push (← genSig)
    let vb ← vaBoundary
    let mut v := #[]
    for _ in [0:vcount] do v := v.push (← genVaSig)
    return (b ++ r.toList, vb ++ v.toList)
  -- Every C file includes all the type definitions, which are cheap.
  let st0 : GenState := { rng := (seed.toUInt64 * 0x9E3779B97F4A7C15) ||| 1 }
  let ((sigs, vsigs), st) := gen.run st0
  let keep (g : GSig) := !psabiOnly || !(classify g.sig (g.unnamed.map (·.ty))).gccOnly
  let (sigs, vsigs) := (sigs.filter keep, vsigs.filter keep)
  let defs := String.join st.defs.toList
  let checks := String.join st.layoutChecks.toList
  IO.FS.createDirAll dir
  let mut runs := #[]
  let chunks := (sigs.zipIdx.toArray.toSubarray).toArray
  let mut file := 0
  let mut i := 0
  while i < chunks.size do
    let part := chunks.extract i (i + chunkSize)
    let mut body := header ++ defs
    for (g, k) in part do body := body ++ emitTest mutated k g
    body := body ++ s!"void run_calls{file}(void) \{\n" ++
      String.join (part.toList.map fun (_, k) => s!"  testA{k}(); testB{k}();\n") ++ "}\n"
    IO.FS.writeFile s!"{dir}/calls{file}.c" body
    runs := runs.push s!"run_calls{file}"
    file := file + 1
    i := i + chunkSize
  -- varargs
  let mut items : List (X86Asm.Item) := []
  let mut syms : List VerifiedAsm.Symbol := []
  let mut vbody := header ++ defs
  for (g, k) in vsigs.zipIdx do
    -- Under `LXA_PEEPHOLE`, the peephole pass on the function, through `check` and `peephole`.
    items := items ++ (← X86Asm.peepholeItems {} s!"vfun{k}" (vfunItems mutated k g)) ++
      [VerifiedAsm.Item.label s!".Lvfe{k}"]
    syms := syms ++ [{ name := s!"vfun{k}", type := .function,
                       definition := some (.atLabel (.untilLabel s!".Lvfe{k}")) },
                     { name := s!"vcheck{k}" }]
    vbody := vbody ++ emitVarargs k g
  vbody := vbody ++ "void run_varargs(void) {\n" ++
    String.join (vsigs.zipIdx.map fun (_, k) => s!"  testC{k}();\n") ++ "}\n"
  IO.FS.writeFile s!"{dir}/varargs.c" vbody
  let p : X86Asm.Program :=
    { sections := [{ name := .text, items }], symbols := syms }
  unless p.check.isEmpty do
    IO.eprintln s!"calls-harness: Program.check: {repr (p.check.take 3)}"
    return 1
  ElfOut.writeProgram s!"{dir}/vfuns" p
  runs := runs.push "run_varargs"
  let mainC := header ++ defs ++ String.join (runs.toList.map fun r => s!"void {r}(void);\n") ++
    "int run_all(void) {\n" ++ checks ++ String.join (runs.toList.map fun r => s!"  {r}();\n") ++
    "  return 0;\n}\n"
  IO.FS.writeFile s!"{dir}/main.c" mainC
  IO.println s!"calls-harness: {sigs.length} call signatures, {vsigs.length} variadic functions, {file} chunks"
  return 0

end CallsHarness

def main (args : List String) : IO UInt32 := CallsHarness.main args
