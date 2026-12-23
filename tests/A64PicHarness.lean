/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Frame.Function
import AArch64Asm.Tls
import AArch64Asm.Interface
import A64LinkSample

/-!
# The AArch64 PIC and interposition harness (`lake exe a64-pic-harness`)

The AArch64 port of `tests/PicHarness.lean` (milestone 19, step 19.9; PLAN.md, *Testing*,
"PIC"), with thread-local data since milestone 20 (step 20.12). Generates, per variant, the GNU
`as` source of a shared library `libgen.so` from the program layer under the `pic` code model,
and the C files that load it. `tests/aarch64/pic-harness.sh` assembles, links and runs them.

**The library.** Every reference is emitted by `CodeModel.dataAddr`, `dataLoad` (aligned and
not), `funcAddr` and `call` (the nullable GOT call sequence for an undefined weak function),
or for a thread-local symbol by `Tls.address` (the descriptor sequence, the `pic` default),
and every function is a `Frame.function`: a leaf one for the accessors that take an address
or load, a framed one (a frame record) for those that call, the descriptor's included. The program must pass
`AArch64Asm.check` under `pic`, which includes the code-model and link checkers.

The library defines *own* symbols (data, functions and thread-local data in `.tdata`) of every binding (global, weak),
visibility (default, protected, hidden) and *interposer* (none, the executable, an
earlier-loaded C library `libint.so`, or both), and for each one accessors that take its
address, load it or call it. It also refers to symbols defined elsewhere: data, functions and
thread-local data of the executable and of a second C library `liboth.so` (a `DT_NEEDED` of `libgen.so`),
`strlen` and `environ` of libc, and undefined weak symbols of random visibility that are absent
(null) or defined by the executable or by `liboth.so`. The calls to the undefined weak
functions go through the GOT and are skipped when the slot holds 0, so an absent one's call
accessor returns the value it put in `x0` first (`skipped`). A writable table `lx_ptrs` holds
an absolute 64-bit word (`.8byte`, an `R_AARCH64_ABS64` in `gen.o`) for every data and
function symbol (none for a thread-local one, whose address is per thread). A thread-local
symbol's accessor returns its address in the calling thread: through a descriptor that the
loader binds to the interposer for a default-visibility one, and to the library's own
definition (a descriptor with no symbol, its offset as the addend) for a protected or hidden one. What survives the shared-library link differs by symbol: a symbolic
`R_AARCH64_ABS64` for a preemptible or protected one (which the loader binds locally), an
`R_AARCH64_RELATIVE` for a defined hidden one, and nothing for an undefined hidden weak one,
which `ld` resolves to 0.

**The C side.** `main.c` checks every accessor against what C computes. A default-visibility
symbol's accesses from inside the library reach the interposer when there is one (the
executable wins over `libint.so`), and otherwise the library's definition, at the same address
C sees (also through a copy relocation or a canonical PLT entry of a `-no-pie` executable). A
protected or hidden symbol's accesses from inside the library always reach the library's own
definition, while C sees the interposer; for a hidden one without an interposer C's lookup
(`dlsym(RTLD_DEFAULT)`) must find nothing. Every value is 64-bit (`val`), so that a wrong-width,
wrong-sign or wrong-offset access fails.
`main.c` is built as a `-no-pie` and a `-pie` executable linked against the libraries, and
(`LX_DLOPEN`) as a PIE that links `libint.so` and `liboth.so` and `dlopen`s `libgen.so`.

The generator also writes `own.txt`, a line `NAME KIND VISIBILITY BINDING INTERPOSER IBINDING`
per own symbol (`data`, `func` or `tls`; `default`, `protected` or `hidden`; `global` or `weak`;
`none`, `exe`, `lib` or `both`; the interposers' binding, `global` or `weak`, or `-` when there
is no interposer: the script checks the C fixtures' and the executables' definitions against
it, and variant 0's against the symbol's own binding), and `weak.txt`, a
line `NAME KIND VISIBILITY WHERE` per undefined weak reference (`absent`, `exe` or `oth`), for
the script's checks of `gen.o`'s symbol table and `libgen.so`'s dynamic symbols and
relocations; and `prot-data.c` and `prot-fn.c` (`protC`), executables that need
a copy relocation of a protected data symbol or a canonical PLT entry of a protected function
(variant 0 always has both). `ld` refuses both linked `-no-pie` on AArch64 (step 19.0's
probes, 2.42, 2.45.1 and 2.46), which the script requires; linked `-pie` they must agree.

Variant 0 has every combination of kind, binding, visibility and interposer, and every kind of
undefined weak reference; the others are random. Usage: `a64-pic-harness DIR SEED COUNT`
(writes `DIR/v0` … `DIR/v(COUNT-1)`).
-/

open VerifiedAsm AArch64Asm AArch64Asm.Frame Kraken.AArch64
open A64LinkSample (L word fnSym)

namespace A64PicHarness

/-! ## Random generation -/

abbrev GenM := StateM UInt64

def next : GenM UInt64 := modifyGet fun (x : UInt64) =>
  let x := x ^^^ (x >>> 12)
  let x := x ^^^ (x <<< 25)
  let x := x ^^^ (x >>> 27)
  (x * (2685821657736338717 : UInt64), x)

/-- Uniform in `[0, n)` (`0` when `n = 0`). -/
def rand (n : Nat) : GenM Nat := do
  if n = 0 then return 0
  return ((← next).toNat >>> 11) % n

def pickL {α} [Inhabited α] (xs : List α) : GenM α := do
  return xs[← rand xs.length]!

/-! ## Variants -/

inductive Kind where
  | data | func | tls
  deriving BEq, Repr, Inhabited

/-- Who else defines an own symbol of the library. -/
inductive Interp where
  | none | exe | lib | both
  deriving BEq, Repr, Inhabited

/-- Where an undefined weak symbol is defined, if anywhere. -/
inductive Where where
  | absent | exe | oth
  deriving BEq, Repr, Inhabited

/-- A symbol defined by the generated library. -/
structure Own where
  name : String
  kind : Kind
  binding : Binding
  vis : Visibility
  interp : Interp
  /-- The interposers' definitions are weak (in C), which makes no difference at run time. -/
  weakInterp : Bool
  deriving Inhabited

/-- An undefined weak symbol of the generated library (data or a function). -/
structure WeakRef where
  name : String
  kind : Kind
  vis : Visibility
  at_ : Where
  deriving Inhabited

structure Variant where
  own : List Own
  weak : List WeakRef
  /-- The string passed to `strlen`. -/
  str : String

/-- A 64-bit test value for source `src` (a byte) and index `j` (below `2^8`), chosen so that a
wrong-width, wrong-sign or wrong-offset access gives a different value: its two 32-bit halves
differ and neither is 0, the lower one has bit 31 set (so a 32-bit load, zero- or
sign-extended, differs), and each half alone determines (`src`, `j`): the index is in bits 0-7
and 40-47, the source in bits 16-23 and 56-63, so no two values share a half, and a load of a
neighbouring object, or of the wrong half, reads a different value. -/
def val (src j : Nat) : Nat :=
  (src <<< 56) ||| (j <<< 40) ||| (0x5A <<< 32) ||| 0x80000000 ||| (src <<< 16) ||| j

/-- The values the definitions return or hold: the library's (with bit 63 set), the
executable's, `libint.so`'s and the weak references' definitions'. -/
def libVal (j : Nat) : Nat := val 0x91 j
def exeVal (j : Nat) : Nat := val 0x22 j
def intVal (j : Nat) : Nat := val 0x33 j
def weakVal (j : Nat) : Nat := val 0x44 j

/-- What a skipped call to an absent undefined weak function leaves in `x0`. -/
def skipped : Nat := val 0x55 0

/-- What the stores write into the own data, and the protected-data probe's store. -/
def storeVal (j : Nat) : Nat := val 0x88 j
def protVal : Nat := val 0x99 0

/-- A value as a C expression of type `long`. -/
def cv (k : Nat) : String := s!"(long)0x{String.mk (Nat.toDigits 16 k)}UL"

/-- The value the library's own references see: the interposer's for a default-visibility
symbol (the executable first), else the library's. -/
def Own.libSees (o : Own) (j : Nat) : Nat :=
  if o.vis != .default then libVal j else
  match o.interp with
  | .none => libVal j | .exe | .both => exeVal j | .lib => intVal j

/-- The value C sees through the symbol's name (the first definition in the global scope). -/
def Own.cSees (o : Own) (j : Nat) : Nat :=
  match o.interp with
  | .none => libVal j | .exe | .both => exeVal j | .lib => intVal j

/-- Every combination of kind, binding, visibility and interposer, and every kind of undefined
weak reference. -/
def exhaustive : Variant :=
  let combos := Id.run do
    let mut out : Array Own := #[]
    for k in [Kind.data, .func, .tls] do
      for b in [Binding.global, .weak] do
        for v in [Visibility.default, .«protected», .hidden] do
          for i in [Interp.none, .exe, .lib, .both] do
            out := out.push
              { name := s!"lx_s{out.size}", kind := k, binding := b, vis := v, interp := i,
                weakInterp := b == .weak }
    return out.toList
  let weak : List WeakRef :=
    [⟨"lx_w0", .data, .default, .absent⟩, ⟨"lx_w1", .data, .default, .exe⟩,
     ⟨"lx_w2", .data, .default, .oth⟩, ⟨"lx_w3", .data, .hidden, .absent⟩,
     ⟨"lx_w4", .func, .default, .absent⟩, ⟨"lx_w5", .func, .default, .exe⟩,
     ⟨"lx_w6", .func, .default, .oth⟩, ⟨"lx_w7", .func, .hidden, .absent⟩]
  { own := combos, weak, str := "position independent" }

def genVariant : GenM Variant := do
  let n := 1 + (← rand 24)
  let mut own : Array Own := #[]
  for j in [0:n] do
    own := own.push
      { name := s!"lx_s{j}", kind := ← pickL [.data, .func, .tls],
        binding := ← pickL [.global, .weak], vis := ← pickL [.default, .«protected», .hidden],
        interp := ← pickL [.none, .exe, .lib, .both], weakInterp := (← rand 2) == 0 }
  let mut weak : Array WeakRef := #[]
  for j in [0:(← rand 7)] do
    let vis ← pickL [Visibility.default, .hidden]
    let at_ ← if vis == .hidden then pure .absent else pickL [.absent, .exe, .oth]
    weak := weak.push { name := s!"lx_w{j}", kind := ← pickL [.data, .func], vis, at_ }
  let str := String.ofList ((List.range (← rand 40)).map fun i => Char.ofNat (97 + i % 26))
  return { own := own.toList, weak := weak.toList, str }

/-! ## The generated library -/

/-- The external symbols the library refers to: name, kind, the value C defines it with. -/
def externals : List (String × Kind × Nat) :=
  [("lx_exe_data", .data, val 0x66 1), ("lx_exe_fn", .func, val 0x66 2),
   ("lx_oth_data", .data, val 0x77 1), ("lx_oth_fn", .func, val 0x77 2),
   ("environ", .data, 0), ("lx_exe_tls", .tls, val 0x66 3), ("lx_oth_tls", .tls, val 0x77 3)]

def symType : Kind → SymType
  | .data => .object | .func => .function | .tls => .tlsObject

/-- The accessors of a symbol of kind `k`: name suffix, and whether it returns a pointer. A
data symbol's are loaded only when it is present (`present`); a function's call accessor is
there in every case, since the call to an absent undefined weak function is skipped. A
thread-local symbol has one, which returns its address in the calling thread. -/
def accessors (k : Kind) (present : Bool := true) : List (String × Bool) :=
  match k with
  | .data => [("addr", true)] ++ (if present then [("load", false)] else [])
  | .func => [("addr", true), ("call", false)]
  | .tls => [("tls", true)]

/-- Every symbol the library refers to, with its kind and whether it is present (not for
absent weak symbols). -/
def targets (v : Variant) : List (String × Kind × Bool) :=
  v.own.map (fun o => (o.name, o.kind, true)) ++
  externals.map (fun (n, k, _) => (n, k, true)) ++
  v.weak.map fun w => (w.name, w.kind, w.at_ != .absent)

/-- The names in `lx_ptrs`, in order: every target but the thread-local ones, and `strlen`. -/
def ptrNames (v : Variant) : List String :=
  ((targets v).filter (·.2.1 != .tls)).map (·.1) ++ ["strlen"]

def accessorNames (v : Variant) : List String :=
  ((targets v).flatMap fun (n, k, d) => (accessors k d).map fun (a, _) => s!"{n}_{a}") ++
  ["lx_strlen_call", "lx_strlen_addr"]

def symbols (v : Variant) : List Symbol :=
  (v.own.map fun o =>
    match o.kind with
    | .func => fnSym o.name o.binding o.vis
    | k => { name := o.name, binding := o.binding, visibility := o.vis, type := symType k,
             definition := some (.atLabel (.bytes 8) 3) }) ++
  (externals.map fun (n, k, _) => { name := n, type := symType k }) ++
  (v.weak.map fun w =>
    { name := w.name, binding := .weak, visibility := w.vis, type := symType w.kind }) ++
  [{ name := "strlen", type := .function },
   { name := "lx_ptrs", type := .object,
     definition := some (.atLabel (.bytes (8 * (ptrNames v).length)) 3) }] ++
  (accessorNames v).map (fnSym ·)

def strLabel : String := ".Llx_str"

/-- The registers the accessors compute into, in turn (caller-saved, not `x18`). -/
def regs : List XReg := [.X0, .X1, .X7, .X9, .X15, .X16, .X17, .X3]

def reg (i : Nat) : XReg := regs.getD (i % regs.length) .X0

/-- A leaf frame (no record) and a frame with a record, for the functions that call. -/
def leafCfg : FrameConfig := { leaf := true }
def callCfg : FrameConfig := {}

/-- The function `name`, a `Frame.function` in the frame `cfg` with the body `parts`, then the
label that ends its symbol (`fnSym`). -/
def frameParts (cfg : FrameConfig) (name : String) (parts : List Frame.FnPart) :
    Except String (List AArch64Asm.Item) := do
  let items ← Frame.function cfg name parts
  return items ++ [Item.label s!".Lend_{name}"]

/-- `frameParts` with the one code part `body`. -/
def frameFn (cfg : FrameConfig) (name : String) (body : Code) :
    Except String (List AArch64Asm.Item) :=
  frameParts cfg name [.code { prog := body }]

/-- `body`, whose result is in `r`, then `mov x0, r`. -/
def into0 (r : XReg) (body : Code) : Code :=
  body ++ (if r == .X0 then [] else [Emit.ins (.ORR_s (w := .W64) (.low (.reg .X0) .W64) .XZR
    { reg := .low (.reg r) .W64, amount := 0, shift := .LSL })])

/-- `k` (below `2^64`) in `x0`: `movz x0, #k0` and `movk x0, #ki, lsl #16i`. -/
def mov0 (k : Nat) : Code :=
  let part (i : Nat) : ConstExpr := .int64 (Int64.ofNat ((k >>> (16 * i)) % 0x10000))
  [Emit.ins (.MOVZ (w := .W64) (.low (.reg .X0) .W64) (part 0) .LSL0),
   Emit.ins (.MOVK (w := .W64) (.low (.reg .X0) .W64) (part 1) .LSL16),
   Emit.ins (.MOVK (w := .W64) (.low (.reg .X0) .W64) (part 2) .LSL32),
   Emit.ins (.MOVK (w := .W64) (.low (.reg .X0) .W64) (part 3) .LSL48)]

def text (v : Variant) : Except String (List AArch64Asm.Item) := do
  let syms := symbols v
  let cm := CodeModel.pic
  let pre := cm.indirectName syms
  let nul := nullableName syms
  let mut out : Array AArch64Asm.Item := #[]
  for (o, j) in v.own.zipIdx do
    if o.kind == .func then
      out := out ++ (← frameFn leafCfg o.name (mov0 (libVal j)))
  for ((n, k, d), i) in (targets v).zipIdx do
    for (a, _) in accessors k d do
      let name := s!"{n}_{a}"
      let r := reg i
      let f ← match k, a with
        | .data, "addr" => frameFn leafCfg name (into0 r (CodeModel.dataAddr cm (pre n) n r))
        -- The direct load's scaled `:lo12:` on every other target, and the load through the
        -- address on the others (every own data symbol is 8-aligned in an 8-aligned `.data`):
        -- `aligned` exactly for an even target index, which for an own symbol is its index in
        -- `own.txt`, so the script derives each direct load's form from it.
        | .data, _ =>
          frameFn leafCfg name (into0 r (CodeModel.dataLoad cm (pre n) n r (i % 2 == 0)))
        | .func, "addr" => frameFn leafCfg name (into0 r (CodeModel.funcAddr cm (pre n) n r))
        | .func, _ =>
          frameFn callCfg name (mov0 skipped ++ CodeModel.call cm (nul n) n s!".Lskip_{n}")
        -- The descriptor sequence (`pic`'s default), through the public constructor; it calls
        -- the resolver, so in a frame with a record.
        | .tls, _ => do
          let acc ← Tls.address cm syms n r (if r == .X1 then .X2 else .X1)
          unless acc.model == .generalDynamic do throw s!"{name}: not the descriptor sequence"
          frameParts callCfg name [.code acc.fragment, .code { prog := into0 r [] }]
      out := out ++ f
  out := out ++ (← frameFn callCfg "lx_strlen_call"
    (CodeModel.dataAddr cm (pre strLabel) strLabel .X0 ++
      CodeModel.call cm (nul "strlen") "strlen" ".Lskip_strlen"))
  out := out ++ (← frameFn leafCfg "lx_strlen_addr"
    (into0 .X9 (CodeModel.funcAddr cm (pre "strlen") "strlen" .X9)))
  return out.toList

/-- The own symbols of kind `k` (data in `.data`, thread-local in `.tdata`), each 8-aligned. -/
def defs (v : Variant) (k : Kind := .data) : List AArch64Asm.Item :=
  v.own.zipIdx.flatMap fun (o, j) =>
    if o.kind == k then
      [Item.align 3 .explicit, Item.label o.name] ++ (Item.int? 8 (libVal j)).toList
    else []

def program (v : Variant) : Except String AArch64Asm.Program :=
  (text v).map fun code =>
    { sections :=
        [{ name := .text, items := code },
         { name := .data, items := defs v ++ [Item.align 3 .explicit, Item.label "lx_ptrs"] ++
            (ptrNames v).map (fun n => word 8 (L n)) },
         { name := .rodata, items := [Item.label strLabel, Item.cstring v.str] }] ++
        -- `.tdata` only when the library defines thread-local data.
        (if v.own.any (·.kind == .tls) then [{ name := .tdata, items := defs v .tls }] else []),
      symbols := symbols v }

/-! ## The C side -/

def cDecl (n : String) : Kind → String
  | .data => s!"extern long {n};\n"
  | .func => s!"extern long {n}(void);\n"
  | .tls => s!"extern __thread long {n};\n"

def cDef (n : String) (k : Kind) (val : Nat) (weak : Bool) : String :=
  let w := if weak then "__attribute__((weak)) " else ""
  match k with
  | .data => s!"{w}long {n} = {cv val};\n"
  | .func => s!"{w}long {n}(void) \{ return {cv val}; }\n"
  | .tls => s!"{w}__thread long {n} = {cv val};\n"

/-- The C file defining the interposers of `libint.so` (`inLib`), or those of the executable. -/
def interposers (v : Variant) (inLib : Bool) : String :=
  String.join <| v.own.zipIdx.filterMap fun (o, j) =>
    match o.interp, inLib with
    | .lib, true | .both, true => some (cDef o.name o.kind (intVal j) o.weakInterp)
    | .exe, false | .both, false => some (cDef o.name o.kind (exeVal j) o.weakInterp)
    | _, _ => none

/-- The lazy-binding probe, linked into `libgen.so` (`lazy.c`): `lx_lazy_probe` calls the
preemptible `lx_late` through the library's PLT (an `R_AARCH64_JUMP_SLOT`, which the script
requires). `liblate.so` (`late.c`) defines `lx_late` too, and the `dlopen` build of `main.c`
`dlopen`s it (`RTLD_GLOBAL`) after `libgen.so` (`RTLD_LOCAL`, so outside the global scope) and
before the first call. Under lazy binding the slot is resolved at that first call, in the
global scope, which now has `liblate.so` (2); under eager binding it was bound when
`libgen.so` was loaded, to the library's own definition (1). In the linked executables
`libgen.so` is in the global scope ahead of `liblate.so`, so both bindings give 1 and the
probe is not run there. The two runs expect 2 and 1 (the script passes `lazy` or `eager`), so
a library loaded eagerly in the lazy run (`RTLD_NOW`, `-z now`, or `LD_BIND_NOW` in both runs)
fails the check (step 19.0's probe: `-z now` and `LD_BIND_NOW` give 1, lazy binding 2). -/
def lazyC : String :=
  "/* libgen.so's lazy-binding probe (tests/A64PicHarness.lean, lazyC). */\n" ++
  "__attribute__((noinline)) int lx_late(void) { return 1; }\n" ++
  "int lx_lazy_probe(void) { return lx_late(); }\n"

def lateC : String :=
  "/* liblate.so: the definition of lx_late that only a lazy binding sees. */\n" ++
  "int lx_late(void) { return 2; }\n"

def othC (v : Variant) : String :=
  "/* liboth.so: data and a function the generated library refers to. */\n" ++
  String.join ((externals.filter (·.1.startsWith "lx_oth")).map fun (n, k, x) => cDef n k x false) ++
  String.join (v.weak.zipIdx.filterMap fun (w, j) =>
    if w.at_ == .oth then some (cDef w.name w.kind (weakVal j) false) else none)

def intC (v : Variant) : String :=
  "/* libint.so: loaded before libgen.so, it interposes on some of its symbols. */\n" ++
  "int lx_int_present = 1;\n" ++ interposers v true

def check (c : String) : String := s!"  CHECK({c});\n"

def fp (ptr : Bool) : String := if ptr then "void *(*)(void)" else "long (*)(void)"

/-- The C expression for where C finds `o` (`CA`): its address through its name, when C can
link against it (an interposer, or a default-visibility symbol of the library), else `FIND`
(`dlsym(RTLD_DEFAULT)`; with the library's handle in the `dlopen` build, which loads it
`RTLD_LOCAL`), which finds a protected symbol of the library and no hidden one. In the `dlopen`
build the library's own symbols are not linked against: `LIBADDR` is `FIND` there. -/
def cAddr (o : Own) : String :=
  if o.interp != .none then s!"(void *)&{o.name}"
  else if o.vis == .default then s!"LIBADDR({o.name})"
  else s!"FIND(\"{o.name}\")"

def ownChecks (v : Variant) (ptrIdx : String → Nat) : String :=
  String.join <| v.own.zipIdx.map fun (o, j) =>
    let n := o.name
    let w := o.libSees j
    let ca := cAddr o
    let addr := s!"p_{n}_{if o.kind == .tls then "tls" else "addr"}()"
    s!"  /* {n}: {repr o.kind} {repr o.binding} {repr o.vis}, interposer {repr o.interp} */\n" ++
    (match o.kind with
     | .data => check s!"p_{n}_load() == {cv w}" ++ check s!"*(long *){addr} == {cv w}"
     | .func => check s!"p_{n}_call() == {cv w}" ++ check s!"((long (*)(void)){addr})() == {cv w}"
     | .tls => check s!"*(long *){addr} == {cv w}") ++
    (if o.vis == .default then check s!"{addr} == {ca}"
     else if o.interp != .none then check s!"{addr} != {ca}"
     else if o.vis == .«protected» then check s!"{addr} == {ca}"
     else check s!"{ca} == NULL") ++
    -- What C finds is the first definition in the global scope.
    (if o.interp != .none || o.vis != .hidden then
       (if o.kind == .func then
          check s!"((long (*)(void)){ca})() == {cv (o.cSees j)}" ++
          -- A direct call from C (through the executable's PLT).
          (if o.interp == .none then "#ifndef LX_DLOPEN\n" else "") ++
          check s!"{n}() == {cv (o.cSees j)}" ++ (if o.interp == .none then "#endif\n" else "")
        else check s!"*(long *){ca} == {cv (o.cSees j)}")
     else "") ++
    -- An interposed default-visibility symbol: nothing above reaches the library's own
    -- definition, so it is read or called through `dlsym` on the library's handle.
    (if o.vis == .default && o.interp != .none then
       (match o.kind with
        | .data | .tls => check s!"*(long *)need(\"{n}\") == {cv (libVal j)}"
        | .func => check s!"((long (*)(void))need(\"{n}\"))() == {cv (libVal j)}")
     else "") ++
    (if o.kind != .tls then check s!"ptrs[{ptrIdx n}] == {addr}" else "")

def main_c (v : Variant) : String :=
  let ptrs := ptrNames v
  let ptrIdx (n : String) : Nat := ptrs.idxOf n
  let accs := (targets v).flatMap fun (n, k, d) =>
    (accessors k d).map fun (a, p) => (s!"{n}_{a}", p)
  let accs := accs ++ [("lx_strlen_call", false), ("lx_strlen_addr", true)]
  let decls := String.join <|
    (accs.map fun (a, p) => s!"extern {if p then "void *" else "long "}{a}(void);\n" ++
      s!"static {if p then "void *" else "long "}(*p_{a})(void);\n") ++
    (v.own.map fun o => cDecl o.name o.kind) ++
    (externals.filter (·.1 != "environ") |>.map fun (n, k, _) => cDecl n k) ++
    (v.weak.filter (·.at_ != .absent) |>.map fun w => cDecl w.name w.kind) ++
    ["extern void *lx_ptrs[];\nextern int lx_int_present;\n"]
  let exeDefs := String.join <|
    (externals.filter (·.1.startsWith "lx_exe") |>.map fun (n, k, x) => cDef n k x false) ++
    -- The functions defined here for weak references (strong definitions, which `libgen.so`
    -- reaches through its weak references) go to `.lxhi`, which the script links at 4 GiB in
    -- the `-no-pie` executable: the first one's address has a zero low half, which a nullable
    -- call that tests only 32 bits of the pointer would take for absent.
    (v.weak.zipIdx.filterMap fun (w, j) =>
      if w.at_ == .exe then
        some ((if w.kind == .func then "__attribute__((section(\".lxhi\"))) " else "") ++
          cDef w.name w.kind (weakVal j) false)
      else none) ++
    [interposers v false]
  let init := String.join <| accs.map fun (a, p) =>
    s!"  p_{a} = ({fp p})GET({a});\n"
  let extChecks := String.join <| externals.map fun (n, k, x) =>
    match k with
    | .data =>
      check s!"p_{n}_addr() == (void *)&{n}" ++ check s!"p_{n}_load() == (long){n}" ++
      (if n == "environ" then "" else check s!"p_{n}_load() == {cv x}") ++
      check s!"ptrs[{ptrIdx n}] == p_{n}_addr()"
    | .func =>
      check s!"p_{n}_addr() == (void *)&{n}" ++ check s!"p_{n}_call() == {cv x}" ++
      check s!"((long (*)(void))p_{n}_addr())() == {cv x}" ++
      check s!"ptrs[{ptrIdx n}] == p_{n}_addr()"
    | .tls => check s!"p_{n}_tls() == (void *)&{n}" ++ check s!"*(long *)p_{n}_tls() == {cv x}"
  let weakChecks := String.join <| v.weak.zipIdx.map fun (w, j) =>
    let n := w.name
    s!"  /* {n}: weak undefined {repr w.kind} {repr w.vis}, {repr w.at_} */\n" ++
    (if w.at_ == .absent then
       check s!"p_{n}_addr() == NULL" ++
       -- The call through the null GOT slot is skipped (the nullable call sequence).
       (if w.kind == .func then check s!"p_{n}_call() == {cv skipped}" else "")
     else check s!"p_{n}_addr() == (void *)&{n}" ++
       check s!"p_{n}_{if w.kind == .data then "load" else "call"}() == {cv (weakVal j)}" ++
       -- A function's address is called too.
       (if w.kind == .func then check s!"((long (*)(void))p_{n}_addr())() == {cv (weakVal j)}" else "")) ++
    check s!"ptrs[{ptrIdx n}] == p_{n}_addr()"
  let strChecks :=
    check s!"p_lx_strlen_call() == {v.str.length}" ++
    -- Through the address the library takes (GCC would fold a C `strlen` of the literal).
    check s!"((size_t (*)(const char *))p_lx_strlen_addr())(\"{v.str}\") == {v.str.length}" ++
    check "p_lx_strlen_addr() == (void *)&strlen" ++
    check s!"ptrs[{ptrIdx "strlen"}] == p_lx_strlen_addr()"
  -- Stores through the library's address are seen by its loads, and by C.
  let stores := String.join <| v.own.zipIdx.filterMap fun (o, j) =>
    if o.kind != .data then none else
    some (s!"  *(long *)p_{o.name}_addr() = {cv (storeVal j)};\n" ++
      check s!"p_{o.name}_load() == {cv (storeVal j)}" ++
      (if o.vis == .default || o.interp == .none && o.vis == .«protected» then
        check s!"*(long *){cAddr o} == {cv (storeVal j)}"
       -- The interposer C sees is not the library's object.
       else if o.interp != .none then check s!"*(long *){cAddr o} == {cv (o.cSees j)}" else ""))
  "/* Generated by tests/A64PicHarness.lean. */\n#define _GNU_SOURCE\n" ++
  "#include <dlfcn.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n" ++
  "#include <unistd.h>\n" ++
  "static int bad, nchecks;\n" ++
  "#define CHECK(c) do { nchecks++; if (!(c)) { printf(\"FAIL: %s\\n\", #c); bad = 1; } } while (0)\n" ++
  -- `lib` is libgen.so's handle (in the linked builds, the loaded library's, `RTLD_NOLOAD`):
  -- `dlsym` on it finds the library's own definitions first, interposed or not.
  "static void *lib;\n" ++
  "static void *need(const char *n) {\n" ++
  "  void *p = dlsym(lib, n);\n" ++
  "  if (!p) { printf(\"FAIL: dlsym %s\\n\", n); exit(1); }\n  return p;\n}\n" ++
  "#ifdef LX_DLOPEN\n" ++
  "#define GET(n) need(#n)\n#define FIND(n) dlsym(lib, n)\n#define LIBADDR(n) FIND(#n)\n" ++
  "#else\n#define GET(n) (n)\n#define FIND(n) dlsym(RTLD_DEFAULT, n)\n" ++
  "#define LIBADDR(n) ((void *)&(n))\n#endif\n" ++
  decls ++ exeDefs ++
  "int main(int argc, char **argv) {\n" ++
  "  int eager = argc > 1 && strcmp(argv[1], \"eager\") == 0;\n" ++
  "#ifdef LX_DLOPEN\n" ++
  "  lib = dlopen(\"libgen.so\", RTLD_LAZY);\n" ++
  "  if (!lib) { printf(\"FAIL: dlopen: %s\\n\", dlerror()); return 1; }\n" ++
  "  void **ptrs = need(\"lx_ptrs\");\n" ++
  "#else\n  lib = dlopen(\"libgen.so\", RTLD_LAZY | RTLD_NOLOAD);\n" ++
  "  if (!lib) { printf(\"FAIL: dlopen NOLOAD: %s\\n\", dlerror()); return 1; }\n" ++
  "  void **ptrs = lx_ptrs;\n#endif\n" ++
  "  CHECK(lx_int_present == 1);\n" ++
  init ++ ownChecks v ptrIdx ++ extChecks ++ weakChecks ++ strChecks ++ stores ++
  "#ifdef LX_DLOPEN\n" ++
  "  /* Lazy binding (lazyC): liblate.so enters the global scope before lx_late's first call. */\n" ++
  "  {\n    void *late = dlopen(\"liblate.so\", RTLD_NOW | RTLD_GLOBAL);\n" ++
  "    CHECK(late != NULL);\n" ++
  "    int (*probe)(void) = (int (*)(void))GET(lx_lazy_probe);\n" ++
  "    CHECK(probe() == (eager ? 1 : 2));\n  }\n#else\n  (void)eager;\n#endif\n" ++
  "  if (!bad) printf(\"ok %d checks\\n\", nchecks);\n  return bad;\n}\n"

/-- C programs that refer directly to a protected data symbol (`data`), or take the address of
a protected function (`func`), of the library that nothing interposes: an executable then needs
a copy relocation or a canonical PLT entry, which the library's own direct references would
miss. The script links each program twice, with a separate verdict for each mode (no outcome
stands in for the other). Linked `-no-pie`, `ld` must refuse it with "copy relocation against
non-copyable protected symbol" naming the symbol (step 19.0's probes); a link that succeeds is
a failure, even if the program would agree. Linked `-pie`, where GCC's code reaches the symbol
through the GOT, it must link (a PIE, without `TEXTREL`) and run to the marker `lx-prot ok NAME`,
which it prints only after its accesses agree with the library's. -/
def protC (v : Variant) (k : Kind) : Option String :=
  (v.own.find? fun o => o.kind == k && o.vis == .«protected» && o.interp == .none).map fun o =>
    let n := o.name
    -- What the library needs from the executable.
    String.join ((externals.filter (·.1.startsWith "lx_exe")).map fun (n, k, x) => cDef n k x false) ++
    match k with
    | .func => s!"extern long {n}(void);\nextern void *{n}_addr(void);\n" ++
        "#include <stdio.h>\n" ++
        s!"int main(void) \{ if ({n}_addr() != (void *)&{n}) return 1; puts(\"lx-prot ok {n}\"); return 0; }\n"
    | .data => s!"extern long {n};\nextern long *{n}_addr(void);\nextern long {n}_load(void);\n" ++
        "#include <stdio.h>\n" ++
        s!"int main(void) \{ {n} = {cv protVal}; if ({n}_addr() != &{n} || {n}_load() != {cv protVal}) return 1; puts(\"lx-prot ok {n}\"); return 0; }\n"
    -- Not asked for: a thread-local symbol is never copied or given a PLT entry.
    | .tls => ""

def visName : Visibility → String
  | .default => "default" | .«protected» => "protected" | .hidden => "hidden"
  | .internal => "internal"

def kindName : Kind → String
  | .data => "data" | .func => "func" | .tls => "tls"

def bindName : Binding → String
  | .global => "global" | .weak => "weak" | .«local» => "local"

def interpName : Interp → String
  | .none => "none" | .exe => "exe" | .lib => "lib" | .both => "both"

/-- `own.txt`: each own symbol's name, kind, visibility, binding, interposer and the
interposers' binding (`-` without one; it is
preemptible under `pic` exactly when its visibility is default). The script checks it against
`gen.o`, pins variant 0's to every combination, and derives each executable's expected number
of checks from it and `weak.txt` by its own formula, not from `main.c`. -/
def ownList (v : Variant) : String :=
  String.join <| v.own.map fun o =>
    s!"{o.name} {kindName o.kind} {visName o.vis} {bindName o.binding} {interpName o.interp} " ++
      s!"{if o.interp == .none then "-" else if o.weakInterp then "weak" else "global"}\n"

/-- `weak.txt`: each undefined weak reference's name, kind, visibility and where it is
defined. -/
def weakList (v : Variant) : String :=
  String.join <| v.weak.map fun w =>
    s!"{w.name} {kindName w.kind} {visName w.vis} {match w.at_ with
      | .absent => "absent" | .exe => "exe" | .oth => "oth"}\n"

end A64PicHarness

open A64PicHarness in
def main (args : List String) : IO UInt32 := do
  let [dir, seed, count] := args | IO.eprintln "usage: a64-pic-harness DIR SEED COUNT"; return 2
  let (some seed, some count) := (seed.toNat?, count.toNat?)
    | IO.eprintln "a64-pic-harness: SEED and COUNT are numbers"; return 2
  let mut bad := false
  for i in [0:count] do
    let v := if i == 0 then exhaustive else
      (genVariant.run ((UInt64.ofNat (seed * 1000003 + i) * 0x9E3779B97F4A7C15) ||| 1)).1
    let d := s!"{dir}/v{i}"
    IO.FS.createDirAll d
    let p ← match program v with
      | .ok p => pure p
      | .error e => IO.eprintln s!"FAIL v{i}: Frame.function refuses an accessor: {e}"; return 1
    -- The preemptibility the harness expects is the program layer's.
    for o in v.own do
      let s := p.symbols.find? (·.name == o.name)
      unless (s.map (·.preemptible .pic)) == some (o.vis == .default) do
        IO.eprintln s!"FAIL v{i}: {o.name} preemptibility differs from the harness's"
        bad := true
    match AArch64Asm.check { codeModel := .pic } p with
    | .ok c => IO.FS.writeFile s!"{d}/gen.s" (AArch64Asm.print c)
    | .error es =>
      IO.eprintln s!"FAIL v{i}: the library has checker errors: {es.toList.take 5 |>.map toString}"
      bad := true
      IO.FS.writeFile s!"{d}/gen.s" p.print
    IO.FS.writeFile s!"{d}/main.c" (main_c v)
    IO.FS.writeFile s!"{d}/int.c" (intC v)
    IO.FS.writeFile s!"{d}/oth.c" (othC v)
    IO.FS.writeFile s!"{d}/lazy.c" lazyC
    IO.FS.writeFile s!"{d}/late.c" lateC
    if let some c := protC v .data then IO.FS.writeFile s!"{d}/prot-data.c" c
    if let some c := protC v .func then IO.FS.writeFile s!"{d}/prot-fn.c" c
    IO.FS.writeFile s!"{d}/own.txt" (ownList v)
    IO.FS.writeFile s!"{d}/weak.txt" (weakList v)
  return if bad then 1 else 0
