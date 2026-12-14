/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import LinkSample
import ElfOut
import X86Asm.Link.Relocs
import X86Asm.Interface

/-!
# The PIC and interposition harness

Generates, per variant, a shared library `libgen.so` from the program layer under the `pic`
code model (every reference emitted by `CodeModel.dataAddr`, `dataLoad`, `funcAddr`, `call` and
`tlsAddr`; the program must pass `Program.check` and `Program.checkLink .pic`), and the C files
that load it. `tests/pic-harness.sh` builds and runs them.

The library defines *own* symbols (data, functions, thread-local data) of random binding
(global or weak), visibility (default, protected, hidden) and *interposer* (none, the
executable, an earlier-loaded C library `libint.so`, or both), and for each one accessor
functions that take its address, load it, call it or compute its thread-local address through
the code model. It also refers to symbols defined elsewhere: data, functions and thread-local
data of the executable and of a second C library `liboth.so` (a `DT_NEEDED` of `libgen.so`),
`strlen` and `environ` of libc, and undefined weak symbols of random visibility that are
absent (null) or defined by the executable or by `liboth.so`. A writable table `lx_ptrs` holds
absolute 64-bit words (dynamic relocations) for every data and function symbol.

`main.c` checks every accessor against what C computes: a default-visibility symbol's accesses
from inside the library reach the interposer when there is one (the executable wins over
`libint.so`), and otherwise the library's definition, at the same address C sees (also through a
copy relocation or a canonical PLT entry of a `-no-pie` executable); a protected or hidden
symbol's accesses from inside the library always reach the library's own definition, while C
sees the interposer (`dlsym(RTLD_DEFAULT)` finds no hidden symbol). `main.c` is built as a
`-no-pie` and a `-pie` executable linked against the libraries, and (`LX_DLOPEN`) as a PIE that
links `libint.so` and `liboth.so` and `dlopen`s `libgen.so`.

The generator also writes `pre.txt` and `nonpre.txt`: the own symbols that are and are not
preemptible, for the script's check of `libgen.so`'s dynamic relocations; and `prot-data.c`
and `prot-fn.c` (`protC`), executables that need a copy relocation of a protected data symbol
or a canonical PLT entry of a protected function, which must fail to link or run correctly.

Variant 0 has every combination of kind, binding, visibility and interposer; the others are
random. Usage: `pic-harness DIR SEED COUNT` (writes `DIR/v0` … `DIR/v(COUNT-1)`).
-/

open X86Asm VerifiedAsm LinkSample

namespace PicHarness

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

def libVal (j : Nat) : Nat := 0x10000 + j
def exeVal (j : Nat) : Nat := 0x20000 + j
def intVal (j : Nat) : Nat := 0x30000 + j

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

/-- Every combination of kind, binding, visibility and interposer. -/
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
  [("lx_exe_data", .data, 0x501), ("lx_exe_fn", .func, 0x502), ("lx_exe_tls", .tls, 0x503),
   ("lx_oth_data", .data, 0x601), ("lx_oth_fn", .func, 0x602), ("lx_oth_tls", .tls, 0x603),
   ("environ", .data, 0)]

def symType : Kind → SymType
  | .data => .object | .func => .function | .tls => .tlsObject

/-- The accessors of a symbol of kind `k`: name suffix, and whether it returns a pointer. -/
def accessors (k : Kind) (deref : Bool := true) : List (String × Bool) :=
  match k with
  | .data => [("addr", true)] ++ (if deref then [("load", false)] else [])
  | .func => [("addr", true)] ++ (if deref then [("call", false)] else [])
  | .tls => [("tls", true)]

/-- Every symbol the library refers to, with its kind and whether its accessors dereference
it (not for absent weak symbols). -/
def targets (v : Variant) : List (String × Kind × Bool) :=
  v.own.map (fun o => (o.name, o.kind, true)) ++
  externals.map (fun (n, k, _) => (n, k, true)) ++
  v.weak.map fun w => (w.name, w.kind, w.at_ != .absent)

/-- The names in `lx_ptrs`, in order: every data and function target, and `strlen`. -/
def ptrNames (v : Variant) : List String :=
  ((targets v).filter (fun (_, k, _) => k != .tls)).map (·.1) ++ ["strlen"]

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
  [{ name := "strlen", type := .function }, { name := Emit.tlsGetAddr, type := .function },
   { name := "lx_ptrs", type := .object,
     definition := some (.atLabel (.bytes (8 * (ptrNames v).length)) 3) }] ++
  (accessorNames v).map fun n => fnSym n

def strLabel : String := ".Llx_str"

def text (v : Variant) : List Item :=
  let syms := symbols v
  let cm := CodeModel.pic
  let pre := CodeModel.indirectName cm syms
  (v.own.zipIdx.flatMap fun (o, j) =>
    if o.kind == .func then
      fn o.name [ins (.mov (.reg (.low .rax .W64)) (.imm (.int64 (libVal j).toInt64))), ret]
    else []) ++
  ((targets v).flatMap fun (n, k, d) =>
    (accessors k d).flatMap fun (a, _) =>
      fn s!"{n}_{a}" <| match k, a with
        | .data, "addr" => Emit.items (CodeModel.dataAddr cm (pre n) n .rax) ++ [ret]
        | .data, _ => Emit.items (CodeModel.dataLoad cm (pre n) n .rax) ++ [ret]
        | .func, "addr" => Emit.items (CodeModel.funcAddr cm (pre n) n .rax) ++ [ret]
        | .func, _ => aligned (Emit.items (CodeModel.call cm (pre n) n))
        | .tls, _ => aligned (Emit.items (CodeModel.tlsAddr cm (pre n) n .rax))) ++
  fn "lx_strlen_call"
    (aligned (Emit.items (CodeModel.dataAddr cm (pre strLabel) strLabel .rdi ++ CodeModel.call cm (pre "strlen") "strlen"))) ++
  fn "lx_strlen_addr" (Emit.items (CodeModel.funcAddr cm (pre "strlen") "strlen" .rax) ++ [ret])

def defs (v : Variant) (k : Kind) : List Item :=
  v.own.zipIdx.flatMap fun (o, j) =>
    if o.kind == k then [Item.align 3 .explicit, Item.label o.name] ++ (Item.int? 8 (libVal j)).toList
    else []

def program (v : Variant) : X86Asm.Program :=
  { sections :=
      [⟨.text, text v⟩,
       ⟨.data, defs v .data ++ [Item.align 3 .explicit, Item.label "lx_ptrs"] ++
          (ptrNames v).map fun n => Item.symAbs 8 n 0⟩,
       ⟨.tdata, defs v .tls⟩,
       ⟨.rodata, [Item.label strLabel, Item.cstring v.str]⟩],
    symbols := symbols v }

/-! ## The C side -/

def cDecl (n : String) : Kind → String
  | .data => s!"extern long {n};\n"
  | .func => s!"extern long {n}(void);\n"
  | .tls => s!"extern __thread long {n};\n"

def cDef (n : String) (k : Kind) (val : Nat) (weak : Bool) : String :=
  let w := if weak then "__attribute__((weak)) " else ""
  match k with
  | .data => s!"{w}long {n} = {val};\n"
  | .func => s!"{w}long {n}(void) \{ return {val}; }\n"
  | .tls => s!"{w}__thread long {n} = {val};\n"

/-- The C file defining the interposers of `libint.so` (`lib`), or those of the executable. -/
def interposers (v : Variant) (inLib : Bool) : String :=
  String.join <| v.own.zipIdx.filterMap fun (o, j) =>
    match o.interp, inLib with
    | .lib, true | .both, true => some (cDef o.name o.kind (intVal j) o.weakInterp)
    | .exe, false | .both, false => some (cDef o.name o.kind (exeVal j) o.weakInterp)
    | _, _ => none

def weakVal (j : Nat) : Nat := 0x700 + j

/-- The lazy-binding probe, linked into `libgen.so` (`lazy.c`): `lx_lazy_probe` calls the
preemptible `lx_late` through the library's PLT (a `R_X86_64_JUMP_SLOT`, which the script
requires). `liblate.so` (`late.c`) defines `lx_late` too, and the `dlopen` build of `main.c`
`dlopen`s it (`RTLD_GLOBAL`) after `libgen.so` (`RTLD_LOCAL`, so outside the global scope) and
before the first call. Under lazy binding the slot is resolved at that first call, in the
global scope, which now has `liblate.so` (2); under eager binding it was bound when
`libgen.so` was loaded, to the library's own definition (1). (In the linked executables
`libgen.so` is in the global scope ahead of `liblate.so`, so both bindings give 1 and the
probe is not run there.) The
two runs expect 2 and 1 (the script passes `lazy` or `eager`), so a library loaded eagerly in
the lazy run (`RTLD_NOW`, or `LD_BIND_NOW` in both runs) fails the check. -/
def lazyC : String :=
  "/* libgen.so's lazy-binding probe (tests/PicHarness.lean, lazyC). */\n" ++
  "__attribute__((noinline)) int lx_late(void) { return 1; }\n" ++
  "int lx_lazy_probe(void) { return lx_late(); }\n"

def lateC : String :=
  "/* liblate.so: the definition of lx_late that only a lazy binding sees. */\n" ++
  "int lx_late(void) { return 2; }\n"

def othC (v : Variant) : String :=
  "/* liboth.so: data, a function and thread-local data the generated library refers to. */\n" ++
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
     | .data => check s!"p_{n}_load() == {w}" ++ check s!"*(long *){addr} == {w}"
     | .func => check s!"p_{n}_call() == {w}" ++ check s!"((long (*)(void)){addr})() == {w}"
     | .tls => check s!"*(long *){addr} == {w}") ++
    (if o.vis == .default then check s!"{addr} == {ca}"
     else if o.interp != .none then check s!"{addr} != {ca}"
     else if o.vis == .«protected» then check s!"{addr} == {ca}"
     else check s!"{ca} == NULL") ++
    -- What C finds is the first definition in the global scope.
    (if o.interp != .none || o.vis != .hidden then
       (if o.kind == .func then
          check s!"((long (*)(void)){ca})() == {o.cSees j}" ++
          -- A direct call from C (through the executable's PLT).
          (if o.interp == .none then "#ifndef LX_DLOPEN\n" else "") ++
          check s!"{n}() == {o.cSees j}" ++ (if o.interp == .none then "#endif\n" else "")
        else check s!"*(long *){ca} == {o.cSees j}")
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
    (v.weak.zipIdx.filterMap fun (w, j) =>
      if w.at_ == .exe then some (cDef w.name w.kind (weakVal j) false) else none) ++
    [interposers v false]
  let init := String.join <| accs.map fun (a, p) =>
    s!"  p_{a} = ({fp p})GET({a});\n"
  let extChecks := String.join <| externals.map fun (n, k, x) =>
    match k with
    | .data =>
      check s!"p_{n}_addr() == (void *)&{n}" ++ check s!"p_{n}_load() == (long){n}" ++
      (if n == "environ" then "" else check s!"p_{n}_load() == {x}") ++
      check s!"ptrs[{ptrIdx n}] == p_{n}_addr()"
    | .func =>
      check s!"p_{n}_addr() == (void *)&{n}" ++ check s!"p_{n}_call() == {x}" ++
      check s!"ptrs[{ptrIdx n}] == p_{n}_addr()"
    | .tls => check s!"p_{n}_tls() == (void *)&{n}" ++ check s!"*(long *)p_{n}_tls() == {x}"
  let weakChecks := String.join <| v.weak.zipIdx.map fun (w, j) =>
    let n := w.name
    s!"  /* {n}: weak undefined {repr w.kind} {repr w.vis}, {repr w.at_} */\n" ++
    (if w.at_ == .absent then check s!"p_{n}_addr() == NULL"
     else check s!"p_{n}_addr() == (void *)&{n}" ++
       check s!"p_{n}_{if w.kind == .data then "load" else "call"}() == {weakVal j}") ++
    check s!"ptrs[{ptrIdx n}] == p_{n}_addr()"
  let strChecks :=
    check s!"p_lx_strlen_call() == {v.str.length}" ++
    check s!"p_lx_strlen_call() == (long)strlen(\"{v.str}\")" ++
    check "p_lx_strlen_addr() == (void *)&strlen" ++
    check s!"ptrs[{ptrIdx "strlen"}] == p_lx_strlen_addr()"
  -- Stores through the library's address are seen by its loads, and by C.
  let stores := String.join <| v.own.zipIdx.filterMap fun (o, j) =>
    if o.kind != .data then none else
    some (s!"  *(long *)p_{o.name}_addr() = {0x900000 + j};\n" ++
      check s!"p_{o.name}_load() == {0x900000 + j}" ++
      (if o.vis == .default || o.interp == .none && o.vis == .«protected» then
        check s!"*(long *){cAddr o} == {0x900000 + j}"
       -- The interposer C sees is not the library's object.
       else if o.interp != .none then check s!"*(long *){cAddr o} == {o.cSees j}" else ""))
  "/* Generated by tests/PicHarness.lean. */\n#define _GNU_SOURCE\n" ++
  "#include <dlfcn.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n" ++
  "#include <unistd.h>\n" ++
  "static int bad, nchecks;\n" ++
  "#define CHECK(c) do { nchecks++; if (!(c)) { printf(\"FAIL: %s\\n\", #c); bad = 1; } } while (0)\n" ++
  "#ifdef LX_DLOPEN\nstatic void *lib;\n" ++
  "static void *need(const char *n) {\n" ++
  "  void *p = dlsym(lib, n);\n" ++
  "  if (!p) { printf(\"FAIL: dlsym %s\\n\", n); exit(1); }\n  return p;\n}\n" ++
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
  "#else\n  void **ptrs = lx_ptrs;\n#endif\n" ++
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
a protected function (`fn`), of the library that nothing interposes: an executable then needs a
copy relocation or a canonical PLT entry, which the library's own direct references would miss.
The linker must reject them, or the accesses must agree (the program exits 0). -/
def protC (v : Variant) (k : Kind) : Option String :=
  (v.own.find? fun o => o.kind == k && o.vis == .«protected» && o.interp == .none).map fun o =>
    let n := o.name
    -- What the library needs from the executable.
    String.join ((externals.filter (·.1.startsWith "lx_exe")).map fun (n, k, x) => cDef n k x false) ++
    match k with
    | .func => s!"extern long {n}(void);\nextern void *{n}_addr(void);\n" ++
        s!"int main(void) \{ return {n}_addr() == (void *)&{n} ? 0 : 1; }\n"
    | _ => s!"extern long {n};\nextern long *{n}_addr(void);\nextern long {n}_load(void);\n" ++
        s!"int main(void) \{ {n} = 5; return {n}_addr() == &{n} && {n}_load() == 5 ? 0 : 1; }\n"

/-- The own symbols that are (`true`) or are not preemptible under `pic`. -/
def preNames (v : Variant) (pre : Bool) : String :=
  String.join <| v.own.filterMap fun o =>
    if (o.vis == .default) == pre then some (o.name ++ "\n") else none

end PicHarness

open PicHarness in
def main (args : List String) : IO UInt32 := do
  let [dir, seed, count] := args | IO.eprintln "usage: pic-harness DIR SEED COUNT"; return 2
  let (some seed, some count) := (seed.toNat?, count.toNat?)
    | IO.eprintln "pic-harness: SEED and COUNT are numbers"; return 2
  let mut bad := false
  for i in [0:count] do
    let v := if i == 0 then exhaustive else
      (genVariant.run ((UInt64.ofNat (seed * 1000003 + i) * 0x9E3779B97F4A7C15) ||| 1)).1
    let p := program v
    let errs := p.check ++ p.checkLink .pic
    unless errs.isEmpty do
      IO.eprintln s!"FAIL v{i}: the library has checker errors: {errs.take 5}"
      bad := true
    -- The preemptibility the harness expects is the program layer's.
    for o in v.own do
      let s := p.symbols.find? (·.name == o.name)
      unless (s.map (·.preemptible .pic)) == some (o.vis == .default) do
        IO.eprintln s!"FAIL v{i}: {o.name} preemptibility differs from the harness's"
        bad := true
    let d := s!"{dir}/v{i}"
    IO.FS.createDirAll d
    ElfOut.writeProgram s!"{d}/gen" (← peepholeChecked { codeModel := .pic } p)
    IO.FS.writeFile s!"{d}/main.c" (main_c v)
    IO.FS.writeFile s!"{d}/int.c" (intC v)
    IO.FS.writeFile s!"{d}/oth.c" (othC v)
    IO.FS.writeFile s!"{d}/lazy.c" lazyC
    IO.FS.writeFile s!"{d}/late.c" lateC
    if let some c := protC v .data then IO.FS.writeFile s!"{d}/prot-data.c" c
    if let some c := protC v .func then IO.FS.writeFile s!"{d}/prot-fn.c" c
    IO.FS.writeFile s!"{d}/pre.txt" (preNames v true)
    IO.FS.writeFile s!"{d}/nonpre.txt" (preNames v false)
  return if bad then 1 else 0
