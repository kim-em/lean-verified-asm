/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Interface
import A64ProgramTests

/-!
# AArch64 code-model sample programs

The programs of the AArch64 link oracle (`tests/A64LinkOracle.lean`, run by
`tests/aarch64/link-oracle.sh`; step 16.9 of milestone 16), the AArch64 counterpart of
`tests/LinkSample.lean`.

`sample cm` reaches every kind of symbol (undefined, global, hidden, local, common, undefined
weak of default and of hidden visibility; data and functions; no TLS, which is milestone 20's)
by every reference kind, with the code-model emitters for `cm` (`CodeModel.dataAddr`,
`dataLoad` both aligned and not, `funcAddr`, `call`; into several registers), plus absolute
8-byte words in writable data. Each access is a function returning its result in `x0`, which a C
harness (`harness cm`) calls and compares with what C computes. Under `pic` the harness, a PIE
linked against the shared library, also defines (interposes) the library's global symbols and
the default-visibility weak function; `harness cm true` instead leaves the executables' imports
to the `provider` library.

`negatives cm` are single-reference programs the code-model checker refuses under `pie` or
`pic` and `ld` refuses too, each with the diagnostic it must give. `facts` are the black-box
`ld` behaviours of step 16.0 (`docs/ASM-aarch64.md`) that the checker's rules rest on, most of
them programs the checker refuses although `ld` links them without a diagnostic: they are
asserted so that a binutils change fails loudly.

`copySample` and `copyCases`, `pltSample` and `pltCases` are the AArch64 copy-relocation and
canonical-PLT samples (`--assume-copy-relocs`, `--assume-canonical-plt`), with AArch64's own
forcing rules (`Check.forcesCopy`, `Check.forcesCanonicalPlt`: unlike on x86-64, a PC-relative
reference alone forces either). `veneerSample` calls between `.text` and a section placed
512 MiB away (`--section-start`), through the veneers `ld` adds. `farCases` are link-only
programs at the edges of the `ADR_PREL_PG_HI21`, `ADR_GOT_PAGE` and `PREL32` ranges.
-/

open VerifiedAsm AArch64Asm AArch64Asm.AArch64 Kraken.AArch64
open A64ProgramTests (off offE pre post imm immE sh)

namespace A64LinkSample

/-! ## Helpers -/

def ins {w} (op : Operation w) : AArch64Asm.Item := .instr ⟨w, op⟩
def ret : AArch64Asm.Item := ins (.RET .X30)
def L (l : String) : ConstExpr := .label l
def plus (l : String) (k : Int64) : ConstExpr := .add (.label l) (.int64 k)
/-- A data word of `n` bytes. -/
def word (n : Nat) (e : ConstExpr) : AArch64Asm.Item := .kraken (.word n e)
/-- `e - .`. -/
def rel (e : ConstExpr) : ConstExpr := .sub e .before_current_instruction
def r64 (r : XReg) : RegOrZr .W64 := .low (.reg r) .W64
/-- `mov Xd, Xn` (`orr Xd, xzr, Xn`). -/
def movReg (dst src : XReg) : AArch64Asm.Item :=
  ins (.ORR_s (w := .W64) (r64 dst) .XZR (sh (r64 src) .LSL 0))
/-- `movz Xd, #k`. -/
def movImm (dst : XReg) (k : Int64) : AArch64Asm.Item := ins (.MOVZ (w := .W64) (r64 dst) (.int64 k) .LSL0)
def items (c : Code) : List AArch64Asm.Item := Emit.items c

def fnSym (n : String) (b : Binding := .global) (v : Visibility := .default) : Symbol :=
  { name := n, binding := b, visibility := v, type := .function,
    definition := some (.atLabel (.untilLabel s!".Lend_{n}")) }

/-- A function `n` with body `body` (ending in `ret`). -/
def fn (n : String) (body : List AArch64Asm.Item) : List AArch64Asm.Item :=
  [Item.label n] ++ body ++ [Item.label s!".Lend_{n}"]

/-- A frame record around `body`, for a function that calls: `stp x29, x30, [sp, #-16]!;
mov x29, sp; body; ldp x29, x30, [sp], #16; ret`. -/
def framed (body : List AArch64Asm.Item) : List AArch64Asm.Item :=
  [ins (.STP (w := .W64) .X29 .X30 (pre .SP (-16))), ins (.ADD_e (w := .W64) .X29 .SP (imm 0))] ++
    body ++ [ins (.LDP (w := .W64) .X29 .X30 (post .SP 16)), ret]

/-- `body`, whose result is in `r`, then `mov x0, r` and `ret`. -/
def leaf (r : XReg) (body : Code) : List AArch64Asm.Item :=
  items body ++ (if r == .X0 then [] else [movReg .X0 r]) ++ [ret]

/-- A data object of 8 bytes, defined here, aligned to 8. -/
def obj (n : String) (b : Binding := .global) (v : Visibility := .default) (size : Nat := 8)
    (log2Align : Nat := 3) (type : SymType := .object) : Symbol :=
  { name := n, binding := b, visibility := v, type,
    definition := some (.atLabel (.bytes size) log2Align) }

/-- `[.p2align 3, l:]`. -/
def at8 (l : String) : List AArch64Asm.Item := [Item.align 3 .explicit, Item.label l]

/-! ## The sample -/

/-- The data symbols: name, binding, visibility, defined here (in `.data`, with this value). -/
def dataSyms : List (String × Binding × Visibility × Option Int) :=
  [("lx_ext_data", .global, .default, none),
   ("lx_glob_data", .global, .default, some 0x1111),
   ("lx_hid_data", .global, .hidden, some 0x2222),
   ("lx_loc_data", .«local», .default, some 0x3333)]

/-- A global common data symbol (8 bytes): indirect under every code model, since another
object's or a shared library's definition may take its place. -/
def commSyms : List String := ["lx_comm"]

/-- A hidden undefined weak data object, which resolves to 0 (only its address is taken). -/
def weakData : List String := ["lx_weak_hid"]

/-- The functions: name, binding, visibility, defined here (returning this value). -/
def fnSyms : List (String × Binding × Visibility × Option Int64) :=
  [("lx_ext_fn", .global, .default, none),
   ("lx_glob_fn", .global, .default, some 7),
   ("lx_hid_fn", .global, .hidden, some 8),
   ("lx_loc_fn", .«local», .default, some 9)]

/-- The undefined weak functions: `lx_weak_fn` (default visibility; under `pic` the harness
defines it, and so does the provider library), and `lx_weak_hid_fn` (hidden, always absent).
Their calls go through the GOT and are skipped when the slot holds 0. -/
def weakFns : List (String × Visibility) :=
  [("lx_weak_fn", .default), ("lx_weak_hid_fn", .hidden)]

/-- The value a skipped call to an absent weak function leaves in `x0`. -/
def skipped : Int64 := 5

/-- The registers the accessors compute into, in turn (caller-saved, not `x18`). -/
def regs : List XReg := [.X0, .X1, .X7, .X9, .X15, .X16, .X17, .X3]

def reg (i : Nat) : XReg := regs.getD (i % regs.length) .X0

def accessors : List String :=
  dataSyms.flatMap (fun (n, _) => [s!"{n}_addr", s!"{n}_load", s!"{n}_loadu"]) ++
  commSyms.flatMap (fun n => [s!"{n}_addr", s!"{n}_load", s!"{n}_loadu"]) ++
  weakData.map (fun n => s!"{n}_addr") ++
  (fnSyms.map (·.1) ++ weakFns.map (·.1)).flatMap fun n => [s!"{n}_addr", s!"{n}_call"]

def symbols : List Symbol :=
  dataSyms.map (fun (n, b, v, d) => match d with
    | some _ => obj n b v
    | none => { name := n, binding := b, visibility := v, type := .object }) ++
  commSyms.map (fun n => { name := n, type := .object, definition := some (.common 8 8) }) ++
  weakData.map (fun n => { name := n, binding := .weak, visibility := .hidden, type := .object }) ++
  fnSyms.map (fun (n, b, v, d) => match d with
    | some _ => fnSym n b v
    | none => { name := n, binding := b, visibility := v, type := .function }) ++
  weakFns.map (fun (n, v) => { name := n, binding := .weak, visibility := v, type := .function }) ++
  [obj "lx_ptrs" (size := 40)] ++
  accessors.map (fnSym ·)

def text (cm : CodeModel) : List AArch64Asm.Item :=
  let pre := cm.indirectName symbols
  let nul := nullableName symbols
  let data := (dataSyms.map (·.1) ++ commSyms).zipIdx.flatMap fun (n, i) =>
    fn s!"{n}_addr" (leaf (reg i) (CodeModel.dataAddr cm (pre n) n (reg i))) ++
    fn s!"{n}_load" (leaf (reg (i + 1)) (CodeModel.dataLoad cm (pre n) n (reg (i + 1)) true)) ++
    fn s!"{n}_loadu" (leaf (reg (i + 2)) (CodeModel.dataLoad cm (pre n) n (reg (i + 2)) false))
  let weak := weakData.flatMap fun n => fn s!"{n}_addr" (leaf .X9 (CodeModel.dataAddr cm (pre n) n .X9))
  let fns := (fnSyms.map (·.1) ++ weakFns.map (·.1)).zipIdx.flatMap fun (n, i) =>
    fn s!"{n}_addr" (leaf (reg (i + 3)) (CodeModel.funcAddr cm (pre n) n (reg (i + 3)))) ++
    fn s!"{n}_call" (framed (movImm .X0 skipped :: items (CodeModel.call cm (nul n) n s!".Lskip_{n}")))
  (fnSyms.flatMap fun (n, _, _, d) => match d with
    | some v => fn n [movImm .X0 v, ret]
    | none => []) ++ data ++ weak ++ fns

def data : List AArch64Asm.Item :=
  (dataSyms.flatMap fun (n, _, _, d) => match d with
    | some v => at8 n ++ (Item.int? 8 v).toList
    | none => []) ++
  -- Absolute 64-bit words in writable data: dynamic relocations under `pie` and `pic`.
  at8 "lx_ptrs" ++ ["lx_ext_data", "lx_glob_fn", "lx_loc_data", "lx_hid_fn", "lx_weak_hid"].map
    (word 8 <| L ·)

def sample (cm : CodeModel) : AArch64Asm.Program :=
  { sections := [{ name := .text, items := text cm }, { name := .data, items := data }],
    symbols := symbols }

/-! ## The C harness -/

/-- The provider library for the executables' imports (`harness cm true`): the undefined
symbols, the default-visibility weak function, and a protected definition of the common symbol
(which takes the common symbol's place). -/
def provider : String :=
  "long lx_ext_data = 0x4444;\nlong lx_ext_fn(void) { return 42; }\n" ++
  "long lx_weak_fn(void) { return 1234; }\n" ++
  "__attribute__((visibility(\"protected\"))) long lx_comm = 0x6666;\n"

def check (c : String) : String := s!"  if (!({c})) \{ printf(\"FAIL: %s\\n\", \"{c}\"); bad = 1; }\n"

/-- The harness: defines the undefined symbols (or, with `dso`, leaves them to the provider
library, which the executable is linked against), under `pic` interposes the global ones and
defines `lx_weak_fn`, calls every accessor and compares. Exits 0 when all agree. -/
def harness (cm : CodeModel) (dso : Bool := false) : String :=
  let pic := cm == .pic
  -- Whether `lx_weak_fn` is defined somewhere in the link.
  let weakHere := pic || dso
  let decls := String.join <|
    ((dataSyms.map (·.1) ++ commSyms).map fun n =>
      s!"extern long *{n}_addr(void); extern long {n}_load(void), {n}_loadu(void);\n") ++
    (weakData.map fun n => s!"extern long *{n}_addr(void);\n") ++
    ((fnSyms.map (·.1) ++ weakFns.map (·.1)).map fun n =>
      s!"extern void *{n}_addr(void); extern long {n}_call(void);\n") ++
    ["extern long lx_comm;\nextern void *lx_ptrs[5];\n"]
  let defs := String.join <|
    (if dso then ["extern long lx_ext_data;\n", "extern long lx_ext_fn(void);\n",
       "extern long lx_weak_fn(void);\n"]
     else ["long lx_ext_data = 0x4444;\n", "long lx_ext_fn(void) { return 42; }\n"]) ++
    (if pic then ["long lx_glob_data = 0x5555;\n", "long lx_glob_fn(void) { return 1007; }\n",
       "long lx_weak_fn(void) { return 1234; }\n"]
     else ["extern long lx_glob_data;\n", "extern long lx_glob_fn(void);\n"])
  let loads (n v : String) : List String :=
    [check s!"{n}_load() == {v}", check s!"{n}_loadu() == {v}"]
  let checks := String.join <|
    [check "lx_ext_data_addr() == &lx_ext_data"] ++ loads "lx_ext_data" "lx_ext_data" ++
    [check "lx_glob_data_addr() == &lx_glob_data"] ++ loads "lx_glob_data" "lx_glob_data" ++
    [check "*lx_hid_data_addr() == 0x2222"] ++ loads "lx_hid_data" "0x2222" ++
    [check "*lx_loc_data_addr() == 0x3333"] ++ loads "lx_loc_data" "0x3333" ++
    [check "lx_comm_addr() == &lx_comm"] ++ loads "lx_comm" "lx_comm" ++
    [check "lx_weak_hid_addr() == 0",
     check "lx_ext_fn_call() == 42", check "lx_ext_fn_addr() == (void *)lx_ext_fn",
     check "lx_glob_fn_addr() == (void *)lx_glob_fn",
     check s!"lx_glob_fn_call() == {if pic then 1007 else 7}",
     check "lx_hid_fn_call() == 8", check "lx_loc_fn_call() == 9",
     check "((long (*)(void))lx_hid_fn_addr())() == 8",
     check "((long (*)(void))lx_loc_fn_addr())() == 9",
     check "lx_weak_hid_fn_addr() == 0", check s!"lx_weak_hid_fn_call() == {skipped}",
     check "lx_ptrs[0] == (void *)&lx_ext_data", check "lx_ptrs[1] == lx_glob_fn_addr()",
     check "lx_ptrs[2] == (void *)lx_loc_data_addr()", check "lx_ptrs[3] == lx_hid_fn_addr()",
     check "lx_ptrs[4] == 0"] ++
    (if weakHere then [check "lx_weak_fn_addr() == (void *)lx_weak_fn",
       check "lx_weak_fn_call() == 1234"]
     else [check "lx_weak_fn_addr() == 0", check s!"lx_weak_fn_call() == {skipped}"]) ++
    (if pic then [check "lx_glob_data == 0x5555"] else [check "lx_glob_data == 0x1111"]) ++
    (if dso then [check "lx_ext_data == 0x4444", check "lx_comm == 0x6666"] else [])
  "#include <stdio.h>\n" ++ decls ++ defs ++
  "int main(void) {\n  int bad = 0;\n" ++ checks ++ "  return bad;\n}\n"

/-! ## Refused references `ld` refuses too -/

/-- A one-function program: `lx_f` with `text` in `.text`, the data `lx_ds` (global, at the start
of `.data`), `lx_g` (global) and `lx_d` (local), and the sections `other`. The symbols: those,
the undefined weak `lx_w`, the hidden undefined weak `lx_hw`, and `extra`. -/
def prog (text : List AArch64Asm.Item) (other : List AArch64Asm.Section := [])
    (extra : List Symbol := []) (framedFn : Bool := false) : AArch64Asm.Program :=
  { sections := [{ name := .text, items := fn "lx_f" (if framedFn then framed text else text ++ [ret]) },
      { name := .data, items := at8 "lx_ds" ++ [Item.int 8 3] ++ at8 "lx_g" ++ [Item.int 8 2] ++
          at8 "lx_d" ++ [Item.int 8 1] }] ++ other,
    symbols := [fnSym "lx_f", obj "lx_ds", obj "lx_g", obj "lx_d" (b := .«local»),
      { name := "lx_w", binding := .weak }, { name := "lx_hw", binding := .weak, visibility := .hidden }] ++
      extra }

/-- The extern object `lx_e`, defined in the shared library the script links the negatives
against. -/
def eSym : Symbol := { name := "lx_e", type := .object }

/-- A section `sec` holding the data word `it`, at the global object `lx_rel` (aligned to 8). -/
def wordSec (sec : SectionName) (it : AArch64Asm.Item) : AArch64Asm.Section :=
  { name := sec, items := at8 "lx_rel" ++ [it] }
def relSym : Symbol := obj "lx_rel"

def adrpAdd (s : String) : List AArch64Asm.Item := items (Emit.addrSeq .pageLo12 s .X0)
def gotLoad (s : String) : List AArch64Asm.Item := items (Emit.gotLoad s .X0)
def lo12Add (s : String) : List AArch64Asm.Item := [ins (.ADD_e (w := .W64) .X0 .X0 (immE (.lo12 (L s))))]

/-- The `ld` diagnostics the negative samples give. -/
def mayBindExt : String := "which may bind externally can not be used when making a shared object"
def abs32Local : String :=
  "relocation R_AARCH64_ABS32 against `a local symbol' can not be used when making a shared object"
def textRel : String := "read-only segment has dynamic relocations"

/-- One-reference programs `check` refuses under `cm` (`pie`, `pic`): name, a part of the text of
every error `check` reports, the program, and a part of the diagnostic `ld` must give when the
script links it (`gcc -pie -nostartfiles -Wl,-z,text` against a library defining `lx_e`, or
`gcc -shared -Wl,-z,text`). -/
def negatives (cm : CodeModel) : List (String × String × AArch64Asm.Program × String) :=
  let pd (s : String) := s!"a direct reference to {repr s}"
  let abs32 := ("abs32-data", "a 4-byte absolute data word to \"lx_d\" under --pie or --pic",
    prog [] [{ name := .data, items := [Item.align 2 .explicit, word 4 (L "lx_d")] }], abs32Local)
  let absRo := ("abs64-rodata", "an absolute data word to \"lx_d\" in the read-only section",
    prog [] [{ name := .rodata, items := [Item.align 3 .explicit, word 8 (L "lx_d")] }], textRel)
  let adrpExt := ("adrp-extern", pd "lx_e", prog (adrpAdd "lx_e") [] [eSym], mayBindExt)
  match cm with
  | .nonPic => []
  | .pie =>
    [adrpExt,
     ("prel32-extern-rodata", pd "lx_e", prog [] [wordSec .rodata (word 4 (rel (L "lx_e")))]
       [relSym, eSym], mayBindExt),
     abs32, absRo,
     ("adrp-weak", "a direct reference to the undefined weak symbol \"lx_w\"", prog (adrpAdd "lx_w"),
       mayBindExt),
     ("prel32-weak-rodata", "a direct reference to the undefined weak symbol \"lx_w\"",
       prog [] [wordSec .rodata (word 4 (rel (L "lx_w")))] [relSym], mayBindExt)]
  | .pic =>
    [adrpExt, abs32, absRo,
     ("adrp-preemptible", pd "lx_g", prog (adrpAdd "lx_g"), mayBindExt),
     ("prel32-preemptible-rodata", pd "lx_g",
       prog [] [wordSec .rodata (word 4 (rel (L "lx_g")))] [relSym], mayBindExt)]

/-! ## The `ld` facts of step 16.0 -/

/-- The black-box `ld` behaviours the checker's rules rest on (step 16.0: `docs/ASM-aarch64.md`,
"References and code models"), each a program: name, how the script links it (`nopie`, `pie`,
`shared`: with a C `main`, `FACT.c`, built non-PIE, PIE, or as a PIE against the shared
library; `static`), what it checks (`run`: the program runs and `main` exits 0; `link`: it links
with no diagnostic; `nop`: in the static link `lx_f`'s branch became a `nop`; `plt`: it links,
with an `R_AARCH64_JUMP_SLOT` for `lx_w`; `gotload`: `lx_f` still loads from the GOT, `ldr`
after the `adrp`, with no dynamic relocation against `lx_h`), the part of the text of every
error `check` reports under the link's code model (`""`: `check` accepts it), the program, and
`main` (`""` for none). -/
def facts : List (String × String × String × String × AArch64Asm.Program × String) :=
  let nd := "a direct reference to the undefined weak symbol \"lx_hw\""
  let hdr := "#include <stdio.h>\nextern long lx_f(void);\n"
  let nonzero (decl e : String) := hdr ++ decl ++ s!"int main(void) \{ return ({e}) != 0 ? 0 : 1; }\n"
  let relNz := nonzero "extern const int lx_rel;\n" "(char *)&lx_rel + lx_rel"
  let lh : Symbol := obj "lx_h" (v := .hidden)
  let hidData : AArch64Asm.Section := { name := .data, items := at8 "lx_h" ++ [Item.int 8 4] }
  [-- A hidden undefined weak name, which is absent, reached by `adrp` or `PREL32`: `ld` gives a
   -- nonzero address under every link type, silently (so: `nullableDirect`).
   ("adrp-hidden-weak-nopie", "nopie", "run", nd, prog (adrpAdd "lx_hw"), nonzero "" "lx_f()"),
   ("adrp-hidden-weak-pie", "pie", "run", nd, prog (adrpAdd "lx_hw"), nonzero "" "lx_f()"),
   ("adrp-hidden-weak-shared", "shared", "run", nd, prog (adrpAdd "lx_hw"), nonzero "" "lx_f()"),
   ("prel32-hidden-weak-pie", "pie", "run", nd,
     prog [] [wordSec .rodata (word 4 (rel (L "lx_hw")))] [relSym], relNz),
   -- A default-visibility one: `ld` refuses `adrp`, and `PREL32` in read-only data, under `-pie`
   -- (`negatives`), but not `PREL32` in writable data.
   ("prel32-weak-data-pie", "pie", "run", "a direct reference to the undefined weak symbol \"lx_w\"",
     prog [] [wordSec .data (word 4 (rel (L "lx_w")))] [relSym], relNz),
   -- Under `-shared`, `:lo12:` alone and `PREL32` in writable data to a preemptible definition
   -- link silently, bound to the library's own definition, which the executable interposes.
   ("lo12-preemptible-shared", "shared", "link", "a direct reference to \"lx_g\"", prog (lo12Add "lx_g"),
     ""),
   ("prel32-preemptible-data-shared", "shared", "run", "a direct reference to \"lx_g\"",
     prog [] [wordSec .data (word 4 (rel (L "lx_g")))] [relSym],
     hdr ++ "long lx_g = 7;\nextern const int lx_rel;\n" ++
       "int main(void) { return (char *)&lx_rel + lx_rel != (char *)&lx_g && lx_g == 7 ? 0 : 1; }\n"),
   -- A GOT form to a name of local binding: `as` writes `.data+16`, `ld` drops the offset, so
   -- the slot holds the start of the object's `.data` (`lx_ds`), not `lx_d`.
   ("got-local-nopie", "nopie", "run", "a GOT reference to \"lx_d\", which has local binding",
     prog (gotLoad "lx_d"),
     hdr ++ "extern long lx_ds;\nint main(void) { return lx_f() == (long)&lx_ds ? 0 : 1; }\n"),
   -- `bl` to an undefined weak name: a `nop` in a static link, a call through a PLT entry
   -- (to address 0 when it is absent) in a dynamic one.
   ("bl-weak-static", "static", "nop", "a branch to the undefined weak symbol \"lx_w\"",
     prog [ins (.BL (L "lx_w"))] (framedFn := true), hdr ++ "int main(void) { return 0; }\n"),
   ("bl-weak-nopie", "nopie", "plt", "a branch to the undefined weak symbol \"lx_w\"",
     prog [ins (.BL (L "lx_w"))] (framedFn := true), hdr ++ "int main(void) { return 0; }\n"),
   -- No GOT relaxation: a GOT load of a hidden definition stays a GOT load, its slot filled
   -- statically (accepted).
   ("got-hidden-nopie", "nopie", "gotload", "", prog (gotLoad "lx_h") [hidData] [lh],
     hdr ++ "extern long lx_h;\nint main(void) { return lx_f() == (long)&lx_h ? 0 : 1; }\n"),
   ("got-hidden-pie", "pie", "gotload", "", prog (gotLoad "lx_h") [hidData] [lh],
     hdr ++ "extern long lx_h;\nint main(void) { return lx_f() == (long)&lx_h ? 0 : 1; }\n")]

/-! ## Copy relocations -/

/-- The copied symbols: undefined data objects of shared libraries, and a common symbol. -/
def copyExt : List String := ["stdout", "stderr", "lx_copy_obj"]
def copyComm : String := "lx_copy_comm"
def copyNames : List String := copyExt ++ [copyComm]

def copyKinds : List String := ["addr", "addr8", "ld", "got", "st"]

def copySymbols : List Symbol :=
  copyExt.map (fun n => { name := n, type := .object }) ++
  [{ name := copyComm, type := .object, definition := some (.common 8 8) }] ++
  [obj "lx_cp_ptrs" (size := 32), obj "lx_cp_roq" (size := 32), obj "lx_cp_rol" (size := 16) (log2Align := 2),
   obj "lx_cp_rel" (size := 16) (log2Align := 2), obj "lx_cp_relq" (size := 32)] ++
  copyNames.flatMap fun n => copyKinds.map fun k => fnSym s!"lx_cp_{n}_{k}"

/-- `copySample`: for each copied name `n`, accessors `lx_cp_n_addr` (`adrp x0, n;
add x0, x0, :lo12:n`), `_addr8` (`n + 8`), `_ld` (`adrp x0, n; ldr x0, [x0, :lo12:n]`), `_got`
(the emitters' GOT access) and `_st` (`adrp x1, n; str x0, [x1, :lo12:n]`), and data words:
`.8byte n` in `.data` (`lx_cp_ptrs`) and `.rodata` (`lx_cp_roq`), `.4byte n` (`lx_cp_rol`),
`.4byte n - .` (`lx_cp_rel`) and `.8byte n - .` (`lx_cp_relq`) in `.rodata`. -/
def copySample : AArch64Asm.Program :=
  let acc (n : String) : List AArch64Asm.Item :=
    fn s!"lx_cp_{n}_addr" (leaf .X0 (Emit.addrSeq .pageLo12 n .X0)) ++
    fn s!"lx_cp_{n}_addr8" ([ins (.ADRP .X0 (plus n 8)),
      ins (.ADD_e (w := .W64) .X0 .X0 (immE (.lo12 (plus n 8)))), ret]) ++
    fn s!"lx_cp_{n}_ld" (leaf .X0 (Emit.loadSeq .pageLo12 n .X0 true)) ++
    fn s!"lx_cp_{n}_got" (leaf .X0 (CodeModel.dataAddr .nonPic true n .X0)) ++
    fn s!"lx_cp_{n}_st" [ins (.ADRP .X1 (L n)), ins (.STR (w := .W64) .X0 (offE .X1 (.lo12 (L n)))), ret]
  let words (l : String) (align : Nat) (w : String → AArch64Asm.Item) : List AArch64Asm.Item :=
    [Item.align align .explicit, Item.label l] ++ copyNames.map w
  { sections := [{ name := .text, items := copyNames.flatMap acc },
      { name := .data, items := words "lx_cp_ptrs" 3 (word 8 <| L ·) },
      { name := .rodata, items := words "lx_cp_roq" 3 (word 8 <| L ·) ++
          words "lx_cp_rol" 2 (word 4 <| L ·) ++ words "lx_cp_rel" 2 (word 4 <| rel <| L ·) ++
          words "lx_cp_relq" 3 (word 8 <| rel <| L ·) }],
    symbols := copySymbols }

/-- `libcopy.so`: the object `lx_copy_obj` and a definition of the common symbol, both default
visibility, and the library's own view of them (through its GOT, since it is built `-fPIC`). -/
def copyLib : String :=
  "long lx_copy_obj = 0x7777;\nlong lx_copy_comm = 0x8888;\n" ++
  "long *lx_copy_obj_dso(void) { return &lx_copy_obj; }\n" ++
  "long *lx_copy_comm_dso(void) { return &lx_copy_comm; }\n" ++
  "long lx_copy_obj_get(void) { return lx_copy_obj; }\n" ++
  "long lx_copy_comm_get(void) { return lx_copy_comm; }\n"

/-- The copy-relocation harness (compiled `-fPIC`, so that only the sample creates copy
relocations): every accessor and data word reaches `&n` as C sees it, the loads see the copied
initial contents, the library's own references reach the copy and see stores through the
sample's direct references, and `stdout`/`stderr` loaded by the sample work as streams (the
script checks the two lines printed). Exits 0 when all agree. -/
def copyHarness : String :=
  let decls := String.join <| copyNames.map fun n =>
    s!"extern char *lx_cp_{n}_addr(void), *lx_cp_{n}_addr8(void), *lx_cp_{n}_got(void);\n" ++
    s!"extern long lx_cp_{n}_ld(void);\nextern void lx_cp_{n}_st(long);\n"
  let checks := String.join <| copyNames.zipIdx.flatMap fun (n, i) =>
    let a := s!"(char *)&{n}"
    [check s!"lx_cp_{n}_addr() == {a}", check s!"lx_cp_{n}_addr8() == {a} + 8",
     check s!"lx_cp_{n}_got() == {a}", check s!"lx_cp_{n}_ld() == *(long *)&{n}",
     check s!"lx_cp_ptrs[{i}] == {a}", check s!"lx_cp_roq[{i}] == {a}",
     check s!"lx_cp_rol[{i}] == (unsigned long){a}",
     check s!"(char *)&lx_cp_rel[{i}] + lx_cp_rel[{i}] == {a}",
     check s!"(char *)&lx_cp_relq[{i}] + lx_cp_relq[{i}] == {a}"]
  "#include <stdio.h>\n" ++
  "extern long lx_copy_obj, lx_copy_comm;\n" ++
  "extern long *lx_copy_obj_dso(void), *lx_copy_comm_dso(void);\n" ++
  "extern long lx_copy_obj_get(void), lx_copy_comm_get(void);\n" ++
  "extern char *const lx_cp_ptrs[4], *const lx_cp_roq[4];\n" ++
  "extern const unsigned lx_cp_rol[4];\nextern const int lx_cp_rel[4];\n" ++
  "extern const long lx_cp_relq[4];\n" ++ decls ++
  "int main(void) {\n  int bad = 0;\n" ++ checks ++
  check "lx_copy_obj == 0x7777" ++ check "lx_copy_comm == 0x8888" ++
  check "lx_copy_obj_dso() == &lx_copy_obj" ++ check "lx_copy_comm_dso() == &lx_copy_comm" ++
  "  lx_cp_lx_copy_obj_st(0x1234); lx_cp_lx_copy_comm_st(0x5678);\n" ++
  check "lx_copy_obj_get() == 0x1234 && lx_copy_obj == 0x1234" ++
  check "lx_copy_comm_get() == 0x5678 && lx_copy_comm == 0x5678" ++
  "  fflush(stdout);\n" ++
  "  fputs(\"lx-copy: stdout ok\\n\", (FILE *)lx_cp_stdout_ld()); fflush(stdout);\n" ++
  "  fprintf((FILE *)lx_cp_stderr_ld(), \"lx-copy: stderr %s\\n\", \"ok\");\n" ++
  "  return bad;\n}\n"

/-- `p` with the data word `it` alone in section `sec`, at the global object `lx_w8`, whose
linked value the script checks (`wordSpec`). -/
def withWord (p : AArch64Asm.Program) (sec : SectionName) (it : AArch64Asm.Item) :
    AArch64Asm.Program :=
  { p with sections := p.sections ++ [{ name := sec, items := at8 "lx_w8" ++ [it] }],
           symbols := p.symbols ++
             [obj "lx_w8" (type := if sec == .tdata then .tlsObject else .object)] }

/-- The data word at `lx_w8` (`withWord`), for the script: `BYTES:abs:A` (`sym+A`),
`BYTES:rel:A` (`sym+A - .`), or `-` without one. -/
def wordSpec (p : AArch64Asm.Program) : String :=
  let w := p.sections.findSome? fun s =>
    match s.items.dropWhile (fun i => !(i matches .kraken (.label "lx_w8"))) with
    | _ :: .kraken (.word n e) :: _ => some (n, e)
    | _ => none
  match w with
  | none => "-"
  | some (n, e) =>
    match wordShape n e with
    | some (.abs _ a) => s!"{n}:abs:{a}"
    | some (.pcRel _ a) => s!"{n}:rel:{a}"
    | _ => "?"

/-- A case: name, program, whether `check` accepts it with the opt-in, what `ld` must do with it,
and for a failure the diagnostic. -/
abbrev Case := String × AArch64Asm.Program × Bool × String × String

/-- The reference forms of the cases, to `s`: code in `lx_cc`, and the data word `withWord`
places. -/
def caseProg (s : String) (ty : SymType) (text : List AArch64Asm.Item) : AArch64Asm.Program :=
  { sections := [{ name := .text, items := fn "lx_cc" (text ++ [ret]) }],
    symbols := [{ name := s, type := ty }, fnSym "lx_cc"] }

def noAlloc : SectionName := .custom ".lx_noalloc" { alloc := false }
def wtext : SectionName := .custom ".lx_wtext" { write := true, exec := true }

/-- What makes `ld` copy (`Check.forcesCopy`, `Check.copyExempt`), one case per program: the
references to `lx_copy_obj` (of `libcopy.so`), whether the checker accepts it under `nonPic` with
`--assume-copy-relocs`, and what `ld` must do with it (`gcc -no-pie -Wl,-z,text` against
`libcopy.so` and a trivial `main`): `copy` (links, with an `R_AARCH64_COPY` for `lx_copy_obj`),
`nocopy` (links, without one) or `fail` (does not link, with the diagnostic). The script checks
the outcome exactly, and the linked value of the data word (`withWord`): the copy's address plus
the addend (less its own place, if PC-relative), or a dynamic relocation against `lx_copy_obj`
with the addend. -/
def copyCases : List Case :=
  let o := "lx_copy_obj"
  let p (text : List AArch64Asm.Item) := caseProg o .object text
  let alone (sec : SectionName) (it : AArch64Asm.Item) := withWord (p []) sec it
  let forced (sec : SectionName) (it : AArch64Asm.Item) := withWord (p [ins (.ADRP .X0 (L o))]) sec it
  let unres (k : String) := s!"unresolvable R_AARCH64_{k} relocation against symbol `{o}'"
  [-- Code: every direct form copies, alone; the GOT does not.
   ("adrp", p [ins (.ADRP .X0 (L o))], true, "copy", ""),
   ("adrp-add", p (adrpAdd o), true, "copy", ""),
   ("adrp-ldr", p (items (Emit.loadSeq .pageLo12 o .X0 true)), true, "copy", ""),
   ("lo12-add", p (lo12Add o), true, "copy", ""),
   ("lo12-ldr", p [ins (.LDR (w := .W64) .X0 (.addr (offE .X0 (.lo12 (L o)))))], true, "copy", ""),
   ("got", p (gotLoad o), true, "nocopy", ""),
   -- `:lo12:` from a writable section does not force the copy: alone, `ld` refuses it.
   ("lo12-wtext", { p [] with sections := (p []).sections ++ [{ name := wtext, items := lo12Add o }] },
     false, "fail", unres "ADD_ABS_LO12_NC"),
   -- Words: PC-relative ones copy from any section, absolute 8-byte ones from a read-only one; in
   -- writable data an absolute 8-byte word stays a dynamic relocation.
   ("data-quad", alone .data (word 8 (L o)), true, "nocopy", ""),
   ("data-quad-addend", alone .data (word 8 (plus o 8)), true, "nocopy", ""),
   ("data-rel", alone .data (word 4 (rel (L o))), true, "copy", ""),
   ("data-rel64", alone .data (word 8 (rel (L o))), true, "copy", ""),
   ("rodata-quad", alone .rodata (word 8 (L o)), true, "copy", ""),
   ("rodata-quad-addend", alone .rodata (word 8 (plus o 8)), true, "copy", ""),
   ("rodata-rel", alone .rodata (word 4 (rel (L o))), true, "copy", ""),
   ("rodata-rel64", alone .rodata (word 8 (rel (L o))), true, "copy", ""),
   ("tdata-quad", alone .tdata (word 8 (L o)), true, "nocopy", ""),
   -- `ABS32` forces nothing: alone `ld` refuses it; with a copy forced, it reaches the copy.
   ("data-long", alone .data (word 4 (L o)), false, "fail", unres "ABS32"),
   ("rodata-long", alone .rodata (word 4 (L o)), false, "fail", unres "ABS32"),
   ("data-long-forced", forced .data (word 4 (L o)), true, "copy", ""),
   ("rodata-long-forced", forced .rodata (word 4 (L o)), true, "copy", ""),
   -- A non-allocated section forces nothing either; a writable `.tdata` word reaches a forced copy.
   ("noalloc-quad", alone noAlloc (word 8 (L o)), false, "fail", unres "ABS64"),
   ("noalloc-quad-forced", forced noAlloc (word 8 (L o)), true, "copy", ""),
   ("tdata-quad-forced", forced .tdata (word 8 (L o)), true, "copy", "")]

/-! ## Canonical PLT entries -/

/-- The functions whose addresses `pltSample` takes: glibc's `puts`, and `lx_plt_fn` of
`libplt.so` (`pltLib`). -/
def pltNames : List String := ["puts", "lx_plt_fn"]

def pltKinds : List String := ["addr", "addr8", "got", "ld"]

def pltSymbols : List Symbol :=
  pltNames.map (fun n => { name := n, type := .function }) ++
  [obj "lx_pl_ptrs" (size := 16), obj "lx_pl_relq" (size := 16), obj "lx_pl_roq" (size := 16),
   obj "lx_pl_rol" (size := 8) (log2Align := 2),
   obj "lx_pl_rel" (size := 8) (log2Align := 2)] ++
  (pltNames.flatMap fun n => pltKinds.map fun k => fnSym s!"lx_pl_{n}_{k}") ++
  ["lx_pl_call", "lx_pl_jump", "lx_pl_callptr"].map (fnSym ·)

/-- `pltSample`: a `nonPic` program that takes the addresses of shared-library functions
directly, as GCC's `-fno-pic` code does, for each name `n` of `pltNames`: accessors `lx_pl_n_addr`
(`adrp x0, n; add x0, x0, :lo12:n`, which gives `n` its canonical PLT entry), `_addr8` (`n + 8`),
`_got` (the emitters' GOT access) and `_ld` (`adrp x0, n; ldr x0, [x0, :lo12:n]`: the first 8
bytes at the address, the PLT entry's); data words `.8byte n` and `.8byte n - .` in `.data`
(`lx_pl_ptrs`, `lx_pl_relq`), `.8byte n`, `.4byte n` and `.4byte n - .` in `.rodata`
(`lx_pl_roq`, `lx_pl_rol`, `lx_pl_rel`); and calls of `lx_plt_fn`, which returns `0x4242`:
`lx_pl_call` (`bl`), `lx_pl_jump` (a tail call, `b`) and `lx_pl_callptr` (`blr` through the
direct address). -/
def pltSample : AArch64Asm.Program :=
  let acc (n : String) : List AArch64Asm.Item :=
    fn s!"lx_pl_{n}_addr" (leaf .X0 (Emit.addrSeq .pageLo12 n .X0)) ++
    fn s!"lx_pl_{n}_addr8" [ins (.ADRP .X0 (plus n 8)),
      ins (.ADD_e (w := .W64) .X0 .X0 (immE (.lo12 (plus n 8)))), ret] ++
    fn s!"lx_pl_{n}_got" (leaf .X0 (CodeModel.funcAddr .nonPic true n .X0)) ++
    fn s!"lx_pl_{n}_ld" (leaf .X0 (Emit.loadSeq .pageLo12 n .X0 true))
  let f := "lx_plt_fn"
  let words (l : String) (align : Nat) (w : String → AArch64Asm.Item) : List AArch64Asm.Item :=
    [Item.align align .explicit, Item.label l] ++ pltNames.map w
  let text := pltNames.flatMap acc ++ fn "lx_pl_call" (framed [ins (.BL (L f))]) ++
    fn "lx_pl_jump" [ins (.B (L f))] ++
    fn "lx_pl_callptr" (framed (items (Emit.addrSeq .pageLo12 f .X9 ++ [Emit.blr .X9])))
  { sections := [{ name := .text, items := text },
      { name := .data, items := words "lx_pl_ptrs" 3 (word 8 <| L ·) ++
          words "lx_pl_relq" 3 (word 8 <| rel <| L ·) },
      { name := .rodata, items := words "lx_pl_roq" 3 (word 8 <| L ·) ++
          words "lx_pl_rol" 2 (word 4 <| L ·) ++ words "lx_pl_rel" 2 (word 4 <| rel <| L ·) }],
    symbols := pltSymbols }

/-- `libplt.so`: the function `lx_plt_fn`, default visibility, and the library's own view of
its address (through its GOT, since it is built `-fPIC`). -/
def pltLib : String :=
  "long lx_plt_fn(void) { return 0x4242; }\n" ++
  "void *lx_plt_fn_dso(void) { return (void *)&lx_plt_fn; }\n"

/-- The canonical-PLT harness (compiled `-fPIC`, so that its own `&n` goes through its GOT):
every accessor and data word reaches `&n` as C sees it, which for `lx_plt_fn` is also the
address `libplt.so` sees (function-pointer equality), the load reads the bytes C reads there,
the three calls return `lx_plt_fn`'s value, and `puts` called through the sample's address
works (the script checks the line printed). Exits 0 when all agree. -/
def pltHarness : String :=
  let decls := String.join <| pltNames.map fun n =>
    s!"extern char *lx_pl_{n}_addr(void), *lx_pl_{n}_addr8(void), *lx_pl_{n}_got(void);\n" ++
    s!"extern long lx_pl_{n}_ld(void);\n"
  let checks := String.join <| pltNames.zipIdx.flatMap fun (n, i) =>
    let a := s!"(char *)&{n}"
    [check s!"lx_pl_{n}_addr() == {a}", check s!"lx_pl_{n}_addr8() == {a} + 8",
     check s!"lx_pl_{n}_got() == {a}", check s!"lx_pl_{n}_ld() == *(long *){a}",
     check s!"lx_pl_ptrs[{i}] == {a}", check s!"(char *)&lx_pl_relq[{i}] + lx_pl_relq[{i}] == {a}",
     check s!"lx_pl_roq[{i}] == {a}", check s!"lx_pl_rol[{i}] == (unsigned long){a}",
     check s!"(char *)&lx_pl_rel[{i}] + lx_pl_rel[{i}] == {a}"]
  "#include <stdio.h>\n" ++
  "extern long lx_plt_fn(void);\nextern void *lx_plt_fn_dso(void);\n" ++
  "extern char *const lx_pl_ptrs[2], *const lx_pl_roq[2];\nextern const long lx_pl_relq[2];\n" ++
  "extern const unsigned lx_pl_rol[2];\nextern const int lx_pl_rel[2];\n" ++
  "extern long lx_pl_call(void), lx_pl_jump(void), lx_pl_callptr(void);\n" ++ decls ++
  "int main(void) {\n  int bad = 0;\n" ++ checks ++
  check "lx_plt_fn_dso() == (void *)&lx_plt_fn" ++
  check "lx_pl_lx_plt_fn_addr() == (char *)lx_plt_fn_dso()" ++
  check "lx_pl_roq[1] == (char *)lx_plt_fn_dso()" ++
  check "lx_pl_call() == 0x4242 && lx_pl_jump() == 0x4242 && lx_pl_callptr() == 0x4242" ++
  check "((long (*)(void))lx_pl_lx_plt_fn_addr())() == 0x4242" ++
  "  fflush(stdout);\n" ++
  "  ((int (*)(const char *))lx_pl_puts_addr())(\"lx-plt: puts ok\"); fflush(stdout);\n" ++
  "  return bad;\n}\n"

/-- What gives a function its canonical PLT entry (`Check.forcesCanonicalPlt`), one case per
program: the references to `lx_plt_fn` (of `libplt.so`), whether the checker accepts it under
`nonPic` with `--assume-canonical-plt`, and what `ld` must do with it (`gcc -no-pie -Wl,-z,text`
against `libplt.so` and a trivial `main`): `canonical` (links, with the executable's dynamic
symbol `lx_plt_fn` undefined, `STT_FUNC`, and its value the PLT entry's address), `plain` (links,
with value 0: the libraries see the function's own address) or `fail` (does not link, with the
diagnostic). The script also checks the linked value of the data word (`withWord`): the PLT
entry's address plus the addend (less its own place, if PC-relative). Printed with the imports
typed (`Target.typedImports`). -/
def pltCases : List Case :=
  let f := "lx_plt_fn"
  let p (text : List AArch64Asm.Item) := caseProg f .function text
  let alone (sec : SectionName) (it : AArch64Asm.Item) := withWord (p []) sec it
  let forced (sec : SectionName) (it : AArch64Asm.Item) := withWord (p [ins (.ADRP .X0 (L f))]) sec it
  let unres (k : String) := s!"unresolvable R_AARCH64_{k} relocation against symbol `{f}'"
  [-- Code: every direct form gives the entry, alone (unlike on x86-64, PC-relative ones too);
   -- the GOT and branches do not.
   ("adrp", p [ins (.ADRP .X0 (L f))], true, "canonical", ""),
   ("adrp-add", p (adrpAdd f), true, "canonical", ""),
   ("adrp-add-addend", p [ins (.ADRP .X0 (plus f 8)), ins (.ADD_e (w := .W64) .X0 .X0 (immE (.lo12 (plus f 8))))],
     true, "canonical", ""),
   ("adrp-ldr", p (items (Emit.loadSeq .pageLo12 f .X0 true)), true, "canonical", ""),
   ("lo12-add", p (lo12Add f), true, "canonical", ""),
   ("got", p (gotLoad f), true, "plain", ""),
   ("bl", { p [] with sections := [{ name := .text, items := fn "lx_cc" (framed [ins (.BL (L f))]) }] },
     true, "plain", ""),
   ("b", { p [] with sections := [{ name := .text, items := fn "lx_cc" [ins (.B (L f))] }] },
     true, "plain", ""),
   -- Words: every 8-byte word and `PREL32`, from writable data and read-only data alike.
   ("data-quad", alone .data (word 8 (L f)), true, "canonical", ""),
   ("data-quad-addend", alone .data (word 8 (plus f 8)), true, "canonical", ""),
   ("data-rel", alone .data (word 4 (rel (L f))), true, "canonical", ""),
   ("data-rel64", alone .data (word 8 (rel (L f))), true, "canonical", ""),
   ("rodata-quad", alone .rodata (word 8 (L f)), true, "canonical", ""),
   ("rodata-rel", alone .rodata (word 4 (rel (L f))), true, "canonical", ""),
   ("tdata-quad", alone .tdata (word 8 (L f)), true, "canonical", ""),
   -- `ABS32` and non-allocated sections force nothing: alone `ld` refuses them.
   ("data-long", alone .data (word 4 (L f)), false, "fail", unres "ABS32"),
   ("rodata-long", alone .rodata (word 4 (L f)), false, "fail", unres "ABS32"),
   ("rodata-long-forced", forced .rodata (word 4 (L f)), true, "canonical", ""),
   ("data-long-forced", forced .data (word 4 (L f)), true, "canonical", ""),
   ("noalloc-quad", alone noAlloc (word 8 (L f)), false, "fail", unres "ABS64"),
   ("noalloc-quad-forced", forced noAlloc (word 8 (L f)), true, "canonical", "")]

/-! ## Veneers -/

/-- The far section, which the script places 512 MiB above `.text`
(`--section-start=.lx_far=0x20000000`). -/
def farSec : SectionName := .custom ".lx_far" { exec := true }

/-- `lx_vn_call` (in `.text`) calls `lx_vn_far` (in `.lx_far`), which calls `lx_vn_near` (in
`.text`, returning `0x1233`) and adds 1: both `bl`s are out of `CALL26`'s ±128 MiB, so `ld`
inserts a veneer for each, which may clobber only `x16`, `x17` and the flags. `lx_vn_call`
returns `0x1234`. -/
def veneerSample : AArch64Asm.Program :=
  { sections := [
      { name := .text, items := fn "lx_vn_call" (framed [ins (.BL (L "lx_vn_far"))]) ++
          fn "lx_vn_near" [movImm .X0 0x1233, ret] },
      { name := farSec, items := fn "lx_vn_far"
          (framed [ins (.BL (L "lx_vn_near")), ins (.ADD_e (w := .W64) .X0 .X0 (imm 1))]) }],
    symbols := [fnSym "lx_vn_call", fnSym "lx_vn_near", fnSym "lx_vn_far"] }

def veneerHarness : String :=
  "extern long lx_vn_call(void);\nint main(void) { return lx_vn_call() == 0x1234 ? 0 : 1; }\n"

/-! ## The edges of the page and `PREL32` ranges (linked, not run) -/

/-- Where the script places `.text` (`-Ttext`): `lx_start`, the reference, is its first word, so
`Page(P)` is `farText`. -/
def farText : Int := 0x200000000

/-- `lx_start: adrp x0, lx_tgt + a`, with `lx_tgt` at offset 0x1000 of the writable section
`.lx_tgt` of 0x2008 bytes (so `lx_tgt ± 0x1000` stays in it). -/
def farPage (a : Int64) : AArch64Asm.Program :=
  { sections := [{ name := .text, items := fn "lx_start" [ins (.ADRP .X0 (plus "lx_tgt" a)), ret] },
      { name := .custom ".lx_tgt" { write := true },
        items := [Item.align 3 .explicit, .zero 0x1000, Item.align 3 .explicit, Item.label "lx_tgt",
          .zero 0x1008] }],
    symbols := [fnSym "lx_start", obj "lx_tgt" (size := 0x1008)] }

/-- `lx_start: adrp x0, :got:lx_tgt; ldr x0, [x0, :got_lo12:lx_tgt]`. -/
def farGot : AArch64Asm.Program :=
  { sections := [{ name := .text, items := fn "lx_start" (gotLoad "lx_tgt" ++ [ret]) },
      { name := .data, items := at8 "lx_tgt" ++ [Item.int 8 0] }],
    symbols := [fnSym "lx_start", obj "lx_tgt"] }

/-- `.4byte lx_start - .` alone in `.data`. -/
def farPrel : AArch64Asm.Program :=
  { sections := [{ name := .text, items := fn "lx_start" [ret] },
      { name := .data, items := [Item.align 2 .explicit, word 4 (rel (L "lx_start"))] }],
    symbols := [fnSym "lx_start"] }

/-- The far cases, each linked alone by `ld -static -e lx_start -Ttext=farText` with one section
placed by `--section-start`: name, program, the section, its address, and what `ld` must do:
`ok`; `ok-got` (links, and the `adrp` reaches the page of `.got`); `wrap` (links, but the `adrp`
does not reach the page of `.got`: `ld` does not check `ADR_GOT_PAGE`, so the window over the GOT
slots is a hypothesis of the range theorem, not something `ld` enforces); `truncated:KIND`
(`ld` reports "relocation truncated to fit: R_AARCH64_KIND"). `ADR_PREL_PG_HI21` is checked
exactly: `Page(S + A) - Page(P)` in `[-2^32, 2^32)`, addend included; `PREL32` as signed 32 bits.
All accepted by `check` (the final layout is the link's, which the checker cannot see). -/
def farCases : List (String × AArch64Asm.Program × String × Int × String) :=
  let t := farText
  -- `.lx_tgt` such that `lx_tgt + a` is at `x`.
  let page (n : String) (a : Int64) (x : Int) (want : String) :=
    (n, farPage a, ".lx_tgt", x - 0x1000 - a.toInt, want)
  let pg := "truncated:ADR_PREL_PG_HI21"
  [page "page-fwd-max" 0 (t + 0xFFFFF000) "ok",
   page "page-fwd-max-subpage" 0 (t + 0xFFFFFFF8) "ok",
   page "page-fwd-over" 0 (t + 0x100000000) pg,
   page "page-back-max" 0 (t - 0x100000000) "ok",
   page "page-back-over" 0 (t - 0x100001000) pg,
   page "page-addend-fwd-max" 0x1000 (t + 0xFFFFF000) "ok",
   page "page-addend-fwd-over" 0x1000 (t + 0x100000000) pg,
   page "page-addend-back-max" (-0x1000) (t - 0x100000000) "ok",
   page "page-addend-back-over" (-0x1000) (t - 0x100001000) pg,
   ("got-fwd-max", farGot, ".got", t + 0xFFFFF000, "ok-got"),
   ("got-fwd-over", farGot, ".got", t + 0x100000000, "wrap"),
   -- `.data` at `t - X`, for `X = S - P`.
   ("prel32-min", farPrel, ".data", t + 0x80000000, "ok"),
   ("prel32-under", farPrel, ".data", t + 0x80000004, "truncated:PREL32"),
   ("prel32-max", farPrel, ".data", t - 0x7ffffffc, "ok"),
   ("prel32-over", farPrel, ".data", t - 0x80000000, "truncated:PREL32")]

end A64LinkSample
