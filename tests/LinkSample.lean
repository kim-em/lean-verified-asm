/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Program.CodeModel
import VerifiedAsm.Program.Print

/-!
# Code-model sample programs

`sample cm iePic` is a program that reaches every kind of symbol (undefined, global, hidden,
local, common, hidden undefined weak; data, functions, thread-local) by every reference kind, using the
`CodeModel` constructors for `cm` (`iePic`: initial-exec TLS in the shared library, whose GOT
loads of the thread-pointer offsets survive linking), plus absolute data words in writable data. Each access is a function returning its result
in `%rax`, which a C harness (`harness cm`) calls and compares with what C computes. Under `pic`
the harness, an executable linked against the shared library, also defines (interposes) the
library's global symbols; `harness cm true` instead leaves the executables' imports to the
`provider` library. Used by `tests/LinkTests.lean` (checker) and the link oracle
(`tests/LinkOracle.lean`, run by `tests/link-oracle.sh`).

`negatives cm` are single-reference programs the code-model checker rejects under `pie` or `pic`,
which the linker must also reject (`-z text`, or a relocation it cannot use).

`copySample` (issue #39) is a `nonPic` program that refers *directly*, in every form, to
shared-library data objects (glibc's `stdout` and `stderr`, and `lx_copy_obj` of `libcopy.so`,
`copyLib`) and to a common symbol that `libcopy.so` also defines: `ld` resolves these references
with copy relocations. `copyHarness` (compiled `-fPIC`, so that only the sample creates copy
relocations) checks that the direct references, the GOT accesses, C and the library itself all
see one object, the executable's copy, with the library's initial contents.

`pltSample` (issue #56) is a `nonPic` program that takes the addresses of shared-library
functions (glibc's `puts` and `lx_plt_fn` of `libplt.so`, `pltLib`) directly, in every form:
`ld` resolves these references through canonical PLT entries. `pltHarness` (compiled `-fPIC`)
checks that the direct references, the GOT accesses, C and the library itself all see one
address for each function, and that calls through it work.
-/

open X86Asm VerifiedAsm

namespace LinkSample

def ins (op : Operation .W64) : Item := .instr (.regular .W64 .W64 op false)
def ret : Item := ins .ret
def rsp (k : Int64) (add : Bool) : Item :=
  if add then ins (.add (.reg (.low .rsp .W64)) (.imm (.int64 k)))
  else ins (.sub (.reg (.low .rsp .W64)) (.imm (.int64 k)))

def fnSym (n : String) (b : Binding := .global) (v : Visibility := .default) : Symbol :=
  { name := n, binding := b, visibility := v, type := .function,
    definition := some (.atLabel (.untilLabel s!".Lend_{n}")) }

/-- A function `n` with body `body` (ending in `ret`). -/
def fn (n : String) (body : List Item) : List Item :=
  [Item.align 4 .explicit, Item.label n] ++ body ++ [Item.label s!".Lend_{n}"]

/-- The data symbols: name, binding, visibility, defined here (in `.data`, with this value). -/
def dataSyms : List (String × Binding × Visibility × Option Int) :=
  [("lx_ext_data", .global, .default, none),
   ("lx_glob_data", .global, .default, some 0x1111),
   ("lx_hid_data", .global, .hidden, some 0x2222),
   ("lx_loc_data", .«local», .default, some 0x3333)]

/-- Global common data symbols (`.comm`, 8 bytes): indirect under every code model, since a
shared library's definition may win (the provider library defines `lx_comm` protected, for
which a copy relocation would fail). -/
def commSyms : List String := ["lx_comm"]

/-- Undefined weak data symbols, which resolve to 0 (only their address is taken). -/
def weakSyms : List (String × Visibility) :=
  [("lx_weak_hid", .hidden)]

/-- The functions called: name, binding, visibility, defined here (returning this value). -/
def fnSyms : List (String × Binding × Visibility × Option Int64) :=
  [("lx_ext_fn", .global, .default, none),
   ("lx_glob_fn", .global, .default, some 7),
   ("lx_hid_fn", .global, .hidden, some 8),
   ("lx_loc_fn", .«local», .default, some 9)]

/-- The thread-local symbols: name, binding, visibility, defined here (in `.tdata`). -/
def tlsSyms : List (String × Binding × Visibility × Option Int) :=
  [("lx_tls_ext", .global, .default, none),
   ("lx_tls_glob", .global, .default, some 0x55),
   ("lx_tls_hid", .global, .hidden, some 0x66),
   ("lx_tls_loc", .«local», .default, some 0x77)]

def symbols (cm : CodeModel) : List Symbol :=
  dataSyms.map (fun (n, b, v, d) =>
    { name := n, binding := b, visibility := v, type := .object,
      definition := d.map fun _ => .atLabel (.bytes 8) 3 }) ++
  commSyms.map (fun n => { name := n, type := .object, definition := some (.common 8 8) }) ++
  weakSyms.map (fun (n, v) => { name := n, binding := .weak, visibility := v, type := .object }) ++
  fnSyms.map (fun (n, b, v, d) => match d with
    | some _ => fnSym n b v
    | none => { name := n, binding := b, visibility := v, type := .function }) ++
  tlsSyms.map (fun (n, b, v, d) =>
    { name := n, binding := b, visibility := v, type := .tlsObject,
      definition := d.map fun _ => .atLabel (.bytes 8) 3 }) ++
  [{ name := "lx_ptrs", type := .object, definition := some (.atLabel (.bytes 24) 3) }] ++
  (if cm == .pic then [{ name := Emit.tlsGetAddr, type := .function }] else []) ++
  -- The access functions.
  (accessors.map fun n => fnSym n)
where
  accessors : List String :=
    dataSyms.flatMap (fun (n, _) => [s!"{n}_addr", s!"{n}_load"]) ++
    commSyms.flatMap (fun n => [s!"{n}_addr", s!"{n}_load"]) ++
    weakSyms.map (fun (n, _) => s!"{n}_addr") ++
    fnSyms.flatMap (fun (n, _) => [s!"{n}_addr", s!"{n}_call"]) ++
    tlsSyms.map (fun (n, _) => s!"{n}_tls")

/-- Calls keep the stack 16-byte aligned. -/
def aligned (body : List Item) : List Item :=
  [rsp 8 false] ++ body ++ [rsp 8 true, ret]

def text (cm : CodeModel) (iePic : Bool := false) : List Item :=
  let syms := symbols cm
  let pre := CodeModel.indirectName cm syms
  (fnSyms.flatMap fun (n, _, _, d) => match d with
    | some v => fn n [ins (.mov (.reg (.low .rax .W64)) (.imm (.int64 v))), ret]
    | none => []) ++
  (dataSyms.flatMap fun (n, _) =>
    fn s!"{n}_addr" (Emit.items (CodeModel.dataAddr cm (pre n) n .rax) ++ [ret]) ++
    fn s!"{n}_load" (Emit.items (CodeModel.dataLoad cm (pre n) n .rax) ++ [ret])) ++
  (commSyms.flatMap fun n =>
    fn s!"{n}_addr" (Emit.items (CodeModel.dataAddr cm (pre n) n .rax) ++ [ret]) ++
    fn s!"{n}_load" (Emit.items (CodeModel.dataLoad cm (pre n) n .rax) ++ [ret])) ++
  (weakSyms.flatMap fun (n, _) =>
    fn s!"{n}_addr" (Emit.items (CodeModel.dataAddr cm (pre n) n .rax) ++ [ret])) ++
  (fnSyms.flatMap fun (n, _) =>
    fn s!"{n}_addr" (Emit.items (CodeModel.funcAddr cm (pre n) n .rax) ++ [ret]) ++
    fn s!"{n}_call" (aligned (Emit.items (CodeModel.call cm (pre n) n)))) ++
  (tlsSyms.flatMap fun (n, _) =>
    let m := CodeModel.tlsModel cm (pre n) iePic
    let body := Emit.items (CodeModel.tlsAddr cm (pre n) n .rax iePic)
    fn s!"{n}_tls" (match m with
      | .localExec | .initialExec => body ++ [ret]
      | .generalDynamic | .localDynamic => aligned body))

def data : List Item :=
  (dataSyms.flatMap fun (n, _, _, d) => match d with
    | some v => [Item.align 3 .explicit, Item.label n] ++ (Item.int? 8 v).toList
    | none => []) ++
  -- Absolute 64-bit words in writable data: dynamic relocations in `pie` and `pic`.
  [Item.align 3 .explicit, Item.label "lx_ptrs", Item.symAbs 8 "lx_ext_data" 0, Item.symAbs 8 "lx_glob_fn" 0,
   Item.symAbs 8 "lx_loc_data" 0]

def tdata : List Item :=
  tlsSyms.flatMap fun (n, _, _, d) => match d with
    | some v => [Item.align 3 .explicit, Item.label n] ++ (Item.int? 8 v).toList
    | none => []

def sample (cm : CodeModel) (iePic : Bool := false) : X86Asm.Program :=
  { sections := [⟨.text, text cm iePic⟩, ⟨.data, data⟩, ⟨.tdata, tdata⟩], symbols := symbols cm }

/-! ## The C harness -/

/-- The provider library for the executables' imports (`harness cm true`): the undefined
symbols, and a protected definition of the common symbol. -/
def provider : String :=
  "long lx_ext_data = 0x4444;\nlong lx_ext_fn(void) { return 42; }\n" ++
  "__thread long lx_tls_ext = 0x88;\n" ++
  "__attribute__((visibility(\"protected\"))) long lx_comm = 0x6666;\n"

/-- The harness: defines the undefined symbols (or, with `dso`, leaves them to the provider
library, which the executable is linked against), under `pic` interposes the global ones,
calls every accessor and compares. Exits 0 when all agree. -/
def harness (cm : CodeModel) (dso : Bool := false) : String :=
  let pic := cm == .pic
  let decls := String.join <|
    (dataSyms.map fun (n, _) => s!"extern long *{n}_addr(void); extern long {n}_load(void);\n") ++
    (commSyms.map fun n =>
      s!"extern long *{n}_addr(void); extern long {n}_load(void); extern long {n};\n") ++
    (weakSyms.map fun (n, _) => s!"extern long *{n}_addr(void);\n") ++
    (fnSyms.map fun (n, _) => s!"extern void *{n}_addr(void); extern long {n}_call(void);\n") ++
    (tlsSyms.map fun (n, _) => s!"extern long *{n}_tls(void);\n") ++
    ["extern void *lx_ptrs[3];\n"]
  -- Definitions in the executable: the undefined symbols, and the interposed globals in `pic`.
  let defs := String.join <|
    (if dso then ["extern long lx_ext_data;\n", "extern long lx_ext_fn(void);\n",
       "extern __thread long lx_tls_ext;\n"]
     else ["long lx_ext_data = 0x4444;\n", "long lx_ext_fn(void) { return 42; }\n",
       "__thread long lx_tls_ext = 0x88;\n"]) ++
    (if pic then ["long lx_glob_data = 0x5555;\n", "long lx_glob_fn(void) { return 1007; }\n",
       "__thread long lx_tls_glob = 0x99;\n"]
     else ["extern long lx_glob_data;\n", "extern long lx_glob_fn(void);\n",
       "extern __thread long lx_tls_glob;\n"])
  let check (c : String) : String := s!"  if (!({c})) \{ printf(\"FAIL: %s\\n\", \"{c}\"); bad = 1; }\n"
  let checks := String.join <|
    [check "lx_ext_data_addr() == &lx_ext_data", check "lx_ext_data_load() == lx_ext_data",
     check "lx_glob_data_addr() == &lx_glob_data", check "lx_glob_data_load() == lx_glob_data",
     check "lx_weak_hid_addr() == 0",
     check "lx_comm_addr() == &lx_comm", check "lx_comm_load() == lx_comm",
     check "*lx_hid_data_addr() == 0x2222", check "lx_hid_data_load() == 0x2222",
     check "*lx_loc_data_addr() == 0x3333", check "lx_loc_data_load() == 0x3333",
     check "lx_ext_fn_call() == 42", check "lx_ext_fn_addr() == (void *)lx_ext_fn",
     check "lx_glob_fn_addr() == (void *)lx_glob_fn",
     check s!"lx_glob_fn_call() == {if pic then 1007 else 7}",
     check "lx_hid_fn_call() == 8", check "lx_loc_fn_call() == 9",
     check "((long (*)(void))lx_hid_fn_addr())() == 8",
     check "((long (*)(void))lx_loc_fn_addr())() == 9",
     check "lx_ptrs[0] == (void *)&lx_ext_data", check "lx_ptrs[1] == lx_glob_fn_addr()",
     check "lx_ptrs[2] == (void *)lx_loc_data_addr()",
     check "lx_tls_ext_tls() == &lx_tls_ext", check "lx_tls_glob_tls() == &lx_tls_glob",
     check "*lx_tls_hid_tls() == 0x66", check "*lx_tls_loc_tls() == 0x77"] ++
    (if pic then [check "lx_glob_data == 0x5555", check "lx_tls_glob == 0x99"]
     else [check "lx_glob_data == 0x1111", check "lx_tls_glob == 0x55"]) ++
    (if dso then [check "lx_ext_data == 0x4444", check "lx_tls_ext == 0x88",
       check "lx_comm == 0x6666"] else [])
  "#include <stdio.h>\n" ++ decls ++ defs ++
  "int main(void) {\n  int bad = 0;\n" ++ checks ++ "  return bad;\n}\n"

/-! ## Rejected references -/

def movAbs (l : String) : Item := ins (.mov (.reg (.low .rax .W64)) (.imm (.label l)))
def leaRip (l : String) : Item :=
  ins (.lea (.low .rax .W64) (Emit.ripRel (.label l)))

def jrcxz (l : String) : Item := .instr (.regular .W64 .W64 (.jrcxz l) false)
def nops (n : Nat) : Item := .kraken (.byteArray ⟨Array.replicate n 0x90⟩)
def gottpoffLea (l : String) : Item :=
  ins (.lea (.low .rax .W64) (Emit.ripRel (.sym .gottpoff l)))

/-- `n` adjacent `jrcxz .Lk; .Lk:` pairs, each branch to the next item, and one (unrelated,
undefined) symbol declaration per branch: a performance smoke test of the short-branch check
(linear in the program size, symbol table included). -/
def branchPairs (n : Nat) : X86Asm.Program :=
  { sections := [⟨.text, (List.range n).flatMap (fun k => [jrcxz s!".Lp{k}", Item.label s!".Lp{k}"])
      ++ [ret]⟩],
    symbols := (List.range n).map fun k => { name := s!"lx_s{k}", type := .object } }

/-! ## Assembler fixtures -/

/-- `btq $a-b, %rax` with `.La` one byte before `.Lb` in `.data`, the data before the code
(`labelsFirst`) or after it. -/
def btDiff (a b : String) (labelsFirst : Bool) : X86Asm.Program :=
  let bt : Item := ins (.bt (.reg (.low .rax .W64)) (.imm (.sub (.label a) (.label b))))
  let data : Section := ⟨.data, [Item.label ".La", Item.int 1 0, Item.label ".Lb"]⟩
  let text : Section := ⟨.text, [bt]⟩
  { sections := if labelsFirst then [data, text] else [text, data], symbols := [] }

/-- The `bt` fixtures: name, program, whether the code-model checker accepts it, and whether
GNU `as` does. A negative difference (`.La-.Lb`, −1) is rejected by `as` only when the labels
precede the instruction; the checker rejects it in both orders. -/
def btFixtures : List (String × X86Asm.Program × Bool × Bool) :=
  [("bt-pos-before", btDiff ".Lb" ".La" true, true, true),
   ("bt-pos-after", btDiff ".Lb" ".La" false, true, true),
   ("bt-neg-before", btDiff ".La" ".Lb" true, false, false),
   ("bt-neg-after", btDiff ".La" ".Lb" false, false, true)]

/-- The return-address fixture (PIE): `lx_ra_test` calls the global `lx_ra_callee` through its
GOT slot (the emitter's indirect form, so `ld` relaxes it to a direct call), the callee returns
the address it was called from (`movq (%rsp), %rax`), and the caller returns that minus the
address of the label right after the call: 0 exactly when the pushed return address is the
call's successor, as `call_correct` states. -/
def retAddr : X86Asm.Program :=
  let text := fn "lx_ra_callee" [ins (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (Emit.regAt .rsp)))),
      ret] ++
    fn "lx_ra_test" (Emit.items (CodeModel.call CodeModel.pie true "lx_ra_callee") ++
      [Item.label ".Lra_after", ins (.lea (.low .rcx .W64) (Emit.ripRel (.label ".Lra_after"))),
       ins (.sub (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64)))), ret])
  { sections := [⟨.text, text⟩], symbols := [fnSym "lx_ra_callee", fnSym "lx_ra_test"] }

/-- Exits 0 when the pushed return address is the call's successor, 3 when it is one byte
before it (what `-z call-nop=suffix-nop` does), and 4 otherwise. -/
def retAddrHarness : String :=
  "extern long lx_ra_test(void);\n" ++
  "int main(void) { long d = lx_ra_test(); return d == 0 ? 0 : d == -1 ? 3 : 4; }\n"

/-- One-reference programs `checkCodeModel cm` rejects, with the error and a name; the linker
must reject them too. -/
def negatives (cm : CodeModel) : List (String × ErrorKind × X86Asm.Program) :=
  let d : Symbol :=
    { name := "lx_d", binding := .«local», type := .object, definition := some (.atLabel (.bytes 8)) }
  let g : Symbol := { name := "lx_g", type := .object, definition := some (.atLabel (.bytes 8)) }
  let w : Symbol := { name := "lx_w", binding := .weak, visibility := .hidden, type := .object }
  let t : Symbol := { name := "lx_t", type := .tlsObject, definition := some (.atLabel (.bytes 8)) }
  let e : Symbol := { name := "lx_e", type := .object }
  let base : List Symbol := [d, g, w, fnSym "lx_f"]
  let prog (text other : List Item) (sec : SectionName := .data) (extra : List Symbol := [])
      : X86Asm.Program :=
    { sections := [⟨.text, fn "lx_f" (text ++ [ret])⟩,
        ⟨.data, [Item.align 3 .explicit, Item.label "lx_d", Item.int 8 1, Item.label "lx_g", Item.int 8 2]⟩,
        ⟨sec, other⟩],
      symbols := base ++ extra }
  -- A hidden undefined weak symbol may be 0: `ld` rejects the PC-relative reference.
  let weak := ("weak-direct", ErrorKind.nullableDirect "lx_w", prog [leaRip "lx_w"] [])
  match cm with
  | .nonPic => []
  | .pie =>
    [("abs-imm", .absoluteInPic "lx_d", prog [movAbs "lx_d"] []),
     ("abs-rodata", .absoluteInPic "lx_d", prog [] [Item.symAbs 8 "lx_d" 0] .rodata),
     ("abs32-data", .absoluteInPic "lx_d", prog [] [Item.symAbs 4 "lx_d" 0]),
     -- `as` keeps an `R_X86_64_PC8` against a global symbol even in its own section.
     ("jrcxz-global", .narrowReference "lx_f", prog [nops 150, jrcxz "lx_f"] []),
     -- `ld` relaxes initial-exec to local-exec only in the `movq`/`addq` forms. (GNU `as` 2.46
     -- refuses the `lea` already, and so does `Program.check`: see `wellFormedNegative`.)
     ("gottpoff-lea", .gottpoffForm "lx_t",
       prog [gottpoffLea "lx_t"] [Item.align 3 .explicit, Item.label "lx_t", Item.int 8 0] .tdata [t]),
     weak]
  | .pic =>
    [("abs-imm", .absoluteInPic "lx_d", prog [movAbs "lx_d"] []),
     ("direct-preemptible", .preemptibleDirect "lx_g", prog [leaRip "lx_g"] []),
     -- A data object of another module: copyable under `nonPic`, but a shared library cannot
     -- have copy relocations (`ld`: "relocation R_X86_64_PC32 against symbol `lx_e' can not be
     -- used when making a shared object").
     ("direct-extern-data", .preemptibleDirect "lx_e", prog [leaRip "lx_e"] [] (extra := [e])),
     ("abs32-data", .absoluteInPic "lx_d", prog [] [Item.symAbs 4 "lx_d" 0]),
     ("abs-rodata", .absoluteInPic "lx_d", prog [] [Item.symAbs 8 "lx_d" 0] .rodata),
     -- `ld` rewrites `@dtpoff` words in code (and fails on a 64-bit one).
     ("dtpoff-text", .tlsModel "lx_t" "dtpoff",
       { sections := [⟨.text, fn "lx_f" [Item.symModified 8 .dtpoff "lx_t" 0, ret]⟩,
           ⟨.tdata, [Item.align 3 .explicit, Item.label "lx_t", Item.int 8 0]⟩],
         symbols := [fnSym "lx_f", { t with binding := .«local» }] }),
     weak]

/-! ## Copy relocations -/

/-- The copied symbols: undefined data objects of shared libraries, and a common symbol. -/
def copyExt : List String := ["stdout", "stderr", "lx_copy_obj"]
def copyComm : String := "lx_copy_comm"
def copyNames : List String := copyExt ++ [copyComm]

def copySymbols : List Symbol :=
  copyExt.map (fun n => { name := n, type := .object }) ++
  [{ name := copyComm, type := .object, definition := some (.common 8 8) }] ++
  [{ name := "lx_cp_ptrs", type := .object, definition := some (.atLabel (.bytes 32) 3) },
   { name := "lx_cp_roq", type := .object, definition := some (.atLabel (.bytes 32) 3) },
   { name := "lx_cp_rol", type := .object, definition := some (.atLabel (.bytes 16) 2) },
   { name := "lx_cp_rel", type := .object, definition := some (.atLabel (.bytes 16) 2) }] ++
  (copyNames.flatMap fun n => ["lea", "lea8", "abs", "abs32", "got", "ld", "ldabs", "st"].map
    fun k => fnSym s!"lx_cp_{n}_{k}")

/-- `copySample`: for each copied name `n`, accessors `lx_cp_n_lea` (`leaq n(%rip), %rax`),
`_lea8` (`leaq n+8(%rip), %rax`), `_abs` (`movq $n, %rax`), `_abs32` (`movl $n, %eax`), `_got`
(the emitters' GOT access), `_ld` (`movq n(%rip), %rax`), `_ldabs` (`movq n, %rax`) and `_st`
(`movq %rdi, n(%rip)`), and data words: `.quad n` in `.data` (`lx_cp_ptrs`) and `.rodata`
(`lx_cp_roq`), `.long n` (`lx_cp_rol`) and `.long n - .` (`lx_cp_rel`) in `.rodata`. -/
def copySample : X86Asm.Program :=
  let rax := Reg64.rax
  let acc (n : String) : List Item :=
    fn s!"lx_cp_{n}_lea" [leaRip n, ret] ++
    fn s!"lx_cp_{n}_lea8" [ins (.lea (.low rax .W64) (Emit.ripRel (.add (.label n) (.int64 8)))),
      ret] ++
    fn s!"lx_cp_{n}_abs" [movAbs n, ret] ++
    fn s!"lx_cp_{n}_abs32" [.instr (.regular .W64 .W32 (.mov (.reg (.low rax .W32))
      (.imm (.label n))) false), ret] ++
    fn s!"lx_cp_{n}_got" (Emit.items (CodeModel.dataAddr .nonPic true n rax) ++ [ret]) ++
    fn s!"lx_cp_{n}_ld" [ins (.mov (.reg (.low rax .W64)) (.regOrMem (.mem
      (Emit.ripRel (.label n))))), ret] ++
    fn s!"lx_cp_{n}_ldabs" [ins (.mov (.reg (.low rax .W64)) (.regOrMem (.mem
      (Emit.absAt (.label n))))), ret] ++
    fn s!"lx_cp_{n}_st" [ins (.mov (.mem (Emit.ripRel (.label n))) (.reg (.low .rdi .W64))), ret]
  let words (l : String) (align : Nat) (w : String → List Item) : List Item :=
    [Item.align align .explicit, Item.label l] ++ copyNames.flatMap w
  { sections := [⟨.text, copyNames.flatMap acc⟩,
      ⟨.data, words "lx_cp_ptrs" 3 fun n => [Item.symAbs 8 n 0]⟩,
      ⟨.rodata, words "lx_cp_roq" 3 (fun n => [Item.symAbs 8 n 0]) ++
        words "lx_cp_rol" 2 (fun n => [Item.symAbs 4 n 0]) ++
        words "lx_cp_rel" 2 (fun n => [Item.symPcRel32 n 0])⟩],
    symbols := copySymbols }

/-- `libcopy.so`: the object `lx_copy_obj` and a definition of the common symbol, both default
visibility, and the library's own view of them (through its GOT, since it is built `-fPIC`). -/
def copyLib : String :=
  "long lx_copy_obj = 0x7777;\nlong lx_copy_comm = 0x8888;\n" ++
  "long *lx_copy_obj_dso(void) { return &lx_copy_obj; }\n" ++
  "long *lx_copy_comm_dso(void) { return &lx_copy_comm; }\n" ++
  "long lx_copy_obj_get(void) { return lx_copy_obj; }\n" ++
  "long lx_copy_comm_get(void) { return lx_copy_comm; }\n"

/-- The copy-relocation harness: every accessor and data word reaches `&n` as C sees it, the
loads see the copied initial contents, the library's own references reach the copy and see
stores through the sample's direct references, and `stdout`/`stderr` loaded by the sample
work as streams (the script checks the two lines printed). Exits 0 when all agree. -/
def copyHarness : String :=
  let check (c : String) : String := s!"  if (!({c})) \{ printf(\"FAIL: %s\\n\", \"{c}\"); bad = 1; }\n"
  let decls := String.join <| copyNames.map fun n =>
    s!"extern char *lx_cp_{n}_lea(void), *lx_cp_{n}_lea8(void), *lx_cp_{n}_abs(void), " ++
    s!"*lx_cp_{n}_got(void);\nextern unsigned lx_cp_{n}_abs32(void);\n" ++
    s!"extern long lx_cp_{n}_ld(void), lx_cp_{n}_ldabs(void);\n" ++
    s!"extern void lx_cp_{n}_st(long);\n"
  let checks := String.join <| copyNames.zipIdx.flatMap fun (n, i) =>
    let a := s!"(char *)&{n}"
    [check s!"lx_cp_{n}_lea() == {a}", check s!"lx_cp_{n}_lea8() == {a} + 8",
     check s!"lx_cp_{n}_abs() == {a}", check s!"lx_cp_{n}_abs32() == (unsigned long){a}",
     check s!"lx_cp_{n}_got() == {a}",
     check s!"lx_cp_{n}_ld() == *(long *)&{n}", check s!"lx_cp_{n}_ldabs() == *(long *)&{n}",
     check s!"lx_cp_ptrs[{i}] == {a}", check s!"lx_cp_roq[{i}] == {a}",
     check s!"lx_cp_rol[{i}] == (unsigned long){a}",
     check s!"(char *)&lx_cp_rel[{i}] + lx_cp_rel[{i}] == {a}"]
  "#include <stdio.h>\n" ++
  "extern long lx_copy_obj, lx_copy_comm;\n" ++
  "extern long *lx_copy_obj_dso(void), *lx_copy_comm_dso(void);\n" ++
  "extern long lx_copy_obj_get(void), lx_copy_comm_get(void);\n" ++
  "extern char *const lx_cp_ptrs[4], *const lx_cp_roq[4];\n" ++
  "extern const unsigned lx_cp_rol[4];\nextern const int lx_cp_rel[4];\n" ++ decls ++
  "int main(void) {\n  int bad = 0;\n" ++ checks ++
  check "lx_copy_obj == 0x7777" ++ check "lx_copy_comm == 0x8888" ++
  check "lx_copy_obj_dso() == &lx_copy_obj" ++ check "lx_copy_comm_dso() == &lx_copy_comm" ++
  "  lx_cp_lx_copy_obj_st(0x1234); lx_cp_lx_copy_comm_st(0x5678);\n" ++
  check "lx_copy_obj_get() == 0x1234 && lx_copy_obj == 0x1234" ++
  check "lx_copy_comm_get() == 0x5678 && lx_copy_comm == 0x5678" ++
  "  fflush(stdout);\n" ++
  "  fputs(\"lx-copy: stdout ok\\n\", (FILE *)lx_cp_stdout_ld()); fflush(stdout);\n" ++
  "  fprintf((FILE *)lx_cp_stderr_ldabs(), \"lx-copy: stderr %s\\n\", \"ok\");\n" ++
  "  return bad;\n}\n"

/-- `p` with the data word `it` alone in section `sec`, at the global object `lx_w`, whose
linked value the script checks (`wordSpec`). -/
def withWord (p : X86Asm.Program) (sec : SectionName) (it : Item) : X86Asm.Program :=
  { p with sections := p.sections ++ [⟨sec, [Item.align 3 .explicit, Item.label "lx_w", it]⟩],
           symbols := p.symbols ++
             [{ name := "lx_w", type := .object, definition := some (.atLabel (.bytes 8) 3) }] }

/-- The data word at `lx_w` (`withWord`), for the script: `BYTES:abs:A` (`sym+A`),
`BYTES:rel:A` (`sym+A - .`), or `-` without one. -/
def wordSpec (p : X86Asm.Program) : String :=
  let word := p.sections.findSome? fun s =>
    match s.items.dropWhile (fun i => !(i matches .kraken (.label "lx_w"))) with
    | _ :: .kraken (.word n e) :: _ => some (n, e)
    | _ => none
  match word with
  | none => "-"
  | some (n, e) =>
    match X86.labelAddend e, e with
    | some (_, k), _ => s!"{n}:abs:{k}"
    | none, .sub t .before_current_instruction =>
      match X86.labelAddend t with
      | some (_, k) => s!"{n}:rel:{k}"
      | none => "?"
    | _, _ => "?"

/-- What makes `ld` copy (`Check.forcesCopy`, `Check.copyExempt`), one case per program: name, the
references to `lx_copy_obj` (of `libcopy.so`), whether the checkers accept it under `nonPic`, and
what `ld` must do with it (`gcc -no-pie -Wl,-z,text` against `libcopy.so` and a trivial `main`):
`"copy"` (links, with an `R_X86_64_COPY` for `lx_copy_obj`), `"nocopy"` (links, without one) or
`"fail"` (does not link), and for a failure the diagnostic `ld` must report. The script checks
the outcome exactly, so an accepted case must be `"copy"`, or `"nocopy"` with only dynamic
relocations (the `.quad` in writable data), and checks the linked value of the data word
(`withWord`): the copy's address plus the addend (less its own, if PC-relative), or a dynamic
relocation against `lx_copy_obj` with the addend. -/
def copyCases : List (String × X86Asm.Program × Bool × String × String) :=
  let o := "lx_copy_obj"
  let pc64 : Item := .kraken (.word 8 (.sub (.label o) .before_current_instruction))
  let call : List Item := Emit.items (CodeModel.call .nonPic false o)
  let noAlloc : SectionName := .custom ".lx_noalloc" { alloc := false }
  let prog (text : List Item) (secs : List Section) : X86Asm.Program :=
    { sections := ⟨.text, fn "lx_cc" (text ++ [ret])⟩ :: secs,
      symbols := [{ name := o, type := .object }, fnSym "lx_cc"] }
  let alone (sec : SectionName) (it : Item) := withWord (prog [] []) sec it
  let forced (sec : SectionName) (it : Item) := withWord (prog [leaRip o] []) sec it
  [-- Writable data alone: dynamic relocations (`.long` is refused by `ld`), no copy.
   ("data-long", alone .data (Item.symAbs 4 o 0), false, "fail",
     s!"relocation R_X86_64_32 against symbol `{o}' can not be used when making a PDE object"),
   ("data-rel", alone .data (Item.symPcRel32 o 0), false, "nocopy", ""),
   ("data-quad", alone .data (Item.symAbs 8 o 0), true, "nocopy", ""),
   ("data-quad-rel", alone .data pc64, false, "nocopy", ""),
   -- Read-only data alone: a copy.
   ("rodata-long", alone .rodata (Item.symAbs 4 o 0), true, "copy", ""),
   ("rodata-rel", alone .rodata (Item.symPcRel32 o 0), true, "copy", ""),
   ("rodata-quad", alone .rodata (Item.symAbs 8 o 0), true, "copy", ""),
   ("rodata-quad-rel", alone .rodata pc64, true, "copy", ""),
   -- A non-allocated section alone does not link.
   ("noalloc-quad", alone noAlloc (Item.symAbs 8 o 0), false, "fail",
     s!"unresolvable R_X86_64_64 relocation against symbol `{o}'"),
   -- With a copy forced from code, writable and non-allocated words reach it, but for a `.long`
   -- in writable data.
   ("data-long-forced", forced .data (Item.symAbs 4 o 0), false, "fail",
     s!"relocation R_X86_64_32 against symbol `{o}' can not be used when making a PDE object"),
   ("data-rel-forced", forced .data (Item.symPcRel32 o 0), true, "copy", ""),
   ("data-quad-rel-forced", forced .data pc64, true, "copy", ""),
   ("noalloc-long-forced", forced noAlloc (Item.symAbs 4 o 0), true, "copy", ""),
   ("noalloc-quad-forced", forced noAlloc (Item.symAbs 8 o 0), true, "copy", ""),
   -- Code: a copy, unless the name is also a branch target (then a canonical PLT entry, which
   -- `leaq` would reach).
   ("lea-only", prog [leaRip o] [], true, "copy", ""),
   ("call-only", prog call [], false, "nocopy", ""),
   ("lea-and-call", prog (leaRip o :: call) [], false, "nocopy", "")]

/-- Counterexamples outside the contract of `assumeCopyRelocs` (`docs/ASM-x86_64.md`, *Copy
relocations*): programs the checker accepts with the flag, linked by the script in ways that
break one of the whole-link requirements, to show what `ld` then does. They document why the
flag is opt-in; the script reports them and does not fail on them.
* `gc-sections`: the copy-forcing `leaq` is alone in its section, which `--gc-sections` drops,
  while the `.long lx_copy_obj - .` it licensed survives as a dynamic `R_X86_64_PC32`;
* `addr` (`lx_addr`, `leaq lx_copy_obj(%rip)`), linked with another object's
  `call lx_copy_obj@PLT` (a canonical PLT entry), against a versioned library (an old client
  library binds to `lx_copy_obj@V1`, the copy is of `lx_copy_obj@@V2`), and against a library
  whose `lx_copy_obj` has `st_size` 0 (no copy is made). -/
def outsideContract : List (String × X86Asm.Program) :=
  let o := "lx_copy_obj"
  [("gc-sections",
     { sections := [⟨.custom ".text.lx_force" { exec := true }, fn "lx_force" [leaRip o, ret]⟩,
         ⟨.data, [Item.align 2 .explicit, Item.label "lx_rel", Item.symPcRel32 o 0]⟩],
       symbols := [{ name := o, type := .object }, fnSym "lx_force",
         { name := "lx_rel", type := .object, definition := some (.atLabel (.bytes 4) 2) }] }),
   ("addr",
     { sections := [⟨.text, fn "lx_addr" [leaRip o, ret]⟩],
       symbols := [{ name := o, type := .object }, fnSym "lx_addr"] })]

/-! ## Canonical PLT entries -/

/-- The functions whose addresses `pltSample` takes: glibc's `puts`, and `lx_plt_fn` of
`libplt.so` (`pltLib`). -/
def pltNames : List String := ["puts", "lx_plt_fn"]

/-- A direct call `call t`. -/
def callRel (t : ConstExpr) : Item := ins (.call (.rel (.sub t .after_current_instruction)) false)

def pltSymbols : List Symbol :=
  pltNames.map (fun n => { name := n, type := .function }) ++
  [{ name := "lx_pl_ptrs", type := .object, definition := some (.atLabel (.bytes 16) 3) },
   { name := "lx_pl_relq", type := .object, definition := some (.atLabel (.bytes 16) 3) },
   { name := "lx_pl_roq", type := .object, definition := some (.atLabel (.bytes 16) 3) },
   { name := "lx_pl_rol", type := .object, definition := some (.atLabel (.bytes 8) 2) },
   { name := "lx_pl_rel", type := .object, definition := some (.atLabel (.bytes 8) 2) }] ++
  (pltNames.flatMap fun n => ["abs", "abs32", "lea", "lea8", "got", "ldabs"].map
    fun k => fnSym s!"lx_pl_{n}_{k}") ++
  ["lx_pl_call", "lx_pl_callplt", "lx_pl_callptr", "lx_pl_bnd_abs", "lx_pl_bnd_abs32",
    "lx_pl_bnd_lea_hi", "lx_pl_bnd_lea_lo"].map (fnSym ·) ++
  [{ name := "lx_pl_bnd", type := .object, definition := some (.atLabel (.bytes 8) 2) }]

/-- `pltSample` (issue #56): a `nonPic` program that takes the addresses of shared-library
functions directly, as GCC's `-fno-pic` code does, for each name `n` of `pltNames`: accessors
`lx_pl_n_abs` (`movq $n, %rax`, which gives `n` its canonical PLT entry), `_abs32`
(`movl $n, %eax`), `_lea` (`leaq n(%rip), %rax`), `_lea8` (`leaq n+8(%rip), %rax`), `_got` (the
emitters' GOT access) and `_ldabs` (`movq n, %rax`: the first 8 bytes at the address, the PLT
entry's), and data words `.quad n` and `.quad n - .` in `.data` (`lx_pl_ptrs`, `lx_pl_relq`),
`.quad n`, `.long n` and `.long n - .` in `.rodata` (`lx_pl_roq`, `lx_pl_rol`, `lx_pl_rel`); and
calls of `lx_plt_fn`, which returns `0x4242`: `lx_pl_call` (`call lx_plt_fn`), `lx_pl_callplt`
(`call lx_plt_fn@PLT`) and `lx_pl_callptr` (through `movq $lx_plt_fn, %rax`); and at the
ends of the addend ranges (`RelocKind.addendRange` for the layout bounds `Check.layout`, under
`nonPic`), `lx_pl_bnd_abs` (`movq $lx_plt_fn+2^24`), `lx_pl_bnd_abs32` (`movl $lx_plt_fn-2^22`),
`lx_pl_bnd_lea_hi` and `_lo` (`leaq lx_plt_fn+(2^24+2^22+4)(%rip)`,
`leaq lx_plt_fn-(2^24+2^22-3)(%rip)`: fixup addends `2^24+2^22` and `-(2^24+2^22)-1`), and
`.long lx_plt_fn+2^31+2^24`, `.long lx_plt_fn-(2^24+2^22)-1 - .` in `.rodata` (`lx_pl_bnd`). `addendSample` covers every end. -/
def pltSample : X86Asm.Program :=
  let rax := Reg64.rax
  let acc (n : String) : List Item :=
    fn s!"lx_pl_{n}_abs" [movAbs n, ret] ++
    fn s!"lx_pl_{n}_abs32" [.instr (.regular .W64 .W32 (.mov (.reg (.low rax .W32))
      (.imm (.label n))) false), ret] ++
    fn s!"lx_pl_{n}_lea" [leaRip n, ret] ++
    fn s!"lx_pl_{n}_lea8" [ins (.lea (.low rax .W64) (Emit.ripRel (.add (.label n) (.int64 8)))),
      ret] ++
    fn s!"lx_pl_{n}_got" (Emit.items (CodeModel.funcAddr .nonPic true n rax) ++ [ret]) ++
    fn s!"lx_pl_{n}_ldabs" [ins (.mov (.reg (.low rax .W64)) (.regOrMem (.mem
      (Emit.absAt (.label n))))), ret]
  let f := "lx_plt_fn"
  let words (l : String) (align : Nat) (w : String → List Item) : List Item :=
    [Item.align align .explicit, Item.label l] ++ pltNames.flatMap w
  let pc64 (n : String) : Item := .kraken (.word 8 (.sub (.label n) .before_current_instruction))
  { sections := [⟨.text, pltNames.flatMap acc ++
        fn "lx_pl_call" (aligned [callRel (.label f)]) ++
        fn "lx_pl_callplt" (aligned [callRel (.sym .plt f)]) ++
        fn "lx_pl_callptr" (aligned [movAbs f, ins (.call (.reg (.low rax .W64)) false)]) ++
        fn "lx_pl_bnd_abs" [ins (.mov (.reg (.low rax .W64)) (.imm (.add (.label f)
          (.int64 16777216)))), ret] ++
        fn "lx_pl_bnd_abs32" [.instr (.regular .W64 .W32 (.mov (.reg (.low rax .W32))
          (.imm (.add (.label f) (.int64 (-4194304))))) false), ret] ++
        fn "lx_pl_bnd_lea_hi" [ins (.lea (.low rax .W64) (Emit.ripRel (.add (.label f)
          (.int64 20971524)))), ret] ++
        fn "lx_pl_bnd_lea_lo" [ins (.lea (.low rax .W64) (Emit.ripRel (.add (.label f)
          (.int64 (-20971517))))), ret]⟩,
      ⟨.data, words "lx_pl_ptrs" 3 (fun n => [Item.symAbs 8 n 0]) ++
        words "lx_pl_relq" 3 (fun n => [pc64 n])⟩,
      ⟨.rodata, words "lx_pl_roq" 3 (fun n => [Item.symAbs 8 n 0]) ++
        words "lx_pl_rol" 2 (fun n => [Item.symAbs 4 n 0]) ++
        words "lx_pl_rel" 2 (fun n => [Item.symPcRel32 n 0]) ++
        [Item.align 2 .explicit, Item.label "lx_pl_bnd", Item.symAbs 4 f 2164260864,
          Item.symPcRel32 f (-20971521)]⟩],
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
  let check (c : String) : String := s!"  if (!({c})) \{ printf(\"FAIL: %s\\n\", \"{c}\"); bad = 1; }\n"
  let decls := String.join <| pltNames.map fun n =>
    s!"extern char *lx_pl_{n}_abs(void), *lx_pl_{n}_lea(void), *lx_pl_{n}_lea8(void), " ++
    s!"*lx_pl_{n}_got(void);\nextern unsigned lx_pl_{n}_abs32(void);\n" ++
    s!"extern long lx_pl_{n}_ldabs(void);\n"
  let checks := String.join <| pltNames.zipIdx.flatMap fun (n, i) =>
    let a := s!"(char *)&{n}"
    [check s!"lx_pl_{n}_abs() == {a}", check s!"lx_pl_{n}_abs32() == (unsigned long){a}",
     check s!"lx_pl_{n}_lea() == {a}", check s!"lx_pl_{n}_lea8() == {a} + 8",
     check s!"lx_pl_{n}_got() == {a}", check s!"lx_pl_{n}_ldabs() == *(long *){a}",
     check s!"lx_pl_ptrs[{i}] == {a}", check s!"(char *)&lx_pl_relq[{i}] + lx_pl_relq[{i}] == {a}",
     check s!"lx_pl_roq[{i}] == {a}", check s!"lx_pl_rol[{i}] == (unsigned long){a}",
     check s!"(char *)&lx_pl_rel[{i}] + lx_pl_rel[{i}] == {a}"]
  "#include <stdio.h>\n" ++
  "extern long lx_plt_fn(void);\nextern void *lx_plt_fn_dso(void);\n" ++
  "extern char *const lx_pl_ptrs[2], *const lx_pl_roq[2];\nextern const long lx_pl_relq[2];\n" ++
  "extern const unsigned lx_pl_rol[2];\nextern const int lx_pl_rel[2];\n" ++
  "extern long lx_pl_call(void), lx_pl_callplt(void), lx_pl_callptr(void);\n" ++
  "extern char *lx_pl_bnd_abs(void), *lx_pl_bnd_lea_hi(void), *lx_pl_bnd_lea_lo(void);\n" ++
  "extern unsigned lx_pl_bnd_abs32(void);\nextern const unsigned lx_pl_bnd[2];\n" ++ decls ++
  "int main(void) {\n  int bad = 0;\n" ++ checks ++
  check "lx_plt_fn_dso() == (void *)&lx_plt_fn" ++
  check "lx_pl_lx_plt_fn_abs() == (char *)lx_plt_fn_dso()" ++
  check "lx_pl_lx_plt_fn_lea() == (char *)lx_plt_fn_dso()" ++
  check "lx_pl_roq[1] == (char *)lx_plt_fn_dso()" ++
  check "lx_pl_call() == 0x4242 && lx_pl_callplt() == 0x4242 && lx_pl_callptr() == 0x4242" ++
  check "lx_pl_bnd_abs() == (char *)&lx_plt_fn + 16777216" ++
  check "lx_pl_bnd_abs32() == (unsigned long)&lx_plt_fn - 4194304" ++
  check "lx_pl_bnd_lea_hi() == (char *)&lx_plt_fn + 20971524" ++
  check "lx_pl_bnd_lea_lo() == (char *)&lx_plt_fn - 20971517" ++
  check "(unsigned long)lx_pl_bnd[0] == (unsigned long)&lx_plt_fn + 2164260864UL" ++
  check "(char *)&lx_pl_bnd[1] + (int)lx_pl_bnd[1] == (char *)&lx_plt_fn - 20971521" ++
  check "((long (*)(void))lx_pl_lx_plt_fn_lea())() == 0x4242" ++
  "  fflush(stdout);\n" ++
  "  ((int (*)(const char *))lx_pl_puts_abs())(\"lx-plt: puts ok\"); fflush(stdout);\n" ++
  "  return bad;\n}\n"

/-- What gives a function its canonical PLT entry (`Check.forcesCanonicalPlt`), one case per
program: name, the references to `lx_plt_fn` (of `libplt.so`), whether the checkers accept it
under `nonPic` with `assumePlt`, and what `ld` must do with it (`gcc -no-pie -Wl,-z,text` against
`libplt.so` and a trivial `main`): `"canonical"` (links, with the executable's dynamic symbol
`lx_plt_fn` undefined and its value the PLT entry's address), `"plain"` (links, with value 0:
the libraries see the function's own address) or `"fail"` (does not link), and for a failure the
diagnostic `ld` must report. The script also checks the linked value of the data word
(`withWord`): the PLT entry's address plus the addend (less its own, if PC-relative), or a
dynamic relocation against `lx_plt_fn` with the addend. The script checks the
outcome exactly, so an accepted case must be `"canonical"`, or `"plain"` with no direct
reference to the address (the dynamic `.quad` in writable data, a `@PLT` call). -/
def pltCases : List (String × X86Asm.Program × Bool × String × String) :=
  let f := "lx_plt_fn"
  let pc64 : Item := .kraken (.word 8 (.sub (.label f) .before_current_instruction))
  let noAlloc : SectionName := .custom ".lx_noalloc" { alloc := false }
  let prog (text : List Item) (secs : List Section) : X86Asm.Program :=
    { sections := ⟨.text, fn "lx_pc" (text ++ [ret])⟩ :: secs,
      symbols := [{ name := f, type := .function }, fnSym "lx_pc"] }
  let alone (sec : SectionName) (it : Item) := withWord (prog [] []) sec it
  let forced (sec : SectionName) (it : Item) := withWord (prog [movAbs f] []) sec it
  let abs32 : Item := .instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32))
    (.imm (.label f))) false)
  let ldabs : Item := ins (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (Emit.absAt (.label f)))))
  let ldrip : Item := ins (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (Emit.ripRel (.label f)))))
  let got : List Item := Emit.items (CodeModel.funcAddr .nonPic true f .rcx)
  let movPlus (l : String) (k : Int64) : Item :=
    ins (.mov (.reg (.low .rax .W64)) (.imm (.add (.label l) (.int64 k))))
  let mov32Plus (l : String) (k : Int64) : Item :=
    .instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.imm (.add (.label l) (.int64 k))))
      false)
  let leaPlus (l : String) (k : Int64) : Item :=
    ins (.lea (.low .rax .W64) (Emit.ripRel (.add (.label l) (.int64 k))))
  [-- Code: absolute references give the canonical entry; PC-relative ones, branches and GOT
   -- references do not.
   ("abs", prog [movAbs f] [], true, "canonical", ""),
   ("abs32", prog [abs32] [], true, "canonical", ""),
   ("ldabs", prog [ldabs] [], true, "canonical", ""),
   ("lea", prog [leaRip f] [], false, "plain", ""),
   ("ldrip", prog [ldrip] [], false, "plain", ""),
   ("call", prog [callRel (.label f)] [], false, "plain", ""),
   ("callplt", prog [callRel (.sym .plt f)] [], true, "plain", ""),
   ("lea-and-got", prog (leaRip f :: got) [], false, "plain", ""),
   ("lea-and-abs", prog [leaRip f, movAbs f] [], true, "canonical", ""),
   ("call-and-abs", prog [callRel (.label f), movAbs f] [], true, "canonical", ""),
   -- Data alone: `.quad`/`.long` in read-only data give it; `.long f - .` does too, but is not
   -- counted; `.quad f - .` does not; in writable data `.quad` stays a dynamic relocation and
   -- `.long` is refused by `ld`; a non-allocated section alone does not link.
   ("rodata-quad", alone .rodata (Item.symAbs 8 f 0), true, "canonical", ""),
   ("rodata-long", alone .rodata (Item.symAbs 4 f 0), true, "canonical", ""),
   ("rodata-rel", alone .rodata (Item.symPcRel32 f 0), false, "canonical", ""),
   ("rodata-quad-rel", alone .rodata pc64, false, "plain", ""),
   ("data-quad", alone .data (Item.symAbs 8 f 0), true, "plain", ""),
   ("data-long", alone .data (Item.symAbs 4 f 0), false, "fail",
     s!"relocation R_X86_64_32 against symbol `{f}' can not be used when making a PDE object"),
   ("data-rel", alone .data (Item.symPcRel32 f 0), false, "canonical", ""),
   ("data-quad-rel", alone .data pc64, false, "plain", ""),
   ("noalloc-quad", alone noAlloc (Item.symAbs 8 f 0), false, "fail",
     s!"unresolvable R_X86_64_64 relocation against symbol `{f}'"),
   -- With the entry forced from code, every word reaches it, but for a `.long` in writable data.
   ("data-quad-forced", forced .data (Item.symAbs 8 f 0), true, "canonical", ""),
   ("data-long-forced", forced .data (Item.symAbs 4 f 0), false, "fail",
     s!"relocation R_X86_64_32 against symbol `{f}' can not be used when making a PDE object"),
   ("data-rel-forced", forced .data (Item.symPcRel32 f 0), true, "canonical", ""),
   ("data-quad-rel-forced", forced .data pc64, true, "canonical", ""),
   ("rodata-quad-rel-forced", forced .rodata pc64, true, "canonical", ""),
   ("noalloc-quad-forced", forced noAlloc (Item.symAbs 8 f 0), true, "canonical", ""),
   ("noalloc-long-forced", forced noAlloc (Item.symAbs 4 f 0), true, "canonical", ""),
   -- Addends: on addresses they are offsets from the canonical entry, as C's `(char *)&f + 8`
   -- (and `movq $f+8` gives the entry as `movq $f` does); on a branch they would jump into the
   -- PLT stub (`call f+1` reaches `f@plt+1`), so the checker refuses them (`pltAddend`).
   ("abs-addend", prog [ins (.mov (.reg (.low .rax .W64)) (.imm (.add (.label f) (.int64 8))))] [],
     true, "canonical", ""),
   ("rodata-quad-addend", alone .rodata (Item.symAbs 8 f 8), true, "canonical", ""),
   ("call-addend-forced", prog [movAbs f, callRel (.add (.label f) (.int64 1))] [], false,
     "canonical", ""),
   -- At each end of the addend ranges (`RelocKind.addendRange` for the layout bounds
   -- `Check.layout`, under `nonPic`: `R_X86_64_32S` `[-2^31 - 2^22, 2^24]`, `R_X86_64_32`
   -- `[-2^22, 2^31 + 2^24]`, `R_X86_64_PC32` `[-(2^24 + 2^22) - 1, 2^24 + 2^22]` on the fixup's
   -- addend, `A - 4`
   -- for `leaq`) and one past it: `ld` links both at its default layout (the checker's bound is
   -- the range theorem's, not `ld`'s exact limit), but not `movq $f+2147483647`, whose `S + A`
   -- does not fit `R_X86_64_32S` although `|A| < 2 ^ 31`.
   ("abs-addend-max", prog [movPlus f 16777216] [], true, "canonical", ""),
   ("abs-addend-over", prog [movPlus f 16777217] [], false, "canonical", ""),
   ("abs-addend-2g", prog [movPlus f 2147483647] [], false, "fail",
     s!"relocation truncated to fit: R_X86_64_32S against symbol `{f}'"),
   ("abs-addend-min", prog [movPlus f (-2151677952)] [], true, "canonical", ""),
   ("abs-addend-under", prog [movPlus f (-2151677953)] [], false, "canonical", ""),
   ("abs32-addend-min", prog [mov32Plus f (-4194304)] [], true, "canonical", ""),
   ("abs32-addend-under", prog [mov32Plus f (-4194305)] [], false, "canonical", ""),
   ("abs32-addend-max", prog [mov32Plus f 2164260864] [], true, "canonical", ""),
   ("abs32-addend-over", prog [mov32Plus f 2164260865] [], false, "canonical", ""),
   ("lea-addend-max", prog [movAbs f, leaPlus f 20971524] [], true, "canonical", ""),
   ("lea-addend-over", prog [movAbs f, leaPlus f 20971525] [], false, "canonical", ""),
   ("lea-addend-min", prog [movAbs f, leaPlus f (-20971517)] [], true, "canonical", ""),
   ("lea-addend-under", prog [movAbs f, leaPlus f (-20971518)] [], false, "canonical", ""),
   ("rodata-long-addend-max", alone .rodata (Item.symAbs 4 f 2164260864), true, "canonical", ""),
   ("rodata-long-addend-over", alone .rodata (Item.symAbs 4 f 2164260865), false, "canonical", ""),
   ("rodata-rel-addend-min", forced .rodata (Item.symPcRel32 f (-20971521)), true, "canonical", ""),
   ("rodata-rel-addend-under", forced .rodata (Item.symPcRel32 f (-20971522)), false,
     "canonical", "")]

/-- Counterexamples outside the contract of `assumeCanonicalPlt` (`docs/ASM-x86_64.md`,
*Canonical PLT entries*): `pltAddr` (`lx_pl_addr`, `leaq lx_plt_fn(%rip)` with the forcing
`movq $lx_plt_fn` alone in section `.text.lx_force`), accepted with the flag, which the script
links against a `-Bsymbolic` `libplt.so` (the library binds its own references to the function
itself), and with `--gc-sections` (the forcing reference's section is dropped, and the
`leaq` reaches a PLT entry that is not canonical). Reported, not checked. -/
def pltAddr : X86Asm.Program :=
  let f := "lx_plt_fn"
  { sections := [⟨.custom ".text.lx_force" { exec := true }, fn "lx_pl_force" [movAbs f, ret]⟩,
      ⟨.text, fn "lx_pl_addr" [leaRip f, ret]⟩],
    symbols := [{ name := f, type := .function }, fnSym "lx_pl_force", fnSym "lx_pl_addr"] }

/-! ## References from a non-allocated section (issue #154) -/

/-- What may refer from a non-allocated section (`SectionName.makesEntries`, `Ref.gotPltTls`),
one case per program: name, code model, `iePic`, the program, whether `X86Asm.check` accepts
it, and what GNU `ld` must do with it, linked alone by the script (`-no-pie`, `-pie` with entry
`lx_f`, or `-shared`, all `-z text`):
* `"link"`: link (the accepted cases);
* `"link-dtpmod"`: link, with an `R_X86_64_DTPMOD64` (the local-dynamic GOT pair's module slot)
  at the RIP-relative target of `lx_ld`'s `leaq` (an accepted case);
* `"fail"`: fail (exit nonzero), whatever the diagnostic;
* `"may-link"`: link, or fail reporting `in non-alloc section`;
* `"may-link-nodtpmod"`: the same, and when it links, with no `R_X86_64_DTPMOD64`.

The refused cases' references are GOT, PLT and TLS ones. Ubuntu's 2.46-3ubuntu2.2 build of GNU
`ld` failed every one with `relocation R_X86_64_... against symbol ... in non-alloc section`.
Upstream 2.46 failed the `"fail"` cases and linked the `"may-link"` ones, `ld-local-get-addr` with
no `R_X86_64_DTPMOD64`, where the same sequence in `.text` (`ld-local-get-addr-text`) got one.
Each case's outcome on each build is in `docs/ASM-x86_64.md`, "Non-allocated references,
measured". The accepted controls are direct
references to a local object, a call to a local function, and a `jmp` and a `jcc` to a hidden
function of the non-allocated section itself, which `as` resolves (`jmp-hidden`). -/
def nonAllocCases : List (String × CodeModel × Bool × X86Asm.Program × Bool × String) :=
  let obj (n : String) (b : Binding) (t : SymType := .object) (v : Visibility := .default) :
      Symbol :=
    { name := n, binding := b, visibility := v, type := t, definition := some (.atLabel (.bytes 8)) }
  let base (t : Binding := .global) (tv : Visibility := .default) : List Symbol :=
    [fnSym "lx_f", obj "lx_g" .global, obj "lx_d" .«local», obj "lx_t" t .tlsObject tv,
     obj "lx_u" .«local» .tlsObject]
  let secs (items : List Item) (exec : Bool) (text : List Item) : List Section :=
    [⟨.text, fn "lx_f" [ret] ++ text⟩,
     ⟨.data, [Item.align 3 .explicit, Item.label "lx_g", Item.int 8 1, Item.label "lx_d",
       Item.int 8 2]⟩,
     ⟨.tdata, [Item.align 3 .explicit, Item.label "lx_t", Item.int 8 3, Item.label "lx_u",
       Item.int 8 4]⟩,
     ⟨.custom ".lx_nx" { alloc := false, exec }, items⟩]
  let prog (items : List Item) (exec : Bool := true) : X86Asm.Program :=
    { sections := secs items exec [], symbols := base ++ [{ name := "__tls_get_addr", type := .function }] }
  let cms : List (String × CodeModel) := [("nonpic", .nonPic), ("pie", .pie), ("pic", .pic)]
  let exes : List (String × CodeModel) := [("nonpic", .nonPic), ("pie", .pie)]
  let ie (cm : CodeModel) (l : String) := Emit.items (CodeModel.tlsAddr cm true l .rax (cm == .pic))
  let gd (l : String) := Emit.items (CodeModel.tlsAddr .pic true l .rax)
  -- The local-dynamic sequence with `__tls_get_addr` a hidden function of `.text`, which the
  -- `@PLT` call binds to locally, in the non-allocated section or in `.text` itself.
  let ldLocal (alloc : Bool) : X86Asm.Program :=
    let seq := Emit.items (CodeModel.tlsAddr .pic false "lx_u" .rax)
    { sections := secs (if alloc then [] else seq) true
        ((if alloc then fn "lx_ld" (seq ++ [ret]) else []) ++ fn "__tls_get_addr" [ret]),
      symbols := base ++ [fnSym "__tls_get_addr" .global .hidden] ++
        (if alloc then [{ fnSym "lx_ld" with binding := .«local» }] else []) }
  -- A `jmp` and a `jcc` to a hidden function of the non-allocated section itself, which `as`
  -- relaxes and resolves, leaving no relocation.
  let jmpHere : X86Asm.Program :=
    let j : Item := ins (.jmp (.rel (.sub (.label "lx_n") .after_current_instruction)) false)
    { sections := secs ([j, ins (.jcc .e "lx_n")] ++ fn "lx_n" [ret]) true [],
      symbols := base ++ [{ name := "__tls_get_addr", type := .function },
        fnSym "lx_n" .global .hidden] }
  -- A call from the non-allocated section to a function `f` of `.text`.
  let callIn (f : String) (b : Binding) (v : Visibility := .default) : X86Asm.Program :=
    { sections := secs [callRel (.label f)] true (fn f [ret]),
      symbols := base ++ [{ name := "__tls_get_addr", type := .function }, fnSym f b v] }
  -- Refused, failing with both tested `ld` builds: a GOT load, under every code model;
  -- initial-exec and general-dynamic to a global (and to a hidden global) everywhere, and to a symbol of local
  -- binding under `pic`; local-dynamic under `pic`.
  cms.map (fun (n, cm) =>
      (s!"got-{n}", cm, false, prog (Emit.items (CodeModel.dataLoad cm true "lx_g" .rax)), false,
        "fail")) ++
  cms.flatMap (fun (n, cm) =>
    [(s!"ie-{n}", cm, cm == .pic, prog (ie cm "lx_t"), false, "fail"),
     (s!"gd-{n}", cm, false, prog (gd "lx_t"), false, "fail")]) ++
  let hidden (q : X86Asm.Program) : X86Asm.Program :=
    { q with symbols := base .global .hidden ++ [{ name := "__tls_get_addr", type := .function }] }
  exes.flatMap (fun (n, cm) =>
    [(s!"ie-hidden-{n}", cm, false, hidden (prog (ie cm "lx_t")), false, "fail"),
     (s!"gd-hidden-{n}", cm, false, hidden (prog (gd "lx_t")), false, "fail")]) ++
  [("ie-local-pic", .pic, true, prog (ie .pic "lx_u"), false, "fail"),
   ("gd-local-pic", .pic, false, prog (gd "lx_u"), false, "fail"),
   ("ld-pic", .pic, false, prog (Emit.items (CodeModel.tlsAddr .pic false "lx_u" .rax)), false,
     "fail"),
   -- Refused, linking with upstream 2.46 only.
   ("ld-local-get-addr", .pic, false, ldLocal false, false, "may-link-nodtpmod"),
   -- Its allocated twin, accepted, gets the pair.
   ("ld-local-get-addr-text", .pic, false, ldLocal true, true, "link-dtpmod")] ++
  -- Refused, linking with upstream 2.46 only: initial-exec and general-dynamic to a symbol of
  -- local binding in executables, local-exec in executables, `@dtpoff` words (in a
  -- non-executable section), and a call to a hidden function of `.text`.
  exes.flatMap (fun (n, cm) =>
    [(s!"ie-local-{n}", cm, false, prog (ie cm "lx_u"), false, "may-link"),
     (s!"gd-local-{n}", cm, false, prog (gd "lx_u"), false, "may-link"),
     (s!"le-{n}", cm, false, prog (Emit.items (CodeModel.tlsAddr cm false "lx_u" .rax)), false,
       "may-link")]) ++
  cms.flatMap (fun (n, cm) =>
    [(s!"dtpoff-{n}", cm, false,
       prog [Item.symModified 4 .dtpoff "lx_u" 0, Item.symModified 8 .dtpoff "lx_u" 0] false, false,
       "may-link"),
     (s!"call-hidden-{n}", cm, false, callIn "lx_h" .global .hidden, false, "may-link")]) ++
  -- Accepted: direct references to a local object (`leaq`, a PC-relative word, and under
  -- `nonPic` absolute ones), and a call to a local function.
  [("abs-nonpic", .nonPic, false,
     { prog [movAbs "lx_d"] with sections := (prog [movAbs "lx_d"]).sections ++
         [⟨.custom ".lx_nd" { alloc := false }, [Item.symAbs 8 "lx_d" 0, Item.symAbs 4 "lx_d" 0]⟩] },
     true, "link")] ++
  cms.flatMap fun (n, cm) =>
    [(s!"direct-{n}", cm, false,
       { prog [leaRip "lx_d"] with sections := (prog [leaRip "lx_d"]).sections ++
           [⟨.custom ".lx_nd" { alloc := false }, [Item.symPcRel32 "lx_d" 0]⟩] }, true, "link"),
     (s!"call-local-{n}", cm, false, callIn "lx_l" .«local», true, "link"),
     (s!"jmp-hidden-{n}", cm, false, jmpHere, true, "link")]

/-! ## Addend bounds (issue #79) -/

/-- The local data object the addend cases refer to (in `.data`, so at or above `0x400000` in
`ld`'s default `-no-pie` layout), and the thread-local object (global, defined here, so
local-exec under `nonPic`). -/
def abObj : String := "lx_ab_obj"
def abTls : String := "lx_ab_t"

/-- `movq $o+k`, `movl $o+k`, `leaq o+k(%rip)` (into `%rax`), and the local-exec
`movq %fs:0, %rax; leaq t@tpoff+k(%rax), %rax`. -/
def abMovq (k : Int64) : Item :=
  ins (.mov (.reg (.low .rax .W64)) (.imm (.add (.label abObj) (.int64 k))))
def abMovl (k : Int64) : Item := .instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32))
  (.imm (.add (.label abObj) (.int64 k)))) false)
def abLea (k : Int64) : Item := ins (.lea (.low .rax .W64) (Emit.ripRel (.add (.label abObj) (.int64 k))))
def abTpoff (k : Int64) : List Item :=
  [ins (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem Emit.fsZero))),
   ins (.lea (.low .rax .W64) (Emit.regAt .rax (.add (.sym .tpoff abTls) (.int64 k))))]
/-- `.long t@dtpoff+k`. -/
def abDtpoff (k : Int64) : Item := Item.symModified 4 .dtpoff abTls k

/-- The references of `addendSample`, each at one end of its kind's addend range under
`nonPic` (`RelocKind.addendRange` for the layout bounds `Check.layout`): name, code (returning
the value in `%rax`) and the C expression of the value it must give, with `o` the object's
address. `R_X86_64_32S` (`movq $o+A`): `[-2^31 - 2^22, 2^24]`; `R_X86_64_32` (`movl $o+A`,
`.long o+A`): `[-2^22, 2^31 + 2^24]`; `R_X86_64_PC32` (`leaq o+A(%rip)`, fixup addend `A - 4`;
`.long o+A - .`): `[-(2^24 + 2^22) - 1, 2^24 + 2^22]`; `R_X86_64_TPOFF32`
(`leaq t@tpoff+A(%rax)`): `[-2^22, 2^31 - 1]`; `_DTPOFF32` (`.long t@dtpoff+A`):
`[-2^31, 2^22 - 1]`. -/
def addendFns : List (String × List Item × String) :=
  [("lx_ab_s_hi", [abMovq 16777216], "o + 16777216L"),
   ("lx_ab_s_lo", [abMovq (-2151677952)], "o - 2151677952L"),
   ("lx_ab_z_hi", [abMovl 2164260864], "o + 2164260864L"),
   ("lx_ab_z_lo", [abMovl (-4194304)], "o - 4194304L"),
   ("lx_ab_pc_hi", [abLea 20971524], "o + 20971524L"),
   ("lx_ab_pc_lo", [abLea (-20971517)], "o - 20971517L"),
   ("lx_ab_tp_hi", abTpoff 2147483647, "(long)&lx_ab_t + 2147483647L"),
   ("lx_ab_tp_lo", abTpoff (-4194304), "(long)&lx_ab_t - 4194304L"),
   ("lx_ab_addr", [leaRip abObj], "o")]

def addendSymbols : List Symbol :=
  [{ name := abObj, binding := .«local», type := .object, definition := some (.atLabel (.bytes 8) 3) },
   { name := abTls, type := .tlsObject, definition := some (.atLabel (.bytes 8) 3) },
   { name := "lx_ab_w", type := .object, definition := some (.atLabel (.bytes 16) 2) },
   { name := "lx_ab_d", type := .object, definition := some (.atLabel (.bytes 12) 2) },
   { name := "lx_ab_q", type := .object, definition := some (.atLabel (.bytes 8) 3) }] ++
  addendFns.map fun (n, _, _) => fnSym n

/-- `addendSample` (issue #79): a `nonPic` program whose references to a local object and a
thread-local one are at each end of their addend ranges (`addendFns`), and the data words
`.long o+2^31+2^24`, `.long o-2^22`, `.long o+2^24+2^22 - .`, `.long o-(2^24+2^22)-1 - .`
(`lx_ab_w`), `.long t@dtpoff`, `.long t@dtpoff+2^22-1`, `.long t@dtpoff-2^31` (`lx_ab_d`) and
`.quad o+2^40` (`lx_ab_q`, a 64-bit field: any addend). The checkers accept it, and
`addendHarness` checks every linked value. -/
def addendSample : X86Asm.Program :=
  { sections := [⟨.text, addendFns.flatMap fun (n, c, _) => fn n (c ++ [ret])⟩,
      ⟨.data, [Item.align 3 .explicit, Item.label abObj, Item.int 8 0x1234]⟩,
      ⟨.tdata, [Item.align 3 .explicit, Item.label abTls, Item.int 8 0x5678]⟩,
      ⟨.rodata, [Item.align 2 .explicit, Item.label "lx_ab_w", Item.symAbs 4 abObj 2164260864,
        Item.symAbs 4 abObj (-4194304), Item.symPcRel32 abObj 20971520,
        Item.symPcRel32 abObj (-20971521), Item.align 2 .explicit, Item.label "lx_ab_d", abDtpoff 0, abDtpoff 4194303,
        abDtpoff (-2147483648), Item.align 3 .explicit, Item.label "lx_ab_q",
        Item.symAbs 8 abObj 0x10000000000]⟩],
    symbols := addendSymbols }

/-- The harness of `addendSample`: every value is the object's address plus the addend, exactly
(`o + A`, less the word's own address for a PC-relative word; `&t + A` for the local-exec
address; for a module offset, the offset of `t`, 0, plus `A`). Exits 0 when all agree. -/
def addendHarness : String :=
  let check (c : String) : String := s!"  if (!({c})) \{ printf(\"FAIL: %s\\n\", \"{c}\"); bad = 1; }\n"
  let decls := String.join <| addendFns.map fun (n, _, _) => s!"extern long {n}(void);\n"
  "#include <stdio.h>\n" ++ decls ++
  "extern const unsigned lx_ab_w[4];\nextern const int lx_ab_d[3];\nextern const long lx_ab_q;\n" ++
  "extern __thread long lx_ab_t;\n" ++
  "int main(void) {\n  int bad = 0;\n  long o = lx_ab_addr();\n" ++
  check "*(long *)o == 0x1234" ++ check "lx_ab_t == 0x5678" ++
  String.join (addendFns.map fun (n, _, v) => check s!"{n}() == {v}") ++
  check "(long)lx_ab_w[0] == o + 2164260864L" ++ check "(long)lx_ab_w[1] == o - 4194304L" ++
  check "(long)&lx_ab_w[2] + (int)lx_ab_w[2] == o + 20971520L" ++
  check "(long)&lx_ab_w[3] + (int)lx_ab_w[3] == o - 20971521L" ++
  -- `lx_ab_t` is the only thread-local object, at the start of the module's TLS block: its
  -- module offset is 0, so the words are the addends themselves.
  check "lx_ab_d[0] == 0" ++ check "lx_ab_d[1] == 4194303" ++
  check "(long)lx_ab_d[2] == -2147483648L" ++
  check "lx_ab_q == o + 0x10000000000L" ++
  "  return bad;\n}\n"

/-- `jmp lx_ab_g+2^24+2^22+5` to the global `lx_ab_g` of its own section, past the PC-relative
range: `as` relaxes and resolves the branch itself (`Item.relaxesTo`), leaving no relocation, so
the checkers accept it with any addend; the script checks that `as` writes no relocation. The
direct object writer refuses `label + k` branches across relaxable ones, so only the `as` path
is used. Never run. -/
def addendJmp : X86Asm.Program :=
  { sections := [⟨.text, fn "lx_ab_g" [ins (.jmp (.rel (.sub (.add (.label "lx_ab_g")
      (.int64 20971525)) .after_current_instruction)) false), ret]⟩],
    symbols := [fnSym "lx_ab_g"] }

/-- One reference just past one end of its addend range, as a program: name, program, the
symbol the checker names and, if `ld` must refuse it, its diagnostic. The checkers refuse each
(`addendRange`); `ld` links all but `s-2g` (the issue's `movq $local+2147483648`) and
`dtp-under` (the module offset is 0) at its default layout, where the object is far from the
image's edges: the bound is the range theorem's, not `ld`'s limit at one layout. `addendFar`
shows `ld`'s limit at the layouts where the premises are tight. -/
def addendOver : List (String × X86Asm.Program × String × String) :=
  let prog (text : List Item) (rodata : List Item := []) : X86Asm.Program :=
    { sections := [⟨.text, fn "lx_ab_f" (text ++ [ret])⟩,
        ⟨.data, [Item.align 3 .explicit, Item.label abObj, Item.int 8 0]⟩,
        ⟨.tdata, [Item.align 3 .explicit, Item.label abTls, Item.int 8 0]⟩,
        ⟨.rodata, Item.align 2 .explicit :: rodata⟩],
      symbols := [addendSymbols[0]!, addendSymbols[1]!, fnSym "lx_ab_f"] }
  [("s-over", prog [abMovq 16777217], abObj, ""),
   ("s-under", prog [abMovq (-2151677953)], abObj, ""),
   ("s-2g", prog [abMovq 2147483648], abObj,
     "relocation truncated to fit: R_X86_64_32S against `.data'"),
   ("z-over", prog [abMovl 2164260865], abObj, ""),
   ("z-under", prog [abMovl (-4194305)], abObj, ""),
   ("pc-over", prog [abLea 20971525], abObj, ""),
   ("pc-under", prog [abLea (-20971518)], abObj, ""),
   ("long-over", prog [] [Item.symAbs 4 abObj 2164260865], abObj, ""),
   ("long-under", prog [] [Item.symAbs 4 abObj (-4194305)], abObj, ""),
   ("rel-over", prog [] [Item.symPcRel32 abObj 20971521], abObj, ""),
   ("rel-under", prog [] [Item.symPcRel32 abObj (-20971522)], abObj, ""),
   ("tp-over", prog (abTpoff 2147483648), abTls, ""),
   ("tp-under", prog (abTpoff (-4194305)), abTls, ""),
   ("dtp-over", prog [] [abDtpoff 4194304], abTls, ""),
   ("dtp-under", prog [] [abDtpoff (-2147483649)], abTls,
     "relocation truncated to fit: R_X86_64_DTPOFF32 against symbol `lx_ab_t'")]

/-- The size of the TLS block of the `addendFar` TLS cases: the largest the TLS contract of
`Check.layout` allows, `2 ^ 31 - 2 ^ 22`. -/
def farTls : Nat := 2 ^ 31 - 2 ^ 22

/-- The size of the `.bss` padding of the `addendFar` PC-relative probes and of `addendEdge` as
generated: it puts the object about `0x7ed02000` bytes past the referring instruction's end,
within the psABI's `pie`/`pic` limit `2 ^ 31 - 2 ^ 24 - 1` (the script checks the linked
distance; for `addendEdge` it then resizes the padding to reach the limit exactly). -/
def farPad : Nat := 0x7ed00000

/-- The extreme layouts the range theorem's premises allow, which `ld` links, with references
at and one past the ends of the addend ranges there: name, program, code model, the symbol the
checker names if it must refuse the case, and `ld`'s diagnostic if it must refuse it (`""`: it
links). Never run.

* TLS (`nonPic`): `lx_ab_big`, a `.tbss` object of `farTls` bytes, so that its static TLS offset
  is `-farTls`, and `lx_ab_end` at the end of the block, module offset `farTls` (Codex's examples,
  `TPOFF32 = -0x7f800000` and `DTPOFF32 = 0x7f800000`, lie within). `ld` links
  `leaq lx_ab_big@tpoff-2^22(%rax)` and `.long lx_ab_end@dtpoff+2^22-1`, and refuses one past
  them, as the checker does.
* PC-relative (`pie`, `pic`), regression probes for Codex's round-2 counterexample, not at the
  limit (`addendEdge` is): `leaq lx_ab_far+A(%rip)` with `lx_ab_far` after `farPad` bytes of
  `.bss`, about `0x7ed02000` bytes from the instruction's end. `ld` links `A = 2^24`, and refuses
  `A = 2^24+2^22+4` (Codex's example, which the `nonPic` range would allow), as the checker
  does. -/
def addendFar : List (String × X86Asm.Program × CodeModel × String × String) :=
  let tls (text : List Item) (rodata : List Item) : X86Asm.Program :=
    { sections := [⟨.text, fn "lx_ab_f" (text ++ [ret])⟩,
        ⟨.tbss, [Item.align 3 .explicit, Item.label "lx_ab_big", Item.zero farTls,
          Item.label "lx_ab_end"]⟩,
        ⟨.rodata, Item.align 2 .explicit :: rodata⟩],
      symbols := [
        { name := "lx_ab_big", type := .tlsObject, definition := some (.atLabel (.bytes farTls) 3) },
        { name := "lx_ab_end", binding := .«local», type := .tlsObject,
          definition := some (.atLabel (.bytes 0)) },
        fnSym "lx_ab_f"] }
  let tp (k : Int64) : List Item :=
    [ins (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem Emit.fsZero))),
     ins (.lea (.low .rax .W64) (Emit.regAt .rax (.add (.sym .tpoff "lx_ab_big") (.int64 k))))]
  let dtp (k : Int64) : Item := Item.symModified 4 .dtpoff "lx_ab_end" k
  let far (k : Int64) : X86Asm.Program :=
    { sections := [⟨.text, fn "lx_ab_f" [ins (.lea (.low .rax .W64)
          (Emit.ripRel (.add (.label "lx_ab_far") (.int64 k)))), ret]⟩,
        ⟨.bss, [Item.zero farPad, Item.align 3 .explicit, Item.label "lx_ab_far", Item.zero 8]⟩],
      symbols := [
        { name := "lx_ab_far", binding := .«local», type := .object,
          definition := some (.atLabel (.bytes 8) 3) },
        fnSym "lx_ab_f"] }
  let trunc (k : String) : String := s!"relocation truncated to fit: {k}"
  [("tp-big", tls (tp 0) [], .nonPic, "", ""),
   ("tp-big-min", tls (tp (-4194304)) [], .nonPic, "", ""),
   ("tp-big-under", tls (tp (-4194305)) [], .nonPic, "lx_ab_big", trunc "R_X86_64_TPOFF32"),
   ("dtp-end", tls [] [dtp 0], .nonPic, "", ""),
   ("dtp-end-max", tls [] [dtp 4194303], .nonPic, "", ""),
   ("dtp-end-over", tls [] [dtp 4194304], .nonPic, "lx_ab_end", trunc "R_X86_64_DTPOFF32"),
   ("pc-probe-pie-max", far 16777216, .pie, "", ""),
   ("pc-probe-pie-over", far 20971524, .pie, "lx_ab_far", trunc "R_X86_64_PC32"),
   ("pc-probe-pic-max", far 16777216, .pic, "", ""),
   ("pc-probe-pic-over", far 20971524, .pic, "lx_ab_far", trunc "R_X86_64_PC32")]

/-- The `pie`/`pic` PC-relative range at the psABI's limit itself: the object `lx_ab_far`
(unaligned, after `farPad` bytes of `.bss`, which the script resizes) exactly
`2 ^ 31 - 2 ^ 24 - 1 = 0x7effffff` bytes past the anchor, the end of `lx_ab_f`'s
`leaq lx_ab_far+A(%rip), %rax` (7 bytes) or the field of `lx_ab_w`'s `.long lx_ab_far+A - .`.
There `ld` links `A = 2^24` and refuses `A = 2^24 + 1`, the first addend past the range, as the
checker does. Name, program, code model, the anchor's symbol and its offset, the symbol the
checker names if it must refuse the case, `ld`'s diagnostic if it must, the addend and a control
addend: for a refused case `2^24`, which the script substitutes into the resized source to link
an otherwise identical control and check its distance. Never run. -/
def addendEdge :
    List (String × X86Asm.Program × CodeModel × String × Nat × String × String × Int64 × Int64) :=
  let prog (text : List Item) (rodata : List Item) : X86Asm.Program :=
    { sections := [⟨.text, fn "lx_ab_f" (text ++ [ret])⟩, ⟨.rodata, rodata⟩,
        ⟨.bss, [Item.zero farPad, Item.label "lx_ab_far", Item.zero 8]⟩],
      symbols := [
        { name := "lx_ab_far", binding := .«local», type := .object,
          definition := some (.atLabel (.bytes 8)) },
        { name := "lx_ab_w", binding := .«local», type := .object,
          definition := some (.atLabel (.bytes 4)) },
        fnSym "lx_ab_f"] }
  let lea (k : Int64) : X86Asm.Program :=
    prog [ins (.lea (.low .rax .W64) (Emit.ripRel (.add (.label "lx_ab_far") (.int64 k))))]
      [Item.label "lx_ab_w", Item.zero 4]
  let word (k : Int64) : X86Asm.Program :=
    prog [] [Item.label "lx_ab_w", Item.symPcRel32 "lx_ab_far" k]
  let trunc := "relocation truncated to fit: R_X86_64_PC32"
  [CodeModel.pie, .pic].flatMap fun cm =>
    let m := if cm == .pie then "pie" else "pic"
    [(s!"lea-{m}-max", lea 16777216, cm, "lx_ab_f", 7, "", "", 16777216, 16777216),
     (s!"lea-{m}-over", lea 16777217, cm, "lx_ab_f", 7, "lx_ab_far", trunc, 16777217, 16777216),
     (s!"word-{m}-max", word 16777216, cm, "lx_ab_w", 0, "", "", 16777216, 16777216),
     (s!"word-{m}-over", word 16777217, cm, "lx_ab_w", 0, "lx_ab_far", trunc, 16777217,
       16777216)]

/-- Outside the TLS contract of `Check.layout` (`tlsStatic`): `lx_ab_ta`, a hidden `.tbss`
object at module offset 0, read with `leaq lx_ab_ta@tpoff+A(%rax)` under `pie`, `A = 0`
(`tpAlignSample 0`) and `A = -2^22` (the end of the `TPOFF32` range, which the checker accepts).
The script links each in two layouts outside the contract, both with `PT_TLS`
`p_memsz = 0x7fc00000` (within the module-offset contract), and checks the `lea` displacement
`ld` writes for `A = 0`:

* with a companion object whose `.tbss` is aligned to `0x800000`, at `ld`'s default layout:
  `p_align = 0x800000`, so the static TLS size `ld` subtracts,
  `align_up(p_vaddr + p_memsz, p_align) - p_vaddr`, is `2^31`, and the static offset of
  `lx_ab_ta` is `-0x80000000` (Codex's round-4 example);
* with a companion aligned to `0x400000` and `--section-start=.tbss=0x800008`: `p_align =
  0x400000` and `p_vaddr = 0x800008`, misaligned, so the size is `0x80800000 - 0x800008 =
  0x7ffffff8` although `align_up(p_memsz, p_align)` is `0x7fc00000`, and the offset is
  `-0x7ffffff8` (Codex's round-5 example).

In both `ld` refuses `A = -2^22`. The checker cannot see the segment's alignment or placement,
which other objects and the link set, so the contract must cover them. Never run. -/
def tpAlignSample (k : Int64) : X86Asm.Program :=
  { sections := [⟨.text, fn "lx_ab_f" [ins (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem Emit.fsZero))),
        ins (.lea (.low .rax .W64) (Emit.regAt .rax (.add (.sym .tpoff "lx_ab_ta") (.int64 k)))),
        ret]⟩,
      ⟨.tbss, [Item.align 3 .explicit, Item.label "lx_ab_ta", Item.zero 8]⟩],
    symbols := [
      { name := "lx_ab_ta", visibility := .hidden, type := .tlsObject,
        definition := some (.atLabel (.bytes 8) 3) },
      fnSym "lx_ab_f"] }

/-- The negative samples are well formed (`Program.check` finds nothing), except `gottpoff-lea`,
which GNU `as` 2.46 refuses to assemble ("@GOTTPOFF operator cannot be used with `lea'"; 2.41
accepted it), so that `Program.check` reports its `lea` as `modifierInstr`. -/
def wellFormedNegative (name : String) (p : X86Asm.Program) : Bool :=
  if name == "gottpoff-lea" then
    p.check.map (·.kind) == [.form (.modifierInstr "gottpoff")]
  else p.check.isEmpty

end LinkSample
