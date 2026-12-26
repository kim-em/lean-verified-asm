/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Interface
import AArch64Asm.Tls

/-!
# The TLS samples of the AArch64 link oracle (milestone 20, step 20.12)

For `tests/A64LinkOracle.lean` and `tests/aarch64/link-oracle.sh`. Each sample is one function
`lx_f`, returning in `x0` the address of a thread-local symbol (`Tls.address`, or for the addend
cases `Emit.localExecSeq`), with its TLS storage.

* **The cases** (`cases`), which `check` accepts under `nonPic`: linked `-no-pie` with a C main
  (`harness`), with what `ld` must do (`run`: link, and the linked `lx_f` computes `TPREL` as
  listed and returns C's address of the symbol, which holds its value; `fail`: refuse it with
  the listed diagnostic) and what the local-exec note must say at the `:tprel_hi12:` (`flag`: out
  of range if linked as written; `bound:N`: at least `N`; `weak`: no bound, a weak definition).
  They are the overflow edges (`TPREL` at `2^24 - 1` links and runs, at `2^24` is refused, and
  flagged), the segment's alignment (the first byte at `TPREL` 64 under `.p2align 6`), and
  Codex's counterexamples from step 20.0: a weak definition here replaced by another input's
  strong one, which `ld` links at that one's offset (0x118) or refuses (16 MiB further), with no
  bound in the note; and a 16 MiB `.tbss.pad` before the symbol's own section, which the note's
  bound ignores (16), refused without `--gc-sections` and linked at `TPREL` 16 with it.
* **The negatives** (`negatives`), which `check` refuses at their TLS items and `ld` refuses
  too, each with its diagnostic: local-exec to a symbol of a shared library (`ld` reports it
  as undefined: no executable's TPREL can reach another module's block), under `nonPic` and
  `pie`, and to a symbol defined nowhere. (Accesses the checker refuses and `ld` links,
  local-exec in a shared library, a descriptor in an executable, are the checker's fixtures,
  step 20.9; initial-exec to an object that is not thread-local is refused by `as` already,
  "Accessing `lx_o' as thread-local object".)
* **The addend cases** (`addendCases`): `TPREL(S + A)` with `S` at `2^24 - 2` and `A = 1` links,
  with `S` at `2^24 - 1` it is refused (`ld` checks the addend-inclusive value). The oracle
  writes them with its argument `addends`, which `link-oracle.sh` passes by default.
-/

open VerifiedAsm AArch64Asm Kraken.AArch64

namespace A64TlsLinkSample

def fnSym : Symbol :=
  { name := "lx_f", type := .function, definition := some (.atLabel (.untilLabel ".Lend_lx_f")) }

def tlsSym (n : String) (b : Binding := .global) (size : Nat := 1) (log2Align : Nat := 0) : Symbol :=
  { name := n, binding := b, type := .tlsObject, definition := some (.atLabel (.bytes size) log2Align) }

def ret : AArch64Asm.Item := .kraken (.instr ⟨.W64, .RET .X30⟩)

/-- `lx_f`: `code` (the address in `x0`), then `ret`. -/
def fnItems (code : Code) : List AArch64Asm.Item :=
  [Item.align 2 .explicit, Item.label "lx_f"] ++ Emit.items code ++ [ret, Item.label ".Lend_lx_f"]

/-- The access to `sym` that `Tls.address` makes under `nonPic` with the symbols `syms`. -/
def access (syms : List Symbol) (sym : String) : Code :=
  match Tls.address .nonPic syms sym .X0 .X1 with
  | .ok a => a.code
  | .error _ => []

/-- A program: `lx_f` with the access to `sym`, the sections `secs`, the symbols `syms`. -/
def prog (secs : List AArch64Asm.Section) (syms : List Symbol) (code : Code) : AArch64Asm.Program :=
  { sections := { name := .text, items := fnItems code } :: secs, symbols := fnSym :: syms }

def tbss (items : List AArch64Asm.Item) : AArch64Asm.Section := { name := .tbss, items }
def tdata (items : List AArch64Asm.Item) : AArch64Asm.Section := { name := .tdata, items }
def custom (n : String) (nobits : Bool) (items : List AArch64Asm.Item) : AArch64Asm.Section :=
  { name := .custom n { write := true, tls := true, nobits }, items }

/-- `lx_v`, `size` bytes (default one) at `off` in `.tbss` (after a local pad). -/
def at_ (off : Nat) (size : Nat := 1) : List AArch64Asm.Section × List Symbol :=
  ([tbss ([Item.label "lx_pad", Item.zero off, Item.label "lx_v", Item.zero size])],
   [tlsSym "lx_pad" .«local» off, tlsSym "lx_v" (size := size)])

/-- A case: name, program, link (`nopie`, `nopie-gc`), the other input's source (`as`, or
empty), outcome, the linked `TPREL` (`run`), the `ld` diagnostic (`fail`), the note at the
access (`bound:N`, the lower bound N; `flag:N`, the bound N, flagged out of range; `weak`, no
bound for a weak definition), and the symbol the access and the C harness use (`name+K`: K
bytes past it) with its value; `obj`, when not empty, the case whose object (the same program)
it links, so that two links of one object differ only in their link. -/
structure Case where
  name : String
  prog : AArch64Asm.Program
  link : String := "nopie"
  obj : String := ""
  other : String := ""
  outcome : String
  tprel : Nat := 0
  diag : String := ""
  note : String
  sym : String := "lx_v"
  value : Nat := 0

def truncated (s : String) : String :=
  s!"relocation truncated to fit: R_AARCH64_TLSLE_ADD_TPREL_HI12 against {s}"

/-- Another input defining `lx_w` (strong) after a `pad`-byte pad: in `.tdata`, where `lx_w`
holds 42, or in `.tbss`. -/
def strongW (pad : Nat) (tdata : Bool) : String :=
  let sec := if tdata then "\t.section .tdata,\"awT\",%progbits\n" else "\t.section .tbss,\"awT\",%nobits\n"
  sec ++ "\t.p2align 3\n.Lpad:\t.zero " ++ toString pad ++
  "\n\t.globl lx_w\n\t.type lx_w, %tls_object\n\t.size lx_w, 8\nlx_w:\t" ++
  (if tdata then ".quad 42" else ".zero 8") ++ "\n\t.section .note.GNU-stack,\"\",%progbits\n"

def cases : List Case :=
  let edge := 2 ^ 24 - 1 - 16
  let (s1, y1) := at_ edge
  let (s2, y2) := at_ (edge + 1)
  let wSyms := [tlsSym "lx_w" .weak 8 3]
  let wProg := prog [tdata [Item.align 3 .explicit, Item.label "lx_w", Item.zero 8]] wSyms
    (access wSyms "lx_w")
  let gcSecs := [custom ".tbss.pad" true [Item.zero (2 ^ 24)],
    custom ".tbss.v" true [Item.label "lx_v", Item.zero 1]]
  let gcSyms := [tlsSym "lx_v"]
  let gcProg := prog gcSecs gcSyms (access gcSyms "lx_v")
  let aSyms := [tlsSym "lx_v" (size := 8) (log2Align := 6)]
  [{ name := "le-edge", prog := prog s1 y1 (access y1 "lx_v"), outcome := "run",
     tprel := 2 ^ 24 - 1, note := s!"bound:{2 ^ 24 - 1}" },
   { name := "le-over", prog := prog s2 y2 (access y2 "lx_v"), outcome := "fail",
     diag := truncated "symbol `lx_v' defined in .tbss section in", note := s!"flag:{2 ^ 24}" },
   { name := "le-align64", outcome := "run", tprel := 64, note := "bound:64", value := 0x5a,
     prog := prog [tdata [Item.align 6 .explicit, Item.label "lx_v", Item.int 8 0x5a]] aSyms
       (access aSyms "lx_v") },
   { name := "weak-over", prog := wProg, other := strongW 0x100 true, outcome := "run",
     tprel := 0x118, note := "weak", sym := "lx_w", value := 42 },
   { name := "weak-over-far", prog := wProg, other := strongW (2 ^ 24) false, outcome := "fail",
     diag := truncated "symbol `lx_w' defined in .tbss section in", note := "weak", sym := "lx_w" },
   { name := "gc-pad", prog := gcProg, outcome := "fail",
     diag := truncated "symbol `lx_v' defined in .tbss.v section in", note := "bound:16" },
   { name := "gc-pad-gc", prog := gcProg, link := "nopie-gc", obj := "gc-pad",
     outcome := "run", tprel := 16, note := "bound:16" }]

/-- The addend cases: `lx_v` at `off`, the access to `lx_v + 1`. The one that runs gives `lx_v`
two bytes, so that `lx_v + 1`, which its C harness reads and writes, is inside the object (at the
same offset: its `TPREL` is unchanged). -/
def addendCases : List Case :=
  let mk (off : Nat) (size : Nat := 1) : AArch64Asm.Program :=
    let (s, y) := at_ off size
    prog s y (Emit.localExecSeq "lx_v" .X0 1)
  [{ name := "le-edge-addend", prog := mk (2 ^ 24 - 2 - 16) 2, outcome := "run",
     tprel := 2 ^ 24 - 1, note := s!"bound:{2 ^ 24 - 1}", sym := "lx_v+1" },
   { name := "le-over-addend", prog := mk (2 ^ 24 - 1 - 16), outcome := "fail",
     diag := truncated "symbol `lx_v' defined in .tbss section in", note := s!"flag:{2 ^ 24}", sym := "lx_v+1" }]

/-- The C main of a `run` case: `lx_f()` is C's address of `sym` (`name+K`: K bytes past it),
which holds `value`; a write through it is seen by C. -/
def harness (c : Case) : String :=
  let (base, k) := match c.sym.splitOn "+" with
    | [b, k] => (b, k)
    | _ => (c.sym, "0")
  s!"#include <stdio.h>\nextern __thread char {base}[];\nextern char *lx_f(void);\n" ++
  s!"int main(void) \{\n  char *p = lx_f(), *c = {base} + {k};\n" ++
  s!"  if (p != c) \{ printf(\"FAIL: lx_f gives %p, C %p\\n\", (void *)p, (void *)c); return 1; }\n" ++
  s!"  if ((unsigned char)*p != {c.value % 256}) \{ printf(\"FAIL: holds %d\\n\", *p); return 1; }\n" ++
  s!"  *p = 0x77;\n  if ({base}[{k}] != 0x77) \{ printf(\"FAIL: C does not see the write\\n\"); return 1; }\n" ++
  "  printf(\"lx-tls ok\\n\");\n  return 0;\n}\n"

/-- A negative: name, link mode, program, the symbol its local-exec access names, the checker's
error at each of the access's two relocated items, `ld`'s diagnostic. -/
structure Neg where
  name : String
  mode : String
  prog : AArch64Asm.Program
  sym : String
  err : String
  diag : String

/-- The checker's refusal of a local-exec reference to `s`, which the program does not define. -/
def notLocal (s : String) : String :=
  s!"a local-exec TLS reference to {repr s}, which is not defined in this program"

def leSeq (s : String) : Code := Emit.localExecSeq s .X0

def negatives : List Neg :=
  let dso := { name := "lx_d", type := .tlsObject : Symbol }
  let undef := { name := "lx_u", type := .tlsObject : Symbol }
  [{ name := "le-dso", mode := "nopie", prog := prog [] [dso] (leSeq "lx_d"), sym := "lx_d",
     err := notLocal "lx_d", diag := "TLS relocation R_AARCH64_TLSLE_ADD_TPREL_HI12 against undefined symbol `lx_d'" },
   { name := "le-dso-pie", mode := "pie", prog := prog [] [dso] (leSeq "lx_d"), sym := "lx_d",
     err := notLocal "lx_d", diag := "TLS relocation R_AARCH64_TLSLE_ADD_TPREL_HI12 against undefined symbol `lx_d'" },
   { name := "le-undef", mode := "nopie", prog := prog [] [undef] (leSeq "lx_u"), sym := "lx_u",
     err := notLocal "lx_u", diag := "undefined reference to `lx_u'" }]

/-- References from a non-allocated section (issue #154, Codex's round 1 of #225): name, link
mode (`nopie`, `pie`, `shared`), `iePic`, the program (`lx_f` in `.text`, the access in the
non-allocated executable section `.nx`), whether `check` accepts it, and what GNU `ld` must do
with it, linked alone (against `libtlsneg.so`, which defines `lx_d`; with mode `nopie-def` or
`pie-def` also with `nonAllocDef`, a regular object defining `lx_w`): `"link"`; `"link-refused"`,
links although the checker refuses it (a conservative refusal); or fail with the listed
diagnostic. The checker refuses a GOT or descriptor reference from a non-allocated section; in the
tested links with no allocated reference to the same name, `ld` failed to link one, but in the
tested executables it rewrote initial-exec to local-exec, with no slot, for the names that resolve
within them: the unit's definitions with any binding, and imports another regular object defines.
The checker exempts the names that are not preemptible there (`Interface.ieExeExempt`): its
definitions and its non-weak
imports with non-default visibility;
a default-visible import may
come from a shared library, where `ld` cannot rewrite it (`relocation truncated to fit`, the
`ie-import` cases against `libtlsneg.so`). Black box, 2.42, 2.45.1 and 2.46. (Initial-exec to a local definition under `-shared` makes
`ld` crash with a segmentation fault, so that case is not linked here; the checker refuses it.) -/
def nonAllocCases : List (String × String × Bool × AArch64Asm.Program × Bool × String) :=
  let v (b : Binding) (vis : Visibility := .default) : Symbol :=
    { tlsSym "lx_v" b 8 with visibility := vis }
  let mk (syms : List Symbol) (code : Code) : AArch64Asm.Program :=
    { sections := [{ name := .text, items := fnItems [] },
        tdata [Item.align 3 .explicit, Item.label "lx_v", Item.int 8 7],
        { name := .custom ".nx" { alloc := false, exec := true }, items := Emit.items code }],
      symbols := fnSym :: syms }
  let ie (s : String) : Code := Emit.initialExecSeq s .X0 .X1
  let trunc (r : String) := s!"relocation truncated to fit: {r}"
  let ieTrunc := trunc "R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC"
  let binds : List (String × Symbol) :=
    [("global", v .global), ("local", v .«local»), ("hidden", v .global .hidden), ("weak", v .weak)]
  let w (vis : Visibility) : Symbol := { name := "lx_w", type := .tlsObject, visibility := vis }
  (["nopie", "pie"].flatMap fun m =>
    binds.map (fun (n, y) => (s!"ie-{n}-{m}", m, false, mk [y] (ie "lx_v"), true, "link")) ++
    -- An import another regular object defines (`nonAllocDef`, mode `-def`): hidden, it is not
    -- preemptible and is accepted; default-visible, `ld` rewrites it too, but the checker cannot
    -- tell that object from a shared library, so it refuses it (conservative: `link-refused`).
    [(s!"ie-hidden-import-{m}", s!"{m}-def", false, mk [v .global, w .hidden] (ie "lx_w"), true,
       "link"),
     (s!"ie-import-static-{m}", s!"{m}-def", false, mk [v .global, w .default] (ie "lx_w"), false,
       "link-refused")] ++
    [(s!"le-{m}", m, false, mk [v .global] (leSeq "lx_v"), true, "link"),
     (s!"ie-import-{m}", m, false, mk [v .global, { name := "lx_d", type := .tlsObject }] (ie "lx_d"),
       false, ieTrunc)]) ++
  [("ie-global-shared", "shared", true, mk [v .global] (ie "lx_v"), false, ieTrunc),
   ("desc-global-shared", "shared", false, mk [v .global] (Emit.descriptorSeq "lx_v" .X2), false,
     trunc "R_AARCH64_TLSDESC_LD64_LO12")]

/-- The regular object defining `lx_w` that the `-def` cases of `nonAllocCases` link with. -/
def nonAllocDef : AArch64Asm.Program :=
  { sections := [tdata [Item.align 3 .explicit, Item.label "lx_w", Item.int 8 5]],
    symbols := [tlsSym "lx_w" .global 8] }

/-- The shared library the `le-dso` negatives link against. -/
def negLib : String := "__thread long lx_d = 3;\n"

end A64TlsLinkSample
