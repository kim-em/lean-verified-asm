/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Interface
import AArch64Asm.Json.Program
import A64ProgramTests
import AArch64Asm.Guarded
import AArch64Asm.Linked
import AArch64Asm.Feasibility.Frame
import AArch64Asm.Link.Lowering
import AArch64Asm.Link.Tls

/-!
# Unit tests of the AArch64 code-model checker and link checker

`#guard`s, run at build time (`lake build A64LinkTests`), on `AArch64Asm.Program.CodeModel`
(the references and the rules), `AArch64Asm.Link.Relocs` (the emitted relocations and
`CodeModel.kindOk`) and `AArch64Asm.Interface.checkLink` (step 16.4 of milestone 16): every
reference form to every kind of name under each code model, with and without the opt-ins
`assumeCopyRelocs` and `assumeCanonicalPlt`; the forcing rules; the cases GNU `ld` links without
a diagnostic but wrongly (black box, binutils 2.42, 2.45.1 and 2.46), which the checker must
refuse; the agreement of `Ref.kind?` with the encoder's fixups; and the code-model emitters
(step 16.5): their text, and every output passing `check` under every code model it applies to.
Also the AArch64 instances of the core's linked fragments and guarded runs (step 17.1b of
milestone 17): `resolverFreeB` and its soundness theorem, `isCall` and `noCalls`, and a verified
fragment as a linked one.

`wordFixupFailures` (run by `lake test`) checks the modelled relocations of data words
(`itemFixups`) of each fixture of `tests/json/aarch64/cases.json` with `"a64fixups"` against
that list (and `"a64fixupsFolded"`; a key present but not a list of strings fails), which
`tests/aarch64/cli.sh` checks against the relocations GNU `as` writes.
-/

open VerifiedAsm AArch64Asm AArch64Asm.AArch64 Kraken.AArch64 A64ProgramTests

namespace A64LinkTests

/-! ## The names -/

def obj (n : String) (b : Binding := .global) (v : Visibility := .default) : Symbol :=
  { name := n, binding := b, visibility := v, type := .object,
    definition := some (.atLabel (.bytes 8)) }

/-- Defined here: global (`g`), hidden (`h`), local (`lo`) and weak (`wd`) data, and the global
function `f`. -/
def gDef : Symbol := obj "g"
def hDef : Symbol := obj "h" (v := .hidden)
def loDef : Symbol := obj "lo" (b := .local)
def wdDef : Symbol := obj "wd" (b := .weak)
def fDef : Symbol :=
  { name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Lf_end")) }
/-- Not defined here: an extern data object (`eo`, copyable), an extern function (`ef`, may have a
canonical PLT entry), an untyped extern (`en`), a hidden one (`hx`, defined in another object of
the link), an undefined weak one (`wk`) and an undefined hidden weak one (`hw`). -/
def eo : Symbol := { name := "eo", type := .object }
def ef : Symbol := { name := "ef", type := .function }
def en : Symbol := { name := "en" }
def hx : Symbol := { name := "hx", visibility := .hidden }
def wk : Symbol := { name := "wk", binding := .weak }
def hw : Symbol := { name := "hw", binding := .weak, visibility := .hidden }
/-- A common symbol of default visibility (copyable). -/
def cmn : Symbol := { name := "cmn", type := .object, definition := some (.common 8 8) }
/-- A local and a hidden common symbol of 16 bytes aligned to 8, which `as` and `ld` place. -/
def lcm : Symbol :=
  { name := "lcm", binding := .local, type := .object, definition := some (.common 16 8) }
def hcm : Symbol :=
  { name := "hcm", visibility := .hidden, type := .object, definition := some (.common 16 8) }
/-- An undefined weak data object (`wo`). -/
def wo : Symbol := { name := "wo", binding := .weak, type := .object }
/-- A global data object defined in a non-allocated section (`gn`). -/
def gnDef : Symbol := obj "gn"

def syms : List Symbol := [gDef, hDef, loDef, wdDef, fDef, eo, ef, en, hx, wk, hw]

def dataSec : AArch64Asm.Section :=
  { name := .data, items := [.align 3 .explicit, Item.label "g", Item.int 8 0, Item.label "h",
      Item.int 8 0, Item.label "lo", Item.int 8 0, Item.label "wd", Item.int 8 0, Item.label ".Ld",
      Item.int 8 0] }

def ret : AArch64Asm.Item := ins (.RET .X30)

/-- A program: `items` in `.text` after the function `f`, the data, and `extra` sections. -/
def prog (items : List AArch64Asm.Item) (extra : List AArch64Asm.Section := [])
    (more : List Symbol := []) : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [Item.label "f", ret, Item.label ".Lf_end"] ++ items },
      dataSec] ++ extra,
    symbols := syms ++ more }

def tgt (cm : CodeModel) (copy plt : Bool := false) : Target :=
  { codeModel := cm, assumeCopyRelocs := copy, assumeCanonicalPlt := plt }

def ok (t : Target) (p : AArch64Asm.Program) : Bool := (checkErrors t p).isEmpty

/-- Whether `check` accepts `p` under `nonPic`, `pie` and `pic`. -/
def verdicts (p : AArch64Asm.Program) (copy plt : Bool := false) : List Bool :=
  [CodeModel.nonPic, .pie, .pic].map fun cm => ok (tgt cm copy plt) p

/-- The errors' texts. -/
def errText (p : AArch64Asm.Program) (t : Target := {}) : List String :=
  (checkErrors t p).toList.map toString

/-! ## The reference forms -/

def L (l : String) : ConstExpr := .label l
def adrpAdd (s : String) : List AArch64Asm.Item :=
  [ins (.ADRP .X0 (L s)), ins (.ADD_e (w := .W64) .X0 .X0 (immE (.lo12 (L s))))]
def adrpLdr (s : String) : List AArch64Asm.Item :=
  [ins (.ADRP .X0 (L s)), ins (.LDR (w := .W64) .X0 (.addr (offE .X0 (.lo12 (L s)))))]
/-- `:lo12:` alone, which `ld` links silently to a local definition under `-shared`. -/
def lo12Only (s : String) : List AArch64Asm.Item :=
  [ins (.ADD_e (w := .W64) .X0 .X0 (immE (.lo12 (L s))))]
def got (s : String) : List AArch64Asm.Item :=
  [ins (.ADRP .X0 (.pg_hi21 (.sym .got s))),
    ins (.LDR (w := .W64) .X0 (.addr (offE .X0 (.lo12 (.sym .got s)))))]
def call (s : String) : List AArch64Asm.Item := [ins (.BL (L s))]
def jump (s : String) : List AArch64Asm.Item := [ins (.B (L s))]

def wordAt (n : Nat) (e : ConstExpr) : AArch64Asm.Item := .kraken (.word n e)
def rel (e : ConstExpr) : ConstExpr := .sub e .before_current_instruction
/-- A word to `s` in a section named `sec`: absolute or relative to itself, of `n` bytes. -/
def word (sec : SectionName) (n : Nat) (pc : Bool) (s : String) : AArch64Asm.Section :=
  { name := sec, items := [.align 3 .explicit, wordAt n (if pc then rel (L s) else L s)] }
def rw : SectionName := .custom ".data.x" { write := true }
def nl : SectionName := .custom ".nl" { alloc := false }
/-- Writable but not allocated: not a place for a dynamic relocation (`Check.dynRelocOk`). -/
def nw : SectionName := .custom ".nw" { alloc := false, write := true }

/-! ## Direct references from code: `adrp`, `:lo12:` -/

-- Defined here and not preemptible: under every code model; preemptible (global or weak, of
-- default visibility) under `--pic`: no.
#guard ["g", "wd"].all fun s => [adrpAdd s, adrpLdr s, lo12Only s].all fun r =>
  verdicts (prog r) == [true, true, false]
#guard ["h", "lo", ".Ld"].all fun s => [adrpAdd s, adrpLdr s, lo12Only s].all fun r =>
  verdicts (prog r) == [true, true, true]
-- An undefined hidden name is defined in another object of the link: directly, everywhere.
#guard [adrpAdd "hx", adrpLdr "hx", lo12Only "hx"].all fun r => verdicts (prog r) == [true, true, true]
-- An extern name: never, without an opt-in.
#guard ["eo", "ef", "en"].all fun s => [adrpAdd s, adrpLdr s, lo12Only s].all fun r =>
  verdicts (prog r) == [false, false, false]
-- With the opt-ins, under `nonPic` only: a copyable object with `--assume-copy-relocs`, an extern
-- function with `--assume-canonical-plt`, an untyped extern with neither.
#guard [adrpAdd "eo", adrpLdr "eo", lo12Only "eo"].all fun r =>
  verdicts (prog r) (copy := true) == [true, false, false] &&
    verdicts (prog r) (plt := true) == [false, false, false]
#guard [adrpAdd "ef", adrpLdr "ef", lo12Only "ef"].all fun r =>
  verdicts (prog r) (plt := true) == [true, false, false] &&
    verdicts (prog r) (copy := true) == [false, false, false]
#guard [adrpAdd "en", lo12Only "en"].all fun r =>
  verdicts (prog r) (copy := true) (plt := true) == [false, false, false]
-- An undefined weak name, hidden or not: never directly (`ld` resolves `adrp` to a hidden one
-- to a nonzero address, even under `-pie` and `-shared`, silently).
#guard ["wk", "hw"].all fun s => [adrpAdd s, adrpLdr s, lo12Only s].all fun r =>
  verdicts (prog r) (copy := true) (plt := true) == [false, false, false]

/-! ## The GOT forms -/

-- Not to a symbol of a non-allocated section, from an allocated one: its slot would not hold a
-- loaded address (black box: `ld` fills it with the offset in the section).
def nlSec : AArch64Asm.Section :=
  { name := nl, items := [Item.label "gn", Item.int 8 0] }
#guard verdicts (prog (got "gn") [nlSec] [gnDef]) == [false, false, false]
-- A GOT form (or any reference) to a hidden import is accepted: its definition is in another
-- object, which the checker does not see. That it is in an allocated section is a whole-link
-- requirement, the user's (`ld` would fill the slot with its offset in a non-allocated section,
-- as for `gn` above).
#guard verdicts (prog (got "hx")) == [true, true, true]
#guard verdicts (prog (adrpAdd "hx")) == [true, true, true]
#guard (errText (prog (got "gn") [nlSec] [gnDef])).head? ==
  some "sections[0].items[3]: adrp x0, :got:gn: \"gn\" is in the non-allocated section .nl, \
    which is not loaded"

-- Every global or weak name, defined or not, under every code model.
#guard ["g", "h", "wd", "f", "eo", "ef", "en", "hx", "wk", "hw"].all fun s =>
  verdicts (prog (got s)) == [true, true, true]
-- Not a name of local binding: `ld` drops the section-symbol offset `as` writes, so the slot
-- would hold the section's start (silently).
#guard verdicts (prog (got "lo")) == [false, false, false]
#guard errText (prog (got "lo")) ==
  ["sections[0].items[3]: adrp x0, :got:lo: a GOT reference to \"lo\", which has local binding \
    (GNU as writes its relocation against the section symbol plus an offset, and ld drops the \
    offset, so the slot would hold the section's start; refer to it directly)",
   "sections[0].items[4]: ldr x0, [x0, :got_lo12:lo]: a GOT reference to \"lo\", which has local \
    binding (GNU as writes its relocation against the section symbol plus an offset, and ld drops \
    the offset, so the slot would hold the section's start; refer to it directly)"]

/-! ## Branches -/

-- `b`/`bl` to a function defined here, an extern function or untyped name, or a hidden one.
#guard ["f", "ef", "en", "hx"].all fun s => [call s, jump s].all fun r =>
  verdicts (prog r) == [true, true, true]
-- Not to an undefined weak name, hidden or not (Q4): `ld` turns the branch into a `nop` in a
-- static link and sends it through a PLT entry to address 0 otherwise.
#guard ["wk", "hw"].all fun s => [call s, jump s].all fun r =>
  verdicts (prog r) == [false, false, false]
-- The diagnostic tests the GOT slot for 0 before the indirect call.
#guard errText (prog (call "hw")) ==
  ["sections[0].items[3]: bl hw: a branch to the undefined weak symbol \"hw\" (it may be absent: \
    ld turns the branch into a nop in a static link, and into a call through a PLT entry to \
    address 0 otherwise; load its address from its GOT slot and call it only if it is not 0: \
    adrp x16, :got:hw; ldr x16, [x16, :got_lo12:hw]; cbz x16, 1f; blr x16; 1:)"]

/-! ## Data words -/

-- `ABS64` in a writable section: a dynamic relocation, to any name (an undefined weak one
-- resolves to 0) under `--pie` and `--pic`; under `nonPic`, to a name not declared a data object
-- that a shared library may define as a function, see below.
#guard ["g", "h", "wd", "f", "eo", "hx", "hw", ".Ld"].all fun s =>
  verdicts (prog [] [word .data 8 false s]) == [true, true, true]
#guard verdicts (prog [] [word .data 8 false "wo"] (more := [wo])) == [true, true, true]
-- Under `nonPic`, to an extern function or untyped name, `ld` resolves the word to a canonical
-- PLT entry (black box: a protected function's address in its library differs), so it relies on
-- the canonical-PLT contract; the word itself forces the entry.
#guard ["ef", "en"].all fun s =>
  verdicts (prog [] [word .data 8 false s]) == [false, true, true] &&
  verdicts (prog [] [word .data 8 false s]) (plt := true) == [true, true, true] &&
  verdicts (prog [] [word .data 8 false s]) (copy := true) == [false, true, true]
#guard errText (prog [] [word .data 8 false "en"]) ==
  ["sections[2].items[1]: .8byte en: an 8-byte data word to \"en\", which may be a shared \
    library's function: in a non-PIE executable ld resolves the word to a canonical PLT entry, the \
    function's address only under the canonical-PLT contract (opt in with \
    --assume-canonical-plt; or give the symbol type object if it is a data object, or load its \
    address from its GOT slot, adrp Xd, :got:en; ldr Xd, [Xd, :got_lo12:en])"]
-- Under `nonPic`, to an undefined weak name of default visibility not declared an object: if a
-- shared library defines it as a function, `ld` resolves the word to a PLT entry that is not
-- canonical, nonzero when the function is absent (black box, silently); opt-in or not.
#guard verdicts (prog [] [word .data 8 false "wk"]) (copy := true) (plt := true) ==
  [false, true, true]
#guard errText (prog [] [word .data 8 false "wk"]) ==
  ["sections[2].items[1]: .8byte wk: an 8-byte data word to the undefined weak symbol \"wk\" in a \
    non-PIE executable: if a shared library defines it as a function, ld resolves the word to a \
    PLT entry that is not canonical, which is not 0 when the function is absent and is not its \
    address elsewhere, silently (load its address from its GOT slot, adrp Xd, :got:wk; ldr Xd, \
    [Xd, :got_lo12:wk], or give the symbol type object if it is a data object)"]
-- `ABS64` in a read-only section: under `--pie` and `--pic` a text relocation; to an extern name
-- only by relying on a copy or a canonical PLT entry; never to an undefined weak name.
#guard ["h", "hx", ".Ld"].all fun s => verdicts (prog [] [word .rodata 8 false s]) == [true, false, false]
#guard verdicts (prog [] [word .rodata 8 false "g"]) == [true, false, false]
#guard verdicts (prog [] [word .rodata 8 false "eo"]) == [false, false, false]
#guard verdicts (prog [] [word .rodata 8 false "eo"]) (copy := true) == [true, false, false]
#guard verdicts (prog [] [word .rodata 8 false "ef"]) (plt := true) == [true, false, false]
#guard ["wk", "hw"].all fun s =>
  verdicts (prog [] [word .rodata 8 false s]) (copy := true) (plt := true) == [false, false, false]
-- `ABS32` only under `nonPic`, and to a name that may be in a shared library only by relying on a
-- copy or canonical PLT entry another reference forces: `ld` refuses it alone, and links it to
-- the copy or the entry otherwise (black box, 2.42, 2.45.1, 2.46).
#guard ["g", "h", "hx", ".Ld"].all fun s => [SectionName.data, .rodata].all fun sec =>
  verdicts (prog [] [word sec 4 false s]) == [true, false, false]
#guard ["eo", "ef", "en", "wk", "hw"].all fun s =>
  verdicts (prog [] [word .rodata 4 false s]) (copy := true) (plt := true) == [false, false, false]
#guard errText (prog [] [word .rodata 4 false "eo"]) (tgt .nonPic (copy := true)) ==
  ["sections[2].items[1]: .4byte eo: a 4-byte absolute data word to \"eo\", which is not defined \
    in this program (it may be in a shared library): ld refuses R_AARCH64_ABS32 against it unless \
    another reference of the program forces a copy relocation or a canonical PLT entry (opted in, \
    under the contract, with --assume-copy-relocs or --assume-canonical-plt; the word itself \
    forces neither); use 8 bytes"]
-- With the forcing reference (an `adrp`, a read-only `ABS64`, a `PREL32`, or, for a function, a
-- writable `ABS64`), and the opt-in.
#guard [adrpAdd "eo", []].all fun r => [word .rodata 4 false "eo", word .data 4 false "eo"].all
  fun w => verdicts (prog r [w, word .rodata 8 false "eo"]) (copy := true) == [true, false, false]
#guard verdicts (prog (adrpAdd "eo") [word .data 4 false "eo"]) (copy := true) == [true, false, false]
#guard verdicts (prog [] [word .data 4 true "eo", word .data 4 false "eo"]) (copy := true) ==
  [true, false, false]
#guard verdicts (prog (adrpAdd "eo") [word .data 4 false "eo"]) (plt := true) ==
  [false, false, false]
#guard verdicts (prog (adrpAdd "ef") [word .data 4 false "ef"]) (plt := true) == [true, false, false]
#guard verdicts (prog [] [word .data 8 false "ef", word .data 4 false "ef"]) (plt := true) ==
  [true, false, false]
#guard verdicts (prog [] [word .data 8 false "ef", word .data 4 false "ef"]) == [false, false, false]
-- From a non-allocated section, nothing forces it.
#guard verdicts (prog [] [word nl 8 false "eo", word .data 4 false "eo"]) (copy := true) ==
  [false, false, false]
-- `PREL32`/`PREL64` to another section: to a name that is not preemptible; an extern one by
-- relying on a copy or a canonical PLT entry; never to an undefined weak one (`ld` links a
-- `PREL32` to one under `-pie`, and to a hidden one even under `-shared`, silently).
#guard [4, 8].all fun n => [SectionName.rodata, rw].all fun sec =>
  ["h", "hx", ".Ld"].all (fun s => verdicts (prog [] [word sec n true s]) == [true, true, true]) &&
  ["g", "wd"].all (fun s => verdicts (prog [] [word sec n true s]) == [true, true, false]) &&
  verdicts (prog [] [word sec n true "eo"]) (copy := true) == [true, false, false] &&
  verdicts (prog [] [word sec n true "ef"]) (plt := true) == [true, false, false] &&
  ["wk", "hw"].all fun s =>
    verdicts (prog [] [word sec n true s]) (copy := true) (plt := true) == [false, false, false]
-- A word relative to itself to a label of its own section name, which `as` folds: not to a
-- preemptible or weak one.
#guard verdicts (prog [] [word .data 4 true "h"]) == [true, true, true]
#guard verdicts (prog [] [word .data 4 true "g"]) == [true, true, false]
#guard verdicts (prog [] [word .data 4 true "wd"]) == [false, false, false]

/-! ## What `ld` links silently under `-shared` -/

-- `:lo12:` alone, and `PREL` words in a writable section, to a preemptible definition: `ld`
-- binds them to the local definition without a diagnostic; refused under `--pic`.
#guard errText (prog (lo12Only "g")) (tgt .pic) ==
  ["sections[0].items[3]: add x0, x0, :lo12:g: a direct reference to \"g\", which is preemptible \
    under --pic (a global or weak symbol of default visibility: make it hidden, or use a local \
    alias): reach it through its GOT slot (adrp Xd, :got:g; ldr Xd, [Xd, :got_lo12:g])"]
#guard errText (prog [] [word rw 4 true "g"]) (tgt .pic) ==
  ["sections[2].items[1]: .4byte g-.: a direct reference to \"g\", which is preemptible under \
    --pic (a global or weak symbol of default visibility: make it hidden, or use a local alias): \
    reach it through its GOT slot (adrp Xd, :got:g; ldr Xd, [Xd, :got_lo12:g])"]
-- A hidden undefined weak name referred to by `adrp` or `PREL32`: `ld` gives a nonzero address.
#guard (errText (prog (adrpAdd "hw")) (tgt .pie)).head? ==
  some "sections[0].items[3]: adrp x0, hw: a direct reference to the undefined weak symbol \
    \"hw\" (it may be absent, at address 0, but ld may resolve a direct reference to it \
    elsewhere, silently: load its address from its GOT slot, adrp Xd, :got:hw; ldr Xd, [Xd, \
    :got_lo12:hw])"
#guard (errText (prog [] [word .rodata 4 true "wk"]) (tgt .pie)).length == 1

/-! ## Words stored in TLS data -/

-- An `ABS64` word in `.tdata` to a name that is not a TLS symbol is a dynamic relocation of the
-- TLS template, as in any writable section (black box, 2.42, 2.45.1, 2.46: `-pie -z text` and
-- `-shared -z text` link it, and each thread's copy holds the address).
#guard ["g", "h", "eo", "hx", ".Ld"].all fun s =>
  verdicts (prog [] [word .tdata 8 false s]) == [true, true, true]
-- Non-PIC, to an extern function or untyped name, `ld` gives it a canonical PLT entry, as from
-- `.data`; the word forces it.
#guard ["ef", "en"].all fun s =>
  verdicts (prog [] [word .tdata 8 false s]) == [false, true, true] &&
  verdicts (prog [] [word .tdata 8 false s]) (plt := true) == [true, true, true]
#guard verdicts (prog [] [word .tdata 8 false "ef", word nl 8 false "ef"]) (plt := true) ==
  [true, false, false]

/-! ## Weak words: no addend -/

-- An undefined weak name's dynamic word holds `S + A`: with an addend, an absent name's word is
-- the addend, not 0 (black box: `.8byte w+8` in `.tdata` and `.data` gives 8).
#guard ["wo", "hw"].all fun s =>
  verdicts (prog [] [{ name := .data, items := [.align 3 .explicit,
    wordAt 8 (A64ProgramTests.plus s 8)] }] (more := [wo])) == [false, false, false]
#guard errText (prog [] [{ name := .data, items := [.align 3 .explicit,
    wordAt 8 (A64ProgramTests.plus "hw" 8)] }]) (tgt .pic) ==
  ["sections[2].items[1]: .8byte hw+8: an 8-byte data word to the undefined weak symbol \"hw\" \
    with a nonzero addend (ld resolves it to the symbol's address plus the addend, so when the \
    symbol is absent the word holds the addend, not 0; use the addend 0 and add it after testing \
    the word for 0)"]

/-! ## Copy relocations and canonical PLT entries: the forcing rules -/

open Check in
section
def r (f : RefField) (got : Bool := false) : Ref := { sym := "s", got, field := f }
-- The matrix of section kind x form, from the black-box probe (`ld` 2.42, 2.45.1, 2.46: each
-- reference alone, non-PIE, to a shared library's object and function). The section kinds:
-- read-only code, writable code, read-only data, writable data, TLS data, not allocated.
def wx : SectionName := .custom ".wx" { write := true, exec := true }
def kinds : List SectionName := [.text, wx, .rodata, .data, .tdata, nl]
-- A copy: `adrp` and `PREL` from every allocated section; `:lo12:` and `ABS64` only from a
-- read-only one; never a GOT form or `ABS32`.
#guard kinds.map (fun sec => [RefField.page, .lo12 none, .lo12 (some 3), .data false 8,
    .data false 4, .data true 4, .data true 8].map fun f => forcesCopy sec (r f)) ==
  [[true, true, true, true, false, true, true], [true, false, false, false, false, true, true],
   [true, true, true, true, false, true, true], [true, false, false, false, false, true, true],
   [true, false, false, false, false, true, true], [false, false, false, false, false, false, false]]
#guard kinds.all fun sec => !forcesCopy sec (r .page true) && !forcesCopy sec (r (.lo12 (some 3)) true)
-- A canonical PLT entry: every form but `ABS32` from every allocated section; never a GOT form
-- or a branch.
#guard kinds.map (fun sec => [RefField.page, .lo12 none, .lo12 (some 3), .data false 8,
    .data false 4, .data true 4, .data true 8].map fun f => forcesCanonicalPlt sec (r f)) ==
  [[true, true, true, true, false, true, true], [true, true, true, true, false, true, true],
   [true, true, true, true, false, true, true], [true, true, true, true, false, true, true],
   [true, true, true, true, false, true, true], [false, false, false, false, false, false, false]]
#guard kinds.all fun sec => !forcesCanonicalPlt sec (r (.branch26 true)) &&
  !forcesCanonicalPlt sec (r (.branch26 false)) && !forcesCanonicalPlt sec (r .page true)
#guard copyExempt .data (r (.data false 8)) && !copyExempt .rodata (r (.data false 8)) &&
  copyExempt .text (r .page true) && copyExempt wx (r (.lo12 none)) && !copyExempt .text (r (.lo12 none))
end

-- At the program level: `:lo12:` alone in a writable code section does not force the copy (`ld`
-- refuses it), but relies on an `adrp` that does; it does force a canonical PLT entry.
def wxSec (items : List AArch64Asm.Item) : AArch64Asm.Section := { name := wx, items }
#guard verdicts (prog [] [wxSec (lo12Only "eo")]) (copy := true) == [false, false, false]
#guard verdicts (prog (adrpAdd "eo") [wxSec (lo12Only "eo")]) (copy := true) == [true, false, false]
#guard verdicts (prog [] [wxSec (lo12Only "ef")]) (plt := true) == [true, false, false]
-- A reference from any section relies on what another forces, `.tdata` and a non-allocated
-- section included (black box: every form links to the copy or the entry).
#guard ["eo", "ef"].all fun s => [4, 8].all fun n => [false, true].all fun pc =>
  [SectionName.tdata, nl, .rodata, .data].all fun sec =>
    verdicts (prog (adrpAdd s) [word sec n pc s]) (copy := true) (plt := true) == [true, false, false]
-- `.tdata` words force too: `PREL32`/`PREL64` both, `ABS64` a canonical PLT entry.
#guard ["eo", "ef"].all fun s => [4, 8].all fun n =>
  verdicts (prog [] [word .tdata n true s]) (copy := true) (plt := true) == [true, false, false]
#guard verdicts (prog [] [word .tdata 8 false "eo", word nl 8 false "eo"]) (copy := true) ==
  [false, false, false]

-- At the program level: a reference that does not force the copy itself (here from a
-- non-allocated section) relies on one that does.
#guard verdicts (prog [] [word nl 8 false "eo"]) (copy := true) == [false, false, false]
#guard verdicts (prog (adrpAdd "eo") [word nl 8 false "eo"]) (copy := true) == [true, false, false]
#guard verdicts (prog [] [word nl 8 false "ef"]) (plt := true) == [false, false, false]
#guard verdicts (prog [] [word .data 8 false "ef", word nl 8 false "ef"]) (plt := true) ==
  [true, false, false]
-- The opt-ins change nothing under `--pie` and `--pic`, and nothing for defined names.
#guard ["g", "wd"].all fun s => verdicts (prog (adrpAdd s)) (copy := true) (plt := true) ==
  [true, true, false]
-- A common symbol of default visibility is copyable.
#guard verdicts (prog (adrpAdd "cmn") (more := [cmn])) == [false, false, false]
#guard verdicts (prog (adrpAdd "cmn") (more := [cmn])) (copy := true) == [true, false, false]
-- The diagnostic says which opt-in would accept it.
#guard (errText (prog (adrpAdd "eo"))).head?.map (·.endsWith
  ", or, under the copy-relocation contract, opt in with --assume-copy-relocs") == some true
#guard (errText (prog (adrpAdd "ef"))).head?.map (·.endsWith
  ", or, under the canonical-PLT contract, opt in with --assume-canonical-plt") == some true

/-! ## Weak definitions -/

/-- `adrp` and an 8-byte `ldr :lo12:` of `s + a`. -/
def ldrAt (s : String) (a : Int64) : List AArch64Asm.Item :=
  [ins (.ADRP .X0 (A64ProgramTests.plus s a)),
    ins (.LDR (w := .W64) .X0 (.addr (offE .X0 (.lo12 (A64ProgramTests.plus s a)))))]

-- A weak definition may be replaced by a strong one in another object of the link, and `as`
-- writes the relocation against the symbol, so the address follows that definition (black box:
-- `ld` takes the strong one's address for `w + 8`). An addend to it obeys the section window and
-- the external bound `|A| ≤ 2^22` both; a global (strong) definition only the window.
def bigDef (n : String) (b : Binding) : Symbol :=
  { name := n, binding := b, type := .object, definition := some (.atLabel (.bytes 8)) }
def bigSec (n : String) : AArch64Asm.Section :=
  { name := rw, items := [.zero (2 ^ 23), Item.label n, .zero (2 ^ 23)] }
def adrpAddAt (s : String) (a : Int64) : List AArch64Asm.Item :=
  [ins (.ADRP .X0 (A64ProgramTests.plus s a)),
    ins (.ADD_e (w := .W64) .X0 .X0 (immE (.lo12 (A64ProgramTests.plus s a))))]
-- The label is 2^23 into a section of 2^24 bytes, so every address below stays in the section:
-- only the bound tells them apart, for either sign.
#guard [(2 ^ 22 + 8 : Int64), 2 ^ 22, -(2 ^ 22), -(2 ^ 22) - 8].all fun a =>
  verdicts (prog (adrpAddAt "gb" a) [bigSec "gb"] [bigDef "gb" .global]) == [true, true, false]
#guard [(2 ^ 22 : Int64), -(2 ^ 22)].all fun a =>
  verdicts (prog (adrpAddAt "wb" a) [bigSec "wb"] [bigDef "wb" .weak]) == [true, true, false]
#guard [(2 ^ 22 + 8 : Int64), -(2 ^ 22) - 8].all fun a =>
  verdicts (prog (adrpAddAt "wb" a) [bigSec "wb"] [bigDef "wb" .weak]) == [false, false, false]
-- A scaled `:lo12:` access to a weak definition plus an addend: the checker judges this
-- definition's place (`wq` at offset 4 of an 8-aligned section), so `wq + 4` is accepted and
-- `wq` refused. A replacement's address plus the addend must be aligned too, a link
-- requirement: black box, an 8-aligned replacement makes `wq + 4` misaligned, and `ld` refuses it.
def wqSec : AArch64Asm.Section :=
  { name := rw, items := [.align 3 .explicit, .zero 4, Item.label "wq", .zero 12] }
#guard verdicts (prog (ldrAt "wq" 4) [wqSec] [bigDef "wq" .weak]) == [true, true, false]
#guard verdicts (prog (ldrAt "wq" 0) [wqSec] [bigDef "wq" .weak]) == [false, false, false]
#guard verdicts (prog (ldrAt "wq" 8) [wqSec] [bigDef "wq" .weak]) == [false, false, false]
#guard (errText (prog (adrpAddAt "wb" (2 ^ 22 + 8)) [bigSec "wb"] [bigDef "wb" .weak])).head? ==
  some "sections[0].items[3]: adrp x0, (wb + 4194312): the addend 4194312 of a reference to the \
    weak definition \"wb\" is beyond ±2^22 (4194304), the code model's bound: a strong definition \
    in another object would replace it, so the address need not be in this section"

/-! ## Common symbols -/

-- A local or hidden common symbol is reached directly; a scaled `:lo12:` access to it is at a
-- multiple of its size, and within it (black box: `ld` refuses a misaligned
-- `LDST64_ABS_LO12_NC` to `cmn + 1`).
#guard ["lcm", "hcm"].all fun s =>
  verdicts (prog (ldrAt s 8) (more := [lcm, hcm])) == [true, true, true] &&
  verdicts (prog (ldrAt s 1) (more := [lcm, hcm])) == [false, false, false] &&
  verdicts (prog (ldrAt s 24) (more := [lcm, hcm])) == [false, false, false]
#guard errText (prog (ldrAt "lcm" 1) (more := [lcm])) ==
  ["sections[0].items[4]: ldr x0, [x0, :lo12:(lcm + 1)]: a 8-byte :lo12: access to \"lcm\"+1, at \
    offset 1 of the common symbol \"lcm\" (aligned to 8), not a multiple of 8"]
#guard (errText (prog (ldrAt "hcm" 24) (more := [hcm]))).head? ==
  some "sections[0].items[3]: adrp x0, (hcm + 24): the address \"hcm\"+24 is outside the common \
    symbol \"hcm\" (0 to 16): a reference to a common symbol stays within it"

-- A function that relies on a canonical PLT entry: the entry is at a multiple of 8 (16-byte
-- entries, 24-byte ones under `-z force-bti` or `-z pac-plt`), so a scaled
-- access is at a multiple of its size (black box: `ldr x0, [x0, :lo12:f+1]` and `+4` are
-- refused, `+8` and `+16` link).
#guard [8, 16].all fun a => verdicts (prog (ldrAt "ef" a)) (plt := true) == [true, false, false]
#guard [1, 4].all fun a => verdicts (prog (ldrAt "ef" a)) (plt := true) == [false, false, false]
#guard errText (prog (ldrAt "ef" 4)) (tgt .nonPic (plt := true)) ==
  ["sections[0].items[4]: ldr x0, [x0, :lo12:(ef + 4)]: a 8-byte :lo12: access to \"ef\"+4, at \
    offset 4 of its canonical PLT entry (aligned to 8), not a multiple of 8"]

/-! ## Typed imports -/

-- Under `nonPic` with `--assume-canonical-plt`, an undefined function is printed `STT_FUNC`:
-- for an untyped reference to a provider that exports it untyped, `ld` copies the function's
-- bytes instead of giving it a canonical PLT entry (black box, 2.42, 2.45.1, 2.46: a call through
-- the address faults); typed, it gives the entry. Otherwise imports stay untyped.
def printed (t : Target) (p : AArch64Asm.Program) : Option String :=
  match check t p with
  | .ok c => some (print c)
  | .error _ => none
#guard ((printed (tgt .nonPic (plt := true)) (prog (adrpAdd "ef"))).map
  (·.contains "\t.type ef, @function\n")) == some true
#guard [tgt .nonPic, tgt .pie (plt := true), tgt .pic].all fun t =>
  ((printed t (prog (call "ef"))).map (·.contains ".type ef")) == some false
#guard Target.typedImports (tgt .nonPic (plt := true)) && !Target.typedImports (tgt .pie (plt := true)) &&
  !Target.typedImports (tgt .nonPic (copy := true))

/-! ## Addends -/

-- To a label of this program, within its section (`.data` is 40 bytes).
#guard verdicts (prog [ins (.ADRP .X0 (A64ProgramTests.plus "g" 40))]) == [true, true, false]
#guard verdicts (prog [ins (.ADRP .X0 (A64ProgramTests.plus "h" 40))]) == [false, false, false]
#guard verdicts (prog [ins (.ADRP .X0 (A64ProgramTests.plus "h" 32))]) == [true, true, true]
-- To a name not defined here, at most `2 ^ 22`.
#guard verdicts (prog [ins (.ADRP .X0 (A64ProgramTests.plus "hx" 4194304))]) == [true, true, true]
#guard verdicts (prog [ins (.ADRP .X0 (A64ProgramTests.plus "hx" 4194305))]) == [false, false, false]
#guard verdicts (prog [ins (.ADRP .X0 (A64ProgramTests.plus "eo" 4194305))]) (copy := true) ==
  [false, false, false]

/-! ## Thread-local access (milestone 20, step 20.9)

The TLS rules of `checkCodeModel`: the three sequences (`AArch64.tlsSeqs`) and which code model
each is allowed under (`Check.tlsError?`, which agrees with `CodeModel.kindOk`), the opt-in
`Target.iePic`, and the local-exec note (`Interface.tprelNote`). `CheckedProgram.relocs_ok` on
accepted sequences is in "The range theorem on a checked program". -/

def tobj (n : String) (b : Binding := .global) (v : Visibility := .default) : Symbol :=
  { name := n, binding := b, visibility := v, type := .tlsObject,
    definition := some (.atLabel (.bytes 8)) }
/-- Defined here, in `.tdata`: global (`tv`), local (`tl`), hidden (`th`) and weak (`twd`). Not
defined here: default visibility (`te`), hidden (`thx`) and weak (`tw`). -/
def tlsSyms : List Symbol :=
  [tobj "tv", tobj "tl" (b := .local), tobj "th" (v := .hidden), tobj "twd" (b := .weak),
   { name := "te", type := .tlsObject }, { name := "thx", type := .tlsObject, visibility := .hidden },
   { name := "tw", type := .tlsObject, binding := .weak }]
def tdataSec : AArch64Asm.Section :=
  { name := .tdata, items := [.align 3 .explicit, Item.label "tv", Item.int 8 1, Item.label "tl",
      Item.int 8 2, Item.label "th", Item.int 8 3, Item.label "twd", Item.int 8 4] }
def tprog (items : List AArch64Asm.Item) (extra : List AArch64Asm.Section := [])
    (more : List Symbol := []) : AArch64Asm.Program :=
  prog items ([tdataSec] ++ extra) (tlsSyms ++ more)

/-- The TLS access sequences of the first section. -/
def seqsOf (p : AArch64Asm.Program) : List AArch64.TlsSeq :=
  match p.sections with
  | s :: _ => AArch64.tlsSeqs s.items.toArray
  | [] => []

def tp (op : SymModifier) (s : String) : ConstExpr := .sym op s
/-- The local-exec sequence to `s` into `x0`, through `x1`. -/
def le (s : String) (s' : String := s) : List AArch64Asm.Item :=
  [ins (.MRS .X1 .TPIDR_EL0),
   ins (.ADD_e (w := .W64) .X0 .X1 (.imm { imm := .hi12 (tp .tprel s), shift := .S12 })),
   ins (.ADD_e (w := .W64) .X0 .X0 (immE (.lo12 (tp .tprel s'))))]
/-- The initial-exec sequence to `s`: `xA` = `a`, `xT` = `t`, `xD` = `x0`. -/
def ie (s : String) (a : XReg := .X2) (t : XReg := .X3) (ld : XReg := a) : List AArch64Asm.Item :=
  [ins (.ADRP (.low (.reg a) .W64) (.pg_hi21 (tp .gottprel s))),
   ins (.LDR (w := .W64) (.low (.reg ld) .W64) (.addr (offE (.low (.reg a) .W64) (.lo12 (tp .gottprel s))))),
   ins (.MRS (.low (.reg t) .W64) .TPIDR_EL0),
   ins (.ADD_s (w := .W64) .X0 (.low (.reg ld) .W64) { reg := .low (.reg t) .W64, amount := 0, shift := .LSL })]
/-- The TLS descriptor sequence to `s`, calling through `x1` (or `c`). -/
def desc (s : String) (c : XReg := .X1) : List AArch64Asm.Item :=
  [ins (.ADRP .X0 (.pg_hi21 (tp .tlsdesc s))),
   ins (.LDR (w := .W64) (.low (.reg c) .W64) (.addr (offE .X0 (.lo12 (tp .tlsdesc s))))),
   ins (.ADD_e (w := .W64) .X0 .X0 (immE (.lo12 (tp .tlsdesc s)))),
   ins (.BLR_tlsdesc s (.low (.reg c) .W64)),
   ins (.MRS .X1 .TPIDR_EL0),
   ins (.ADD_s (w := .W64) .X0 .X0 (RegOrZr.X1 : ShiftRegExpr .W64))]

/-- The errors' texts. -/
def tlsErrs (t : Target) (p : AArch64Asm.Program) : List String :=
  (checkErrors t p).toList.map toString
/-- Whether `check` accepts `p` under `nonPic`, `pie` and `pic`, with the opt-in `iePic` off. -/
def tlsVerdicts (p : AArch64Asm.Program) : List Bool :=
  [CodeModel.nonPic, .pie, .pic].map fun cm => ok (tgt cm) p
/-- The target `tgt cm` with the initial-exec opt-in. -/
def tgtIe (cm : CodeModel) : Target := { tgt cm with iePic := true }

-- Each sequence is one `TlsSeq` of the expected model, symbol and items (after the function's 3).
#guard (seqsOf (tprog (le "tv"))).map
    (fun q => (q.model, q.sym, q.addend, q.items)) == [(.localExec, "tv", 0, [3, 4, 5])]
-- Initial-exec's sequence is its `adrp` and `ldr`, the descriptor's its four instructions up to
-- the `blr`: the `mrs` and the final `add` after them are ordinary code (issue #156).
#guard (seqsOf (tprog (ie "tv"))).map
    (fun q => (q.model, q.sym, q.items)) == [(.initialExec, "tv", [3, 4])]
#guard (seqsOf (tprog (desc "tv"))).map
    (fun q => (q.model, q.sym, q.items)) == [(.generalDynamic, "tv", [3, 4, 5, 6])]
-- Comments between the instructions do not break a sequence; a label does.
#guard (seqsOf (tprog ((le "tv").intersperse (.comment "c")))).map
    (·.items) == [[3, 5, 7]]
#guard tlsVerdicts (tprog ((ie "tv").intersperse (.comment "c"))) == [true, true, false]
#guard tlsVerdicts (tprog ((le "tv").take 2 ++ [Item.label ".Lm"] ++ (le "tv").drop 2)) ==
  [false, false, false]

-- Local-exec: an executable's own definitions (default visibility too: not preemptible in an
-- executable), and a hidden one in another object of the link; never under `pic`, nor to a name
-- that may be in a shared library, nor to an undefined weak one.
#guard ["tv", "tl", "th", "twd", "thx"].all fun s => tlsVerdicts (tprog (le s)) == [true, true, false]
#guard ["te", "tw"].all fun s => tlsVerdicts (tprog (le s)) == [false, false, false]
-- Initial-exec: any name but an undefined weak one; not under `pic` without the opt-in. (`ie`
-- is `adrp x2; ldr x2; mrs x3; add x0, x2, x3`.)
#guard ["tv", "tl", "th", "twd", "te", "thx"].all fun s =>
  tlsVerdicts (tprog (ie s)) == [true, true, false]
#guard tlsVerdicts (tprog (ie "tw")) == [false, false, false]
-- The descriptor sequence: only under `pic` (`ld` relaxes it in an executable), to any name but an
-- undefined weak one.
#guard ["tv", "tl", "th", "twd", "te", "thx"].all fun s =>
  tlsVerdicts (tprog (desc s)) == [false, false, true]
#guard tlsVerdicts (tprog (desc "tw")) == [false, false, false]
#guard tlsErrs (tgt .pie) (tprog (desc "tv")) ==
  [3, 4, 5, 6].map fun i => s!"sections[0].items[{i}]: {(["adrp x0, :tlsdesc:tv", "ldr x1, [x0, :tlsdesc_lo12:tv]", "add x0, x0, :tlsdesc_lo12:tv", ".tlsdesccall tv; blr x1"])[i - 3]!}: a TLS descriptor sequence for \"tv\" outside --pic (GNU ld relaxes a descriptor in an executable, so the linked words are not the sequence's; use the local-exec or initial-exec sequence)"
-- The opt-in `iePic`: initial-exec under `pic`, to any name but an undefined weak one; it changes
-- nothing else (local-exec stays refused under `pic`, the executables' verdicts are unchanged).
#guard ["tv", "tl", "th", "twd", "te", "thx"].all fun s => ok (tgtIe .pic) (tprog (ie s))
#guard !ok (tgtIe .pic) (tprog (ie "tw")) && !ok (tgtIe .pic) (tprog (le "tv")) &&
  ok (tgtIe .pic) (tprog (desc "tv"))
#guard [CodeModel.nonPic, .pie].all fun cm =>
  [ie "tv", le "tv", desc "tv", ie "tw", le "te"].all fun q =>
    ok (tgtIe cm) (tprog q) == ok (tgt cm) (tprog q)
-- The accepted samples pass `check` itself, not only `checkErrors`.
#guard [(tgt .nonPic, le "tv"), (tgt .pie, le "tl"), (tgt .nonPic, ie "te"), (tgt .pie, ie "tv"),
    (tgt .pic, desc "te"), (tgtIe .pic, ie "te")].all fun (t, q) =>
  match check t (tprog q) with
  | .ok _ => true
  | .error _ => false
-- Registers: initial-exec loads into its `adrp`'s register and reads the thread pointer into
-- another; the descriptor call is through `x1`.
#guard tlsVerdicts (tprog (ie "tv" (a := .X3) (t := .X4))) == [true, true, false]
#guard tlsVerdicts (tprog (ie "tv" (a := .X0) (t := .X1))) == [true, true, false]
#guard tlsVerdicts (tprog (ie "tv" (ld := .X4))) == [false, false, false]
-- The `mrs` after the pair into `xA` (the offset overwritten) is ordinary code (issue #156): the
-- pair is the sequence, and what follows it is the program's.
#guard tlsVerdicts (tprog (ie "tv" (t := .X2) (a := .X2))) == [true, true, false]
#guard tlsVerdicts (tprog (desc "tv" (c := .X2))) == [false, false, false]
-- Wrong source registers with the relocations intact (Codex's round 11): an address computation
-- that reads a register that never got the thread pointer, the GOT slot's value, the page or the
-- descriptor's result. Each variant is the sequence with one instruction replaced; each is
-- refused under every code model, while its unmodified twin is accepted (above).
def withItem (q : List AArch64Asm.Item) (k : Nat) (i : AArch64Asm.Item) : List AArch64Asm.Item := q.set k i
def addS (d n m : XReg) : AArch64Asm.Item :=
  ins (.ADD_s (w := .W64) (.low (.reg d) .W64) (.low (.reg n) .W64) { reg := .low (.reg m) .W64, amount := 0, shift := .LSL })
/-- The final `add` at 32 bits, `add wD, wN, wM`, with the register numbers of `addS d n m`. -/
def addS32 (d n m : XReg) : AArch64Asm.Item :=
  ins (.ADD_s (w := .W32) (.low (.reg d) .W32) (.low (.reg n) .W32) { reg := .low (.reg m) .W32, amount := 0, shift := .LSL })
/-- The final `add` with `lsl #1`, `add xD, xN, xM, lsl #1`. -/
def addSL1 (d n m : XReg) : AArch64Asm.Item :=
  ins (.ADD_s (w := .W64) (.low (.reg d) .W64) (.low (.reg n) .W64) { reg := .low (.reg m) .W64, amount := 1, shift := .LSL })
/-- GCC 15's final `add` of initial-exec, `add x0, x3, x2` (thread pointer first), and of the
descriptor, `add x0, x1, x0` (Codex's round 14). -/
def ieGcc : List AArch64Asm.Item := withItem (ie "tv") 3 (addS .X0 .X3 .X2)
def descGcc : List AArch64Asm.Item := withItem (desc "tv") 5 (addS .X0 .X1 .X0)
def leWrong : List (List AArch64Asm.Item) :=
  [withItem (le "tv") 1 (ins (.ADD_e (w := .W64) .X0 .X2 (.imm { imm := .hi12 (tp .tprel "tv"), shift := .S12 }))),
   withItem (le "tv") 2 (ins (.ADD_e (w := .W64) .X0 .X2 (immE (.lo12 (tp .tprel "tv")))))]
def ieWrong : List (List AArch64Asm.Item) :=
  [withItem (ie "tv") 1 (ins (.LDR (w := .W64) .X2 (.addr (offE .X5 (.lo12 (tp .gottprel "tv"))))))]
def descWrong : List (List AArch64Asm.Item) :=
  [withItem (desc "tv") 1 (ins (.LDR (w := .W64) .X1 (.addr (offE .X2 (.lo12 (tp .tlsdesc "tv")))))),
   withItem (desc "tv") 2 (ins (.ADD_e (w := .W64) .X0 .X2 (immE (.lo12 (tp .tlsdesc "tv")))))]
/-- The final `add`s of Codex's rounds 11 to 14, which the sequences no longer include (issue
#156): the wrong sources, 32 bits, `lsl #1`, `xzr`, one register twice, each in both orders. GNU
`ld` rewrites none of them, and the pair or the four before them end in the state the written
code does, so they are ordinary code: each is accepted where its model is, as one sequence over
the instructions `ld` rewrites. -/
def ieAddAny : List (List AArch64Asm.Item) :=
  [addS .X0 .X2 .X4, addS .X0 .X5 .X3, addS32 .X0 .X2 .X3, addSL1 .X0 .X2 .X3,
   ins (.ADD_s (w := .W64) .XZR .X2 (RegOrZr.X3 : ShiftRegExpr .W64)), addS32 .X0 .X3 .X2,
   addSL1 .X0 .X3 .X2, ins (.ADD_s (w := .W64) .XZR .X3 (RegOrZr.X2 : ShiftRegExpr .W64)),
   addS .X0 .X3 .X3, addS .X0 .X2 .X2, addS .X0 .X4 .X2].map (withItem (ie "tv") 3)
def descAddAny : List (List AArch64Asm.Item) :=
  [addS .X0 .X0 .X2, addS .X0 .X2 .X1, addS32 .X0 .X0 .X1, addSL1 .X0 .X0 .X1,
   ins (.ADD_s (w := .W64) .XZR .X0 (RegOrZr.X1 : ShiftRegExpr .W64)), addS32 .X0 .X1 .X0,
   addSL1 .X0 .X1 .X0, ins (.ADD_s (w := .W64) .XZR .X1 (RegOrZr.X0 : ShiftRegExpr .W64)),
   addS .X0 .X1 .X1, addS .X0 .X0 .X0, addS .X0 .X1 .X2].map (withItem (desc "tv") 5)
#guard ieAddAny.all (fun q => tlsVerdicts (tprog q) == [true, true, false] && ok (tgtIe .pic) (tprog q) &&
    (seqsOf (tprog q)).map (·.items) == [[3, 4]]) &&
  descAddAny.all fun q => tlsVerdicts (tprog q) == [false, false, true] &&
    (seqsOf (tprog q)).map (·.items) == [[3, 4, 5, 6]]
-- GCC's order is accepted, as the twin in the documented order is (Codex's round 14), and parsed
-- as the same sequence.
#guard tlsVerdicts (tprog ieGcc) == [true, true, false] && tlsVerdicts (tprog descGcc) == [false, false, true] &&
  ok (tgtIe .pic) (tprog ieGcc) &&
  (seqsOf (tprog ieGcc)).map (fun q => (q.model, q.sym, q.items)) == [(.initialExec, "tv", [3, 4])] &&
  (seqsOf (tprog descGcc)).map (fun q => (q.model, q.sym, q.items)) == [(.generalDynamic, "tv", [3, 4, 5, 6])]
-- Codex's round 16: every sequence GCC 15 and Clang 15 emit to take a thread-local's address
-- (`-O0` and `-O2`, with and without `-fPIC`/`-fPIE`, every `-ftls-model`), with the compilers'
-- registers, accepted where the model is (local-exec and initial-exec under `nonPic` and `pie`,
-- the descriptor under `pic`), each one sequence of its model over the instructions `ld` may
-- rewrite (local-exec all three; initial-exec the `adrp` and the `ldr`, with an `mrs` between
-- them; the descriptor its four): `seq` lists their positions in the access.
def mrsR (t : XReg) : AArch64Asm.Item := ins (.MRS (.low (.reg t) .W64) .TPIDR_EL0)
/-- Local-exec with `xT`, `xH`, `xD`. -/
def leR (t h d : XReg) (s : String := "tv") : List AArch64Asm.Item :=
  [mrsR t, ins (.ADD_e (w := .W64) (.low (.reg h) .W64) (.low (.reg t) .W64) (.imm { imm := .hi12 (tp .tprel s), shift := .S12 })),
   ins (.ADD_e (w := .W64) (.low (.reg d) .W64) (.low (.reg h) .W64) (immE (.lo12 (tp .tprel s))))]
def adrpIe (a : XReg) (s : String := "tv") : AArch64Asm.Item :=
  ins (.ADRP (.low (.reg a) .W64) (.pg_hi21 (tp .gottprel s)))
def ldrIe (a : XReg) (s : String := "tv") : AArch64Asm.Item :=
  ins (.LDR (w := .W64) (.low (.reg a) .W64) (.addr (offE (.low (.reg a) .W64) (.lo12 (tp .gottprel s)))))
/-- The descriptor with `mrs xT` and `add xD, n, m`. -/
def descR (t d n m : XReg) : List AArch64Asm.Item :=
  (desc "tv").take 4 ++ [mrsR t, addS d n m]
def compilerSeqs : List (String × TlsModel × List Nat × List AArch64Asm.Item) :=
  [("GCC local-exec", .localExec, [0, 1, 2], leR .X0 .X0 .X0), ("GCC local-exec write", .localExec, [0, 1, 2], leR .X1 .X1 .X1),
   ("Clang local-exec", .localExec, [0, 1, 2], leR .X8 .X8 .X0), ("Clang -O0 local-exec write", .localExec, [0, 1, 2], leR .X9 .X9 .X9),
   ("GCC -O0 initial-exec", .initialExec, [1, 2], [mrsR .X1, adrpIe .X0, ldrIe .X0, addS .X0 .X1 .X0]),
   ("GCC -O2 initial-exec", .initialExec, [0, 1], [adrpIe .X0, ldrIe .X0, mrsR .X1, addS .X0 .X1 .X0]),
   ("Clang -O0 initial-exec", .initialExec, [0, 1], [adrpIe .X9, ldrIe .X9, mrsR .X8, addS .X0 .X8 .X9]),
   ("Clang -O2 initial-exec", .initialExec, [0, 1], [adrpIe .X8, ldrIe .X8, mrsR .X9, addS .X0 .X9 .X8]),
   ("the mrs between (dataflow)", .initialExec, [0, 1, 2], [adrpIe .X2, mrsR .X3, ldrIe .X2, addS .X0 .X2 .X3]),
   ("GCC descriptor", .generalDynamic, [0, 1, 2, 3], descR .X1 .X0 .X1 .X0),
   ("Clang descriptor", .generalDynamic, [0, 1, 2, 3], descR .X8 .X0 .X8 .X0),
   ("the descriptor into x5 through x30", .generalDynamic, [0, 1, 2, 3], descR .X30 .X5 .X0 .X30)]
#guard compilerSeqs.all fun (_, m, is, q) =>
  (seqsOf (tprog q)).map (fun x => (x.model, x.sym, x.items)) == [(m, "tv", is.map (· + 3))] &&
  tlsVerdicts (tprog q) == (if m == .generalDynamic then [false, false, true] else [true, true, false]) &&
  (m != .initialExec || ok (tgtIe .pic) (tprog q))
-- The equalities that remain, each broken once with the rest kept: refused under every code
-- model (also with `iePic`), with only the sequence rule's errors. Local-exec: the low `add`
-- reads `x9`, not the high one's `x8`; the high `add` reads `x9`, not the thread pointer.
-- Initial-exec: the `mrs` between the `adrp` and the `ldr`, but into the `adrp`'s register
-- (between the rewritten pair it would overwrite the `movz`'s half).
def dataflowWrong : List (List AArch64Asm.Item) :=
  [leR .X8 .X8 .X0 |>.set 2 (ins (.ADD_e (w := .W64) .X0 .X9 (immE (.lo12 (tp .tprel "tv"))))),
   leR .X8 .X8 .X0 |>.set 1 (ins (.ADD_e (w := .W64) .X8 .X9 (.imm { imm := .hi12 (tp .tprel "tv"), shift := .S12 }))),
   [adrpIe .X0, mrsR .X0, ldrIe .X0, addS .X0 .X0 .X0]]
#guard dataflowWrong.all fun q =>
  tlsVerdicts (tprog q) == [false, false, false] && !ok (tgtIe .pic) (tprog q) &&
  let es := tlsErrs (tgt .nonPic) (tprog q); !es.isEmpty && es.all (·.contains ": not in a")
-- Round 16's dataflow refusals past the instructions `ld` rewrites are ordinary code now (issue
-- #156), each accepted where its model is: initial-exec's `mrs` first into `xA` (the `adrp`
-- overwrites it), its `add` reading `x2`, the `mrs` after the `add`; the descriptor's `mrs x0`
-- (the result overwritten) and an `add` reading `x8` where the `mrs` wrote `x9`. Whatever the
-- code after the sequence computes, it computes from the state the written sequence ends in.
def pastSeq : List (List AArch64Asm.Item) :=
  [[mrsR .X0, adrpIe .X0, ldrIe .X0, addS .X0 .X0 .X0], [mrsR .X1, adrpIe .X0, ldrIe .X0, addS .X0 .X1 .X2],
   [adrpIe .X0, ldrIe .X0, addS .X0 .X1 .X0, mrsR .X1]]
#guard pastSeq.all (fun q => tlsVerdicts (tprog q) == [true, true, false] && (seqsOf (tprog q)).length == 1) &&
  [descR .X0 .X0 .X0 .X0, descR .X9 .X0 .X8 .X0].all fun q =>
    tlsVerdicts (tprog q) == [false, false, true] && (seqsOf (tprog q)).length == 1
-- What the sequence rule refuses, each under every code model (and with `iePic`) with only the
-- sequence rule's errors (issue #156's negative controls): an instruction other than an `mrs`
-- between the `adrp` and the `ldr` (one reading the page and one writing `xA`, which `ld` would
-- rewrite wrongly, and a `nop`, harmless, refused conservatively: 2.42 and 2.46 write
-- `movz; nop; movk`, Codex's round 6), two `mrs` between them (conservative too), and an instruction inside the descriptor's four (between the `ldr` and
-- the `add`, and between the `add` and the `blr`). `ld` rewrites each instruction on its own, so
-- an instruction between them sees the rewritten one's state (black box, 2.46: the `ldr` into
-- another register than its `adrp`'s links under `-no-pie` to `movz x0; movk x1`, which faults).
def nopI : AArch64Asm.Item := ins (w := .W64) .NOP
def movI (d n : XReg) : AArch64Asm.Item := ins (.ADD_e (w := .W64) (.low (.reg d) .W64) (.low (.reg n) .W64) (immE (.int64 0)))
def misRelax : List (List AArch64Asm.Item) :=
  [[adrpIe .X2, movI .X5 .X2, ldrIe .X2, mrsR .X3, addS .X0 .X2 .X3],
   [adrpIe .X2, movI .X2 .X5, ldrIe .X2, mrsR .X3, addS .X0 .X2 .X3],
   [adrpIe .X2, nopI, ldrIe .X2, mrsR .X3, addS .X0 .X2 .X3],
   [adrpIe .X2, mrsR .X3, mrsR .X4, ldrIe .X2, addS .X0 .X2 .X3]]
def descMisRelax : List (List AArch64Asm.Item) :=
  [(desc "tv").take 2 ++ [mrsR .X8] ++ (desc "tv").drop 2,
   (desc "tv").take 3 ++ [movI .X5 .X0] ++ (desc "tv").drop 3]
#guard (misRelax ++ descMisRelax).all fun q =>
  tlsVerdicts (tprog q) == [false, false, false] && !ok (tgtIe .pic) (tprog q) &&
  [tgt .nonPic, tgt .pic].all fun t =>
    let es := tlsErrs t (tprog q); !es.isEmpty && es.all (fun e => e.contains ": not in a" || e.contains "outside --pic" || e.contains "under --pic")
-- Codex's round 17: each documented freedom pinned on its own. Local-exec with three distinct
-- registers (`mrs x3; add x4, x3, hi; add x5, x4, lo`), and initial-exec into `x7` with the `mrs`
-- first, between and after, are accepted where their models are.
#guard ([leR .X3 .X4 .X5] ++ [[mrsR .X3, adrpIe .X2, ldrIe .X2, addS .X7 .X2 .X3],
    [adrpIe .X2, mrsR .X3, ldrIe .X2, addS .X7 .X3 .X2], [adrpIe .X2, ldrIe .X2, mrsR .X3, addS .X7 .X2 .X3]]).all fun q =>
  tlsVerdicts (tprog q) == [true, true, false] && (seqsOf (tprog q)).length == 1
-- The final destination reusing the thread pointer's register (Codex's round 18): local-exec
-- `mrs x3; add x4, x3, hi; add x3, x4, lo`, initial-exec `add x3, x2, x3` (the `mrs` in each
-- position) and the descriptor's `add x1, x0, x1`, accepted where their models are.
#guard ([leR .X3 .X4 .X3, [mrsR .X3, adrpIe .X2, ldrIe .X2, addS .X3 .X2 .X3],
    [adrpIe .X2, mrsR .X3, ldrIe .X2, addS .X3 .X2 .X3], [adrpIe .X2, ldrIe .X2, mrsR .X3, addS .X3 .X2 .X3]]).all (fun q =>
    tlsVerdicts (tprog q) == [true, true, false] && (seqsOf (tprog q)).length == 1) &&
  tlsVerdicts (tprog (descR .X1 .X1 .X0 .X1)) == [false, false, true] &&
  (seqsOf (tprog (descR .X1 .X1 .X0 .X1))).length == 1
-- And each fixed descriptor register on its own, the rest kept: the `adrp`'s destination `x2`,
-- the `ldr`'s destination `x2` (`blr x1` then reads no resolver address), the `add`'s
-- destination `x2`, and the call through `x2` with the `ldr` into `x1`. Under `pic`, each
-- refused at its four TLS items with exactly the sequence rule's error.
def descNotIn : String := "not in a TLS descriptor sequence, `adrp x0, :tlsdesc:s; ldr x1, [x0, :tlsdesc_lo12:s]; add x0, x0, :tlsdesc_lo12:s; .tlsdesccall s; blr x1` (consecutive but for comments: the resolver's convention fixes x0 and x1, and GNU ld rewrites the four)"
def descOne : List (List AArch64Asm.Item × List String) :=
  [(withItem (desc "tv") 0 (ins (.ADRP .X2 (.pg_hi21 (tp .tlsdesc "tv")))),
      ["adrp x2, :tlsdesc:tv", "ldr x1, [x0, :tlsdesc_lo12:tv]", "add x0, x0, :tlsdesc_lo12:tv", ".tlsdesccall tv; blr x1"]),
   (withItem (desc "tv") 1 (ins (.LDR (w := .W64) .X2 (.addr (offE .X0 (.lo12 (tp .tlsdesc "tv")))))),
      ["adrp x0, :tlsdesc:tv", "ldr x2, [x0, :tlsdesc_lo12:tv]", "add x0, x0, :tlsdesc_lo12:tv", ".tlsdesccall tv; blr x1"]),
   (withItem (desc "tv") 2 (ins (.ADD_e (w := .W64) .X2 .X0 (immE (.lo12 (tp .tlsdesc "tv"))))),
      ["adrp x0, :tlsdesc:tv", "ldr x1, [x0, :tlsdesc_lo12:tv]", "add x2, x0, :tlsdesc_lo12:tv", ".tlsdesccall tv; blr x1"]),
   (withItem (desc "tv") 3 (ins (.BLR_tlsdesc "tv" .X2)),
      ["adrp x0, :tlsdesc:tv", "ldr x1, [x0, :tlsdesc_lo12:tv]", "add x0, x0, :tlsdesc_lo12:tv", ".tlsdesccall tv; blr x2"])]
#guard descOne.all fun (q, ts) =>
  tlsErrs (tgt .pic) (tprog q) == ts.zipIdx.map (fun (t, k) => s!"sections[0].items[{k + 3}]: {t}: {descNotIn}") &&
  tlsVerdicts (tprog q) == [false, false, false]
-- The other forms each sequence fixes: local-exec's `:tprel_hi12:` `add` without `lsl #12`, its
-- `:tprel_lo12_nc:` one with it, either at 32 bits. Refused; the unmodified twins are accepted
-- above. (The descriptor's `mrs` before its `adrp`, refused in round 17, is ordinary code now:
-- below.)
def leHi (sh : ImmShift) (w32 : Bool := false) : AArch64Asm.Item :=
  if w32 then ins (.ADD_e (w := .W32) .W0 .W1 (.imm { imm := .hi12 (tp .tprel "tv"), shift := sh }))
  else ins (.ADD_e (w := .W64) .X0 .X1 (.imm { imm := .hi12 (tp .tprel "tv"), shift := sh }))
def leLo (sh : ImmShift) (w32 : Bool := false) : AArch64Asm.Item :=
  if w32 then ins (.ADD_e (w := .W32) .W0 .W0 (.imm { imm := .lo12 (tp .tprel "tv"), shift := sh }))
  else ins (.ADD_e (w := .W64) .X0 .X0 (.imm { imm := .lo12 (tp .tprel "tv"), shift := sh }))
#guard [withItem (le "tv") 1 (leHi .S0), withItem (le "tv") 2 (leLo .S12),
    withItem (le "tv") 1 (leHi .S12 true), withItem (le "tv") 2 (leLo .S0 true)].all fun q =>
  tlsVerdicts (tprog q) == [false, false, false]
#guard tlsVerdicts (tprog (mrsR .X1 :: (desc "tv").take 4 ++ [addS .X0 .X0 .X1])) == [false, false, true]
-- The compilers' fused forms (issue #156): the final `add` folded into a register-offset access,
-- `ldr w0, [x1, x0]` or `str w8, [x9, x0]`, after the `mrs`, and GCC 15 `-O2`'s descriptor read
-- with `ldp x29, x30, [sp], 16` (and its CFI) between the `mrs` and the load. Each is accepted
-- where its model is, as one sequence over the instructions `ld` may rewrite, as are their
-- address twins (the `add`, then `ldr w0, [x0]`).
def ldrFused : AArch64Asm.Item := ins (.LDR (w := .W32) .W0 (.addr (A64ProgramTests.roff .X1 RegOrZr.X0 .UXTX .E0)))
def strFused : AArch64Asm.Item := ins (.STR (w := .W32) .W8 (A64ProgramTests.roff .X9 RegOrZr.X0 .UXTX .E0))
def ldrAt0 : AArch64Asm.Item := ins (.LDR (w := .W32) .W0 (.addr (offE .X0 (.int64 0))))
def ldpFrame : AArch64Asm.Item := .kraken (Frame.ldpSp .X29 .X30 16 (some .Post))
def fusedIe : List (List AArch64Asm.Item) :=
  [[adrpIe .X0, ldrIe .X0, mrsR .X1, ldrFused], [mrsR .X1, adrpIe .X0, ldrIe .X0, ldrFused],
   [adrpIe .X0, mrsR .X1, ldrIe .X0, ldrFused], [adrpIe .X0, ldrIe .X0, mrsR .X9, strFused],
   [adrpIe .X0, ldrIe .X0, mrsR .X1, addS .X0 .X1 .X0, ldrAt0]]
def fusedDesc : List (List AArch64Asm.Item) :=
  [(desc "tv").take 4 ++ [mrsR .X1, ldrFused], (desc "tv").take 4 ++ [mrsR .X9, strFused],
   .cfi .startproc :: (desc "tv").take 4 ++ [mrsR .X1, ldpFrame, .cfi (.restore 30), .cfi (.restore 29),
     .cfi (.defCfaOffset 0), ldrFused, .cfi .endproc],
   (desc "tv").take 4 ++ [mrsR .X1, addS .X0 .X1 .X0, ldrAt0]]
#guard fusedIe.all (fun q => tlsVerdicts (tprog q) == [true, true, false] && ok (tgtIe .pic) (tprog q) &&
    (seqsOf (tprog q)).length == 1) &&
  fusedDesc.all fun q => tlsVerdicts (tprog q) == [false, false, true] && (seqsOf (tprog q)).length == 1
-- `sp` (Codex's round 21): local-exec's final `add` into `sp`, its high `add` into `sp` (with the
-- final `add` reading `sp`, so the flow holds), and the high `add` reading `sp`, are refused at
-- both `add`s under `nonPic` with exactly the sequence rule's error; the twins with `x0` are
-- `le "tv"`, accepted above. The register-form final `add` of initial-exec and the descriptor
-- cannot name `sp` (register 31 there is `xzr`, refused in `ieWrong` and `descWrong`).
def leNotIn : String := "not in a local-exec sequence, `mrs xT, tpidr_el0; add xH, xT, :tprel_hi12:s+a, lsl #12; add xD, xH, :tprel_lo12_nc:s+a` (64-bit general-purpose registers, consecutive but for comments, with the same symbol and addend in both relocations)"
def leSp : List (List AArch64Asm.Item × List String) :=
  [(withItem (le "tv") 2 (ins (.ADD_e (w := .W64) .SP .X0 (immE (.lo12 (tp .tprel "tv"))))),
      ["add x0, x1, :tprel_hi12:tv, lsl #12", "add sp, x0, :tprel_lo12_nc:tv"]),
   ((le "tv").set 1 (ins (.ADD_e (w := .W64) .SP .X1 (.imm { imm := .hi12 (tp .tprel "tv"), shift := .S12 })))
      |>.set 2 (ins (.ADD_e (w := .W64) .X0 .SP (immE (.lo12 (tp .tprel "tv"))))),
      ["add sp, x1, :tprel_hi12:tv, lsl #12", "add x0, sp, :tprel_lo12_nc:tv"]),
   (withItem (le "tv") 1 (ins (.ADD_e (w := .W64) .X0 .SP (.imm { imm := .hi12 (tp .tprel "tv"), shift := .S12 }))),
      ["add x0, sp, :tprel_hi12:tv, lsl #12", "add x0, x0, :tprel_lo12_nc:tv"])]
#guard leSp.all (fun (q, ts) =>
    tlsErrs (tgt .nonPic) (tprog q) == ts.zipIdx.map (fun (t, k) => s!"sections[0].items[{k + 4}]: {t}: {leNotIn}") &&
    tlsVerdicts (tprog q) == [false, false, false]) &&
  tlsVerdicts (tprog (le "tv")) == [true, true, false]
-- Their clean twins: `addS` with the same registers is the sequence's own `add`.
#guard tlsVerdicts (tprog (withItem (ie "tv") 3 (addS .X0 .X2 .X3))) == [true, true, false] &&
  ok (tgt .pic) (tprog (withItem (desc "tv") 5 (addS .X0 .X0 .X1)))
#guard (leWrong ++ ieWrong ++ descWrong).all fun q =>
  tlsVerdicts (tprog q) == [false, false, false] && !ok (tgtIe .pic) (tprog q)
-- For the sequence rule's reason: every error is "not in a … sequence" (under `nonPic` for
-- local-exec and initial-exec, `pic` for the descriptor).
#guard ((leWrong ++ ieWrong).map (tgt .nonPic, ·) ++ descWrong.map (tgt .pic, ·)).all fun (t, q) =>
  let es := tlsErrs t (tprog q)
  !es.isEmpty && es.all (·.contains ": not in a")
#guard tlsVerdicts (tprog (le "tv")) == [true, true, false] &&
  tlsVerdicts (tprog (ie "tv")) == [true, true, false] && tlsVerdicts (tprog (desc "tv")) == [false, false, true]
-- A sequence's every item is refused, each with the rule's reason; the structural refusals
-- come first.
#guard tlsErrs (tgt .pic) (tprog (le "tv")) ==
  [3, 4].map fun i => s!"sections[0].items[{i + 1}]: {(if i == 3 then "add x0, x1, :tprel_hi12:tv, lsl #12" else "add x0, x0, :tprel_lo12_nc:tv")}: a local-exec TLS reference to \"tv\" under --pic (a shared library's thread-local storage is not at a link-time offset from the thread pointer, and GNU ld -shared accepts the relocations silently; use the TLS descriptor sequence)"
#guard (tlsErrs (tgt .pie) (tprog (desc "tw"))).length == 4 &&
  (tlsErrs (tgt .pie) (tprog (desc "tw"))).all (·.endsWith "GNU ld keeps an unrelaxed TLS descriptor for it even in an executable; define it, or declare it strong)")
#guard (tlsErrs (tgt .pic) (tprog (ie "tv"))) ==
  ["sections[0].items[3]: adrp x2, :gottprel:tv: an initial-exec TLS reference to \"tv\" under --pic, without the initial-exec opt-in (`Target.iePic`, an API field): it needs static TLS space in every process that loads the library (use the TLS descriptor sequence)",
   "sections[0].items[4]: ldr x2, [x2, :gottprel_lo12:tv]: an initial-exec TLS reference to \"tv\" under --pic, without the initial-exec opt-in (`Target.iePic`, an API field): it needs static TLS space in every process that loads the library (use the TLS descriptor sequence)"]
-- Both local-exec relocations carry the same symbol (and addend, which the printer refuses for
-- now): the error names both.
#guard tlsErrs (tgt .nonPic) (tprog (le "tv" "tl")) ==
  ["sections[0].items[4]: add x0, x1, :tprel_hi12:tv, lsl #12: the :tprel_hi12: and :tprel_lo12_nc: of a local-exec access name \"tv\" and \"tl\": both relocations must carry the same symbol and addend",
   "sections[0].items[5]: add x0, x0, :tprel_lo12_nc:tl: the :tprel_hi12: and :tprel_lo12_nc: of a local-exec access name \"tv\" and \"tl\": both relocations must carry the same symbol and addend"]
-- The same symbol with unequal addends (Codex's round 4): no sequence, and the error names both
-- addends; with equal addends, one local-exec sequence with that addend, accepted as the bare
-- one is (step 20.3b's printer writes `tv+4`).
def leK (k k' : Int64) : List AArch64Asm.Item :=
  [ins (.MRS .X1 .TPIDR_EL0),
   ins (.ADD_e (w := .W64) .X0 .X1 (.imm { imm := .hi12 (.add (tp .tprel "tv") (.int64 k)), shift := .S12 })),
   ins (.ADD_e (w := .W64) .X0 .X0 (immE (.lo12 (.add (tp .tprel "tv") (.int64 k')))))]
#guard seqsOf (tprog (leK 4 8)) == [] &&
  (seqsOf (tprog (leK 4 4))).map (fun q => (q.model, q.sym, q.addend, q.items)) ==
    [(.localExec, "tv", 4, [3, 4, 5])]
#guard (tlsErrs (tgt .nonPic) (tprog (leK 4 8))).filter (·.endsWith "both relocations must carry the same symbol and addend") ==
  ["sections[0].items[4]: add x0, x1, :tprel_hi12:tv+4, lsl #12: the :tprel_hi12: and :tprel_lo12_nc: of a local-exec access name \"tv\"+4 and \"tv\"+8: both relocations must carry the same symbol and addend",
   "sections[0].items[5]: add x0, x0, :tprel_lo12_nc:tv+8: the :tprel_hi12: and :tprel_lo12_nc: of a local-exec access name \"tv\"+4 and \"tv\"+8: both relocations must carry the same symbol and addend"] &&
  !(tlsErrs (tgt .nonPic) (tprog (leK 4 4))).any (·.endsWith "both relocations must carry the same symbol and addend")
-- An explicit zero addend is the bare symbol's (Codex's round 9): `tv+0` (or `tv-0`) in both
-- local-exec relocations, or in one beside a bare `tv`, is accepted under `nonPic` and `pie`,
-- one sequence with addend 0, printed as written, which GNU `as` reads as `tv`.
def leZero : List AArch64Asm.Item :=
  [ins (.MRS .X1 .TPIDR_EL0),
   ins (.ADD_e (w := .W64) .X0 .X1 (.imm { imm := .hi12 (.sub (tp .tprel "tv") (.int64 0)), shift := .S12 })),
   ins (.ADD_e (w := .W64) .X0 .X0 (immE (.lo12 (tp .tprel "tv"))))]
#guard [leK 0 0, leZero].all fun q =>
  tlsVerdicts (tprog q) == [true, true, false] &&
  (seqsOf (tprog q)).map (fun q => (q.model, q.sym, q.addend)) == [(.localExec, "tv", 0)] &&
  ((printed (tgt .nonPic) (tprog q)).map fun t =>
    t.contains "add x0, x1, :tprel_hi12:tv" && t.contains "add x0, x0, :tprel_lo12_nc:tv" &&
      !t.contains "@tprel") == some true
-- A nonzero addend: accepted when both relocations carry it, printed `tv+4` and `tv-4`.
#guard tlsVerdicts (tprog (leK 0 4)) == [false, false, false] && tlsVerdicts (tprog (leK 4 4)) == [true, true, false] &&
  tlsVerdicts (tprog (leK (-4) (-4))) == [true, true, false] &&
  ((printed (tgt .nonPic) (tprog (leK 4 4))).map fun t =>
    t.contains "add x0, x1, :tprel_hi12:tv+4, lsl #12\n" && t.contains "add x0, x0, :tprel_lo12_nc:tv+4\n") == some true
-- A sequence split across two entries of one section (Codex's round 4): GNU `as` continues the
-- section, so the sequence is whole in the assembled `.text` (black box, 2.46: the same object
-- as unsplit). Accepted as the unsplit twin is, with `.tdata` between the two entries; the
-- note's position is the item's own. A label at the second entry's start breaks it, as inside
-- one entry.
def splitSeq (q : List AArch64Asm.Item) (n : Nat) (lead : List AArch64Asm.Item := []) :
    AArch64Asm.Program :=
  let p := tprog (q.take n)
  { p with sections := p.sections ++ [{ name := .text, items := lead ++ q.drop n }] }
#guard [(ie "tv", 1, [true, true, false]), (le "tv", 1, [true, true, false]),
    (le "tv", 2, [true, true, false]), (desc "tv", 3, [false, false, true])].all fun (q, n, v) =>
  tlsVerdicts (tprog q) == v && tlsVerdicts (splitSeq q n) == v &&
  tlsVerdicts (splitSeq q n [Item.label ".Lsplit"]) == [false, false, false]
#guard (Interface.tprelRefs (splitSeq (le "tv") 1)).map (fun r => (r.pos, r.bound)) ==
  [(.item 3 0, some 16)]
#guard tlsErrs (tgt .nonPic) (splitSeq (ie "tv") 1 [Item.label ".Lsplit"]) ==
  ["sections[0].items[3]: adrp x2, :gottprel:tv: not in an initial-exec sequence, `adrp xA, :gottprel:s; ldr xA, [xA, :gottprel_lo12:s]`, consecutive but for comments and at most one `mrs xT, tpidr_el0` between them with xT not xA (64-bit general-purpose registers: GNU ld rewrites the two in an executable, register by register, to movz/movk xA)",
   "sections[3].items[1]: ldr x2, [x2, :gottprel_lo12:tv]: not in an initial-exec sequence, `adrp xA, :gottprel:s; ldr xA, [xA, :gottprel_lo12:s]`, consecutive but for comments and at most one `mrs xT, tpidr_el0` between them with xT not xA (64-bit general-purpose registers: GNU ld rewrites the two in an executable, register by register, to movz/movk xA)"]
-- A `.loc` ending an intervening code entry (Codex's round 13): GNU `as` attaches it to the next
-- instruction in program order, the second `.text` entry's first, inside the sequence (black
-- box, 2.46: a row at the `ldr`, `.text+4`). Refused at the `.loc`, for initial-exec split after
-- its `adrp` and the descriptor after its `add`; the clean twin, the `.loc` before the entry's
-- own instruction, is accepted.
def locSplit (q : List AArch64Asm.Item) (n : Nat) (mid : List AArch64Asm.Item) : AArch64Asm.Program :=
  let p := tprog (q.take n)
  { p with files := ["a.c"], sections := p.sections ++
      [{ name := .custom ".text.other" { exec := true }, items := mid }, { name := .text, items := q.drop n }] }
#guard tlsVerdicts (locSplit (ie "tv") 1 [ret, .loc 1 7 0]) == [false, false, false] &&
  tlsVerdicts (locSplit (ie "tv") 1 [.loc 1 7 0, ret]) == [true, true, false] &&
  !ok (tgt .pic) (locSplit (desc "tv") 3 [ret, .loc 1 7 0]) &&
  ok (tgt .pic) (locSplit (desc "tv") 3 [.loc 1 7 0, ret])
#guard tlsErrs (tgt .nonPic) (locSplit (ie "tv") 1 [ret, .loc 1 7 0]) ==
  ["sections[3].items[1]: a .loc that GNU as attaches to the next instruction in program order, ldr x2, [x2, :gottprel_lo12:tv] at sections[4].items[0], inside a TLS access sequence past its first instruction (the sequence continues there from an earlier entry of .text): its line row would annotate the sequence's interior; give the .loc an instruction of its own section entry, or keep the sequence in one entry"]
-- A branch into the split sequence's second entry, past its first instruction, is refused: the
-- entry check reads the assembled order too.
#guard tlsVerdicts (splitSeq (ins (.B (A64ProgramTests.plus ".Lq" 4)) :: Item.label ".Lq" :: le "tv") 3) ==
    [false, false, false] &&
  tlsVerdicts (splitSeq (ins (.B (L ".Lq")) :: Item.label ".Lq" :: le "tv") 3) == [true, true, false]
-- One relocation naming another valid TLS object (Codex's round 5): the initial-exec `ldr` to
-- `tl` after `adrp :gottprel:tv` (under `nonPic` and `pie`), and the descriptor's
-- `.tlsdesccall tl` (under `pic`), are in no sequence, so every TLS item is refused; the
-- matching sequences are accepted there.
def ieLdr (s s' : String) : List AArch64Asm.Item :=
  (ie s).take 1 ++ ((ie s').drop 1).take 1 ++ (ie s).drop 2
def descCall (s s' : String) : List AArch64Asm.Item :=
  (desc s).take 3 ++ [ins (.BLR_tlsdesc s' .X1)] ++ (desc s).drop 4
#guard [CodeModel.nonPic, .pie].all fun cm =>
  ok (tgt cm) (tprog (ieLdr "tv" "tv")) && !ok (tgt cm) (tprog (ieLdr "tv" "tl")) &&
  tlsErrs (tgt cm) (tprog (ieLdr "tv" "tl")) ==
    [s!"sections[0].items[3]: adrp x2, :gottprel:tv: not in {Interface.tlsSeqText .initialExec}",
     s!"sections[0].items[4]: ldr x2, [x2, :gottprel_lo12:tl]: not in {Interface.tlsSeqText .initialExec}"]
-- And the descriptor's `ldr` or `add` alone naming `tl` (Codex's round 6): the resolver would be
-- loaded from one descriptor and passed another. Refused under `pic` at every TLS item.
def descAt (k : Nat) (s s' : String) : List AArch64Asm.Item :=
  (desc s).take k ++ ((desc s').drop k).take 1 ++ (desc s).drop (k + 1)
#guard [1, 2].all fun k =>
  ok (tgt .pic) (tprog (descAt k "tv" "tv")) &&
  (tlsErrs (tgt .pic) (tprog (descAt k "tv" "tl"))).length == 4 &&
  (tlsErrs (tgt .pic) (tprog (descAt k "tv" "tl"))).all
    (·.endsWith s!"not in {Interface.tlsSeqText .generalDynamic}")
#guard ok (tgt .pic) (tprog (descCall "tv" "tv")) &&
  tlsErrs (tgt .pic) (tprog (descCall "tv" "tl")) ==
    ["adrp x0, :tlsdesc:tv", "ldr x1, [x0, :tlsdesc_lo12:tv]", "add x0, x0, :tlsdesc_lo12:tv",
      ".tlsdesccall tl; blr x1"].zipIdx.map fun (t, k) =>
      s!"sections[0].items[{k + 3}]: {t}: not in {Interface.tlsSeqText .generalDynamic}"
-- No linker-created entry from a non-allocated section (Codex's round 5): GNU ld makes GOT
-- slots, initial-exec slots and descriptors only for allocated sections' relocations (black
-- box, 2.46: with no allocated reference to create it, the descriptor's and the initial-exec
-- loads fail `ld -shared`, "relocation truncated to fit", also 2.42; a GOT load fails an
-- assertion under every code model). Refused at each such item; local-exec, which needs no
-- entry, is accepted there, and so is initial-exec in an executable to a name that is not
-- preemptible there (`ieExeExempt`), and the same sequences in an allocated code section are
-- accepted.
def nxs (items : List AArch64Asm.Item) (alloc : Bool := false) : AArch64Asm.Section :=
  { name := .custom (if alloc then ".text.x" else ".nx") { alloc, exec := true }, items }
#guard tlsErrs (tgt .pic) (tprog [] [nxs (desc "tv")]) ==
  ["adrp x0, :tlsdesc:tv", "ldr x1, [x0, :tlsdesc_lo12:tv]", "add x0, x0, :tlsdesc_lo12:tv",
    ".tlsdesccall tv; blr x1"].zipIdx.map fun (t, k) =>
    s!"sections[3].items[{k}]: {t}: a TLS descriptor reference to \"tv\" from the non-allocated section .nx: GNU ld creates GOT slots and TLS descriptors only for allocated sections' relocations, so it links only if an allocated reference creates the same entry (code there is never loaded, so it never runs; keep the access in an allocated section)"
#guard tlsVerdicts (tprog [] [nxs (desc "tv")]) == [false, false, false] &&
  tlsVerdicts (tprog [] [nxs (desc "tv") true]) == [false, false, true] &&
  tlsVerdicts (tprog [] [nxs (ie "tv")]) == [true, true, false] &&
  !ok (tgtIe .pic) (tprog [] [nxs (ie "tv")]) &&
  tlsVerdicts (tprog [] [nxs (ie "tv") true]) == [true, true, false] &&
  ok (tgtIe .pic) (tprog [] [nxs (ie "tv") true]) &&
  tlsVerdicts (tprog [] [nxs (le "tv")]) == [true, true, false]
-- Initial-exec in an executable to a name the unit defines needs no entry: GNU ld rewrites it to
-- local-exec (`ieExeExempt`; black box, 2.42, 2.45.1 and 2.46, any binding), and so does a non-weak
-- import with non-default visibility (hidden, protected or internal), such as `thx`, which another
-- regular object must define. A default-visible import (`te`) may
-- be a shared library's, which `ld` cannot rewrite, and the access is refused at both GOT items;
-- `tl` (local), `th` (hidden), `twd` (weak) and `thx` are exempt like `tv`.
#guard (tlsErrs (tgt .nonPic) (tprog [] [nxs (ie "tv")])) == [] &&
  ["tl", "th", "twd", "thx"].all (fun n => tlsVerdicts (tprog [] [nxs (ie n)]) == [true, true, false]) &&
  tlsVerdicts (tprog [] [nxs (ie "te")]) == [false, false, false] &&
  tlsVerdicts (tprog [] [nxs (ie "te") true]) == [true, true, false] &&
  (tlsErrs (tgt .pie) (tprog [] [nxs (ie "te")])).length == 2 &&
  (let si (pre : Bool) : SymInfo := { pre, nullable := false, here := false, global := true }
   [CodeModel.nonPic, .pie, .pic].all (fun cm => !Interface.ieExeExempt cm (si false) .generalDynamic) &&
   !Interface.ieExeExempt .pic (si false) .initialExec && Interface.ieExeExempt .pie (si false) .initialExec &&
   !Interface.ieExeExempt .nonPic (si true) .initialExec)
#guard
  verdicts (prog [] [nxs (got "g")]) == [false, false, false] &&
  verdicts (prog [] [nxs (got "g") true]) == [true, true, true] &&
  tlsErrs (tgt .pie) (prog [] [nxs (got "g")]) ==
    ["sections[2].items[0]: adrp x0, :got:g: a GOT reference to \"g\" from the non-allocated section .nx: GNU ld creates GOT slots and TLS descriptors only for allocated sections' relocations, so it links only if an allocated reference creates the same entry (code there is never loaded, so it never runs; keep the access in an allocated section)",
     "sections[2].items[1]: ldr x0, [x0, :got_lo12:g]: a GOT reference to \"g\" from the non-allocated section .nx: GNU ld creates GOT slots and TLS descriptors only for allocated sections' relocations, so it links only if an allocated reference creates the same entry (code there is never loaded, so it never runs; keep the access in an allocated section)"]
-- A lone TLS instruction: not in a sequence.
#guard tlsErrs (tgt .pic) (tprog ((desc "tv").drop 2 |>.take 1)) ==
  ["sections[0].items[3]: add x0, x0, :tlsdesc_lo12:tv: not in a TLS descriptor sequence, `adrp x0, :tlsdesc:s; ldr x1, [x0, :tlsdesc_lo12:s]; add x0, x0, :tlsdesc_lo12:s; .tlsdesccall s; blr x1` (consecutive but for comments: the resolver's convention fixes x0 and x1, and GNU ld rewrites the four)"]
-- A non-TLS name under a TLS operator: the structural check (`modifierSymbolType`) at each TLS
-- item, as it is the core's rule.
#guard (tlsErrs (tgt .pic) (tprog (desc "g"))).take 4 ==
  [3, 4, 5, 6].map fun i => s!"sections[0].items[{i}]: a TLS reference (a TLS operator or `.tlsdesccall`) to \"g\", which is not a TLS object (symbol type tlsObject; `as` rejects TLS access to other symbols)"
-- A negative control's clean twin: the same program with every TLS item gone is accepted.
#guard verdicts (tprog []) == [true, true, true]
-- A TLS object in a section that is not allocated: GNU `ld` links it into a `PT_TLS` of no
-- memory size, so the access reaches storage the loader never allocated. Named `.tdata.na` (any
-- other name is refused by the TLS name rule, below), the core's family rule refuses it, as
-- `.tdata`'s flags are allocated: at the section, once, under every code model, whether or not
-- the unit accesses it (a provider that only exports `tn` is refused too, as another unit may
-- access it). Its allocated twin `.tdata.a` is accepted with each sequence.
def tlsSecNamed (n : String) (alloc : Bool) : AArch64Asm.Section :=
  { name := .custom n { alloc, write := true, tls := true }, items := [Item.label "tn", Item.int 8 5] }
def naTlsErr : String := "sections[3]: sectionFamilyFlags \".tdata.na\""
#guard [(le "tn", [true, true, false]), (ie "tn", [true, true, false]),
    (desc "tn", [false, false, true])].all fun (q, v) =>
  tlsVerdicts (tprog q [tlsSecNamed ".tdata.na" false] [tobj "tn"]) == [false, false, false] &&
  tlsVerdicts (tprog q [tlsSecNamed ".tdata.a" true] [tobj "tn"]) == v
#guard [le "tn", []].all fun q =>
  tlsErrs (tgt .nonPic) (tprog q [tlsSecNamed ".tdata.na" false] [tobj "tn"]) == [naTlsErr]
-- Per section, labels or none (Codex's round 3: 16 zero bytes of an unlabeled non-allocated TLS
-- section beside a valid `.tdata` give `p_filesz > p_memsz`, black box 2.42 and 2.46): refused
-- under every code model; its allocated twin is accepted.
def naTlsBare (alloc : Bool) : AArch64Asm.Section :=
  { name := .custom ".tdata.na" { alloc, write := true, tls := true }, items := [.zero 16] }
#guard tlsVerdicts (tprog (le "tv") [naTlsBare false]) == [false, false, false] &&
  tlsErrs (tgt .nonPic) (tprog (le "tv") [naTlsBare false]) == [naTlsErr] &&
  tlsVerdicts (tprog (le "tv") [naTlsBare true]) == [true, true, false] &&
  verdicts (tprog [] [naTlsBare true]) == [true, true, true]
-- A TLS object of this program lies within its section's contents: a lone label in an otherwise
-- empty `.tbss` (GNU ld then emits no PT_TLS), or an object longer than what follows its label,
-- is refused at each item of the sequence; with its 8 bytes, it is accepted.
def tzSec (n : Nat) : AArch64Asm.Section :=
  { name := .tbss, items := Item.label "tz" :: (if n == 0 then [] else [.zero n]) }
#guard [0, 4].all fun n => tlsVerdicts (tprog (le "tz") [tzSec n] [tobj "tz"]) == [false, false, false]
#guard tlsVerdicts (tprog (le "tz") [tzSec 8] [tobj "tz"]) == [true, true, false]
#guard tlsVerdicts (tprog (desc "tz") [tzSec 0] [tobj "tz"]) == [false, false, false] &&
  tlsVerdicts (tprog (desc "tz") [tzSec 8] [tobj "tz"]) == [false, false, true]
-- A zero-size TLS object claims no storage: at the end of a nonempty section it is accepted,
-- exported and referenced (the data oracle's generated symbols include such ones); a local one
-- nothing references is accepted even in an empty `.tbss`.
def tz0 (b : Binding := .global) : Symbol := { tobj "tz" b with definition := some (.atLabel (.bytes 0)) }
def tzEnd : AArch64Asm.Section := { name := .tbss, items := [.zero 8, Item.label "tz"] }
#guard verdicts (tprog [] [tzEnd] [tz0]) == [true, true, true] &&
  tlsVerdicts (tprog (le "tz") [tzEnd] [tz0]) == [true, true, false] &&
  verdicts (tprog [] [tzSec 0] [tz0 .local]) == [true, true, true]
-- Referenced or exported, its own section must have TLS bytes (Codex's rounds 3 and 4): with
-- none linked, GNU ld emits no PT_TLS, so there is no module block (black box: a descriptor
-- for a lone zero-size `tv` under `--pic` returned 0x1). Only its own section is sure to
-- survive `--gc-sections` with the reference: Codex's repro, a descriptor for a local
-- zero-size `tz` whose unit's only TLS bytes are an unreferenced `.tdata.support`, links with
-- `--gc-sections` to no PT_TLS and returned 0x1. Refused at its label, global, weak or
-- referenced, whatever the unit's other TLS sections (`.tdata` here); a conservative refusal
-- when the bytes would survive.
def tzOnly (items : List AArch64Asm.Item) (y : Symbol) (more : List AArch64Asm.Section := []) :
    AArch64Asm.Program := prog items ([tzSec 0] ++ more) [y]
def tdSupport : AArch64Asm.Section :=
  { name := .custom ".tdata.support" { write := true, tls := true }, items := [Item.int 1 1] }
def tzEmptyErr (k : Nat := 2) : String := s!"sections[{k}].items[0]: the TLS object \"tz\" is referenced or exported, but its section .tbss is empty: if no other TLS bytes are linked (another section may be dropped by --gc-sections), GNU ld emits no PT_TLS, so there is no module block for its address (give its section at least one byte)"
#guard [Binding.global, .weak].all fun b => tlsErrs (tgt .pic) (tzOnly [] (tz0 b)) == [tzEmptyErr]
#guard tlsVerdicts (tzOnly (desc "tz") (tz0 .local)) == [false, false, false] &&
  tlsErrs (tgt .pic) (tzOnly (desc "tz") (tz0 .local)) == [tzEmptyErr] &&
  tlsVerdicts (tzOnly (le "tz") (tz0 .local)) == [false, false, false]
#guard tlsErrs (tgt .pic) (tzOnly (desc "tz") (tz0 .local) [tdSupport]) == [tzEmptyErr] &&
  tlsErrs (tgt .nonPic) (tprog [] [tzSec 0] [tz0]) == [tzEmptyErr 3] &&
  verdicts (tzOnly [] (tz0 .local) [tdSupport]) == [true, true, true]
#guard [le "tz", []].all fun q => tlsErrs (tgt .nonPic) (tprog q [tzSec 0] [tobj "tz"]) ==
  ["sections[3].items[0]: the TLS object \"tz\" (8 bytes at offset 0 of .tbss) is not within the 0 bytes of its section: GNU ld allocates thread-local storage only for the TLS segment's contents (an empty .tbss gives no PT_TLS, and the access is to storage never allocated)"]
-- A branch or `adr` the assembler resolves stays within its section, its end included: past the
-- last word of `.text`, `b .La+8` would reach the second instruction of the sequence ld places
-- next (`.text.tls`), which no check of this unit sees. To the end itself (`.La+4`, at most the
-- start of what follows), it is accepted.
def textTls : AArch64Asm.Section := { name := .custom ".text.tls" { exec := true }, items := le "tv" }
#guard [ins (.B (A64ProgramTests.plus ".La" 8)), ins (.CBZ (w := .W64) .X0 (A64ProgramTests.plus ".La" 8)),
    ins (.ADR .X0 (A64ProgramTests.plus ".La" 8)), ins (.B (.int64 8))].all fun b =>
  tlsVerdicts (tprog [Item.label ".La", b] [textTls]) == [false, false, false]
#guard [ins (.B (A64ProgramTests.plus ".La" 4)), ins (.CBZ (w := .W64) .X0 (A64ProgramTests.plus ".La" 4)),
    ins (.ADR .X0 (A64ProgramTests.plus ".La" 4)), ins (.B (.int64 4)), ins (.B (.int64 (-4)))].all fun b =>
  tlsVerdicts (tprog [Item.label ".La", b] [textTls]) == [true, true, false]
#guard tlsErrs (tgt .nonPic) (tprog [Item.label ".La", ins (.B (A64ProgramTests.plus ".La" 8))] [textTls]) ==
  ["sections[0].items[4]: b (.La + 8): the destination is at offset 12 of section .text, outside it (0 to 8): GNU as resolves it without a relocation, so it would reach whatever ld places next; a branch or adr stays within its section"]
#guard tlsVerdicts (tprog [ins (.B (.int64 (-16)))]) == [false, false, false]
-- A direct branch into a sequence, past its first instruction, is refused (the label before it
-- leaves the sequence whole); to its start, or a literal displacement to its start, it is not.
def seqLabel (q : List AArch64Asm.Item) : List AArch64Asm.Item := Item.label ".Lq" :: q
#guard ["ie", "le", "desc"].all fun m =>
  let q := if m == "ie" then ie "tv" else if m == "le" then le "tv" else desc "tv"
  tlsVerdicts (tprog (ins (.B (A64ProgramTests.plus ".Lq" 4)) :: seqLabel q)) == [false, false, false] &&
  tlsVerdicts (tprog (ins (.B (L ".Lq")) :: seqLabel q)) ==
    tlsVerdicts (tprog (seqLabel q)) && (tlsVerdicts (tprog (seqLabel q))).any id
#guard tlsErrs (tgt .nonPic) (tprog (ins (.B (A64ProgramTests.plus ".Lq" 8)) :: seqLabel (le "tv"))) ==
  ["sections[0].items[3]: b (.Lq + 8): goes inside a TLS access sequence, past its first instruction (GNU ld rewrites the sequence as a whole, and its first instruction sets the registers the rest read): branch to its start"]
-- Past a sequence's last instruction is ordinary code (issue #156): a branch to initial-exec's
-- `mrs` after its pair, or to the descriptor's `mrs` after its `blr` (the call's return point),
-- keeps the verdicts; one into the pair or the four is refused (above).
#guard tlsVerdicts (tprog (ins (.B (A64ProgramTests.plus ".Lq" 8)) :: seqLabel (ie "tv"))) == [true, true, false] &&
  tlsVerdicts (tprog (ins (.B (A64ProgramTests.plus ".Lq" 16)) :: seqLabel (desc "tv"))) == [false, false, true] &&
  tlsVerdicts (tprog (ins (.B (A64ProgramTests.plus ".Lq" 12)) :: seqLabel (desc "tv"))) == [false, false, false]
-- Entry at an interposed `mrs` (Codex's round 6): `adrp x0; mrs x1; ldr x0` is one sequence of
-- three, so a branch or `adr` to its `mrs` is refused with the entry rule's error (the `adrp`, or
-- `ld`'s `movz`, would not have set `x0`); one just past the three, to the fused `ldr`, keeps the
-- verdicts (the positive control).
def ieMid : List AArch64Asm.Item := [adrpIe .X0, mrsR .X1, ldrIe .X0, ldrFused]
#guard (seqsOf (tprog (seqLabel ieMid))).map (·.items.length) == [3] &&
  tlsVerdicts (tprog (seqLabel ieMid)) == [true, true, false] &&
  tlsVerdicts (tprog (ins (.B (A64ProgramTests.plus ".Lq" 4)) :: seqLabel ieMid)) == [false, false, false] &&
  tlsVerdicts (tprog (ins (.ADR .X5 (A64ProgramTests.plus ".Lq" 4)) :: seqLabel ieMid)) == [false, false, false] &&
  tlsVerdicts (tprog (ins (.B (A64ProgramTests.plus ".Lq" 12)) :: seqLabel ieMid)) == [true, true, false] &&
  tlsVerdicts (tprog (ins (.ADR .X5 (A64ProgramTests.plus ".Lq" 12)) :: seqLabel ieMid)) == [true, true, false]
#guard tlsErrs (tgt .nonPic) (tprog (ins (.B (A64ProgramTests.plus ".Lq" 4)) :: seqLabel ieMid)) ==
  ["sections[0].items[3]: b (.Lq + 4): goes inside a TLS access sequence, past its first instruction (GNU ld rewrites the sequence as a whole, and its first instruction sets the registers the rest read): branch to its start"]
-- The same for a same-section `adr` (Codex's round 12): to the sequence's start, accepted; to its
-- second instruction, refused. `x5` is outside every sequence's registers.
#guard ["ie", "le", "desc"].all fun m =>
  let q := if m == "ie" then ie "tv" else if m == "le" then le "tv" else desc "tv"
  tlsVerdicts (tprog (ins (.ADR .X5 (A64ProgramTests.plus ".Lq" 4)) :: seqLabel q)) == [false, false, false] &&
  tlsVerdicts (tprog (ins (.ADR .X5 (L ".Lq")) :: seqLabel q)) == tlsVerdicts (tprog (seqLabel q))
-- Every byte from the second instruction to the sequence's end, not only instruction starts
-- (Codex's round 15: `adr x5, .Lq+5` is a byte of the second instruction), refused; the end
-- itself (`.Lq + 4n`, the section's end here) keeps the sequence's verdicts.
#guard ["ie", "le", "desc"].all fun m =>
  let q := if m == "ie" then ie "tv" else if m == "le" then le "tv" else desc "tv"
  let n := ((seqsOf (tprog q)).head?.map (·.items.length)).getD 0
  n ≥ 2 && (List.range (4 * n - 4)).all (fun d =>
    tlsVerdicts (tprog (ins (.ADR .X5 (A64ProgramTests.plus ".Lq" (4 + d).toInt64)) :: seqLabel q)) ==
      [false, false, false]) &&
  tlsVerdicts (tprog (ins (.ADR .X5 (A64ProgramTests.plus ".Lq" (4 * n).toInt64)) :: seqLabel q)) ==
    tlsVerdicts (tprog (seqLabel q))
#guard tlsErrs (tgt .nonPic) (tprog (ins (.ADR .X5 (A64ProgramTests.plus ".Lq" 5)) :: seqLabel (le "tv"))) ==
  ["sections[0].items[3]: adr x5, (.Lq + 5): goes inside a TLS access sequence, past its first instruction (GNU ld rewrites the sequence as a whole, and its first instruction sets the registers the rest read): branch to its start"]
#guard tlsVerdicts (tprog (ins (.B (.int64 8)) :: le "tv")) == [false, false, false] &&
  tlsVerdicts (tprog (ins (.B (.int64 4)) :: le "tv")) == [true, true, false]

-- A TLS section is never mergeable (Codex's review, rounds 1 to 3, found that GNU ld merges the
-- entries of a custom `SHF_MERGE` TLS section): named `.tdata.*`, the core's family rule refuses
-- `SHF_MERGE`; under any other name, the TLS name rule (below) refuses it.
def tmMerge (n : String) : AArch64Asm.Section :=
  { name := .custom n { write := true, tls := true, merge := true, entsize := 4 },
    items := [Item.label "tm", Item.int 4 1, Item.int 4 1] }
#guard [le "tm", []].all fun q =>
  tlsErrs (tgt .nonPic) (tprog q [tmMerge ".tdata.m"] [tobj "tm"]) ==
    ["sections[3]: sectionFamilyFlags \".tdata.m\""] &&
  tlsErrs (tgt .nonPic) (tprog q [tmMerge ".tls.m"] [tobj "tm"]) ==
    [s!"sections[3]: {Interface.tlsNameIssue ".tls.m"}"]
-- Initial-exec to an object whose offset the unit shows to be at least 2^32 (Codex's round 2):
-- ld would relax it to movz/movk of the low 32 bits (black box, 2.46: 0x100000010 becomes 0x10).
-- Refused at both relocated items with the bound, under `pic` with `iePic` too (pic code may be
-- linked into an executable); at `2^32 - 8` (bound `2^32 - 8`) accepted; at exactly `2^32`
-- refused; a weak definition, whose offset is the final link's, accepted.
def bigTbss (pad : Nat) : AArch64Asm.Section := { name := .tbss, items := [.zero pad, Item.label "tb", .zero 8] }
#guard tlsErrs (tgt .nonPic) (tprog (ie "tb") [bigTbss (2 ^ 32)] [tobj "tb"]) ==
  ["adrp x2, :gottprel:tb", "ldr x2, [x2, :gottprel_lo12:tb]"].zipIdx.map fun (t, k) =>
    s!"sections[0].items[{k + 3}]: {t}: an initial-exec TLS reference to \"tb\", whose offset from the thread pointer is at least 4294967312, not below 2^32: GNU ld rewrites the sequence in an executable that defines the name to movz/movk of the low 32 bits (even with --no-relax), silently truncating it"
#guard tlsVerdicts (tprog (ie "tb") [bigTbss (2 ^ 32 - 24)] [tobj "tb"]) == [true, true, false] &&
  tlsVerdicts (tprog (ie "tb") [bigTbss (2 ^ 32 - 16)] [tobj "tb"]) == [false, false, false] &&
  tlsVerdicts (tprog (ie "tb") [bigTbss (2 ^ 32)] [tobj "tb" (b := .weak)]) == [true, true, false] &&
  !ok (tgtIe .pic) (tprog (ie "tb") [bigTbss (2 ^ 32)] [tobj "tb"]) &&
  ok (tgtIe .pic) (tprog (ie "tb") [bigTbss (2 ^ 32 - 24)] [tobj "tb"])
-- The descriptor too (issue #156's review): `pic` code may be linked into an executable, where
-- ld 2.42 and 2.46 rewrite the descriptor to movz/movk of the low 32 bits (`tv` 4 GiB into
-- `.tbss` read at TP + 0x10). Refused at each of its four items under `pic`, with the bound;
-- below `2^32` accepted; a weak definition, whose offset is the final link's, accepted.
#guard tlsErrs (tgt .pic) (tprog (desc "tb") [bigTbss (2 ^ 32)] [tobj "tb"]) ==
  ["adrp x0, :tlsdesc:tb", "ldr x1, [x0, :tlsdesc_lo12:tb]", "add x0, x0, :tlsdesc_lo12:tb",
    ".tlsdesccall tb; blr x1"].zipIdx.map fun (t, k) =>
    s!"sections[0].items[{k + 3}]: {t}: a TLS descriptor reference to \"tb\", whose offset from the thread pointer is at least 4294967312, not below 2^32: GNU ld rewrites the sequence in an executable that defines the name to movz/movk of the low 32 bits (even with --no-relax), silently truncating it"
#guard tlsVerdicts (tprog (desc "tb") [bigTbss (2 ^ 32 - 24)] [tobj "tb"]) == [false, false, true] &&
  tlsVerdicts (tprog (desc "tb") [bigTbss (2 ^ 32 - 16)] [tobj "tb"]) == [false, false, false] &&
  tlsVerdicts (tprog (desc "tb") [bigTbss (2 ^ 32)] [tobj "tb" (b := .weak)]) == [false, false, true]
-- The bound accounts for the section's alignment (Codex's round 3): GNU ld places a 64-aligned
-- TLS segment's first byte at TPREL 64, so `tb` at `2^32 - 32` of a 64-aligned `.tbss` links to
-- TP+0x20 (black box, 2.42 and 2.46). Refused with the bound `2^32 + 32`; without the alignment
-- (bound `2^32 - 16`), accepted.
def alTbss (k : Nat) : AArch64Asm.Section :=
  { name := .tbss, items := [.align k .explicit, .zero (2 ^ 32 - 32), Item.label "tb", .zero 8] }
#guard tlsErrs (tgt .nonPic) (tprog (ie "tb") [alTbss 6] [tobj "tb"]) ==
  ["adrp x2, :gottprel:tb", "ldr x2, [x2, :gottprel_lo12:tb]"].zipIdx.map fun (t, k) =>
    s!"sections[0].items[{k + 3}]: {t}: an initial-exec TLS reference to \"tb\", whose offset from the thread pointer is at least 4294967328, not below 2^32: GNU ld rewrites the sequence in an executable that defines the name to movz/movk of the low 32 bits (even with --no-relax), silently truncating it"
#guard tlsVerdicts (tprog (ie "tb") [alTbss 6] [tobj "tb"]) == [false, false, false] &&
  tlsVerdicts (tprog (ie "tb") [alTbss 4] [tobj "tb"]) == [true, true, false]
-- Every TLS section is named `.tdata`, `.tdata.*`, `.tbss` or `.tbss.*` (Codex's rounds 6 and 7),
-- the names GNU ld's default scripts put in the TLS segment (2.42 and 2.46, `-no-pie`, `-pie` and
-- `-shared`); with the core's family rule, it is then `NOBITS` exactly when in `.tbss`.
def tlsNameErr (k : Nat) (n : String) : String :=
  s!"sections[{k}]: the TLS section {n} is not named .tdata.* or .tbss.*: GNU ld's default scripts put only those in the TLS segment, and map other names elsewhere (.stub goes in .text) or place them by link order, so the link may fail, the PT_TLS be malformed or objects share storage; name it .tdata.* (contents) or .tbss.* (NOBITS)"
def zTls (name : String) (write : Bool) : AArch64Asm.Section :=
  { name := .custom name { write, tls := true, nobits := true }, items := [.zero 8] }
def tdTls (name : String := ".tdata.d") : AArch64Asm.Section :=
  { name := .custom name { write := true, tls := true }, items := [Item.label "td", Item.int 8 7] }
-- Codex's round 6 repro: the descriptor's `td` after an allocated custom `NOBITS` TLS orphan
-- gives the PT_TLS `p_filesz > p_memsz` when the orphan is read-only (black box, 2.42, 2.45.1,
-- 2.46), and the same addresses as `td` when it is writable, so their objects share storage.
-- Refused at the orphan, under every code model; named `.tbss.z` (writable, with `.tbss`'s flags,
-- which the core's family rule requires: read-only, it refuses it), accepted, as is the program
-- without it. The family rule also refuses a PROGBITS `.tbss.*`, and this rule adds nothing.
#guard [false, true].all fun w =>
  tlsVerdicts (tprog (desc "td") [zTls ".tls.z" w, tdTls] [tobj "td"]) == [false, false, false] &&
  tlsErrs (tgt .pic) (tprog (desc "td") [zTls ".tls.z" w, tdTls] [tobj "td"]) == [tlsNameErr 3 ".tls.z"]
#guard tlsVerdicts (tprog (desc "td") [zTls ".tbss.z" true, tdTls] [tobj "td"]) == [false, false, true] &&
  tlsErrs (tgt .pic) (tprog (desc "td") [zTls ".tbss.z" false, tdTls] [tobj "td"]) ==
    ["sections[3]: sectionFamilyFlags \".tbss.z\""]
#guard tlsVerdicts (tprog (desc "td") [tdTls] [tobj "td"]) == [false, false, true] &&
  verdicts (tprog [] [{ name := .custom ".tbss.d" { write := true, tls := true }, items := [Item.int 8 1] }]) ==
    [false, false, false] &&
  tlsErrs (tgt .pic) (tprog [] [{ name := .custom ".tbss.d" { write := true, tls := true }, items := [Item.int 8 1] }]) ==
    ["sections[3]: sectionFamilyFlags \".tbss.d\""]
-- Codex's round 7 repro: an allocated TLS `.stub` beside a `.rodata`, with the descriptor's `td`.
-- GNU ld's scripts put `.stub` in the output `.text`, which becomes TLS, and the link fails with
-- `.rodata` between it and `.tdata` (black box, 2.42 and 2.46). Refused at `.stub`, as is `td`'s
-- own section under such names (an orphan, a name without the family's dot); as `.tdata.stub`,
-- accepted.
def roSec : AArch64Asm.Section := { name := .rodata, items := [Item.int 8 1] }
def stubSec (n : String) : AArch64Asm.Section :=
  { name := .custom n { write := true, tls := true }, items := [Item.int 8 9] }
#guard tlsErrs (tgt .pic) (tprog (desc "td") [stubSec ".stub", roSec, tdTls] [tobj "td"]) ==
    [tlsNameErr 3 ".stub"] &&
  tlsVerdicts (tprog (desc "td") [stubSec ".stub", roSec, tdTls] [tobj "td"]) == [false, false, false] &&
  tlsVerdicts (tprog (desc "td") [stubSec ".tdata.stub", roSec, tdTls] [tobj "td"]) == [false, false, true]
#guard [".stub", ".tls", ".tdatax", ".tbss_x", "my tls"].all fun n =>
  tlsErrs (tgt .pic) (tprog (desc "td") [tdTls n] [tobj "td"]) == [tlsNameErr 3 n] &&
  tlsErrs (tgt .nonPic) (tprog (le "td") [tdTls n] [tobj "td"]) == [tlsNameErr 3 n]
#guard tlsVerdicts (tprog (le "td") [tdTls ".tdata.x"] [tobj "td"]) == [true, true, false]
-- The converse (Codex's round 8): no section, TLS or not, is named `.tcommon`, which GNU ld's
-- default scripts fold into the output `.tbss` (2.42 and 2.46, all three modes). Codex's repro:
-- an ordinary 8-byte object in a writable `NOBITS` `.tcommon` beside a nonempty `.tbss`, which
-- GNU ld 2.46 puts outside every `PT_LOAD` under `-no-pie` (reading it faulted under QEMU).
-- Refused at the section, under every code model, with the exact message; a `PROGBITS` or TLS
-- `.tcommon` (unlabeled) too, by this rule alone. As `.bss.tc`, accepted.
def tcErr (k : Nat) : String := s!"sections[{k}]: a section named .tcommon: GNU ld's default scripts fold it into the TLS .tbss whatever its flags, so its objects get TLS addresses (an ordinary one may be outside every loaded segment); use another name (.bss.* for zero-initialised data, .tbss.* for TLS)"
def tbss8 : AArch64Asm.Section := { name := .tbss, items := [.zero 8] }
def tcSec (n : String) (f : SectionFlags) : AArch64Asm.Section :=
  { name := .custom n f, items := [Item.label "tco", .zero 8] }
def tcSym : Symbol := { name := "tco", type := .object, definition := some (.atLabel (.bytes 8)) }
#guard tlsVerdicts (prog [] [tbss8, tcSec ".tcommon" { write := true, nobits := true }] [tcSym]) ==
    [false, false, false] &&
  errText (prog [] [tbss8, tcSec ".tcommon" { write := true, nobits := true }] [tcSym]) (tgt .nonPic) ==
    [tcErr 3]
#guard [({ write := true } : SectionFlags), { write := true, tls := true, nobits := true }].all fun f =>
  errText (prog [] [tbss8, { name := .custom ".tcommon" f, items := [.zero 8] }]) (tgt .pie) == [tcErr 3]
#guard verdicts (prog [] [tbss8, tcSec ".bss.tc" { write := true, nobits := true }] [tcSym]) ==
  [true, true, true]
-- The exact name only (Codex's round 9): a non-TLS `.tcommon.user` is an ordinary orphan, and
-- the scripts' `*(.tcommon)` does not match it. Accepted under every code model.
#guard verdicts (prog [] [tbss8, tcSec ".tcommon.user" { write := true, nobits := true }] [tcSym]) ==
  [true, true, true]
-- `_TLS_MODULE_BASE_` is GNU ld's (Codex's round 3): it replaces a weak definition with its own,
-- at the TLS segment's start, and a strong one is a multiple definition (black box, 2.45.1 and
-- 2.46). A global or weak definition is refused at the symbol; a local one is accepted.
def tmbSec : AArch64Asm.Section :=
  { name := .custom ".tdata.b" { write := true, tls := true }, items := [Item.label "_TLS_MODULE_BASE_", Item.int 8 5] }
def tmbErr (k : Nat) : String := s!"symbols[{k}]: a global or weak definition of _TLS_MODULE_BASE_, which GNU ld defines itself at the TLS segment's start (it replaces a weak definition, and a strong one is a multiple definition): use another name"
#guard [Binding.global, .weak].all fun b =>
  tlsErrs (tgt .nonPic) (tprog [] [tmbSec] [tobj "_TLS_MODULE_BASE_" b]) ==
    [tmbErr ((tprog [] [tmbSec]).symbols.length)]
#guard verdicts (tprog [] [tmbSec] [tobj "_TLS_MODULE_BASE_" .local]) == [true, true, true] &&
  tlsVerdicts (tprog (le "_TLS_MODULE_BASE_") [tmbSec] [tobj "_TLS_MODULE_BASE_" .local]) ==
    [true, true, false]
-- The names GNU ld's default executable scripts assign unconditionally (Codex's round 7): with
-- the local-exec `tv` renamed `_end`, the linked access reads `TP + 0x18`, the script's `_end`,
-- not the object (black box, 2.42 and 2.46). Refused at the symbol, global or weak, TLS or not,
-- under every code model (a `pic` object may be linked into an executable); local, accepted.
def endSec (n : String) : AArch64Asm.Section :=
  { name := .custom ".tdata.e" { write := true, tls := true }, items := [Item.label n, Item.int 8 5] }
def endErr (k : Nat) : String := s!"symbols[{k}]: a global or weak definition of _end, which GNU ld defines itself in its default executable linker scripts, unconditionally (the assignment replaces a definition, weak or strong): use another name"
-- Its references are refused too (Codex's round 9, `linkerTlsIssue`): they bind to ld's `_end`.
def endRefErrs : List String :=
  ["add x0, x1, :tprel_hi12:_end, lsl #12", "add x0, x0, :tprel_lo12_nc:_end"].zipIdx.map fun (t, k) =>
    s!"sections[0].items[{k + 4}]: {t}: a TLS reference to \"_end\", which GNU ld defines itself in its default executable linker scripts, unconditionally (the assignment replaces a definition, weak or strong): the reference binds to ld's definition, not to this one; use another name"
#guard [Binding.global, .weak].all fun b =>
  tlsVerdicts (tprog (le "_end") [endSec "_end"] [tobj "_end" b]) == [false, false, false] &&
  tlsErrs (tgt .nonPic) (tprog (le "_end") [endSec "_end"] [tobj "_end" b]) ==
    endRefErrs ++ [endErr ((tprog [] []).symbols.length)] &&
  tlsErrs (tgt .nonPic) (tprog [] [endSec "_end"] [tobj "_end" b]) ==
    [endErr ((tprog [] []).symbols.length)]
#guard tlsVerdicts (tprog (le "_end") [endSec "_end"] [tobj "_end" .local]) == [true, true, false]
-- TLS imports of names GNU ld may define itself (Codex's rounds 9 to 11): the implementation's
-- reserved namespace (`__…`, or `_` and an uppercase letter) and the names of both tables
-- (`_end` and `end` are outside the namespace).
-- An imported hidden TLS `name`, which no input defines, binds to ld's non-TLS address. Black
-- box: local-exec to `_end` beside another input's TLS `_end` reads `TP + 0x20`, the script's
-- (2.46); to `end` beside 8 bytes of `.tdata`, `TP + 0x18`, past the block (2.42 and 2.46);
-- initial-exec to `__ehdr_start`, or `__start_foo`/`__stop_foo` beside a section `foo`, links
-- and reads outside the block (2.42 and 2.46). Refused at each TLS item, with the exact message.
def endImp (n : String := "_end") : Symbol := { name := n, visibility := .hidden, type := .tlsObject }
def impErr (n : String) : String :=
  s!"a TLS reference to the import {repr n}, a name GNU ld may define itself as a non-TLS address when no input defines it (a name starting with __, or one ld defines itself or its default scripts assign or PROVIDE): the reference then binds to that address, not to a TLS object; define it in this unit or use another name"
def leImpErrs (n : String) : List String :=
  [s!"add x0, x1, :tprel_hi12:{n}, lsl #12", s!"add x0, x0, :tprel_lo12_nc:{n}"].zipIdx.map fun (t, k) =>
    s!"sections[0].items[{k + 4}]: {t}: {impErr n}"
def ieImpErrs (n : String) : List String :=
  [s!"adrp x2, :gottprel:{n}", s!"ldr x2, [x2, :gottprel_lo12:{n}]"].zipIdx.map fun (t, k) =>
    s!"sections[0].items[{k + 3}]: {t}: {impErr n}"
#guard ["_end", "end"].all fun n =>
  tlsVerdicts (tprog (le n) [] [endImp n]) == [false, false, false] &&
  tlsErrs (tgt .nonPic) (tprog (le n) [] [endImp n]) == leImpErrs n &&
  tlsErrs (tgt .pie) (tprog (le n) [] [endImp n]) == leImpErrs n
-- Codex's round 11 repros: initial-exec to `__ehdr_start`, and to `__start_foo` and `__stop_foo`
-- with a section `foo` in the unit.
def fooSec : AArch64Asm.Section := { name := .custom "foo" { write := true }, items := [Item.int 8 7] }
#guard ["__ehdr_start", "__start_foo", "__stop_foo"].all fun n =>
  tlsVerdicts (tprog (ie n) [fooSec] [endImp n]) == [false, false, false] &&
  tlsErrs (tgt .nonPic) (tprog (ie n) [fooSec] [endImp n]) == ieImpErrs n &&
  !ok (tgt .pic) (tprog (desc n) [fooSec] [endImp n])
-- Every name of both tables, and the names ld synthesises, imported: the same refusal (so
-- `_TLS_MODULE_BASE_` too), and under the descriptor with `pic`.
#guard (Interface.linkerNames.map (·.1) ++ Interface.providedNames ++
    ["_GLOBAL_OFFSET_TABLE_", "__GNU_EH_FRAME_HDR", "__ehdr_start"]).all fun n =>
  n == "_GLOBAL_OFFSET_TABLE_" || ((Interface.reservedNamespace n || Interface.providedNames.contains n ||
    (Interface.linkerNames.lookup n).isSome) &&
    tlsErrs (tgt .nonPic) (tprog (ie n) [] [endImp n]) == ieImpErrs n &&
    !ok (tgt .pic) (tprog (desc n) [] [endImp n]))
-- The namespace exactly: names starting with `__` (Codex's round 14 dropped `_` and an uppercase
-- letter: no such name but the tables' and the core's links silently, black box).
#guard ["__x", "__Zfoo", "__"].all Interface.reservedNamespace &&
  !["_X", "_x", "x__", "_", "te", "_1", "_Zfoo", "_ZN3app7counterE",
    "_RNvCs24DO2BXvqql_3app7COUNTER", "_PROCEDURE_LINKAGE_TABLE_"].any Interface.reservedNamespace
-- An Itanium C++ mangled name is an ordinary TLS import (Codex's round 13; black box, 2.42 and
-- 2.46: initial-exec to an imported `_ZN3app7counterE` binds to another input's TLS definition):
-- accepted as `te` is, by initial-exec under `nonPic` and `pie` and by the descriptor under `pic`.
-- The names GNU ld gives a raw binary input (Codex's round 15, `Interface.binaryInputName`):
-- `_binary_`, the file's name with every character but an ASCII letter or digit made `_`, then
-- `_start`, `_end` or `_size`. Black box, 2.42 and 2.46: a hidden initial-exec import of
-- `_binary_foo_start` beside a 4-byte `.tdata` and a raw `foo` (`-b binary foo`) links to
-- `TP + 20`, outside the block; a weak definition is replaced, a strong one a multiple
-- definition. Imported: refused as the table names are, initial-exec and descriptor.
#guard ["_binary_foo_start", "_binary_foo_end", "_binary_foo_size", "_binary_a_b_c_start",
    "_binary___start", "_binary_x1_size"].all Interface.binaryInputName &&
  !["_binary__start", "_binary_foo", "_binary_foo_startx", "_binaryfoo_start", "_binary_f.o_start",
    "_binary_foo_end_", "binary_foo_start", "_Binary_foo_start", "_binary_fö_start"].any Interface.binaryInputName
#guard ["_binary_foo_start", "_binary_foo_end", "_binary_foo_size"].all fun n =>
  !Interface.reservedNamespace n &&
  tlsErrs (tgt .nonPic) (tprog (ie n) [] [endImp n]) == ieImpErrs n &&
  tlsVerdicts (tprog (ie n) [] [endImp n]) == [false, false, false] &&
  !ok (tgt .pic) (tprog (desc n) [] [endImp n])
-- So are a Rust v0 mangled name (Codex's round 14; black box, 2.42 and 2.46: it binds to another
-- input's TLS definition, or keeps its `TPREL64` against a shared library's) and
-- `_PROCEDURE_LINKAGE_TABLE_`, which AArch64's `ld` does not define (an undefined reference, even
-- with a PLT).
#guard ["_ZN3app7counterE", "_RNvCs24DO2BXvqql_3app7COUNTER", "_PROCEDURE_LINKAGE_TABLE_"].all fun n =>
  tlsVerdicts (tprog (ie n) [] [endImp n]) == [true, true, false] &&
  ok (tgt .pic) (tprog (desc n) [] [endImp n])
-- A definition in this unit takes precedence (over `PROVIDE` and ld's synthesised names alike;
-- black box: `end` defined here at offset 8 is `TP + 0x18`, the object): a global, weak or local
-- TLS `end`, `__ehdr_start` or `__start_foo` defined here, with the same access, is accepted.
#guard ["end", "__ehdr_start", "__start_foo"].all fun n => [Binding.global, .weak, .local].all fun b =>
  tlsVerdicts (tprog (le n) [endSec n, fooSec] [tobj n b]) == [true, true, false]
#guard Interface.providedNames.all fun n => (Interface.linkerNames.lookup n).isNone
-- Imports outside the namespace and the `PROVIDE` names are accepted: `te`, `thx`, `_lower`.
#guard tlsVerdicts (tprog (le "thx")) == [true, true, false] &&
  tlsVerdicts (tprog (ie "_lower") [] [endImp "_lower"]) == [true, true, false]
#guard tlsVerdicts (tprog (ie "te")) == [true, true, false] && ok (tgt .pic) (tprog (desc "te")) &&
  verdicts (prog (got "_end") [] [{ name := "_end" }]) == [true, true, true]
-- Every name of the table, as a plain data object: refused global or weak, at the symbol only;
-- local, accepted. The scripts' `PROVIDE` names yield to a definition (black box, 2.42 and
-- 2.46), and are accepted.
def lnSec (n : String) : AArch64Asm.Section :=
  { name := .custom ".data.ln" { write := true }, items := [Item.label n, Item.int 8 2] }
def lnSym (n : String) (b : Binding) : Symbol :=
  { name := n, binding := b, type := .object, definition := some (.atLabel (.bytes 8)) }
#guard Interface.linkerNames.map (·.1) == ["_TLS_MODULE_BASE_", "_DYNAMIC", "__GNU_EH_FRAME_HDR",
  "_edata", "__bss_start", "__bss_start__", "_bss_end__", "__bss_end__", "__end__", "_end"]
#guard Interface.linkerNames.all fun (n, why) => [Binding.global, .weak].all (fun b =>
    errText (prog [] [lnSec n] [lnSym n b]) (tgt .pie) ==
      [s!"symbols[{(prog [] []).symbols.length}]: a global or weak definition of {n}, which GNU ld defines itself {why}: use another name"] &&
    verdicts (prog [] [lnSec n] [lnSym n b]) == [false, false, false]) &&
  verdicts (prog [] [lnSec n] [lnSym n .local]) == [true, true, true]
#guard ["end", "edata", "etext", "__data_start", "__executable_start", "__tdata_start"].all fun n =>
  verdicts (prog [] [lnSec n] [lnSym n .global]) == [true, true, true]
-- A definition of a binary-input name (Codex's round 15): global or weak, refused at the symbol
-- with the exact message, under every code model; local, accepted. A weak TLS one with an
-- initial-exec access is refused at the reference too.
def binWhy : String := "for a raw binary input (-b binary), as _binary_ and the file's name then _start, _end or _size (it replaces a weak definition, and a strong one is a multiple definition)"
#guard ["_binary_foo_start", "_binary_foo_size"].all fun n => [Binding.global, .weak].all (fun b =>
    errText (prog [] [lnSec n] [lnSym n b]) (tgt .pie) ==
      [s!"symbols[{(prog [] []).symbols.length}]: a global or weak definition of {n}, which GNU ld defines itself {binWhy}: use another name"] &&
    verdicts (prog [] [lnSec n] [lnSym n b]) == [false, false, false]) &&
  verdicts (prog [] [lnSec n] [lnSym n .local]) == [true, true, true]
#guard tlsVerdicts (tprog (ie "_binary_foo_start") [endSec "_binary_foo_start"] [tobj "_binary_foo_start" .weak]) ==
    [false, false, false] &&
  (tlsErrs (tgt .nonPic) (tprog (ie "_binary_foo_start") [endSec "_binary_foo_start"]
    [tobj "_binary_foo_start" .weak])).any (·.contains s!"a TLS reference to \"_binary_foo_start\", which GNU ld defines itself {binWhy}") &&
  tlsVerdicts (tprog (ie "_binary_foo_start") [endSec "_binary_foo_start"] [tobj "_binary_foo_start" .local]) ==
    [true, true, false]
-- Codex's round 12: the names ld synthesises outside `PROVIDE` but not in the table keep the
-- program's definition, weak or strong (black box, 2.42 and 2.46, every mode, with and without
-- `--eh-frame-hdr`), and are accepted: `_PROCEDURE_LINKAGE_TABLE_`, `__ehdr_start`, and
-- `__start_X`/`__stop_X` (with a section `foo`).
#guard ["_PROCEDURE_LINKAGE_TABLE_", "__ehdr_start", "__start_foo", "__stop_foo"].all fun n =>
  [Binding.global, .weak, .local].all fun b =>
    verdicts (prog [] [lnSec n, fooSec] [lnSym n b]) == [true, true, true]
-- A weak TLS `__GNU_EH_FRAME_HDR` with an initial-exec access: refused at the symbol and at
-- the reference (ld's `.eh_frame_hdr` replaces it); local, accepted.
#guard tlsVerdicts (tprog (ie "__GNU_EH_FRAME_HDR") [endSec "__GNU_EH_FRAME_HDR"]
    [tobj "__GNU_EH_FRAME_HDR" .weak]) == [false, false, false] &&
  (tlsErrs (tgt .nonPic) (tprog (ie "__GNU_EH_FRAME_HDR") [endSec "__GNU_EH_FRAME_HDR"]
    [tobj "__GNU_EH_FRAME_HDR" .weak])).any (·.contains "a TLS reference to \"__GNU_EH_FRAME_HDR\", which GNU ld defines itself at .eh_frame_hdr") &&
  tlsVerdicts (tprog (ie "__GNU_EH_FRAME_HDR") [endSec "__GNU_EH_FRAME_HDR"]
    [tobj "__GNU_EH_FRAME_HDR" .local]) == [true, true, false]
-- A branch with an addend to a weak definition (Codex's review): another object's strong `wle`
-- may replace it, so `b wle+4` could skip the `mrs` of that one's sequence. Refused for the
-- addend; `b wle` is accepted; a strong `wle` keeps the entry check (`b wle+4` enters this
-- sequence).
def wleSym (b : Binding) : Symbol :=
  { name := "wle", binding := b, type := .function, definition := some (.atLabel (.untilLabel ".Lwle_end")) }
def wleProg (b : Binding) (a : Int64) : AArch64Asm.Program :=
  tprog ([ins (.B (if a == 0 then L "wle" else A64ProgramTests.plus "wle" a)), Item.label "wle"] ++
    le "tv" ++ [ret, Item.label ".Lwle_end"]) [] [wleSym b]
#guard tlsErrs (tgt .nonPic) (wleProg .weak 4) ==
  ["sections[0].items[3]: b (wle + 4): a branch to \"wle\"+4, a weak definition, with a nonzero addend (another object's strong definition may replace it, and the branch would land at that offset into the replacement): branch to a local label instead",
   "sections[0].items[3]: b (wle + 4): goes inside a TLS access sequence, past its first instruction (GNU ld rewrites the sequence as a whole, and its first instruction sets the registers the rest read): branch to its start"]
-- The weak rule alone: `b wle+4` where `wle` starts no sequence.
#guard (tlsErrs (tgt .nonPic) (tprog [ins (.B (A64ProgramTests.plus "wle" 4)), Item.label "wle", ret, ret,
    Item.label ".Lwle_end"] [] [wleSym .weak])).map (fun e => (e.splitOn "a weak definition").length) == [2]
#guard tlsVerdicts (wleProg .weak 0) == [true, true, false]
#guard (tlsErrs (tgt .nonPic) (wleProg .global 4)).map (·.splitOn "goes inside a TLS access sequence" |>.length) == [2]
-- Initial-exec and the descriptor for one name in one unit (Codex's review): under `pic` with
-- `iePic`, GNU ld -shared relaxes the descriptor to initial-exec (black box, 2.45.1 and 2.46, even
-- with --no-relax), so the descriptor's items are refused; for two names, or either alone, accepted.
#guard tlsErrs (tgtIe .pic) (tprog (ie "tv" ++ desc "tv")) ==
  ["adrp x0, :tlsdesc:tv", "ldr x1, [x0, :tlsdesc_lo12:tv]", "add x0, x0, :tlsdesc_lo12:tv",
    ".tlsdesccall tv; blr x1"].zipIdx.map fun (t, k) =>
    s!"sections[0].items[{k + 7}]: {t}: a TLS descriptor sequence for \"tv\", which this unit also reaches by initial-exec: GNU ld -shared then relaxes the descriptor to initial-exec (even with --no-relax), so the linked words are not the sequence's; use one model for \"tv\""
#guard ok (tgtIe .pic) (tprog (ie "tv" ++ desc "tl")) && ok (tgtIe .pic) (tprog (desc "tv")) &&
  ok (tgtIe .pic) (tprog (ie "tv"))

/-! ### The local-exec note -/

-- One line per local-exec reference, at its `:tprel_hi12:` item, with the lower bound
-- `16 + offset + A`: `tv` at 0 and `tl` at 8 of `.tdata`; nothing for the other sequences.
#guard (Interface.tprelRefs (tprog (le "tv" ++ ie "tv" ++ desc "tv" ++ le "tl"))).map
    (fun r => (r.pos.describe, r.sym, r.bound)) ==
  [("sections[0].items[4]", "tv", some 16), ("sections[0].items[17]", "tl", some 24)]
#guard Interface.tprelNote (tprog (ie "tv" ++ desc "tv")) == []
#guard Interface.tprelNote (tprog (le "tv")) ==
  ["note: 1 local-exec TLS reference(s), not checked for range: TPREL(S + A) must be in [0, 2^24), which depends on the whole link (GNU ld refuses an offset out of range); the lower bounds the unit shows, max(16, the section's alignment) + the symbol's offset in its section + A, are exact only when its section starts the TLS segment:",
   "note:   sections[0].items[4]: \"tv\": at least 16"]
-- No bound for a weak definition, even at offset 0 (a strong one elsewhere may replace it, at any
-- offset), nor for a name not defined here.
#guard (Interface.tprelNote (tprog (le "twd" ++ le "thx"))).drop 1 ==
  ["note:   sections[0].items[4]: \"twd\": no bound (a weak definition: a strong one elsewhere may replace it)",
   "note:   sections[0].items[7]: \"thx\": no bound (not defined here)"]
def weakFirst : AArch64Asm.Section :=
  { name := .tbss, items := [Item.label "tz", .zero 8] }
#guard (Interface.tprelRefs (tprog (le "tz") [weakFirst] [tobj "tz" (b := .weak)])).map (·.bound) == [none]
-- Flagged at `2 ^ 24` and above: a symbol 16 MiB into its own section reaches it; one after a
-- 16 MiB TLS section of its own is not flagged, as the unit does not order the sections (its
-- bound is only 16 + its offset in its section).
def padThen (n : String) : AArch64Asm.Section :=
  { name := .tbss, items := [.zero (2 ^ 24), Item.label n, .zero 8] }
def padSec : AArch64Asm.Section := { name := .custom ".tbss.pad" SectionName.tbss.flags, items := [.zero (2 ^ 24)] }
def ownSec (n : String) : AArch64Asm.Section := { name := .tbss, items := [Item.label n, .zero 8] }
#guard (Interface.tprelNote (tprog (le "tb") [padThen "tb"] [tobj "tb"])).drop 1 ==
  ["note:   sections[0].items[4]: \"tb\": at least 16777232, out of range if linked as written"]
#guard (Interface.tprelNote (tprog (le "tb") [padSec, ownSec "tb"] [tobj "tb"])).drop 1 ==
  ["note:   sections[0].items[4]: \"tb\": at least 16"]
#guard (Interface.tprelNote (tprog (le "tb") [padThen "tb"] [tobj "tb" (b := .weak)])).drop 1 ==
  ["note:   sections[0].items[4]: \"tb\": no bound (a weak definition: a strong one elsewhere may replace it)"]
-- The note does not refuse (Codex's round 5): `check` itself accepts each of these programs,
-- the flagged one included, under the code models that allow local-exec.
#guard [tprog (le "tb") [padThen "tb"] [tobj "tb"], tprog (le "tb") [padSec, ownSec "tb"] [tobj "tb"],
    tprog (le "tb") [padThen "tb"] [tobj "tb" (b := .weak)]].all fun p =>
  [CodeModel.nonPic, .pie].all fun cm => (check (tgt cm) p) matches .ok _
-- The threshold exactly (Codex's round 10): the bound `2^24 - 1` (offset `2^24 - 17`) is not
-- flagged, `2^24` (offset `2^24 - 16`) is; `check` accepts both.
def atSec (off : Nat) : AArch64Asm.Section :=
  { name := .tbss, items := [.zero off, Item.label "tb", .zero 8] }
#guard (Interface.tprelNote (tprog (le "tb") [atSec (2 ^ 24 - 17)] [tobj "tb"])).drop 1 ==
    ["note:   sections[0].items[4]: \"tb\": at least 16777215"] &&
  (Interface.tprelNote (tprog (le "tb") [atSec (2 ^ 24 - 16)] [tobj "tb"])).drop 1 ==
    ["note:   sections[0].items[4]: \"tb\": at least 16777216, out of range if linked as written"]
#guard [2 ^ 24 - 17, 2 ^ 24 - 16].all fun off => [CodeModel.nonPic, .pie].all fun cm =>
  (check (tgt cm) (tprog (le "tb") [atSec off] [tobj "tb"])) matches .ok _
-- Only the conservative bound `16 + A` for a definition in a mergeable TLS section (Codex's
-- round 4): `ld` may merge its entries (black box: two equal 8-byte entries of a `SHF_MERGE`
-- `.tdata.m`, the second's `TPREL` 16, not 24), but the TLS block still starts 16 bytes past
-- the thread pointer. Its clean twin, the same section without `merge`, has the bound 24.
def tmSec (merge : Bool) : AArch64Asm.Section :=
  { name := .custom ".tdata.m" { write := true, tls := true, merge, entsize := if merge then 8 else 0 },
    items := [Item.label "tm0", Item.int 8 1, Item.label "tm", Item.int 8 1] }
#guard (Interface.tprelNote (tprog (le "tm") [tmSec true] [tobj "tm0", tobj "tm"])).drop 1 ==
  ["note:   sections[0].items[4]: \"tm\": at least 16"]
#guard (Interface.tprelRefs (tprog (le "tm") [tmSec false] [tobj "tm0", tobj "tm"])).map (·.bound) == [some 24]
-- The backend's notes are the note's lines (the driver prefixes the input's name).
#guard AArch64Asm.notes (tprog (le "tv")) == Interface.tprelNote (tprog (le "tv"))

/-! ## The emitted relocations -/

-- `Ref.kind?` is the encoder's fixup, for every accepted form and the GOT forms.
#guard (formPairs ++ gotPairs).all fun (i, _) =>
  match Encode.encode i with
  | .ok frag => frag.fixups.map (fun f => (f.kind, f.symbol, f.addend)) ==
      (instrRefList i).filterMap fun r => r.kind?.map (·, r.sym, r.addend)
  | .error _ => false
-- The comparison covers every scaled `:lo12:` kind, the halfword one included.
#guard [Encode.RelocKind.ldst8AbsLo12Nc, .ldst16AbsLo12Nc, .ldst32AbsLo12Nc, .ldst64AbsLo12Nc,
    .addAbsLo12Nc].all fun k => (formPairs ++ gotPairs).any fun (i, _) =>
  (instrRefList i).any (·.kind? == some k)
-- And the data words' relocations.
#guard (wordFixup 8 (L "g")).map (·.kind) == some .abs64 &&
  (wordFixup 4 (L "g")).map (·.kind) == some .abs32 &&
  (wordFixup 8 (rel (L "g"))).map (·.kind) == some .prel64 &&
  (wordFixup 4 (rel (A64ProgramTests.plus "g" 4))).map (fun f => (f.kind, f.addend)) ==
    some (.prel32, 4) &&
  (wordFixup 4 (.sub (L "g") (L "h"))).isNone

-- `kindOk`: a remote name only through the GOT, a branch or `ABS64`; `ABS32` only `nonPic`; the
-- opt-in `iePic` changes none of them.
#guard [Encode.RelocKind.adrGotPage, .ld64GotLo12Nc, .abs64, .call26, .jump26].all fun k =>
  [false, true].all fun ie => CodeModel.kindOk .pic ie true k
#guard [Encode.RelocKind.adrPrelPgHi21, .addAbsLo12Nc, .ldst64AbsLo12Nc, .abs32, .prel32, .prel64,
    .condbr19, .tstbr14, .adrPrelLo21].all fun k =>
  [false, true].all fun ie => !CodeModel.kindOk .nonPic ie true k
#guard [false, true].all fun ie => CodeModel.kindOk .nonPic ie false .abs32 &&
  !CodeModel.kindOk .pie ie false .abs32 && CodeModel.kindOk .pie ie false .prel32

-- The TLS kinds (milestone 20, step 20.8), by code model, opt-in and remoteness. The expected
-- rows are written out, one per kind, over the twelve inputs in the order of `tlsInputs`: the
-- local-exec kinds only in an executable and for a name that is not remote; the initial-exec
-- kinds in an executable, and under `pic` with `iePic`; the descriptor kinds (the marker
-- included) only under `pic`.
def tlsInputs : List (CodeModel × Bool × Bool) :=
  [(.nonPic, false, false), (.nonPic, false, true), (.nonPic, true, false), (.nonPic, true, true),
   (.pie, false, false), (.pie, false, true), (.pie, true, false), (.pie, true, true),
   (.pic, false, false), (.pic, false, true), (.pic, true, false), (.pic, true, true)]

def tlsKindRows : List (Encode.RelocKind × List Bool) :=
  let le := [true, false, true, false, true, false, true, false, false, false, false, false]
  let ie := [true, true, true, true, true, true, true, true, false, false, true, true]
  let desc := [false, false, false, false, false, false, false, false, true, true, true, true]
  [(.tlsleAddTprelHi12, le), (.tlsleAddTprelLo12Nc, le),
   (.tlsieAdrGottprelPage21, ie), (.tlsieLd64GottprelLo12Nc, ie),
   (.tlsdescAdrPage21, desc), (.tlsdescLd64Lo12, desc), (.tlsdescAddLo12, desc),
   (.tlsdescCall, desc)]

-- Twelve distinct inputs, and one row per TLS kind, each kind once, each row of twelve.
#guard tlsInputs.length == 12 && tlsInputs.eraseDups.length == 12
#guard tlsKindRows.length == 8 && (tlsKindRows.map (·.1)).eraseDups.length == 8 &&
  tlsKindRows.all (·.2.length == 12) &&
  (tlsKindRows.map (·.1)).all (·.targetClass.tls)
#guard tlsKindRows.all fun (k, row) =>
  (tlsInputs.map fun (c, ie, r) => CodeModel.kindOk c ie r k) == row

-- The link checker reports an emitted relocation the code model does not allow; `check` leaves
-- it out where an earlier check reports the item (a `cbz` to a name defined elsewhere: its
-- branch-target error gives the reason).
def cbzExt : AArch64Asm.Program := prog [ins (.CBZ (w := .W64) .X0 (L "en"))]
#guard (Interface.checkLink {} cbzExt (Interface.names cbzExt) (Layout.finalLayout cbzExt)).map
  (fun e => e.isRelocKind) == [true]
#guard (checkErrors {} cbzExt).toList.map (fun e => e.isRelocKind) == [false]
-- An instruction with a symbolic operand the encoder refuses is reported by the link checker,
-- and by `check` only through the instruction or form checks.
def unenc : AArch64Asm.Program := prog [ins (.TBZ (w := .W64) .X0 64 (L ".Lf_end"))]
#guard (Interface.checkLink {} unenc (Interface.names unenc) (Layout.finalLayout unenc)).any
  (·.isUnencoded)
#guard !(checkErrors {} unenc).any (·.isUnencoded) && !(checkErrors {} unenc).isEmpty
-- A symbolic operand outside the relocated forms (a literal load, `ldr x0, .Ld`) too.
def litLd : AArch64Asm.Program :=
  prog [ins (.LDR (w := .W64) .X0 (.lit (.addr { label := ".Ld" })))]
#guard (Encode.encode ⟨.W64, .LDR .X0 (.lit (.addr { label := ".Ld" }))⟩
  matches .error _)
#guard (litLd.relocErrors .nonPic false false false).map (·.2) == [.unencoded ".Ld"]
#guard !(checkErrors {} litLd).isEmpty

-- A data word naming a symbol outside the modelled shapes (`.2byte g`, for which GNU `as` emits
-- `R_AARCH64_ABS16`) is reported by the standalone link checker too; `check` refuses it
-- structurally.
def word2 : AArch64Asm.Program := prog [] [{ name := .data, items := [wordAt 2 (L "g")] }]
#guard (word2.relocErrors .pic false false false).map (·.2) == [.unencoded "g"]
#guard (Interface.checkLink (tgt .pic) word2 (Interface.names word2)
  (Layout.finalLayout word2)).any (·.isUnencoded)
#guard !(checkErrors (tgt .pic) word2).isEmpty && !(checkErrors (tgt .pic) word2).any (·.isUnencoded)
-- So is every word outside the modelled shapes, whatever it names: `.4byte .` names no label (GNU
-- `as` emits `R_AARCH64_ABS32` against the section symbol).
def wordDot : AArch64Asm.Program :=
  prog [] [{ name := .data, items := [wordAt 4 .before_current_instruction] }]
#guard (wordDot.relocErrors .pic false false false).map (·.2) == [.unencoded ""]
#guard !(checkErrors (tgt .pic) wordDot).isEmpty
-- A difference of labels, which `as` folds, is not.
#guard ((prog [] [{ name := .data, items := [wordAt 2 (.sub (L "h") (L "g"))] }]).relocErrors
  .pic false false false).isEmpty

-- `checkLink` is stage 7 and assumes stages 1 to 6 passed: what only the structural checker
-- refuses, `check` refuses. A label difference across sections (`as` emits `R_AARCH64_PREL16`):
def crossDiff : AArch64Asm.Program :=
  prog [] [{ name := .data, items := [Item.label ".Lb", wordAt 2 (.sub (L ".Lt") (L ".Lb"))] },
    { name := .rodata, items := [Item.label ".Lt", Item.int 8 0] }]
#guard [CodeModel.nonPic, .pie, .pic].all fun cm => !(checkErrors (tgt cm) crossDiff).isEmpty
-- An `adrp` to a name neither defined nor declared:
#guard [CodeModel.nonPic, .pie, .pic].all fun cm =>
  !(checkErrors (tgt cm true true) (prog (adrpAdd "undeclared"))).isEmpty
-- A branch to an undefined weak symbol written `wk + (1 - 1)`, which the encoder reduces to
-- `wk` (a `CALL26` against it):
def weakSum : AArch64Asm.Program :=
  prog [ins (.BL (.add (L "wk") (.sub (.int64 1) (.int64 1))))]
#guard (match Encode.encode ⟨.W64, .BL (.add (L "wk") (.sub (.int64 1) (.int64 1)))⟩ with
  | .ok frag => frag.fixups.map (·.symbol) == ["wk"] | .error _ => false)
#guard [CodeModel.nonPic, .pie, .pic].all fun cm => !(checkErrors (tgt cm true true) weakSum).isEmpty

-- The emitted-relocation check uses the code-model checker's forcing evidence: a reference
-- from a non-allocated section forces no canonical PLT entry, so a `PREL32` there to an extern
-- function relies on none, opted in or not; with a forcing reference elsewhere, it does.
#guard ((prog [] [word nl 4 true "ef"]).relocErrors .nonPic false false true).map (·.2) ==
  [.kind "ef" "R_AARCH64_PREL32"]
#guard ((prog [] [word nl 4 true "ef", word .data 8 false "ef"]).relocErrors .nonPic false false true).isEmpty
#guard verdicts (prog [] [word nl 4 true "ef"]) (plt := true) == [false, false, false]

-- A checked program passes the link checker (`CheckedProgram.checkLink`), so its relocations
-- are allowed.
#guard match check (tgt .nonPic (copy := true) (plt := true))
    (prog (adrpAdd "eo" ++ adrpAdd "ef" ++ got "wk" ++ call "ef")) with
  | .ok c => (c.program.relocErrors .nonPic false true true).isEmpty
  | .error _ => false

/-! ## The modelled relocations of data words, against GNU `as` -/

/-- A number in lowercase hexadecimal, without a prefix. -/
def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- The relocations GNU `as` writes for the data words of `p`, as the model has them
(`itemFixups`), at the final layout, one line each, as `tests/aarch64/cli.sh` prints `readelf
-r`'s: `SECTION OFFSET TYPE SYMBOL+ADDEND` (hexadecimal; `-` for a negative addend). A fixup `as`
resolves itself (`fixupResolvedByAs`, as under `nonPic`) has none; one to a local label is
against the label's section symbol, at the label's offset plus the addend, except, with
`keepFn`, a label of a local `function` symbol (`.type f, @function`), which keeps its symbol.
Black box: GNU `as` 2.46 keeps a local `STT_FUNC` symbol in a word's relocation (and an
`adrp`'s); 2.42 and 2.45.1 fold it to the section symbol like any other local label. -/
def wordRelocLines (p : AArch64Asm.Program) (keepFn : Bool) : List String :=
  let q := Layout.relax p
  let L := Layout.layout q (fun _ => false)
  let ex := Layout.exported q
  let fn (l : Kraken.Label) : Bool :=
    keepFn && q.symbols.any fun y => y.name == l && y.type == .function
  q.sections.zipIdx.flatMap fun (s, si) => s.items.zipIdx.flatMap fun (it, ii) =>
    match it with
    | .kraken (.word _ _) => (itemFixups it).filterMap fun f =>
      if fixupResolvedByAs f false (q.relocInfo .nonPic false false s.name.name f.symbol) then none
      else
        let (sym, a) : String × Int := match L.labels[f.symbol]? with
          | some (ls, o) =>
            if ex.contains f.symbol || fn f.symbol then (f.symbol, f.addend)
            else (ls, o + f.addend)
          | none => (f.symbol, f.addend)
        let add := if a < 0 then s!"-{hex a.natAbs}" else s!"+{hex a.toNat}"
        some s!"{s.name.name} {hex (L.offset (si, ii) + f.offset)} {f.kind.elfName} {sym}{add}"
    | _ => []

/-- The expected relocations of a case of `tests/json/aarch64/cases.json`: none if it has neither
`"a64fixups"` nor `"a64fixupsFolded"`; otherwise both lists (the folded one defaulting to the
first), and an error if `"a64fixupsFolded"` is there without `"a64fixups"` or either is not a
list of strings. -/
def fixupExpectations (c : Lean.Json) : Except String (Option (List String × List String)) :=
  match c.getObjVal? "a64fixups", c.getObjVal? "a64fixupsFolded" with
  | .error _, .error _ => .ok none
  | .error _, .ok _ => .error s!"a64fixupsFolded without a64fixups in {c.compress}"
  | .ok j, f => do
    let .ok want := Lean.fromJson? (α := List String) j
      | .error s!"a malformed a64fixups (not a list of strings) in {c.compress}"
    match f with
    | .error _ => return some (want, want)
    | .ok k => match Lean.fromJson? (α := List String) k with
      | .ok folded => return some (want, folded)
      | .error _ => .error s!"a malformed a64fixupsFolded (not a list of strings) in {c.compress}"

/-- `fixupExpectations` of a case given as JSON text. -/
def expectationsOf (t : String) : Except String (Option (List String × List String)) :=
  match Lean.Json.parse t with
  | .ok c => fixupExpectations c
  | .error e => .error e

-- Only a case with neither key is skipped; a folded list needs the base list, and both must be
-- lists of strings.
#guard (expectationsOf "{\"file\": \"f\"}" matches .ok none)
#guard (expectationsOf "{\"a64fixups\": [\"a\"]}" matches .ok (some (["a"], ["a"])))
#guard (expectationsOf "{\"a64fixups\": [\"a\"], \"a64fixupsFolded\": [\"b\"]}" matches
  .ok (some (["a"], ["b"])))
#guard (expectationsOf "{\"a64fixupsFolded\": [\"b\"]}" matches .error _)
#guard (expectationsOf "{\"a64fixup\": [\"a\"], \"a64fixupsFolded\": [\"b\"]}" matches .error _)
#guard (expectationsOf "{\"a64fixupsFolded\": 3}" matches .error _)
#guard (expectationsOf "{\"a64fixups\": 3}" matches .error _)
#guard (expectationsOf "{\"a64fixups\": [\"a\"], \"a64fixupsFolded\": \"b\"}" matches .error _)

/-- The fixtures of `tests/json/aarch64/cases.json` with `"a64fixups"`: their `wordRelocLines`
are that list, in order, for an `as` that keeps local function symbols, and `"a64fixupsFolded"`
(if given; otherwise the same list) for one that folds them. A case that `fixupExpectations`
refuses fails. -/
def wordFixupFailures : IO (List String) := do
  let dir : System.FilePath := "tests" / "json" / "aarch64"
  let .ok cases := Lean.Json.parse (← IO.FS.readFile (dir / "cases.json"))
    | return ["cases.json is not JSON"]
  let .ok cases := cases.getArr? | return ["cases.json is not an array"]
  let mut out := []
  for c in cases do
    let (want, folded) ← match fixupExpectations c with
      | .error e => out := out ++ [e]; continue
      | .ok none => continue
      | .ok (some x) => pure x
    let .ok file := c.getObjValAs? String "file"
      | out := out ++ [s!"bad case {c.compress}"]; continue
    let .ok j := Lean.Json.parse (← IO.FS.readFile (dir / file))
      | out := out ++ [s!"{file}: not JSON"]; continue
    match VerifiedAsm.Program.decodeJson aarch64 j with
    | .error e => out := out ++ [s!"{file}: {e}"]
    | .ok p =>
      for (keep, w) in [(true, want), (false, folded)] do
        let got := wordRelocLines p keep
        unless got == w do
          out := out ++ [s!"{file}: the modelled word relocations {got} (local function symbols \
            {if keep then "kept" else "folded"}), expected {w}"]
  return out

-- `ABS64` in a writable section that is not allocated: not a dynamic relocation
-- (`Check.dynRelocOk`), so to an indirect name it is refused under every code model, opted in
-- or not, unlike in `.data`; to a defined or hidden name it is resolved statically.
#guard ["eo", "ef", "en", "wk", "hw"].all fun n =>
  verdicts (prog [] [word nw 8 false n]) == [false, false, false] &&
  verdicts (prog [] [word nw 8 false n]) (copy := true) (plt := true) == [false, false, false] &&
  verdicts (prog [] [word .data 8 false n]) != [false, false, false]
#guard ["g", "wd"].all fun n => verdicts (prog [] [word nw 8 false n]) == [true, true, false]
-- Under `nonPic`, opted in, with another (allocated) reference forcing the copy or the canonical
-- PLT entry, the word relies on it and resolves at link time, as from a read-only section: it is
-- accepted. The word itself forces nothing (not allocated).
#guard verdicts (prog (adrpAdd "eo") [word nw 8 false "eo"]) (copy := true) == [true, false, false]
#guard verdicts (prog (adrpAdd "ef") [word nw 8 false "ef"]) (plt := true) == [true, false, false]
#guard verdicts (prog [] [word .data 4 true "ef", word nw 8 false "ef"]) (plt := true) ==
  [true, false, false]
#guard verdicts (prog (adrpAdd "eo") [word nw 8 false "eo"]) == [false, false, false]
#guard verdicts (prog [] [word nw 8 false "hx"]) == [true, true, true]

/-! ## The emitters (step 16.5) -/

section Emitters
open CodeModel Emit

/-- The printed lines of emitted code. -/
def text (c : Code) : List String := c.map Kraken.AArch64.Print.directive

-- The sequences, as `as` reads them.
#guard text (Emit.addrSeq .pageLo12 "g" .X3) == ["adrp x3, g", "add x3, x3, :lo12:g"]
#guard text (Emit.addrSeq .got "g" .X3) == ["adrp x3, :got:g", "ldr x3, [x3, :got_lo12:g]"]
#guard text (Emit.loadSeq .pageLo12 "g" .X30 true) == ["adrp x30, g", "ldr x30, [x30, :lo12:g]"]
#guard text (Emit.loadSeq .pageLo12 "g" .X30 false) ==
  ["adrp x30, g", "add x30, x30, :lo12:g", "ldr x30, [x30]"]
#guard [true, false].all fun al => text (Emit.loadSeq .got "g" .X0 al) ==
  ["adrp x0, :got:g", "ldr x0, [x0, :got_lo12:g]", "ldr x0, [x0]"]
#guard text (Emit.callSeq .branch "f" ".Lskip") == ["bl f"]
#guard text (Emit.callSeq .gotCall "wk" ".Lskip") ==
  ["adrp x16, :got:wk", "ldr x16, [x16, :got_lo12:wk]", "cbz x16, .Lskip", "blr x16", ".Lskip:"]

-- The access each code model picks: through the GOT for an indirect name, a `bl` for every call
-- but to a nullable name, which goes through the GOT.
#guard [CodeModel.nonPic, .pie, .pic].all fun cm =>
  access cm true == .got && access cm false == .pageLo12 &&
  callAccess cm false == .branch && callAccess cm true == .gotCall
#guard text (dataAddr .pic true "g" .X1) == ["adrp x1, :got:g", "ldr x1, [x1, :got_lo12:g]"]
-- Through the GOT, a load loads the data, not just its address.
#guard [true, false].all fun al => text (dataLoad .pie true "eo" .X4 al) ==
  ["adrp x4, :got:eo", "ldr x4, [x4, :got_lo12:eo]", "ldr x4, [x4]"]
#guard text (dataLoad .nonPic false "g" .X4 false) ==
  ["adrp x4, g", "add x4, x4, :lo12:g", "ldr x4, [x4]"]
#guard text (dataLoad .nonPic false "g" .X1 true) ==
  text (Emit.loadSeq .pageLo12 "g" .X1 true)
#guard text (funcAddr .pie false "f" .X2) == ["adrp x2, f", "add x2, x2, :lo12:f"]
#guard text (funcAddr .pic true "ef" .X2) == ["adrp x2, :got:ef", "ldr x2, [x2, :got_lo12:ef]"]
#guard text (CodeModel.call .pie false "ef" ".Ls") == ["bl ef"]
#guard text (CodeModel.call .nonPic true "wk" ".Ls") == text (Emit.callSeq .gotCall "wk" ".Ls")

/-- Every name of the tests, with the common symbol and the undefined weak object. -/
def allSyms : List Symbol := syms ++ [cmn, wo]

/-- The names a data access may name, and those a call or a function's address may. -/
def dataNames : List String :=
  ["g", "h", "lo", "wd", ".Ld", "eo", "en", "hx", "wk", "hw", "cmn", "wo"]
def fnNames : List String := ["f", "ef", "en", "hx", "wk", "hw"]

/-- Every emitter's output for `sym` under `cm` into `dst`, by its indirection under `cm`
(`CodeModel.indirectName`, `nullableName`). -/
def emitted (cm : CodeModel) (sym : String) (dst : XReg) (fn : Bool) : List Code :=
  let pre := cm.indirectName allSyms sym
  let nul := nullableName allSyms sym
  if fn then [funcAddr cm pre sym dst, CodeModel.call cm nul sym ".Lskip"]
  else [dataAddr cm pre sym dst, dataLoad cm pre sym dst true,
    dataLoad cm pre sym dst false]

/-- Whether `check` accepts the program with code `c` under `t`. -/
def accepts (t : Target) (c : Code) : Bool := ok t (prog (Emit.items c) (more := [cmn, wo]))

def cms : List CodeModel := [.nonPic, .pie, .pic]

-- Every emitter's output for every kind of name passes `check` under the code model it was
-- emitted for.
#guard cms.all fun cm =>
  dataNames.all (fun s => (emitted cm s .X0 false).all (accepts (tgt cm))) &&
  fnNames.all (fun s => (emitted cm s .X0 true).all (accepts (tgt cm)))
-- And `--pic`'s output under every code model (shared-library code may be linked into an
-- executable).
#guard cms.all fun cm =>
  dataNames.all (fun s => (emitted .pic s .X0 false).all (accepts (tgt cm))) &&
  fnNames.all (fun s => (emitted .pic s .X0 true).all (accepts (tgt cm)))
-- Into every register.
def xregs : List XReg := [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12,
  .X13, .X14, .X15, .X16, .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28,
  .X29, .X30]
#guard xregs.length == 31
#guard cms.all fun cm => xregs.all fun r =>
  ["g", "eo"].all (fun s => (emitted cm s r false).all (accepts (tgt cm))) &&
  ["f", "ef", "wk"].all (fun s => (emitted cm s r true).all (accepts (tgt cm)))
-- A label at offset 4 in an 8-aligned section, and one at offset 0 in a section aligned only to
-- 4: the scaled `:lo12:` load is refused, the load through the address (`aligned := false`)
-- accepted, under every code model.
def odd4 : AArch64Asm.Section :=
  { name := rw, items := [.align 3 .explicit, Item.int 4 0, Item.label ".Lo4", Item.int 8 0] }
def al4 : AArch64Asm.Section :=
  { name := .custom ".data.a4" { write := true },
    items := [.align 2 .explicit, Item.label ".La4", Item.int 8 0] }
def acceptsIn (t : Target) (c : Code) : Bool :=
  ok t (prog (Emit.items c) [odd4, al4] (more := [cmn, wo]))
#guard cms.all fun cm => [".Lo4", ".La4"].all fun s =>
  !acceptsIn (tgt cm) (dataLoad cm false s .X2 true) &&
  acceptsIn (tgt cm) (dataLoad cm false s .X2 false)
-- Two calls to nullable names, each with its own fresh skip label; the same label twice is a
-- duplicate definition.
#guard cms.all fun cm =>
  accepts (tgt cm)
    (CodeModel.call cm true "wk" ".Ls1" ++ CodeModel.call cm true "hw" ".Ls2") &&
  !accepts (tgt cm)
    (CodeModel.call cm true "wk" ".Ls" ++ CodeModel.call cm true "hw" ".Ls")
-- The indirect sequences are not just accepted: they are the ones the checker requires. A
-- direct sequence (`pre := false`) to a name indirect under `cm` is refused (but for the opt-ins
-- below), and a `bl` to a nullable one.
#guard cms.all fun cm => dataNames.all fun s =>
  !cm.indirectName allSyms s ||
    (!accepts (tgt cm) (dataAddr cm false s .X0) &&
     !accepts (tgt cm) (dataLoad cm false s .X0 true) &&
     !accepts (tgt cm) (dataLoad cm false s .X0 false))
#guard cms.all fun cm => ["wk", "hw"].all fun s =>
  !accepts (tgt cm) (CodeModel.call cm false s ".Lskip")

-- The opt-ins, under `nonPic`: the direct sequences to a copyable object with
-- `--assume-copy-relocs`, and to an extern function's address with `--assume-canonical-plt`,
-- which force the copy and the entry themselves; under `--pie` and `--pic`, refused.
#guard ["eo", "cmn"].all fun s =>
  accepts (tgt .nonPic (copy := true)) (dataAddr .nonPic false s .X5) &&
  accepts (tgt .nonPic (copy := true)) (dataLoad .nonPic false s .X5 true) &&
  accepts (tgt .nonPic (copy := true)) (dataLoad .nonPic false s .X5 false) &&
  [CodeModel.pie, .pic].all fun cm =>
    !accepts (tgt cm (copy := true)) (dataAddr cm false s .X5)
#guard accepts (tgt .nonPic (plt := true)) (funcAddr .nonPic false "ef" .X5) &&
  !accepts (tgt .pie (plt := true)) (funcAddr .pie false "ef" .X5) &&
  !accepts (tgt .nonPic (copy := true)) (funcAddr .nonPic false "ef" .X5)

-- From a non-allocated executable section, the opt-in direct sequences force nothing: refused
-- alone, accepted with a forcing reference from `.text`.
def nx (c : Code) : AArch64Asm.Section :=
  { name := .custom ".nx" { alloc := false, exec := true }, items := Emit.items c }
#guard !ok (tgt .nonPic (copy := true)) (prog [] [nx (dataAddr .nonPic false "eo" .X5)]) &&
  ok (tgt .nonPic (copy := true))
    (prog (Emit.items (dataAddr .nonPic false "eo" .X6)) [nx (dataAddr .nonPic false "eo" .X5)])
#guard !ok (tgt .nonPic (plt := true)) (prog [] [nx (funcAddr .nonPic false "ef" .X5)])

-- A skip label must not be a section name either (`LabelGen.fresh` does not see them).
#guard cms.all fun cm =>
  !ok (tgt cm) (prog (Emit.items (CodeModel.call cm true "wk" ".Lsec"))
    [{ name := .custom ".Lsec" { write := true }, items := [] }])

end Emitters

/-! ## Unaligned dynamic words and shared veneers -/

-- A dynamic 8-byte word (`R_AARCH64_RELATIVE`, `R_AARCH64_ABS64`) must be 8-aligned: GNU `ld`
-- emits one at any place without a diagnostic (black box). At offset 1 of an 8-aligned writable
-- section: refused where the word is dynamic (under `pie` and `pic` to a defined label; under
-- `nonPic` to an extern), accepted where it is static.
def wordAtOff (sec : SectionName) (pad : Nat) (s : String) (al : Bool := true) :
    AArch64Asm.Section :=
  { name := sec,
    items := (if al then [.align 3 .explicit] else []) ++ .zero pad :: [wordAt 8 (L s)] }
#guard verdicts (prog [] [wordAtOff rw 1 ".Ld"]) == [true, false, false]
#guard verdicts (prog [] [wordAtOff rw 4 "eo"]) == [false, false, false]
#guard verdicts (prog [] [wordAtOff rw 8 ".Ld"]) == [true, true, true]
#guard verdicts (prog [] [wordAtOff rw 8 "eo"]) == [true, true, true]
-- Under `nonPic` a copy relocation or canonical PLT entry the program forces makes the word to
-- a preemptible name static: `ld` resolves it at link time (black box, 2.42, 2.45.1, 2.46), in
-- `.data.x` or `.rodata`. Without the opt-in the word to `eo` is dynamic.
#guard verdicts (prog (adrpAdd "eo") [wordAtOff rw 4 "eo"]) (copy := true) == [true, false, false]
#guard verdicts (prog (adrpAdd "eo") [wordAtOff rw 4 "eo"]) == [false, false, false]
#guard ["eo", "ef", "cmn"].all fun s => [rw, .rodata].all fun sec =>
  (verdicts (prog (adrpAdd s) [wordAtOff sec 4 s] [cmn]) (copy := true) (plt := true)).head? ==
    some true
-- A nullable name may stay a dynamic relocation however it is referenced (an undefined weak
-- object a shared library defines).
#guard (verdicts (prog [] [wordAtOff rw 4 "wo"] [wo]) (copy := true) (plt := true)).head? ==
  some false
#guard (verdicts (prog [] [wordAtOff rw 8 "wo"] [wo]) (copy := true) (plt := true)).head? ==
  some true
-- A direct name under `nonPic` (a local label, a hidden undefined symbol, which `ld` resolves
-- in the executable) is static, in any section; a non-allocated section's words are static.
#guard verdicts (prog [] [wordAtOff .rodata 1 ".Ld"]) == [true, false, false]
#guard (verdicts (prog [] [wordAtOff rw 1 "hx"])).head? == some true
#guard verdicts (prog [] [wordAtOff nw 1 "hx"]) == [true, true, true]
-- Nullable but not preemptible: an undefined hidden weak name (`hw`) is resolved at link time
-- under `nonPic`, to a definition in the executable or to 0 (black box). An undefined weak object
-- of default visibility (`wo`) may be a shared library's, so its word is dynamic under `nonPic`
-- too: refused for its alignment there, accepted aligned.
#guard verdicts (prog [] [wordAtOff rw 1 "hw"]) == [true, false, false]
#guard (errText (prog [] [wordAtOff rw 1 "wo"] [wo]) (tgt .nonPic)) ==
  ["sections[2].items[2]: .8byte wo: an 8-byte word that may be a dynamic relocation must be \
    8-aligned, but it is at offset 1 of section .data.x (GNU ld would emit an unaligned dynamic \
    relocation without a diagnostic; align the word: .p2align 3 before it and before any label \
    that names it)"]
#guard verdicts (prog [] [wordAtOff rw 8 "wo"] [wo]) == [true, true, true]
-- `wk` (an untyped weak import) is refused under `nonPic` whatever its alignment
-- (`nullableFunctionWord`); under `pie` and `pic` it is an alignment case like any other.
#guard (verdicts (prog [] [wordAtOff rw 1 "wk"])).drop 1 == [false, false]
#guard (verdicts (prog [] [wordAtOff rw 8 "wk"])).drop 1 == [true, true]
-- In a section not guaranteed an alignment of 8, the place's alignment is not known.
#guard verdicts (prog [] [wordAtOff rw 0 ".Ld" (al := false)]) == [true, false, false]
#guard (errText (prog [] [wordAtOff rw 0 ".Ld" (al := false)]) (tgt .pie)).head?.map
  (·.endsWith "so its place's alignment is not known (GNU ld would emit an unaligned dynamic \
    relocation without a diagnostic; align the word itself: .p2align 3 before it and before any \
    label that names it)") == some true
#guard (errText (prog [] [wordAtOff rw 1 ".Ld"]) (tgt .pie)) ==
  ["sections[2].items[2]: .8byte .Ld: an 8-byte word that may be a dynamic relocation must be \
    8-aligned, but it is at offset 1 of section .data.x (GNU ld would emit an unaligned dynamic \
    relocation without a diagnostic; align the word: .p2align 3 before it and before any label \
    that names it)"]
-- That advice is right: `.p2align 3` before the word and its label fixes both a section not known
-- to be 8-aligned and an odd offset (after the label, the label would name the padding).
def alignedWord : AArch64Asm.Section :=
  { name := rw, items := [.zero 1, .align 3 .explicit, Item.label ".Lw", wordAt 8 (L ".Ld")] }
#guard verdicts (prog [] [alignedWord]) == [true, true, true]

-- Two `b`/`bl` to one global symbol with different addends: GNU `ld` routes both
-- through one veneer when out of reach, so one reaches the wrong address (black box,
-- `tests/aarch64/veneer.sh`). A local label gets a veneer per addend. A branch to a
-- non-preemptible label of its own section is always in reach (the section is at most 127 MiB
-- and the target, addend included, in it): `bl f` and `bl f+4` from `.text` to `f` in `.text`.
def blAt (s : String) (a : Int64) : AArch64Asm.Item := ins (.BL (A64ProgramTests.plus s a))
#guard verdicts (prog [blAt "f" 0, blAt "f" 4]) == [true, true, false]
-- Under `--pic` `f` is preemptible and may go through the PLT: only `bl f+4` is refused, for its
-- addend, and `bl f` not at all (a target that may go through the PLT has no second addend).
#guard (errText (prog [blAt "f" 0, blAt "f" 4]) (tgt .pic)) ==
  ["sections[0].items[4]: bl (f + 4): a branch to \"f\"+4, which may go through the PLT \
    (undefined, or preemptible under --pic), with a nonzero addend (the linker would apply it to \
    the PLT stub)"]
#guard verdicts (prog [blAt "f" 4, blAt "f" 4]) == [true, true, false]
-- (A branch to a name not defined here has no addend at all, so only a definition is at risk.)
def farSec : AArch64Asm.Section :=
  { name := .custom ".far" { exec := true }, items := [Item.label ".Lfar", ret, ret] }
#guard verdicts (prog [blAt ".Lfar" 0, blAt ".Lfar" 4] [farSec]) == [true, true, true]
-- A global or hidden function in another section: refused, however many branches; one addend
-- is fine. A branch from `.far` to it, in reach, does not count.
def gfar (v : Visibility := .default) : Symbol :=
  { name := "gfar", visibility := v, type := .function,
    definition := some (.atLabel (.untilLabel ".Lgfar_end")) }
def gfarSec (items : List AArch64Asm.Item := []) (n : Nat := 2) : AArch64Asm.Section :=
  { name := .custom ".far" { exec := true },
    items := Item.label "gfar" :: List.replicate n ret ++ Item.label ".Lgfar_end" :: items }
#guard [Visibility.default, .hidden].all fun v =>
  (verdicts (prog [blAt "gfar" 0, blAt "gfar" 4] [gfarSec] [gfar v])).head? == some false
#guard (verdicts (prog [blAt "gfar" 0, blAt "gfar" 4, blAt "gfar" 8] [gfarSec]
  [gfar .hidden])) == [false, false, false]
#guard verdicts (prog [blAt "gfar" 4, blAt "gfar" 4] [gfarSec] [gfar .hidden]) ==
  [true, true, true]
#guard verdicts (prog [blAt "gfar" 4] [gfarSec [blAt "gfar" 0]] [gfar .hidden]) ==
  [true, true, true]
#guard (errText (prog [blAt "gfar" 0, blAt "gfar" 8] [gfarSec] [gfar .hidden])).head? ==
  some "sections[0].items[3]: bl (gfar + 0): a branch to \"gfar\", which another branch names \
    with a different addend: GNU ld routes both through one veneer when they are out of reach, \
    so one would reach the wrong address (use one addend; or a local label beside the definition, \
    but only if no other object's definition may replace the symbol, since a branch to the label \
    bypasses that; or, to keep the symbol's binding, an indirect branch through a register \
    holding its address plus the addend)"
-- A branch whose addend leaves the target's section is refused for that alone, and implicates no
-- other: `bl gfar+12` past the 8-byte `.far`, beside a valid `bl gfar`.
#guard (errText (prog [blAt "gfar" 0, blAt "gfar" 12] [gfarSec] [gfar .hidden])).map
  (·.startsWith "sections[0].items[4]: ") == [true]
#guard (errText (prog [blAt "gfar" 0, blAt "gfar" 12] [gfarSec] [gfar .hidden])).all
  fun e => (e.splitOn "one veneer").length == 1
-- Many distinct addends, all within `gfar`'s section: one pass, and every branch is reported,
-- each as a shared veneer and for nothing else.
def manyAddends : List String :=
  errText (prog ((List.range 200).map fun k => blAt "gfar" (4 * k.toInt64)) [gfarSec (n := 200)]
    [gfar .hidden])
#guard manyAddends.length == 200
#guard manyAddends.all fun e => e.endsWith "which another branch names with a different addend: \
  GNU ld routes both through one veneer when they are out of reach, so one would reach the \
  wrong address (use one addend; or a local label beside the definition, but only if no other \
  object's definition may replace the symbol, since a branch to the label bypasses that; or, to \
  keep the symbol's binding, an indirect branch through a register holding its address plus the \
  addend)"
-- A weak definition beside the branches is not in reach: a strong one in another object may
-- replace it (black box, 2.42, 2.45.1, 2.46: `bl w` and `bl w+4` to a weak `w` in `.text`,
-- replaced by a strong `w` 512 MiB away, both reach `w` through one veneer). A strong one is.
def wfn (b : Binding) : Symbol :=
  { name := "wf", binding := b, type := .function,
    definition := some (.atLabel (.untilLabel ".Lwf_end")) }
def wfBody : List AArch64Asm.Item := [Item.label "wf", ret, ret, Item.label ".Lwf_end"]
#guard (verdicts (prog ([blAt "wf" 0, blAt "wf" 4] ++ wfBody) [] [wfn .weak])).take 2 ==
  [false, false]
-- (`bl wf+4` is also refused for its addend to a weak definition, `bRuleErrors`.)
#guard let es := errText (prog ([blAt "wf" 0, blAt "wf" 4] ++ wfBody) [] [wfn .weak]) (tgt .nonPic)
  let (ws, vs) := es.partition (fun e => (e.splitOn "a weak definition, with a nonzero addend").length > 1)
  ws.length == 1 && !vs.isEmpty && vs.all fun e => e.endsWith "holding its address plus the addend)"
#guard (verdicts (prog ([blAt "wf" 0, blAt "wf" 4] ++ wfBody) [] [wfn .global])).take 2 ==
  [true, true]

/-! ## The range arithmetic at its boundaries (`AArch64Asm.Link.Range`, step 16.6)

`Fixup.value_ok` takes each kind's bound (`RelocKind.InRange`, on the 64-bit value
`RelocKind.value`, wrapped values included) as a premise and proves it suffices for packing:
under the small model the field takes that value and holds it. These check that the stated
bounds suffice, at their ends and just past them; an exact value outside them may still wrap
into range (a branch from `2 ^ 64 - 4` to `4`). -/

section Range
open AArch64Asm.Encode

/-- Whether `RelocKind.apply k v` succeeds on a zero word of the kind's width. -/
def fits (k : RelocKind) (v : Int) : Bool :=
  match k.apply v (List.replicate k.bytes 0) with
  | .ok _ => true
  | .error _ => false

/-- The value of a computation that succeeds. -/
def okVal : Except String Int → Option Int
  | .ok v => some v
  | .error _ => none

-- The page kinds: the extreme pages of a 4 GiB window at a page boundary (`page_delta`), and
-- one page past.
#guard RelocKind.adrPrelPgHi21.exact (2 ^ 32 - 1) 0 == 2 ^ 32 - 4096 &&
  RelocKind.adrPrelPgHi21.exact 0 (2 ^ 32 - 1) == -(2 ^ 32 - 4096)
#guard [RelocKind.adrPrelPgHi21, .adrGotPage].all fun k =>
  fits k (2 ^ 32 - 4096) && fits k (-2 ^ 32) && !fits k (2 ^ 32) && !fits k (-2 ^ 32 - 4096)
-- A window not at a page boundary would allow a 2 ^ 32 page distance, which does not fit.
#guard RelocKind.adrPrelPgHi21.exact (1 + 2 ^ 32 - 1) 1 == 2 ^ 32
-- The branch reaches, and `adr`'s.
#guard [RelocKind.call26, .jump26].all fun k =>
  fits k (2 ^ 27 - 4) && fits k (-2 ^ 27) && !fits k (2 ^ 27) && !fits k 2
#guard fits .condbr19 (2 ^ 20 - 4) && !fits .condbr19 (2 ^ 20) &&
  fits .tstbr14 (-2 ^ 15) && !fits .tstbr14 (-2 ^ 15 - 4)
#guard fits .adrPrelLo21 (2 ^ 20 - 1) && fits .adrPrelLo21 (-2 ^ 20) && !fits .adrPrelLo21 (2 ^ 20)
-- `PREL32` signed, `ABS32` the low 4 GiB of a non-PIC window (and the signed half below 0).
#guard fits .prel32 (2 ^ 31 - 1) && fits .prel32 (-2 ^ 31) && !fits .prel32 (2 ^ 31)
#guard fits .abs32 (2 ^ 32 - 1) && fits .abs32 0 && !fits .abs32 (2 ^ 32)
-- The scaled `:lo12:` fields: the scale (`lo12Scale`) is the alignment needed; the GOT slot's
-- is 8.
#guard [RelocKind.ldst16AbsLo12Nc, .ldst32AbsLo12Nc, .ldst64AbsLo12Nc, .ld64GotLo12Nc].all fun k =>
  fits k (0x1000 + k.lo12Scale) && !fits k (0x1000 + k.lo12Scale / 2)
#guard fits .addAbsLo12Nc 0xfff && fits .ldst8AbsLo12Nc 1

/-- A link model with `g` bound at `0x1000`, `e` remote at `0x7fff00000000` and slots for both. -/
def linkM : Link.LinkModel where
  pre l := l == "e"
  localDef l := if l == "g" then some { addr := 0x1000 } else none
  sel l := if l == "g" then some { addr := 0x1000 } else if l == "e" then some { addr := 0x7fff00000000 } else none
  got l := if l == "g" then some 0x2000 else if l == "e" then some 0x2008 else none
  plt _ := none

/-- No name is nullable. -/
def noNull : Kraken.Label → Bool := fun _ => false
/-- No branch targets. -/
def noT : Kraken.Label → Int → Int → Option Int := fun _ _ _ => none
-- `relocSym`: the binding, the GOT slot for the GOT kinds, and for `CALL26` the site's destination
-- less the addend.
def far : Kraken.Label → Int → Int → Option Int := fun _ _ _ => some 0x3000
#guard linkM.relocSym noNull far 8 0x400 .adrPrelPgHi21 "g" == some 0x1000 &&
  linkM.relocSym noNull far 0 0x400 .adrGotPage "e" == some 0x2008 &&
  linkM.relocSym noNull far 0 0x400 .call26 "e" == some 0x3000 &&
  linkM.relocSym noNull far 4 0x400 .call26 "e" == some 0x2ffc &&
  linkM.relocSym noNull far 0 0x400 .abs64 "e" == some 0x7fff00000000
-- and nothing for a TLS kind of a name without TLS data or slots in the model (`linkM` has
-- none).
#guard [Encode.RelocKind.tlsleAddTprelLo12Nc, .tlsieAdrGottprelPage21, .tlsdescCall].all
  fun k => linkM.relocSym noNull far 0 0x400 k "e" == none
-- `Fixup.valueWith` with `relocSym` computes `RelocKind.exact`: a GOT page and a GOT `lo12` for
-- the remote `e`, from a place at `0x400`.
#guard okVal (VerifiedAsm.Encode.Fixup.valueWith (linkM.relocSym noNull noT 0 0x400) 0x400
    { offset := 0, kind := RelocKind.adrGotPage, symbol := "e", addend := 0 }) ==
  some (RelocKind.adrGotPage.exact 0x2008 0x400) &&
  RelocKind.adrGotPage.exact 0x2008 0x400 == 0x2000
#guard okVal (VerifiedAsm.Encode.Fixup.valueWith (linkM.relocSym noNull noT 0 0x404) 0x400
    { offset := 4, kind := RelocKind.ld64GotLo12Nc, symbol := "e", addend := 0 }) == some 0x2008
-- A `bl e+4` that `ld` sends through a veneer at `0x3000` branches to the veneer's entry, not 4
-- bytes into it (black box, `ld` 2.42 and 2.45.1, tests/aarch64/veneer.sh: the branch targets
-- the entry, and the veneer goes to `e + 4`).
#guard okVal (VerifiedAsm.Encode.Fixup.valueWith (linkM.relocSym noNull far 4 0x400) 0x400
    { offset := 0, kind := RelocKind.call26, symbol := "e", addend := 4 }) == some (0x3000 - 0x400)
-- Through a PLT entry the addend is kept (black box, tests/aarch64/veneer.sh: `bl ext+4` goes to
-- `ext@plt+4`): the target is the entry, at `0x3000`, plus 4.
#guard okVal (VerifiedAsm.Encode.Fixup.valueWith
    (linkM.relocSym noNull (fun _ a _ => some (0x3000 + a)) 4 0x400) 0x400
    { offset := 0, kind := RelocKind.call26, symbol := "e", addend := 4 }) == some (0x3004 - 0x400)
-- One destination map for the link, keyed by the place: two `bl g+4` sites, one in reach of
-- `g + 4` (at `0x400`), one 256 MiB away that `ld` sends through a veneer at `0x10000400`.
def sites : Kraken.Label → Int → Int → Option Int := fun l a p =>
  if p < 0x8000000 then (linkM.symValue l).map (· + a) else some 0x10000400
#guard okVal (VerifiedAsm.Encode.Fixup.valueWith (linkM.relocSym noNull sites 4 0x400) 0x400
    { offset := 0, kind := RelocKind.call26, symbol := "g", addend := 4 }) == some (0x1004 - 0x400)
#guard okVal (VerifiedAsm.Encode.Fixup.valueWith (linkM.relocSym noNull sites 4 0x10000000)
    0x10000000
    { offset := 0, kind := RelocKind.call26, symbol := "g", addend := 4 }) == some 0x400
#guard decide (RelocKind.call26.InRange 0x1004 0x400) && decide (RelocKind.call26.InRange 0x10000400 0x10000000) &&
  !decide (RelocKind.call26.InRange 0x1004 0x10000000)

/-- A descriptor `add` and a local-exec `add` with addend 16, against `s`. -/
def descAddFix : VerifiedAsm.Encode.Fixup Encode.RelocKind :=
  { offset := 0, kind := .tlsdescAddLo12, symbol := "s", addend := 0 }
def tprelLoFix : VerifiedAsm.Encode.Fixup Encode.RelocKind :=
  { offset := 0, kind := .tlsleAddTprelLo12Nc, symbol := "s", addend := 16 }

/-- The TLS arithmetic, instantiated (so that a vacuous statement shows): the descriptor `add`
with its descriptor at 0x3010 gets the value of the unadjusted entry, 0x3010 (its field the low
12 bits, 0x10); the local-exec `add` with `TPREL(S) = 0x123456` and addend 16 gets
`0x123466`. -/
private theorem tls_value_ok_instances :
    descAddFix.valueWith (VerifiedAsm.Encode.withLink (fun _ => none) (fun _ => none)
        (fun _ => none) (fun _ => none) (fun _ => some 0x3010)) 0 = .ok 0x3010 ∧
    tprelLoFix.valueWith (VerifiedAsm.Encode.withLink (fun _ => none) (fun _ => none)
        (fun _ => some 0x123456) (fun _ => none) (fun _ => none)) 0 = .ok 0x123466 :=
  ⟨(Fixup.withLink_indirect_value_ok _ _ _ _ (fun _ => some 0x3010) descAddFix 0 (.inr rfl)
      (fun _ => rfl) rfl (by decide) (by decide)).1,
   (Fixup.withLink_tprel_value_ok _ _ (fun _ => some 0x123456) _ _ tprelLoFix 0 rfl rfl
      (by decide)).1⟩

/-! ### The TLS link model (milestone 20, step 20.8)

`Link.LinkModel.sampleModel`: `t` with `TPREL` 16, its initial-exec slot at `0x30000` and its
descriptor at `0x30010`; `sampleThread`: thread pointer `0x7000`, every block at `0x7010`. -/

open Link.LinkModel (sampleModel sampleThread) in
-- The resolver's TLS lookups, each from its own table, and none for a name without one.
#guard sampleModel.resolver.symbol? .tprel "t" == some 16 &&
  sampleModel.resolver.symbol? .gottprel "t" == some 0x30000 &&
  sampleModel.resolver.symbol? .tlsdesc "t" == some 0x30010 &&
  sampleModel.resolver.symbol? .got "t" == none &&
  [SymModifier.tprel, .gottprel, .tlsdesc].all (sampleModel.resolver.symbol? · "u" == none)

open Link.LinkModel (sampleModel sampleThread) in
-- The thread's address of `t`: its block plus its offset, which is the thread pointer plus
-- `TPREL` (`ThreadTls.Wf`).
#guard sampleModel.tlsAddr sampleThread "t" == some 0x7010 && sampleThread.tp + 16 == 0x7010 &&
  sampleModel.tlsAddr sampleThread "u" == none

/-- A dynamic-only thread-local definition: module 2, offset 8 in its block, no static offset (no
`TPREL`), of the module instance of generation 1 (module id 2 was used before, by an instance of
generation 0 since unloaded). -/
def dynDef : Link.Def := { addr := 0x20100, module := some 2, dtpoff := some 8, gen := 1 }

/-- A link model with one dynamic-only thread-local definition `d` (`dynDef`) and its descriptor
at `0x30020`. -/
def dynModel : Link.LinkModel where
  pre _ := false
  localDef l := if l == "d" then some dynDef else none
  sel l := if l == "d" then some dynDef else none
  got _ := none
  plt _ := none
  tlsdesc l := if l == "d" then some 0x30020 else none

/-- A thread that has no TLS block yet. -/
def bareThread : VerifiedAsm.Link.ThreadTls := { tp := 0x7000, block := fun _ => none }

/-- A thread with a block only for module 3, which `dynModel` does not use (an unloaded
module's). -/
def staleThread : VerifiedAsm.Link.ThreadTls :=
  { tp := 0x7000, block := fun m => if m = 3 then some 0xB000 else none }

/-- A thread whose DTV still has module id 2's block for the unloaded instance of generation 0,
which `d`'s instance (generation 1) reuses the id of. -/
def reusedThread : VerifiedAsm.Link.ThreadTls :=
  { tp := 0x7000, block := fun m => if m = 2 then some 0xB000 else none,
    inst := fun m => if m = 2 then some 0 else none }

-- `d` has no static offset, and no address in the bare thread; allocating its module's block
-- (module 2) at `0x9000` for instance 1 gives `0x9008` (offset 8), keeps the thread pointer,
-- records the instance and allocates no other module; an existing block is kept.
#guard dynModel.tprel "d" == none && dynModel.tlsAddr bareThread "d" == none &&
  dynModel.toLinkCore.gen "d" == some 1 &&
  dynModel.tlsAddr (bareThread.withBlock 2 0x9000 1) "d" == some 0x9008 &&
  (bareThread.withBlock 2 0x9000 1).inst 2 == some 1 &&
  (bareThread.withBlock 2 0x9000 1).tp == 0x7000 &&
  (bareThread.withBlock 2 0x9000 1).block 1 == none &&
  ((bareThread.withBlock 2 0x9000 1).withBlock 2 0xA000 1).block 2 == some 0x9000

theorem dynModel_tpoff (l : Kraken.Label) : dynModel.toLinkCore.tpoff l = none := by
  by_cases e : l = "d"
  · subst e
    simp [VerifiedAsm.Link.LinkCore.tpoff, dynModel, dynDef, VerifiedAsm.Link.HasTls.tls]
  · simp [VerifiedAsm.Link.LinkCore.tpoff, dynModel, e]

/-- `dynModel` has no static TLS, so every thread's TLS state is well formed for it. -/
theorem dynModel_wf (th : VerifiedAsm.Link.ThreadTls) : th.Wf dynModel.toLinkCore where
  static l o h := by simp [dynModel_tpoff] at h

/-- `d` is `dynModel`'s only thread-local definition: module 2, instance 1. -/
theorem dynModel_module (l : Kraken.Label) (m : Int64) (h : dynModel.module l = some m) :
    l = "d" ∧ m = 2 ∧ dynModel.toLinkCore.gen l = some 1 := by
  by_cases e : l = "d"
  · subst e
    simp [VerifiedAsm.Link.LinkCore.module, dynModel, dynDef, VerifiedAsm.Link.HasTls.tls] at h
    exact ⟨rfl, h.symm, by
      simp [VerifiedAsm.Link.LinkCore.gen, dynModel, dynDef, VerifiedAsm.Link.HasTls.tls]⟩
  · simp [VerifiedAsm.Link.LinkCore.module, dynModel, e] at h

/-- `dynModel`'s only module is `d`'s, module 2. -/
theorem dynModel_loaded (m : Int64) : dynModel.toLinkCore.Loaded m ↔ m = 2 := by
  constructor
  · rintro ⟨l, hl⟩
    exact (dynModel_module l m hl).2.1
  · rintro rfl
    exact ⟨"d", by
      simp [VerifiedAsm.Link.LinkCore.module, dynModel, dynDef, VerifiedAsm.Link.HasTls.tls]⟩

/-- Unloading (`ThreadTls.Extends` on the model's modules): the block of module 3, which the model
does not use, may go, but a block of the model's module 2 may not. -/
example : staleThread.Extends dynModel.toLinkCore.Loaded bareThread :=
  ⟨rfl, fun m b hm hb => by
    rw [dynModel_loaded] at hm
    subst hm
    simp [staleThread] at hb⟩

example : ¬ (bareThread.withBlock 2 0x9000 1).Extends dynModel.toLinkCore.Loaded bareThread :=
  fun h => by
    have := (h.block 2 0x9000 ((dynModel_loaded 2).2 rfl) (by decide)).1
    simp [bareThread] at this

/-- **A reused module id** (`ThreadTls.Current`): `reusedThread`'s block for id 2 is the unloaded
instance 0's, so although it gives `d` an address, the thread's blocks are not current, and the
descriptor call's entry premise does not hold of it: the contract cannot be used to rely on the
stale block. The bare thread, which records no stale block, is current. -/
theorem reused_not_current :
    dynModel.tlsAddr reusedThread "d" = some 0xB008 ∧
      ¬ reusedThread.Current dynModel.toLinkCore ∧
      (∀ fn arg ret n R' Lp t, ¬ dynModel.TlsDescEntry reusedThread "d" fn arg ret n R' Lp t) ∧
      bareThread.Current dynModel.toLinkCore := by
  have hnc : ¬ reusedThread.Current dynModel.toLinkCore := fun h => by
    have := h "d" 2 0xB000
      (by simp [VerifiedAsm.Link.LinkCore.module, dynModel, dynDef, VerifiedAsm.Link.HasTls.tls])
      (by decide)
    simp [reusedThread, VerifiedAsm.Link.LinkCore.gen, dynModel, dynDef,
      VerifiedAsm.Link.HasTls.tls] at this
  refine ⟨by decide, hnc, fun _ _ _ _ _ _ _ he => hnc he.2.2.2.2.2.2.1, fun _ _ _ _ hb => ?_⟩
  simp [bareThread] at hb

/-- **The descriptor contract is not vacuous for a dynamic-only definition at its first
access**: `d` has no static offset and no address in `bareThread`, whose TLS state is well
formed and current. From every entry state (`TlsDescEntry`) and a fresh loader address `y`,
there is a return state at the return address, in the thread `bareThread` with module 2's block
allocated at `0x9000` for instance 1, still well formed, where `d`'s address is `0x9008` and the
loader's memory has changed at `y`. The contract gives the address only: nothing here says what
the bytes at `0x9008` hold. -/
theorem tlsDescRet_dyn (fn arg ret : Int64) (n : Nat) (R' : DataMem → Prop)
    (Lp : BitVec 64 → Prop) (t : Kraken.AArch64.MachineState)
    (he : dynModel.TlsDescEntry bareThread "d" fn arg ret n R' Lp t)
    (y : BitVec 64) (hy : Lp y) (hyf : y ∉ t.data.dmem) (v : UInt8) :
    dynModel.tprel "d" = none ∧ dynModel.tlsAddr bareThread "d" = none ∧
      bareThread.Wf dynModel.toLinkCore ∧
      ∃ th' t', dynModel.TlsDescRet bareThread th' "d" fn arg ret n R' Lp t t' ∧
        th'.Wf dynModel.toLinkCore ∧ t'.pc = ret ∧ dynModel.tlsAddr th' "d" = some 0x9008 ∧
        t'.data.dmem[y]? = some v := by
  obtain ⟨th', t', h, rfl, hv⟩ := dynModel.tlsDescRet_exists (m := 2) (off := 8) (g := 1)
    (by decide) (by decide) (fun l' hl' => (dynModel_module l' 2 hl').2.2) 0x9000
    (ret := ret) he y hy hyf v
  exact ⟨by decide, by decide, dynModel_wf _, _, t', h, dynModel_wf _, h.1, by decide, hv⟩

/-! ### The descriptor call, end to end

A concrete round trip through `generalDynamic_runs` and its linked-image form: a ready state
with the descriptor filled and `sp` aligned exists, the sequence's prefix reaches the resolver's
entry, and a return the contract allows, from the blockless thread, gives `d`'s address. -/

section DescRoundTrip

/-- The resolver function and argument the descriptor of `d` holds. -/
def fnD : Int64 := 0x40000
def argD : Int64 := 0x1234
/-- The loader's memory: one byte, at `0x50000`, outside the descriptor. -/
def LpD : BitVec 64 → Prop := fun a => a = 0x50000

/-- The descriptor's bytes: `fnD` then `argD`, at `0x30020`. -/
def descBytes : List UInt8 := fnD.toUInt64.toBytes ++ argD.toUInt64.toBytes

/-- A state ready for the call: the thread pointer `0x7000`, `sp` 16-aligned, memory exactly the
filled descriptor. -/
def sD : MachineData :=
  { regs := { SP := 0x80000 }, tpidrEL0 := 0x7000, dmem := descBytes.At (0x30020 : Int64).toBitVec }

theorem filled : dynModel.TlsDescFilled "d" fnD argD = Eq (descBytes.At (0x30020 : Int64).toBitVec) := by
  rw [dynModel.tlsDescFilled_eq (d := 0x30020) (by rfl), descBytes, Mem.At_append_sep _ _ _ (by decide)]
  rfl

theorem reserve_zero (r : BitVec 64) : Kraken.Stack.Reserve 0 r = Std.ExtHashMap.emp :=
  Kraken.Stack.Owned.zero _

theorem ready : dynModel.TlsDescReady bareThread "d" fnD argD 0 Std.ExtHashMap.emp LpD sD := by
  refine ⟨rfl, dynModel_wf _, fun _ _ _ _ hb => by simp [bareThread] at hb,
    ⟨2, 8, 1, by decide, by decide, fun l' hl' => (dynModel_module l' 2 hl').2.2⟩, by decide,
    by decide, ?_, ?_, ?_⟩
  · intro m hm a ha
    rw [reserve_zero, Std.ExtHashMap.sep_emp, Std.ExtHashMap.sep_emp, filled] at hm
    subst hm
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).1 ha
    simp only [descBytes, List.length_append, UInt64.toBytes_length] at hi
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have e : ((0x30020 : Int64).toBitVec.toNat) = 0x30020 := by decide
    have e2 : (0x50000 : BitVec 64).toNat = 0x50000 := by decide
    rw [e, e2] at this
    omega
  · have h : ((dynModel.TlsDescFilled "d" fnD argD ⋆ Kraken.Stack.Reserve 0 sD.regs.SP.toBitVec ⋆
        Std.ExtHashMap.emp) ⋆ Std.ExtHashMap.emp) sD.dmem := by
      rw [reserve_zero, Std.ExtHashMap.sep_emp, Std.ExtHashMap.sep_emp, Std.ExtHashMap.sep_emp, filled]
      rfl
    exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun m hm a ha => by
      simp only [Std.ExtHashMap.emp] at hm; subst hm; simp at ha) h
  · intro a ha
    simp [sD] at ha

theorem req : AgreesOn (M := machine) dynModel.resolver dynModel.resolver
    (progRefs (M := machine) (Emit.descriptorSeq "d" .X2)) :=
  AgreesOn.of_eq rfl fun k hk => by
    rw [Link.refs_descriptorSeq] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hk
    subst hk
    exact (rfl : (dynModel.tlsdesc "d").isSome = true)

theorem fresh {st : MachineData} (hmem : memory st = memory sD) :
    (0x50000 : BitVec 64) ∉ st.dmem := by
  rw [dmem_of_memory hmem]
  intro ha
  obtain ⟨j, hj, hj'⟩ := (mem_At_iff _ _ _).1 ha
  simp only [descBytes, List.length_append, UInt64.toBytes_length] at hj
  have := congrArg BitVec.toNat hj'
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  have e : ((0x30020 : Int64).toBitVec.toNat) = 0x30020 := by decide
  have e2 : (0x50000 : BitVec 64).toNat = 0x50000 := by decide
  rw [e, e2] at this
  omega

theorem addr_new : dynModel.tlsAddr (bareThread.withBlock 2 0x9000 1) "d" = some 0x9008 := by
  decide

/-- **The descriptor call, end to end, from a blockless thread.** In every unit holding the
descriptor sequence for `d` at `i` (into `x2`), from the ready state `sD` (which exists:
`ready`), the run reaches the resolver with the call's entry premise holding, and the resolver
can return (it allocates `d`'s module's block at `0x9000`); from that return the sequence ends with
`d`'s address in the new thread, `0x9008`, in `x2`. -/
theorem roundTrip (W : Code) [Kraken.WellFormedLayout W] (i : Nat)
    (hk : Frame.CodeAt W i (Emit.descriptorSeq "d" .X2))
    (hal : ∀ j ins, W[j]? = some (.instr ins) → (W.toExecutable.addrOf j).toBitVec.toNat % 4 = 0) :
    Step.Run dynModel.resolver W (fun st =>
        dynModel.TlsDescEntry bareThread "d" fnD argD (W.toExecutable.addrOf (i + 4)) 0
          Std.ExtHashMap.emp LpD st ∧
        ∃ th' t', dynModel.TlsDescRet bareThread th' "d" fnD argD (W.toExecutable.addrOf (i + 4))
            0 Std.ExtHashMap.emp LpD st t' ∧ th' = bareThread.withBlock 2 0x9000 1 ∧
          Step.Run dynModel.resolver W (fun st' => st'.pc = W.toExecutable.addrOf (i + 6) ∧
            st'.data.regs.getXReg .X2 = (0x9008 : Int64).toUInt64) t')
      ⟨sD, W.toExecutable.addrOf i⟩ := by
  refine eventually_weaken _ _ _ _ ?_
    (Link.generalDynamic_runs dynModel "d" .X2 dynModel.resolver req W i hk hal bareThread fnD argD
      0
      Std.ExtHashMap.emp LpD sD ready)
  rintro st ⟨he, -, -, hmem, hback⟩
  have hyf := fresh hmem
  obtain ⟨th', t', hret, hth, -⟩ := dynModel.tlsDescRet_exists (m := 2) (off := 8) (g := 1)
    (by decide) (by decide) (fun l' hl' => (dynModel_module l' 2 hl').2.2) 0x9000 he
    0x50000 rfl hyf 0
  refine ⟨he, th', t', hret, hth, ?_⟩
  refine eventually_weaken _ _ _ _ ?_ (hback th' t' hret)
  rintro st' ⟨hpc, ⟨a, ha, hx⟩, -, -⟩
  subst hth
  have : a = 0x9008 := by rw [addr_new] at ha; exact (Option.some.inj ha).symm
  exact ⟨hpc, this ▸ hx⟩

/-- **The same on the linked image** (`generalDynamic_linked_runs`): wherever the image, in the
AArch64 layout, holds the descriptor sequence resolved under `dynModel`'s symbol map, under any
resolver, with the return address the sequence's start plus 16 and its end the start plus 24. -/
theorem roundTrip_linked (L G : Kraken.Label → Option Int) (W : Code) [Kraken.WellFormedLayout W]
    (h4 : Link.A64Layout W) (i : Nat)
    (hW : Link.Resolved (dynModel.symMap L G) W i (Emit.descriptorSeq "d" .X2)) (R : SymbolResolver) :
    Step.Run R W (fun st =>
        dynModel.TlsDescEntry bareThread "d" fnD argD (W.toExecutable.addrOf i + 16) 0
          Std.ExtHashMap.emp LpD st ∧
        ∃ th' t', dynModel.TlsDescRet bareThread th' "d" fnD argD (W.toExecutable.addrOf i + 16)
            0 Std.ExtHashMap.emp LpD st t' ∧ th' = bareThread.withBlock 2 0x9000 1 ∧
          Step.Run R W (fun st' => st'.pc = W.toExecutable.addrOf i + 24 ∧
            st'.data.regs.getXReg .X2 = (0x9008 : Int64).toUInt64) t')
      ⟨sD, W.toExecutable.addrOf i⟩ := by
  refine eventually_weaken _ _ _ _ ?_
    (Link.generalDynamic_linked_runs dynModel L G "d" .X2 W h4 i hW R bareThread fnD argD 0
      Std.ExtHashMap.emp LpD sD rfl ready)
  rintro st ⟨he, -, -, hmem, hback⟩
  have hyf := fresh hmem
  obtain ⟨th', t', hret, hth, -⟩ := dynModel.tlsDescRet_exists (m := 2) (off := 8) (g := 1)
    (by decide) (by decide) (fun l' hl' => (dynModel_module l' 2 hl').2.2) 0x9000 he
    0x50000 rfl hyf 0
  refine ⟨he, th', t', hret, hth, ?_⟩
  refine eventually_weaken _ _ _ _ ?_ (hback th' t' hret)
  rintro st' ⟨hpc, ⟨a, ha, hx⟩, -, -⟩
  subst hth
  have : a = 0x9008 := by rw [addr_new] at ha; exact (Option.some.inj ha).symm
  exact ⟨hpc, this ▸ hx⟩

/-- **One concrete image**: the descriptor sequence for `d` into `x2`, resolved under
`dynModel`'s symbol map at `0x10000` and decoded. The descriptor is at `0x30020`, so the page
displacement is `0x20000` and the low 12 bits are 32; the `.tlsdesccall` marker is gone from the
`blr`. The words are `0x90000100`, `0xf9401001`, `0x91008000`, `0xd63f0020`, `0xd53bd041` and
`0x8b010002`. -/
def descImage : Code :=
  [.instr ⟨.W64, .ADRP .X0 (.int64 0x20000)⟩,
   .instr ⟨.W64, .LDR .X1 (.addr ⟨.X0, .imm ⟨.int64 32, none⟩⟩)⟩,
   .instr ⟨.W64, .ADD_e .X0 .X0 (.imm ⟨.int64 32, .S0⟩)⟩,
   .instr ⟨.W64, .BLR .X1⟩,
   .instr ⟨.W64, .MRS .X1 .TPIDR_EL0⟩,
   .instr ⟨.W64, .ADD_s .X2 .X0 { reg := .X1, amount := 0, shift := .LSL }⟩]

/-- `descImage` at `0x10000`, 4 bytes per instruction. -/
@[instance_reducible]
def descLayout : Kraken.WellFormedLayout descImage where
  start := 0x10000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

attribute [local instance] descLayout

theorem descImage_a64 : Link.A64Layout descImage :=
  ⟨fun _ _ _ => rfl, fun j ins hj => by
    rcases j with _ | _ | _ | _ | _ | _ | j <;> first | rfl | simp [descImage] at hj⟩

/-- The link's symbol map: `dynModel`'s tables, no other symbol. -/
abbrev symD : AArch64Asm.Decode.SymMap :=
  Link.LinkModel.symMap dynModel (fun _ => none) (fun _ => none)

/-- The image's bytes: the six words at `0x10000`, little-endian, and 0 elsewhere. -/
def descBytesL : List UInt8 :=
  [0x00, 0x01, 0x00, 0x90, 0x01, 0x10, 0x40, 0xf9, 0x00, 0x80, 0x00, 0x91,
   0x20, 0x00, 0x3f, 0xd6, 0x41, 0xd0, 0x3b, 0xd5, 0x02, 0x00, 0x01, 0x8b]
def descImg (a : Int) : UInt8 := if 0x10000 ≤ a then descBytesL.getD (a - 0x10000).toNat 0 else 0

-- The encoder's fragments, resolved at their places under `symD`, are the image's words there,
-- and those words decode to `descImage`.
#guard ((Emit.descriptorSeq "d" .X2).zipIdx.map fun (x, j) => match x with
    | .instr d => match Encode.encode d with
      | .ok f => match f.resolveWith symD (0x10000 + 4 * j) with
        | .ok bs => bs == Link.imageWord descImg (0x10000 + 4 * j)
        | .error _ => false
      | .error _ => false
    | _ => false) == List.replicate 6 true
#guard ((List.range 6).map fun (j : Nat) =>
    (Decode.decodeBytes (Link.imageWord descImg (0x10000 + 4 * (j : Int)))).map
      Kraken.Directive.instr) ==
  descImage.map some

/-- The image-byte match at instruction `j`, as a check: the fragment resolves at its place to
the image's word there. -/
def matchOk (j : Nat) : Bool :=
  match (Emit.descriptorSeq "d" .X2)[j]? with
  | some (.instr d) => match Encode.encode d with
    | .ok fr => match fr.resolveWith symD (Link.pcOf descImage j) with
      | .ok bs => decide (bs = Link.imageWord descImg (Link.pcOf descImage j))
      | .error _ => false
    | .error _ => false
  | _ => false

/-- The range theorem's facts at fixup `j`'s place in `descImage`, as a check. -/
def siteOk (j : Nat) : Bool :=
  match (Emit.descriptorSeq "d" .X2)[j]? with
  | some (.instr d) => match Encode.encode d with
    | .ok fr => fr.fixups.all fun f =>
      match dynModel.relocSym noNull noT f.addend (Link.pcOf descImage j + f.offset) f.kind
          f.symbol with
      | some x => decide (f.kind.InRange (x + f.addend) (Link.pcOf descImage j + f.offset)) &&
        decide ((x + f.addend) % f.kind.lo12Scale = 0)
      | none => false
    | .error _ => true
  | _ => true

/-- That `descImage` holds instruction `j`'s normal form at its place, as a check. -/
def imageOk (j : Nat) : Bool :=
  match (Emit.descriptorSeq "d" .X2)[j]? with
  | some (.instr d) =>
    decide (descImage[j]? = some (.instr (Decode.normalise symD (Link.pcOf descImage j) d)))
  | _ => true

theorem siteOk_all (j : Nat) (hj : j < (Emit.descriptorSeq "d" .X2).length) : siteOk j = true := by
  have : j < 6 := hj
  rcases j with _ | _ | _ | _ | _ | _ | j
  all_goals first | omega | decide

theorem imageOk_all (j : Nat) (hj : j < (Emit.descriptorSeq "d" .X2).length) :
    imageOk j = true := by
  have : j < 6 := hj
  rcases j with _ | _ | _ | _ | _ | _ | j
  all_goals first | omega | decide

theorem matchOk_all (j : Nat) (hj : j < (Emit.descriptorSeq "d" .X2).length) :
    matchOk j = true := by
  have : j < 6 := hj
  rcases j with _ | _ | _ | _ | _ | _ | j
  all_goals first | omega | decide

/-- **The relocation facts at `descImage`'s fixups**: the premise `hsite` of
`resolved_of_relocs`, from the checks `siteOk`. -/
theorem descSites : ∀ j (hj : j < (Emit.descriptorSeq "d" .X2).length) d frag,
    (Emit.descriptorSeq "d" .X2)[j] = .instr d → Encode.encode d = .ok frag →
    ∀ f ∈ frag.fixups, ∃ x,
      dynModel.relocSym noNull noT f.addend (Link.pcOf descImage (0 + j) + f.offset) f.kind
          f.symbol = some x ∧
        f.kind.InRange (x + f.addend) (Link.pcOf descImage (0 + j) + f.offset) ∧
        (x + f.addend) % f.kind.lo12Scale = 0 := by
  intro j hj d frag hc he f hf
  have h := siteOk_all j hj
  simp only [siteOk, List.getElem?_eq_getElem hj, hc, he] at h
  have hf' := List.all_eq_true.1 h f hf
  rw [Nat.zero_add]
  revert hf'
  cases hx : dynModel.relocSym noNull noT f.addend (Link.pcOf descImage j + f.offset) f.kind
      f.symbol with
  | none => simp
  | some x =>
    intro hf'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf'
    exact ⟨x, rfl, hf'.1, hf'.2⟩

/-- **The image-byte match on `descImage`** (`Link.ImageMatch`): at each instruction's place, the
fragment resolves to the image's word (`matchOk`), and `descImage` holds its decode, by the
decoder's inverse theorem and the checks `imageOk`. -/
theorem descMatch : Link.ImageMatch symD descImg descImage 0 (Emit.descriptorSeq "d" .X2) := by
  intro j hj
  have hm := matchOk_all j hj
  have hi := imageOk_all j hj
  rw [Nat.zero_add]
  simp only [matchOk, imageOk, List.getElem?_eq_getElem hj] at hm hi
  split at hm
  next d hc =>
    simp only [Option.some.injEq] at hc
    rw [hc] at hi
    split at hm
    next fr he =>
      split at hm
      next bs hr =>
        have hb := of_decide_eq_true hm
        subst hb
        exact ⟨d, fr, hc, he, hr, _, Decode.Inverse.encode_resolveWith_decode he hr,
          of_decide_eq_true hi⟩
      next => simp at hm
    next => simp at hm
  next => simp at hm

/-- The relocation-facts path on the same words: `resolved_of_relocs` from the range theorem's
facts at each fixup (`descSites`) and the image premise the byte match gives. -/
theorem descResolved : Link.Resolved symD descImage 0 (Emit.descriptorSeq "d" .X2) :=
  Link.resolved_of_relocs dynModel _ _ noNull noT descImage 0 _
    (Link.descriptorSeq_tlsWord "d" .X2) descSites descMatch.decoded

/-- **The descriptor call on `descImage`, from the image's bytes**: the public linked theorem
`generalDynamic_linked_runs_of_image`, with the image-byte match `descMatch` against the image's
bytes `descImg`. The resolver is called with the return address `0x10010`, and the sequence ends
at `0x10018` with `d`'s address in the new thread, `0x9008`, in `x2`. -/
theorem roundTrip_image (R : SymbolResolver) :
    Step.Run R descImage (fun st =>
        dynModel.TlsDescEntry bareThread "d" fnD argD 0x10010 0 Std.ExtHashMap.emp LpD st ∧
        ∃ th' t', dynModel.TlsDescRet bareThread th' "d" fnD argD 0x10010 0 Std.ExtHashMap.emp
            LpD st t' ∧ th' = bareThread.withBlock 2 0x9000 1 ∧
          Step.Run R descImage (fun st' => st'.pc = 0x10018 ∧
            st'.data.regs.getXReg .X2 = (0x9008 : Int64).toUInt64) t')
      ⟨sD, 0x10000⟩ := by
  have h := Link.generalDynamic_linked_runs_of_image dynModel (fun _ => none) (fun _ => none)
    "d" .X2 descImage descImage_a64 0 descImg descMatch R bareThread fnD argD
    0 Std.ExtHashMap.emp LpD sD rfl ready
  dsimp only at h
  rw [show descImage.toExecutable.addrOf 0 = 0x10000 from rfl,
    show (0x10000 : Int64) + 16 = 0x10010 from rfl,
    show (0x10000 : Int64) + 24 = 0x10018 from rfl] at h
  refine eventually_weaken _ _ _ _ ?_ h
  rintro st ⟨he, -, -, hmem, hback⟩
  have hyf := fresh hmem
  obtain ⟨th', t', hret, hth, -⟩ := dynModel.tlsDescRet_exists (m := 2) (off := 8) (g := 1)
    (by decide) (by decide) (fun l' hl' => (dynModel_module l' 2 hl').2.2) 0x9000 he
    0x50000 rfl hyf 0
  refine ⟨he, th', t', hret, hth, ?_⟩
  refine eventually_weaken _ _ _ _ ?_ (hback th' t' hret)
  rintro st' ⟨hpc, ⟨a, ha, hx⟩, -, -⟩
  subst hth
  have : a = 0x9008 := by rw [addr_new] at ha; exact (Option.some.inj ha).symm
  exact ⟨hpc, this ▸ hx⟩

/-! ### A missing entry

`dynModel` without `d`'s descriptor: the descriptor's three relocations and the `blr`'s marker
find no target. An image with `nop`s in their place, and `W` holding those `nop`s, is not an
image-byte match, although no successful resolution disagrees with it: the match asks that each
fragment resolve. -/

/-- `dynModel` with no descriptor. -/
def noDescModel : Link.LinkModel := { dynModel with tlsdesc := fun _ => none }

abbrev symNoDesc : AArch64Asm.Decode.SymMap :=
  Link.LinkModel.symMap noDescModel (fun _ => none) (fun _ => none)

/-- `nop`s for the four instructions with a descriptor fixup, then `mrs` and `add` as resolved. -/
def nopImage : Code :=
  [.instr ⟨.W64, .NOP⟩, .instr ⟨.W64, .NOP⟩, .instr ⟨.W64, .NOP⟩, .instr ⟨.W64, .NOP⟩,
   .instr ⟨.W64, .MRS .X1 .TPIDR_EL0⟩,
   .instr ⟨.W64, .ADD_s .X2 .X0 { reg := .X1, amount := 0, shift := .LSL }⟩]

/-- `nopImage` at `0x10000`, 4 bytes per instruction. -/
@[instance_reducible]
def nopLayout : Kraken.WellFormedLayout nopImage where
  start := 0x10000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

attribute [local instance] nopLayout

/-- The image's bytes: four `nop`s (`0xd503201f`), then the `mrs` and the `add`. -/
def nopBytesL : List UInt8 :=
  [0x1f, 0x20, 0x03, 0xd5, 0x1f, 0x20, 0x03, 0xd5, 0x1f, 0x20, 0x03, 0xd5,
   0x1f, 0x20, 0x03, 0xd5, 0x41, 0xd0, 0x3b, 0xd5, 0x02, 0x00, 0x01, 0x8b]
def nopImg (a : Int) : UInt8 := if 0x10000 ≤ a then nopBytesL.getD (a - 0x10000).toNat 0 else 0

-- The image's words decode to `nopImage`, and under `symNoDesc` the four descriptor fragments
-- do not resolve, while the last two resolve to the image's words: the old, conditional match
-- (every successful resolution is the image's word) holds.
#guard ((List.range 6).map fun (j : Nat) =>
    (Decode.decodeBytes (Link.imageWord nopImg (0x10000 + 4 * (j : Int)))).map
      Kraken.Directive.instr) == nopImage.map some
#guard ((Emit.descriptorSeq "d" .X2).zipIdx.map fun (x, j) => match x with
    | .instr d => match Encode.encode d with
      | .ok f => match f.resolveWith symNoDesc (0x10000 + 4 * j) with
        | .ok bs => some (bs == Link.imageWord nopImg (0x10000 + 4 * j))
        | .error _ => none
      | .error _ => none
    | _ => none) == [none, none, none, none, some true, some true]

/-- The `adrp`'s fragment does not resolve under `symNoDesc`, as a check. -/
def adrpFails : Bool :=
  match ((Emit.descriptorSeq "d" .X2)[0]? : Option Kraken.AArch64.Directive) with
  | some (.instr d) => match Encode.encode d with
    | .ok fr => match fr.resolveWith symNoDesc (Link.pcOf nopImage 0) with
      | .ok _ => false
      | .error _ => true
    | .error _ => false
  | _ => false

/-- **The `nop` image is not an image-byte match** without the descriptor: the `adrp`'s fragment
must resolve to the image's word, and it does not resolve. -/
theorem nop_not_match :
    ¬ Link.ImageMatch symNoDesc nopImg nopImage 0 (Emit.descriptorSeq "d" .X2) := by
  intro h
  obtain ⟨d, frag, hc, he, hr, -⟩ := h 0 (by decide)
  have hf : adrpFails = true := by decide
  simp only [Nat.zero_add] at hr
  simp only [adrpFails, List.getElem?_eq_getElem (show 0 < (Emit.descriptorSeq "d" .X2).length by
    decide), hc, he, hr] at hf
  exact Bool.false_ne_true hf

end DescRoundTrip

/-- The eight TLS forms against `t`, each with its fixup's expected value at a place at
`0x10000` (offset 0): computed by hand from `sampleModel`, not by `RelocKind.value`. The
local-exec values are `TPREL(t) + A` (16, and with the addends 16 and 4096); the page kinds
`Page(slot) - Page(0x10000)`, `0x20000` for both the slot at `0x30000` and the descriptor at
`0x30010`; the `lo12` and marker kinds the slot or descriptor itself. -/
def tlsForms : List (Instr × RelocKind × Int) :=
  [(⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.hi12 (.sym .tprel "t"), .S12⟩)⟩, .tlsleAddTprelHi12, 16),
   (⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.lo12 (.sym .tprel "t"), .S0⟩)⟩, .tlsleAddTprelLo12Nc, 16),
   (⟨.W64, .ADD_e .X2 .X3 (.imm ⟨.lo12 (.add (.sym .tprel "t") (.int64 16)), .S0⟩)⟩,
     .tlsleAddTprelLo12Nc, 32),
   (⟨.W64, .ADD_e .X2 .X3 (.imm ⟨.hi12 (.add (.sym .tprel "t") (.int64 4096)), .S12⟩)⟩,
     .tlsleAddTprelHi12, 4112),
   (⟨.W64, .ADRP .X0 (.pg_hi21 (.sym .gottprel "t"))⟩, .tlsieAdrGottprelPage21, 0x20000),
   (⟨.W64, .LDR .X0 (.addr ⟨.X0, .imm ⟨.lo12 (.sym .gottprel "t"), none⟩⟩)⟩,
     .tlsieLd64GottprelLo12Nc, 0x30000),
   (⟨.W64, .ADRP .X0 (.pg_hi21 (.sym .tlsdesc "t"))⟩, .tlsdescAdrPage21, 0x20000),
   (⟨.W64, .LDR .X1 (.addr ⟨.X0, .imm ⟨.lo12 (.sym .tlsdesc "t"), none⟩⟩)⟩,
     .tlsdescLd64Lo12, 0x30010),
   (⟨.W64, .ADD_e .X0 .X0 (.imm ⟨.lo12 (.sym .tlsdesc "t"), .S0⟩)⟩, .tlsdescAddLo12, 0x30010),
   (⟨.W64, .BLR_tlsdesc "t" .X1⟩, .tlsdescCall, 0x30010)]

-- Ten rows, every TLS kind among them, each form's one fixup of the expected kind against `t`;
-- its value through `relocSym` is the expected one, in range, and the word takes it.
#guard tlsForms.length == 10 &&
  [Encode.RelocKind.tlsleAddTprelHi12, .tlsleAddTprelLo12Nc, .tlsieAdrGottprelPage21,
    .tlsieLd64GottprelLo12Nc, .tlsdescAdrPage21, .tlsdescLd64Lo12, .tlsdescAddLo12,
    .tlsdescCall].all fun k => tlsForms.any (·.2.1 == k)
#guard tlsForms.all fun (i, k, v) =>
  match Encode.encode i with
  | .ok frag => match frag.fixups with
    | [f] => f.kind == k && f.symbol == "t" && f.offset == 0 &&
      okVal (f.valueWith (Link.LinkModel.sampleModel.relocSym noNull noT f.addend 0x10000) 0x10000)
        == some v &&
      (match Link.LinkModel.sampleModel.relocSym noNull noT f.addend 0x10000 f.kind f.symbol with
        | some S => decide (f.kind.InRange (S + f.addend) 0x10000) &&
          (match f.kind.apply v (List.replicate f.kind.bytes 0) with
            | .ok _ => true
            | .error _ => false)
        | none => false)
    | _ => false
  | .error _ => false

-- The local-exec bound includes the addend: `TPREL(t) + A` reaches `2 ^ 24` with `A = 2 ^ 24 - 16`,
-- which `TLSLE_ADD_TPREL_HI12` refuses, and one less fits.
#guard !decide (RelocKind.tlsleAddTprelHi12.InRange (16 + (2 ^ 24 - 16)) 0) &&
  decide (RelocKind.tlsleAddTprelHi12.InRange (16 + (2 ^ 24 - 17)) 0)

/-- **The range theorem's TLS cases, instantiated** at `sampleModel`: the initial-exec `ldr`'s
scaled offset takes its alignment from the slot (`SmallModel.gottprelAlign`), with no alignment
premise (`hAl` asks only of `plain` kinds), and the local-exec `add` with addend 16 from
`TPREL(t) + 16`. -/
private theorem tls_range_instances :
    ({ offset := 0, kind := .tlsieLd64GottprelLo12Nc, symbol := "t", addend := 0 } :
        VerifiedAsm.Encode.Fixup Encode.RelocKind).valueWith
        (Link.LinkModel.sampleModel.relocSym noNull noT 0 0x10000) 0x10000 = .ok 0x30000 ∧
    ({ offset := 0, kind := .tlsleAddTprelLo12Nc, symbol := "t", addend := 16 } :
        VerifiedAsm.Encode.Fixup Encode.RelocKind).valueWith
        (Link.LinkModel.sampleModel.relocSym noNull noT 16 0x10000) 0x10000 = .ok 32 :=
  ⟨(Fixup.value_ok Link.LinkModel.sampleModel_hyps.2.1 noNull noT _ 0x10000 (S := 0x30000) rfl
      (fun _ => rfl) (by decide) (fun h => by cases h)).1,
   (Fixup.value_ok Link.LinkModel.sampleModel_hyps.2.1 noNull noT _ 0x10000 (S := 16) rfl
      (fun h => by cases h) (by decide) (fun h => by cases h)).1⟩

/-- An initial-exec access to the TLS object `t` and a local-exec one, for `relocErrors`. -/
def tlsT : Symbol :=
  { name := "t", type := .tlsObject, definition := some (.atLabel (.bytes 8)) }
def ieItems : List AArch64Asm.Item :=
  [ins (.ADRP .X0 (.pg_hi21 (.sym .gottprel "t"))),
   ins (.LDR .X0 (.addr ⟨.X0, .imm ⟨.lo12 (.sym .gottprel "t"), none⟩⟩))]
def leItems : List AArch64Asm.Item :=
  [ins (.ADD_e .X0 .X1 (.imm ⟨.hi12 (.sym .tprel "t"), .S12⟩)),
   ins (.ADD_e .X0 .X0 (.imm ⟨.lo12 (.sym .tprel "t"), .S0⟩))]
def descItems : List AArch64Asm.Item :=
  [ins (.ADRP .X0 (.pg_hi21 (.sym .tlsdesc "t"))),
   ins (.LDR .X1 (.addr ⟨.X0, .imm ⟨.lo12 (.sym .tlsdesc "t"), none⟩⟩)),
   ins (.ADD_e .X0 .X0 (.imm ⟨.lo12 (.sym .tlsdesc "t"), .S0⟩)), ins (.BLR_tlsdesc "t" .X1)]
/-- `t` defined in `.tdata` (not preemptible in an executable, preemptible under `pic`). -/
def tdataT : AArch64Asm.Section := { name := .tdata, items := [Item.label "t", Item.int 8 0] }

/-- The kinds `relocErrors` reports, under `cm` and `iePic`. -/
def tlsRelocKinds (items : List AArch64Asm.Item) (cm : CodeModel) (iePic : Bool) : List String :=
  ((prog items [tdataT] [tlsT]).relocErrors cm iePic false false).filterMap fun
    | (_, .kind _ k) => some k
    | _ => none

-- `iePic` reaches `relocErrors`: initial-exec under `pic` only with it, and in every executable;
-- local-exec in an executable only (`t` is preemptible under `pic`); the descriptors only under
-- `pic`, with or without it.
#guard tlsRelocKinds ieItems .pic false ==
  ["R_AARCH64_TLSIE_ADR_GOTTPREL_PAGE21", "R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC"]
#guard tlsRelocKinds ieItems .pic true == [] && tlsRelocKinds ieItems .pie false == [] &&
  tlsRelocKinds ieItems .nonPic false == []
#guard tlsRelocKinds leItems .pie false == [] && tlsRelocKinds leItems .nonPic true == [] &&
  tlsRelocKinds leItems .pic true ==
    ["R_AARCH64_TLSLE_ADD_TPREL_HI12", "R_AARCH64_TLSLE_ADD_TPREL_LO12_NC"]
#guard tlsRelocKinds descItems .pic false == [] && tlsRelocKinds descItems .pic true == [] &&
  tlsRelocKinds descItems .pie false ==
    ["R_AARCH64_TLSDESC_ADR_PAGE21", "R_AARCH64_TLSDESC_LD64_LO12", "R_AARCH64_TLSDESC_ADD_LO12",
     "R_AARCH64_TLSDESC_CALL"]
-- `relocErrors` is not the sequence rule: the initial-exec pair and the descriptor's four are whole
-- sequences, accepted where their models are (issue #156: a sequence is the instructions `ld`
-- rewrites), while the local-exec `add`s without their `mrs` are none, refused under every target.
#guard ok { tgt .pic with iePic := true } (prog ieItems [tdataT] [tlsT]) && ok (tgt .pie) (prog ieItems [tdataT] [tlsT]) &&
  ok (tgt .pic) (prog descItems [tdataT] [tlsT]) &&
  !ok (tgt .pie) (prog leItems [tdataT] [tlsT])

-- The per-relocation ranges (`RelocKind.InRange`), at both ends. The page kinds: AAELF64's
-- `[-2 ^ 32, 2 ^ 32)` page displacement, whose endpoints are `-2 ^ 32` (no one window holds that
-- pair) and `2 ^ 32 - 4096`, and a 4 GiB window as a sufficient condition.
#guard [RelocKind.adrPrelPgHi21, .adrGotPage].all fun k =>
  decide (k.InRange 0 (2 ^ 32)) && decide (k.InRange (2 ^ 32 - 1) 0x1000) &&
  decide (k.InRange (2 ^ 32 - 4096) 0) && !decide (k.InRange (2 ^ 32) 0) &&
  !decide (k.InRange 0 (2 ^ 32 + 4096)) && !decide (k.InRange (2 ^ 32 + 4096) 0x1000) &&
  decide (k.InRange (0x100400000 + 0x800000) 0x100400000)
-- The branches: both ends of the reach, one word past each, and an unaligned displacement.
#guard [RelocKind.call26, .jump26].all fun k =>
  decide (k.InRange 0x10000000 (0x10000000 + 2 ^ 27)) && decide (k.InRange (2 ^ 27 - 4) 0) &&
  !decide (k.InRange 0x10000000 (0x10000000 + 2 ^ 27 + 4)) && !decide (k.InRange (2 ^ 27) 0) &&
  !decide (k.InRange 0x1002 0x1000)
#guard decide (RelocKind.condbr19.InRange 0 (2 ^ 20)) && decide (RelocKind.condbr19.InRange (2 ^ 20 - 4) 0) &&
  !decide (RelocKind.condbr19.InRange 0 (2 ^ 20 + 4)) && !decide (RelocKind.condbr19.InRange (2 ^ 20) 0) &&
  !decide (RelocKind.condbr19.InRange 6 0)
#guard decide (RelocKind.tstbr14.InRange 0 (2 ^ 15)) && decide (RelocKind.tstbr14.InRange (2 ^ 15 - 4) 0) &&
  !decide (RelocKind.tstbr14.InRange 0 (2 ^ 15 + 4)) && !decide (RelocKind.tstbr14.InRange (2 ^ 15) 0) &&
  !decide (RelocKind.tstbr14.InRange 1 0)
-- `adr`: both ends, any byte.
#guard decide (RelocKind.adrPrelLo21.InRange 0 (2 ^ 20)) &&
  decide (RelocKind.adrPrelLo21.InRange (2 ^ 20 - 1) 0) && decide (RelocKind.adrPrelLo21.InRange 1 0) &&
  !decide (RelocKind.adrPrelLo21.InRange 0 (2 ^ 20 + 1)) && !decide (RelocKind.adrPrelLo21.InRange (2 ^ 20) 0)
-- `PREL32` is asymmetric, and both ends are in range; `ABS32` is its field's range.
#guard decide (RelocKind.prel32.InRange 0 (2 ^ 31)) && decide (RelocKind.prel32.InRange (2 ^ 31 - 1) 0) &&
  !decide (RelocKind.prel32.InRange (2 ^ 31) 0) && !decide (RelocKind.prel32.InRange 0 (2 ^ 31 + 1))
#guard decide (RelocKind.abs32.InRange (2 ^ 32 - 1) 0) && decide (RelocKind.abs32.InRange (-2 ^ 31) 0) &&
  !decide (RelocKind.abs32.InRange (2 ^ 32) 0) && !decide (RelocKind.abs32.InRange (-2 ^ 31 - 1) 0)
-- The kinds with no overflow check (`RelocKind.checked = false`) have no range: their value is the
-- exact one modulo `2 ^ 64`. An `ABS64` to `2 ^ 63 - 8` plus 8 writes `0x8000000000000000`, a
-- `:lo12:` of that target 0, and a `PREL64` that wraps its low 64 bits.
#guard [RelocKind.abs64, .prel64, .addAbsLo12Nc, .ldst64AbsLo12Nc, .ld64GotLo12Nc].all fun k =>
  !k.checked && decide (k.InRange (2 ^ 63) (-2 ^ 63))
#guard [RelocKind.abs32, .prel32, .call26, .adrPrelPgHi21, .adrGotPage].all (·.checked)
#guard RelocKind.abs64.value (2 ^ 63 - 8 + 8) 0 == -2 ^ 63 &&
  (match RelocKind.abs64.apply (RelocKind.abs64.value (2 ^ 63 - 8 + 8) 0) (List.replicate 8 0) with
    | .ok b => b == [0, 0, 0, 0, 0, 0, 0, 0x80] | .error _ => false)
#guard (match RelocKind.ldst64AbsLo12Nc.apply (RelocKind.ldst64AbsLo12Nc.value (2 ^ 63) 0)
    [0, 0, 0x40, 0xf9] with
  | .ok b => b == [0, 0, 0x40, 0xf9] | .error _ => false)
#guard RelocKind.prel64.value 0 (2 ^ 63 + 8) == 2 ^ 63 - 8 && fits .prel64 (RelocKind.prel64.value 0 (2 ^ 63 + 8))
-- Each end of `InRange` is one the field takes.
#guard [RelocKind.adrPrelPgHi21, .adrGotPage].all fun k => fits k (k.exact 0 (2 ^ 32))
#guard fits .call26 (RelocKind.call26.exact 0x10000000 (0x10000000 + 2 ^ 27)) &&
  fits .prel32 (RelocKind.prel32.exact 0 (2 ^ 31))

-- The opt-ins' contracts (`LinkModel.Faithful`'s `copy`, `cplt`) are keyed on the forcing
-- evidence, whatever the relocation's kind: a writable `.8byte ef` under
-- `--assume-canonical-plt`, and a read-only `.8byte eo` under `--assume-copy-relocs`, are `ABS64`
-- words that force the entry or the copy.
#guard ((prog [] [word rw 8 false "ef"]).relocInfo .nonPic false true ".data.x" "ef").cpltForced &&
  ((prog [] [word .rodata 8 false "eo"]).relocInfo .nonPic true false ".rodata" "eo").copyForced
#guard (itemFixups (wordAt 8 (L "ef"))).map (·.kind) == [RelocKind.abs64]

/-! ### The range theorem on a checked program

`CheckedProgram.relocs_ok` applied to a small checked program and a link model that places it
as laid out. The model's premises, `Wf` and `SmallModel`, are proved below; every premise about
the fixups is evaluated (the kernel cannot reduce the checker, so this is a computation, not a
proof), and so is the conclusion. The program loads, through scaled `:lo12:` accesses, a label
of its own `.data` (`buf`, at offset 8 of a section 8-aligned by `.align 3`) and a local common
symbol (`lcm`, 16 bytes aligned to 8, at `lcm + 8`), calls `ef` and loads `wk` through the GOT.
The placement and the alignment are not assumed: `PlacedFor` is computed of the model, whose
`.data` is at `0x20000` and `lcm` at an 8-aligned address; at a 4-aligned one it fails. -/

def bufDef : Symbol :=
  { name := "buf", binding := .local, type := .object, definition := some (.atLabel (.bytes 8)) }
def rangeProg : AArch64Asm.Program :=
  { sections := [{ name := .text, items := adrpLdr "buf" ++ ldrAt "lcm" 8 ++ call "ef" ++
        (got "wk") ++ [ret] },
      { name := .data, items := [.align 3 .explicit, Item.int 4 0, Item.int 4 0, Item.label "buf",
        Item.int 8 0] }],
    symbols := [bufDef, lcm, ef, wk] }
def rangeTgt : Target := tgt .nonPic

/-- The model: `.data` at `0x20000` (`buf` at `0x20008`), `lcm` at `lcmAt`, both bound in the
executable (`inUnit`), `ef` in another module, `wk` absent with its GOT slot at `0x28000`. -/
def rangeM (lcmAt : Int64) : Link.LinkModel where
  pre l := l == "ef" || l == "wk"
  localDef l := if l == "buf" then some { addr := 0x20008 } else if l == "lcm" then some { addr := lcmAt } else none
  sel l := if (l == "ef" || l == "wk") = true then
      (if l == "ef" then some { addr := 0x7f0000001000 } else none)
    else if l == "buf" then some { addr := 0x20008 } else if l == "lcm" then some { addr := lcmAt } else none
  got l := if l == "wk" then some 0x28000 else none
  plt l := if l == "ef" then some 0x11000 else none
  inUnit l := l == "buf" || l == "lcm"

theorem rangeM_wf (lcmAt : Int64) : (rangeM lcmAt).Wf where
  sel_local l h := by
    simp only [rangeM] at h ⊢; simp [h]
  sel_inUnit l h := by
    simp only [rangeM, Bool.or_eq_true, beq_iff_eq] at h ⊢; rcases h with rfl | rfl <;> rfl
  lookup l h1 h2 := by
    simp only [rangeM, Bool.or_eq_true, beq_iff_eq] at h1 h2
    rcases h1 with rfl | rfl <;> simp at h2

theorem rangeM_small (lcmAt : Int64) : LinkModel.SmallModel (rangeM lcmAt) where
  gotAlign l x h := by
    simp only [rangeM] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; decide
    · simp at h
  gottprelAlign _ _ h := by simp [rangeM] at h
  tlsdescAlign _ _ h := by simp [rangeM] at h

/-- The branch target: `ef`'s PLT entry plus the addend, for a call anywhere. -/
def rangeT : Kraken.Label → Int → Int → Option Int := fun l a _ =>
  if l == "ef" then some (0x11000 + a) else none

/-- `PlacedFor`, computed: the label's address minus its offset, or the common symbol's address
(with no label), is a multiple of the access size. -/
def placedFor (c : CheckedProgram) (M : Link.LinkModel) (l : Kraken.Label) (n : Nat) : Bool :=
  (match (Layout.finalLayout c.program).labels[l]?, M.defAddr l with
    | some (_, o), some x => (x.toInt - o) % (n : Int) == 0
    | _, _ => true) &&
  (match (Layout.finalLayout c.program).labels[l]?,
      (Interface.names c.program).syms[l]?.bind (·.definition), M.bind l with
    | none, some (.common _ _), some x => x.toInt % (n : Int) == 0
    | _, _, _ => true)

/-- The model agrees with the symbol table on which of the program's names are indirect
(`LinkCore.Agrees`, on the names there are). -/
def agrees (c : CheckedProgram) (M : Link.LinkModel) : Bool :=
  (c.program.symbols.map (·.name) ++ ["buf", "lcm", "ef", "wk", "zz"]).all fun l =>
    M.pre l == CodeModel.indirectName c.target.codeModel c.program.symbols l

/-- `hext` of `CheckedProgram.relocs_ok`: a scaled access to a name that is neither a label nor
a common symbol of the program is to a multiple of the access size. -/
def hextOk (c : CheckedProgram) (f : VerifiedAsm.Encode.Fixup RelocKind) (S : Int) : Bool :=
  !f.kind.ldstScaled || (Layout.finalLayout c.program).labels[f.symbol]?.isSome ||
    ((Interface.names c.program).syms[f.symbol]?.bind (·.definition)).isSome ||
    (S + f.addend) % f.kind.lo12Scale == 0

/-- Image facts with no merged names. -/
def noFacts : Link.ImageFacts := ⟨fun _ => false⟩

/-- Every premise of `CheckedProgram.relocs_ok` that is about this fixup (`LinkModel.Faithful` at
it, the theorem's own predicate, against the image facts `F`, included), and its conclusion: the
fixups of `.text` at `0x10000` that `as` does not resolve. -/
def rangeOk (c : CheckedProgram) (M : Link.LinkModel) (F : Link.ImageFacts := noFacts) :
    List (String × Bool) := Id.run do
  let null := nullableName c.program.symbols
  let mut out := []
  for s in c.program.sections do
    let mut at_ : Nat := 0
    for it in s.items do
      for f in itemFixups it do
        let si := c.program.relocInfo c.target.codeModel c.target.assumeCopyRelocs
          c.target.assumeCanonicalPlt s.name.name f.symbol
        if fixupResolvedByAs f (AArch64Asm.Item.isInstr it) si then continue
        let pc : Int := 0x10000 + at_
        let P := pc + f.offset
        let ok := match M.relocSym null rangeT f.addend P f.kind f.symbol with
          | none => false
          | some S =>
            -- The premises: `LinkModel.Faithful` at this fixup, the placement, `hext` (the
            -- alignment of a scaled access to a name that is neither a label nor a common
            -- symbol), `Fixup.Loaded`, and the range.
            decide (M.Faithful c.target.codeModel c.target.assumeCopyRelocs
              c.target.assumeCanonicalPlt c.program F s.name.name f) &&
            (!f.kind.ldstScaled || placedFor c M f.symbol f.kind.lo12Scale) &&
            hextOk c f S &&
            decide (Fixup.Loaded c.target.codeModel c.program.symbols si s.name pc f) &&
              decide (f.kind.InRange (S + f.addend) P) &&
            -- The conclusion: allowed, the linker's value (here, with no wraparound, the exact
            -- one), and the field takes it and holds it (`RelocKind.Writes`, of a word of
            -- `0xa5` bytes).
            CodeModel.kindOk c.target.codeModel c.target.iePic (M.remote f.symbol) f.kind &&
            okVal (f.valueWith (M.relocSym null rangeT f.addend P) pc) ==
              some (f.kind.value (S + f.addend) P) &&
            (!f.kind.checked || f.kind.value (S + f.addend) P == f.kind.exact (S + f.addend) P) &&
            (match f.kind.apply (f.kind.value (S + f.addend) P)
                (List.replicate f.kind.bytes 0xa5) with
              | .ok w' => w'.length == f.kind.bytes &&
                  decide (f.kind.Writes (f.kind.value (S + f.addend) P) w')
              | .error _ => false) &&
            (S + f.addend) % f.kind.lo12Scale == 0
        out := out ++ [(s!"{RelocKind.elfName f.kind} {f.symbol}+{f.addend}", ok)]
      -- `.text` holds only instructions and labels.
      at_ := at_ + (match it with | .kraken (.instr _) => 4 | _ => 0)
  return out

-- `buf` is at offset 8 of `.data`, as the model places it, and the model agrees with the symbol
-- table.
#guard match check rangeTgt rangeProg with
  | .ok c => (Layout.finalLayout c.program).labels["buf"]? == some (".data", 8) &&
      agrees c (rangeM ⟨0x30008⟩)
  | .error _ => false
#guard match check rangeTgt rangeProg with
  | .ok c => rangeOk c (rangeM ⟨0x30008⟩) ==
      [("R_AARCH64_ADR_PREL_PG_HI21 buf+0", true), ("R_AARCH64_LDST64_ABS_LO12_NC buf+0", true),
       ("R_AARCH64_ADR_PREL_PG_HI21 lcm+8", true), ("R_AARCH64_LDST64_ABS_LO12_NC lcm+8", true),
       ("R_AARCH64_CALL26 ef+0", true), ("R_AARCH64_ADR_GOT_PAGE wk+0", true),
       ("R_AARCH64_LD64_GOT_LO12_NC wk+0", true)]
  | .error _ => false
-- `lcm`'s winning definition in a mergeable section (`ImageFacts.merged`): `LinkModel.Faithful`
-- fails for `lcm+8`, and only there; `buf`'s, with addend 0, needs nothing.
#guard match check rangeTgt rangeProg with
  | .ok c => (rangeOk c (rangeM ⟨0x30008⟩) ⟨fun l => l == "lcm" || l == "buf"⟩).map
      (·.2) == [true, true, false, false, true, true, true]
  | .error _ => false
-- `lcm` at a 4-aligned address: the placement fails, and so does the alignment.
#guard match check rangeTgt rangeProg with
  | .ok c => (rangeOk c (rangeM ⟨0x30004⟩)).map (·.2) == [true, true, true, false, true, true, true]
  | .error _ => false
-- Separately, at `lcm + 8` with `lcm` 4-aligned: the placement fails, and the field refuses the
-- misaligned target (each on its own, not through `rangeOk`'s conjunction).
#guard match check rangeTgt rangeProg with
  | .ok c => !placedFor c (rangeM ⟨0x30004⟩) "lcm" 8 && placedFor c (rangeM ⟨0x30008⟩) "lcm" 8
  | .error _ => false
#guard (match RelocKind.ldst64AbsLo12Nc.apply (RelocKind.ldst64AbsLo12Nc.exact (0x30004 + 8) 0x10008)
    (List.replicate 4 0) with | .ok _ => false | .error _ => true) &&
  (match RelocKind.ldst64AbsLo12Nc.apply (RelocKind.ldst64AbsLo12Nc.exact (0x30008 + 8) 0x10008)
    (List.replicate 4 0) with | .ok _ => true | .error _ => false)
/-! A data word under an opt-in: a writable `.8byte ef` under `--assume-canonical-plt` forces
`ef`'s canonical PLT entry, at `0x11000`; `Faithful.cplt` asks that `ef` be bound in the
executable (`inUnit`), to that entry. With it, the `ABS64` resolves to the entry and patches those 8 bytes;
with `inUnit` cleared (`ef` bound to the shared library's body), the contract fails. -/

def optProg : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [ret] }, word .data 8 false "ef"], symbols := [ef] }
def optTgt : Target := tgt .nonPic (plt := true)

/-- `ef` preemptible; in the executable (`inU`), bound to its canonical PLT entry, else to a
shared library's body. -/
def optM (inU : Bool) : Link.LinkModel where
  pre l := l == "ef"
  localDef l := if l == "ef" then some { addr := 0x11000 } else none
  sel l := if l == "ef" then some { addr := if inU then 0x11000 else 0x7f0000001000 } else none
  got _ := none
  plt l := if l == "ef" then some 0x11000 else none
  inUnit l := inU && l == "ef"

theorem optM_wf (inU : Bool) : (optM inU).Wf where
  sel_local l h := by simp only [optM] at h ⊢; simp [h]
  sel_inUnit l h := by
    simp only [optM, Bool.and_eq_true, beq_iff_eq] at h ⊢; obtain ⟨rfl, rfl⟩ := h; rfl
  lookup _ _ _ := rfl

/-- For each data word's fixup that `as` does not resolve: the canonical-PLT contract
(`cpltForced → inUnit`), the value, and the patched 8 bytes. -/
def wordCase (c : CheckedProgram) (M : Link.LinkModel) : List (Bool × Option Int × List UInt8) :=
  c.program.sections.flatMap fun s => s.items.flatMap fun it =>
    (itemFixups it).filterMap fun f =>
      let si := c.program.relocInfo c.target.codeModel c.target.assumeCopyRelocs
        c.target.assumeCanonicalPlt s.name.name f.symbol
      if fixupResolvedByAs f (AArch64Asm.Item.isInstr it) si || AArch64Asm.Item.isInstr it then
        none
      else
        let null := nullableName c.program.symbols
        let v := okVal (f.valueWith (M.relocSym null rangeT f.addend 0x20000) 0x20000)
        let bytes := match v with
          | some v => match f.kind.apply v (List.replicate f.kind.bytes 0) with
            | .ok b => b | .error _ => []
          | none => []
        some ((!si.cpltForced || M.inUnit f.symbol) && f.kind == .abs64, v, bytes)

#guard match check optTgt optProg with
  | .ok c => wordCase c (optM true) == [(true, some 0x11000, [0x00, 0x10, 0x01, 0, 0, 0, 0, 0])] &&
      wordCase c (optM false) == [(false, some 0x7f0000001000, [0x00, 0x10, 0, 0, 0, 0x7f, 0, 0])]
  | .error _ => false

/-! An `ABS64` to an undefined weak name that nothing in the link defines: AAELF64 gives it the
value 0 (`LinkModel.absValue`), a resolved zero (here `wo`, a data object: under `nonPic` the
checker refuses a word to an untyped undefined weak name), not a missing lookup, so the lookup
premise `hS` holds and the word is patched with 0. A name that is not nullable and that the model
does not bind is a missing lookup (`none`). -/

def weakProg : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [ret] }, word .data 8 false "wo"], symbols := [wo] }

/-- `wo` indirect and bound to nothing. -/
def weakM : Link.LinkModel where
  pre l := l == "wo"
  localDef _ := none
  sel _ := none
  got _ := none
  plt _ := none

theorem weakM_wf : weakM.Wf where
  sel_local _ _ := rfl
  sel_inUnit _ h := by simp [weakM] at h
  lookup _ h := by simp [weakM] at h

#guard [CodeModel.nonPic, .pie, .pic].all fun cm =>
  match check (tgt cm) weakProg with
  | .ok c => wordCase c weakM == [(true, some 0, List.replicate 8 0)] && agrees c weakM
  | .error _ => false
#guard weakM.relocSym (nullableName [wo]) noT 8 0 .abs64 "wo" == some 0 &&
  weakM.relocSym (nullableName [wo]) noT 0 0 .abs64 "zz" == none &&
  weakM.relocSym noNull noT 0 0 .abs64 "wo" == none
example : weakM.Wf ∧ LinkModel.SmallModel weakM := ⟨weakM_wf, ⟨fun _ _ h => by simp [weakM] at h, fun _ _ h => by simp [weakM] at h,
    fun _ _ h => by simp [weakM] at h⟩⟩

/-! A direct fixup that relies on an opt-in: `adrp`/`add` to the copyable extern `eo` under
`--assume-copy-relocs`, which forces `eo`'s copy into the executable; `Faithful.copy` asks that
`eo` be bound there (`inUnit`), to the copy at `0x30000`. With it the fixups are allowed
(`CodeModel.kindOk` of a name that is not remote) and resolve; bound to the shared library's
definition (`inUnit` cleared, `eo` remote) the contract fails and the direct kinds are not
allowed. -/

def copyProg : AArch64Asm.Program :=
  { sections := [{ name := .text, items := adrpAdd "eo" ++ [ret] }], symbols := [eo] }
def copyTgt : Target := tgt .nonPic (copy := true)

/-- `eo` preemptible; in the executable (`inU`), its copy at `0x30000`, else a shared
library's definition. -/
def copyM (inU : Bool) : Link.LinkModel where
  pre l := l == "eo"
  localDef l := if l == "eo" then some { addr := 0x30000 } else none
  sel l := if l == "eo" then some { addr := if inU then 0x30000 else 0x7f0000002000 } else none
  got _ := none
  plt _ := none
  inUnit l := inU && l == "eo"

theorem copyM_wf (inU : Bool) : (copyM inU).Wf where
  sel_local l h := by simp only [copyM] at h ⊢; simp [h]
  sel_inUnit l h := by
    simp only [copyM, Bool.and_eq_true, beq_iff_eq] at h ⊢; obtain ⟨rfl, rfl⟩ := h; rfl
  lookup _ _ _ := rfl
example : (copyM true).Wf ∧ (copyM false).Wf ∧ LinkModel.SmallModel (copyM true) :=
  ⟨copyM_wf _, copyM_wf _, ⟨fun _ _ h => by simp [copyM] at h, fun _ _ h => by simp [copyM] at h,
    fun _ _ h => by simp [copyM] at h⟩⟩

/-- For each fixup that `as` does not resolve: the copy contract (`copyForced → inUnit`) and
`CodeModel.kindOk` of the name's remoteness. -/
def copyCase (c : CheckedProgram) (M : Link.LinkModel) : List (Bool × Bool) :=
  c.program.sections.flatMap fun s => s.items.flatMap fun it =>
    (itemFixups it).filterMap fun f =>
      let si := c.program.relocInfo c.target.codeModel c.target.assumeCopyRelocs
        c.target.assumeCanonicalPlt s.name.name f.symbol
      if fixupResolvedByAs f (AArch64Asm.Item.isInstr it) si then none else
        some (!si.copyForced || M.inUnit f.symbol,
          CodeModel.kindOk c.target.codeModel c.target.iePic (M.remote f.symbol) f.kind)

#guard match check copyTgt copyProg with
  | .ok c => copyCase c (copyM true) == [(true, true), (true, true)] &&
      copyCase c (copyM false) == [(false, false), (false, false)] &&
      (rangeOk c (copyM true)).map (·.2) == [true, true]
  | .error _ => false

/-- `Fixup.Loaded` of a fixup of kind `k` against `l` at `pc` in `sec`, with `l`'s facts from a
program with symbols `ss` and sections `extra` (`Program.relocInfo`, under the opt-ins). -/
def loadedW (cm : CodeModel) (ss : List Symbol) (sec : SectionName) (pc : Int) (l : String)
    (k : RelocKind := .abs64) (extra : List AArch64Asm.Section := []) (copy plt : Bool := false) :
    Bool :=
  let p : AArch64Asm.Program :=
    { sections := [{ name := .text, items := [ret] }] ++ extra, symbols := ss }
  decide (Fixup.Loaded cm ss (p.relocInfo cm copy plt sec.name l) sec pc
    { offset := 0, kind := k, symbol := l, addend := 0 })

-- `Fixup.Loaded`: an `ABS64` the loader might relocate (under `pie`, every one) needs an
-- 8-aligned place; under `nonPic` one to a label bound in the executable does not; a
-- non-allocated section is out of scope.
#guard loadedW .pie [ef] .data 0x20000 "ef" && !loadedW .pie [ef] .data 0x20001 "ef" &&
  !loadedW .pie [bufDef] .data 0x20001 "buf" && loadedW .nonPic [bufDef] .data 0x20001 "buf" &&
  !loadedW .nonPic [ef] nl 0x20000 "ef" (k := .prel32)

/-! A scaled access to a name the program does not define, `hx` (hidden, defined in another
object of the link): its alignment is the hypothesis `hext`, the user's contract, which
`rangeOk` evaluates. Bound at an 8-aligned address it holds and the fixups resolve; at a
4-aligned one it fails, and the field refuses the target. -/

def extProg : AArch64Asm.Program :=
  { sections := [{ name := .text, items := adrpLdr "hx" ++ [ret] }], symbols := [hx] }

/-- `hx` direct, defined in another object of the link at `at_`. -/
def extM (at_ : Int64) : Link.LinkModel where
  pre _ := false
  localDef l := if l == "hx" then some { addr := at_ } else none
  sel l := if l == "hx" then some { addr := at_ } else none
  got _ := none
  plt _ := none

theorem extM_wf (at_ : Int64) : (extM at_).Wf where
  sel_local _ _ := rfl
  sel_inUnit l h := by simp [extM] at h
  lookup l h := by simp [extM] at h
example : (extM ⟨0x30008⟩).Wf ∧ LinkModel.SmallModel (extM ⟨0x30008⟩) :=
  ⟨extM_wf _, ⟨fun _ _ h => by simp [extM] at h, fun _ _ h => by simp [extM] at h,
    fun _ _ h => by simp [extM] at h⟩⟩

#guard match check (tgt .pie) extProg with
  | .ok c => rangeOk c (extM ⟨0x30008⟩) ==
        [("R_AARCH64_ADR_PREL_PG_HI21 hx+0", true), ("R_AARCH64_LDST64_ABS_LO12_NC hx+0", true)] &&
      (rangeOk c (extM ⟨0x30004⟩)).map (·.2) == [true, false]
  | .error _ => false
#guard (match RelocKind.ldst64AbsLo12Nc.apply (RelocKind.ldst64AbsLo12Nc.value 0x30004 0x10004)
    (List.replicate 4 0) with | .ok _ => false | .error _ => true)
-- The premise `hext` on its own, apart from the packer's refusal: it holds for `hx` at
-- `0x30008` and fails at `0x30004`.
#guard match check (tgt .pie) extProg with
  | .ok c =>
    let f : VerifiedAsm.Encode.Fixup RelocKind :=
      { offset := 0, kind := .ldst64AbsLo12Nc, symbol := "hx", addend := 0 }
    hextOk c f 0x30008 && !hextOk c f 0x30004
  | .error _ => false

-- `Fixup.mayRelocate`: an `ABS64` to an undefined weak name of default visibility needs an
-- 8-aligned place under every code model, `nonPic` included. A shared library of a `nonPic` link
-- can define an undefined weak object, and `ld` then leaves the word to the loader (black box,
-- 2.45.1: `.8byte w` at an odd offset of `.data`, `w` weak and undefined in the executable's
-- object and defined in a shared library on the plain `ld` command line, links to an
-- `R_AARCH64_ABS64` against `w` at that odd offset, silently). A hidden one (`hw`) needs it under
-- `pie` and `pic` only: under `nonPic` `ld` resolves it statically, to 0 or the definition in the
-- link (black box, 2.42, 2.45.1 and 2.46; the checker's criterion, `Interface.dynWord`).
#guard [CodeModel.nonPic, .pie, .pic].all fun cm =>
  !loadedW cm [wk] .data 0x20001 "wk" && loadedW cm [wk] .data 0x20008 "wk"
#guard loadedW .nonPic [hw] .data 0x20001 "hw" && !loadedW .pie [hw] .data 0x20001 "hw" &&
  !loadedW .pic [hw] .data 0x20001 "hw"
-- Under `nonPic`, a word to a preemptible name needs it too, wherever the model binds it
-- (`Fixup.Loaded` does not ask); one to a name that is neither preemptible nor nullable (`ld`
-- resolves it statically, and the checker does not ask for alignment) does not.
#guard !loadedW .nonPic [ef] .data 0x20001 "ef" && loadedW .nonPic [] .data 0x20001 "zz" &&
  loadedW .nonPic [hx] .data 0x20001 "hx"
-- Nor does one to a name the program forces a canonical PLT entry or a copy relocation for
-- (`Fixup.nonPicDynamic`, the checker's `Interface.dynWord`): `ld` resolves it statically, to the entry or the copy in the
-- executable, the binding `LinkModel.Faithful`'s `cplt` and `copy` ask of the model. Without the
-- opt-in, or without the forcing reference (a writable `.data` word to `eo` does not force its
-- copy), the word is dynamic again.
#guard loadedW .nonPic [ef] rw 0x20001 "ef" (extra := [word rw 8 false "ef"]) (plt := true) &&
  !loadedW .nonPic [ef] rw 0x20001 "ef" (extra := [word rw 8 false "ef"]) &&
  loadedW .nonPic [eo] .data 0x20001 "eo" (extra := [word .rodata 8 false "eo"]) (copy := true) &&
  !loadedW .nonPic [eo] .data 0x20001 "eo" (extra := [word .data 8 false "eo"]) (copy := true)
-- A nullable name stays dynamic: `wo`, a weak object, is not copy-forced by a `.rodata` word
-- (`Symbol.copyable` excludes nullable names), and its word needs the alignment.
#guard !((prog [] [word .rodata 8 false "wo"] [wo]).relocInfo .nonPic true false ".data"
    "wo").copyForced &&
  !loadedW .nonPic [wo] .data 0x20001 "wo" (extra := [word .rodata 8 false "wo"]) (copy := true)

-- `RelocKind.Writes`: the patched word holds the value in the kind's fields, whatever the word
-- held; a word left as it was does not.
#guard (match RelocKind.abs64.apply 0x11000 (List.replicate 8 0xa5) with
    | .ok w' => decide (RelocKind.abs64.Writes 0x11000 w') | .error _ => false) &&
  !decide (RelocKind.abs64.Writes 0x11000 (List.replicate 8 0)) &&
  (match RelocKind.adrPrelPgHi21.apply 0x7000 (List.replicate 4 0xa5) with
    | .ok w' => decide (RelocKind.adrPrelPgHi21.Writes 0x7000 w') &&
        fieldBits w' 29 2 == 3 && fieldBits w' 5 19 == 1 && fieldBits w' 0 5 == 5
    | .error _ => false) &&
  (match RelocKind.ldst64AbsLo12Nc.apply 0x20008 (List.replicate 4 0xa5) with
    | .ok w' => decide (RelocKind.ldst64AbsLo12Nc.Writes 0x20008 w') && fieldBits w' 10 12 == 1
    | .error _ => false)

/-! `CheckedProgram.relocs_ok` applied, as a proof, to the scaled load of `buf` in the checked
`rangeProg`, so that a premise that no checked program can meet would fail to build here. The
kernel cannot run the checker, so two facts about its result are hypotheses, each evaluated on
the actual result by the guard before the example: relaxation keeps the symbol table, and `buf`
is at offset 8 of `.data` at the final layout. Every other premise is proved, from the check's
success and the model: the fixup is in the checked program (relaxation keeps a load as it is,
`expand_keeps`), `Wf`, `SmallModel` and `Agrees` (for every name), `LinkModel.Faithful`
(`faithful_noOptIn`), the placement, `Fixup.Loaded`, the lookup, the range and `hext`. -/

/-- With neither opt-in, and image facts with no merged names, every model meets
`LinkModel.Faithful` at every fixup: nothing is forced, and the mergeability fact asks nothing
of `noFacts`. (`Faithful` is not the image assumption: this
model need not be the image's.) -/
theorem faithful_noOptIn (cm : CodeModel) (p : AArch64Asm.Program) (M : Link.LinkModel)
    (sec : String) (f : VerifiedAsm.Encode.Fixup RelocKind) :
    M.Faithful cm false false p noFacts sec f :=
  ⟨fun h => by simp [Program.relocInfo, withForced, Program.forced] at h,
    fun h => by simp [Program.relocInfo, withForced, Program.forced] at h,
    fun _ => rfl⟩

/-- Relaxation keeps an instruction that it does not rewrite in its section. -/
theorem expand_keeps (p : AArch64Asm.Program) (r : Layout.ItemPos → Bool) {s : AArch64Asm.Section}
    (hs : s ∈ p.sections) {i : Instr} (hi : Item.kraken (.instr i) ∈ s.items)
    (hri : Layout.relaxInstr i = [i]) :
    ∃ s' ∈ (Layout.expand p r).sections, s'.name = s.name ∧ Item.kraken (.instr i) ∈ s'.items := by
  obtain ⟨si, hsi, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨ii, hii, hit⟩ := List.getElem_of_mem hi
  refine ⟨_, List.mem_map.mpr ⟨(p.sections[si], si), ?_, rfl⟩, rfl, ?_⟩
  · rw [List.mem_zipIdx_iff_getElem?]; simp [hsi]
  · refine List.mem_flatMap.mpr ⟨(p.sections[si].items[ii], ii), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]; simp [hii]
    · rw [hit]; dsimp only; split
      · rw [hri]; exact List.mem_singleton_self _
      · exact List.mem_singleton_self _

#guard match check rangeTgt rangeProg with
  | .ok c => c.program.symbols == rangeProg.symbols &&
      (Layout.finalLayout c.program).labels["buf"]? == some (".data", 8)
  | .error _ => false

example (c : CheckedProgram) (hc : check rangeTgt rangeProg = .ok c)
    (hsym : c.program.symbols = rangeProg.symbols)
    (hlab : (Layout.finalLayout c.program).labels["buf"]? = some (".data", 8)) :
    ∀ w : List UInt8, w.length = 4 → ∃ w', RelocKind.ldst64AbsLo12Nc.apply 0x20008 w = .ok w' ∧
      w'.length = 4 ∧ RelocKind.ldst64AbsLo12Nc.Writes 0x20008 w' := by
  obtain ⟨ht, hp⟩ := check_ok hc
  let ldr : Instr := ⟨.W64, .LDR .X0 (.addr (offE .X0 (.lo12 (L "buf"))))⟩
  have hi : Item.kraken (.instr ldr) ∈ (rangeProg.sections[0]'(by decide)).items :=
    List.getElem_mem (l := (rangeProg.sections[0]'(by decide)).items) (n := 1) (by decide)
  obtain ⟨s, hs, hsn, hit⟩ :=
    expand_keeps rangeProg (Layout.relaxedAt (Layout.relaxFlags rangeProg))
      (List.getElem_mem (by decide)) hi rfl
  rw [← Layout.relax] at hs; rw [← hp] at hs
  let f : VerifiedAsm.Encode.Fixup RelocKind :=
    { offset := 0, kind := .ldst64AbsLo12Nc, symbol := "buf", addend := 0 }
  have hf : f ∈ itemFixups (Item.kraken (.instr ldr)) := by decide
  have hag : (rangeM ⟨0x30008⟩).Agrees c.target.codeModel c.program.symbols := by
    intro l
    rw [ht, hsym]
    by_cases h1 : l = "buf"; · subst h1; decide
    by_cases h2 : l = "lcm"; · subst h2; decide
    by_cases h3 : l = "ef"; · subst h3; decide
    by_cases h4 : l = "wk"; · subst h4; decide
    have e1 : ("buf" == l) = false := by simpa using Ne.symm h1
    have e2 : ("lcm" == l) = false := by simpa using Ne.symm h2
    have e3 : ("ef" == l) = false := by simpa using Ne.symm h3
    have e4 : ("wk" == l) = false := by simpa using Ne.symm h4
    have e5 : (l == "ef") = false := by simpa using h3
    have e6 : (l == "wk") = false := by simpa using h4
    simp [rangeM, rangeProg, CodeModel.indirectName, CodeModel.preemptibleName, nullableName,
      bufDef, lcm, ef, wk, List.find?, e1, e2, e3, e4, e5, e6]
  have hnone : (Layout.finalLayout c.program).labels["buf"]? ≠ none := by rw [hlab]; simp
  have hfaith : (rangeM ⟨0x30008⟩).Faithful c.target.codeModel c.target.assumeCopyRelocs
      c.target.assumeCanonicalPlt c.program noFacts s.name.name f := by
    rw [ht]; exact faithful_noOptIn _ _ _ _ _
  have h := c.relocs_ok hs hit hf rfl (rangeM_wf _) hag hfaith
    (fun _ => ⟨fun ls o x hl hx => by
        rw [hlab] at hl; cases hl
        simp only [Link.LinkCore.defAddr, rangeM] at hx; cases hx; decide,
      fun _ _ _ hl => absurd hl hnone⟩)
    (rangeM_small _) rangeT 0x10004 (S := 0x20008) rfl
    ⟨by rw [hsn]; rfl, by simp [Fixup.mayRelocate, f]⟩ trivial
    (fun _ hl => absurd hl hnone)
  intro w hw
  obtain ⟨w', e, hl, hwr⟩ := h.2.2 w hw
  exact ⟨w', e, by rw [hl, hw], hwr⟩

/-! `CheckedProgram.relocs_ok` applied, as a proof, to an accepted sequence of each TLS model
(milestone 20, step 20.9) under `Link.LinkModel.sampleModel`, whose TLS lookups for `t` are
present (`TPREL` 16, the initial-exec slot at `0x30000`, the descriptor at `0x30010`): the
local-exec `:tprel_lo12_nc:` under `nonPic`, the descriptor's `add` under `pic`, and the
initial-exec `adrp` under `pic` with `iePic`. As above, the checker's result is evaluated by the
guard, not reduced; the model's premises are `sampleModel_hyps`; `t` is hidden, so the model,
which binds every name locally, agrees with the symbol table under every code model. -/

/-- `q`, then `ret`, in `.text`; the hidden TLS object `t` in `.tdata` (`td`: at its start, or
elsewhere). -/
def tlsRangeProg (q : List AArch64Asm.Item)
    (td : List AArch64Asm.Item := [Item.label "t", Item.int 8 0]) : AArch64Asm.Program :=
  { sections := [{ name := .text, items := q ++ [ret] },
      { name := .tdata, items := td }],
    symbols := [tobj "t" (v := .hidden)] }

open Link.LinkModel (sampleModel) in
/-- `sampleModel` binds every name locally, as `tlsRangeProg`'s symbol table says. -/
theorem sample_agrees (cm : CodeModel) : sampleModel.Agrees cm (tlsRangeProg []).symbols := by
  intro l
  by_cases h : l = "t"
  · subst h; cases cm <;> decide
  · have e1 : ("t" == l) = false := by simpa using Ne.symm h
    cases cm <;> simp [sampleModel, tlsRangeProg, tobj, CodeModel.indirectName, CodeModel.preemptibleName,
      nullableName, List.find?, e1]

-- Relaxation keeps the symbol table (evaluated: the hypothesis `hsym` below).
#guard [(tgt .nonPic, tlsRangeProg (le "t")), (tgt .pic, tlsRangeProg (desc "t")),
    (tgtIe .pic, tlsRangeProg (ie "t"))].all fun (t, p) =>
  match check t p with
  | .ok c => c.program.symbols == p.symbols
  | .error _ => false

open Link.LinkModel (sampleModel sampleModel_hyps) in
example (c : CheckedProgram) (hc : check (tgt .nonPic) (tlsRangeProg (le "t")) = .ok c)
    (hsym : c.program.symbols = (tlsRangeProg []).symbols) :
    ∀ w : List UInt8, w.length = 4 → ∃ w',
      RelocKind.tlsleAddTprelLo12Nc.apply (RelocKind.tlsleAddTprelLo12Nc.value 16 0x10008) w = .ok w' ∧
      w'.length = 4 ∧ RelocKind.tlsleAddTprelLo12Nc.Writes (RelocKind.tlsleAddTprelLo12Nc.value 16 0x10008) w' := by
  obtain ⟨ht, hp⟩ := check_ok hc
  let add : Instr := ⟨.W64, .ADD_e .X0 .X0 (immE (.lo12 (tp .tprel "t")))⟩
  have hi : Item.kraken (.instr add) ∈ ((tlsRangeProg (le "t")).sections[0]'(by decide)).items :=
    List.getElem_mem (l := ((tlsRangeProg (le "t")).sections[0]'(by decide)).items) (n := 2) (by decide)
  obtain ⟨s, hs, hsn, hit⟩ :=
    expand_keeps (tlsRangeProg (le "t")) (Layout.relaxedAt (Layout.relaxFlags (tlsRangeProg (le "t"))))
      (List.getElem_mem (by decide)) hi rfl
  rw [← Layout.relax] at hs; rw [← hp] at hs
  let f : VerifiedAsm.Encode.Fixup RelocKind :=
    { offset := 0, kind := .tlsleAddTprelLo12Nc, symbol := "t", addend := 0 }
  have hf : f ∈ itemFixups (Item.kraken (.instr add)) := by decide
  have hag : sampleModel.Agrees c.target.codeModel c.program.symbols := by
    rw [ht, hsym]; exact sample_agrees _
  have hfaith : sampleModel.Faithful c.target.codeModel c.target.assumeCopyRelocs
      c.target.assumeCanonicalPlt c.program noFacts s.name.name f := by
    rw [ht]; exact faithful_noOptIn _ _ _ _ _
  have h := c.relocs_ok hs hit hf rfl sampleModel_hyps.1 hag hfaith
    (fun h => absurd h (by decide)) sampleModel_hyps.2.1 (fun _ _ _ => none) 0x10008 (S := 16) rfl
    ⟨by rw [hsn]; rfl, by simp [Fixup.mayRelocate, f]⟩ (by decide)
    (fun h => absurd h (by decide))
  intro w hw
  obtain ⟨w', e, hl, hwr⟩ := h.2.2 w hw
  exact ⟨w', e, by rw [hl, hw], hwr⟩

-- The checked local-exec high part, `TLSLE_ADD_TPREL_HI12` (Codex's round 6), whose range
-- premise `hR` is a real one (`[0, 2^24)`): at `TPREL` 16, `hR` holds, and the theorem gives the
-- field's write.
open Link.LinkModel (sampleModel sampleModel_hyps) in
example (c : CheckedProgram) (hc : check (tgt .nonPic) (tlsRangeProg (le "t")) = .ok c)
    (hsym : c.program.symbols = (tlsRangeProg []).symbols) :
    RelocKind.tlsleAddTprelHi12.InRange 16 0x10004 ∧
    ∀ w : List UInt8, w.length = 4 → ∃ w',
      RelocKind.tlsleAddTprelHi12.apply (RelocKind.tlsleAddTprelHi12.value 16 0x10004) w = .ok w' ∧
      w'.length = 4 ∧ RelocKind.tlsleAddTprelHi12.Writes (RelocKind.tlsleAddTprelHi12.value 16 0x10004) w' := by
  obtain ⟨ht, hp⟩ := check_ok hc
  let add : Instr := ⟨.W64, .ADD_e .X0 .X1 (.imm { imm := .hi12 (tp .tprel "t"), shift := .S12 })⟩
  have hi : Item.kraken (.instr add) ∈ ((tlsRangeProg (le "t")).sections[0]'(by decide)).items :=
    List.getElem_mem (l := ((tlsRangeProg (le "t")).sections[0]'(by decide)).items) (n := 1) (by decide)
  obtain ⟨s, hs, hsn, hit⟩ :=
    expand_keeps (tlsRangeProg (le "t")) (Layout.relaxedAt (Layout.relaxFlags (tlsRangeProg (le "t"))))
      (List.getElem_mem (by decide)) hi rfl
  rw [← Layout.relax] at hs; rw [← hp] at hs
  let f : VerifiedAsm.Encode.Fixup RelocKind :=
    { offset := 0, kind := .tlsleAddTprelHi12, symbol := "t", addend := 0 }
  have hf : f ∈ itemFixups (Item.kraken (.instr add)) := by decide
  have hag : sampleModel.Agrees c.target.codeModel c.program.symbols := by
    rw [ht, hsym]; exact sample_agrees _
  have hfaith : sampleModel.Faithful c.target.codeModel c.target.assumeCopyRelocs
      c.target.assumeCanonicalPlt c.program noFacts s.name.name f := by
    rw [ht]; exact faithful_noOptIn _ _ _ _ _
  have hR : RelocKind.tlsleAddTprelHi12.InRange 16 0x10004 := by decide
  have h := c.relocs_ok hs hit hf rfl sampleModel_hyps.1 hag hfaith
    (fun h => absurd h (by decide)) sampleModel_hyps.2.1 (fun _ _ _ => none) 0x10004 (S := 16) rfl
    ⟨by rw [hsn]; rfl, by simp [Fixup.mayRelocate, f]⟩ hR
    (fun h => absurd h (by decide))
  refine ⟨hR, fun w hw => ?_⟩
  obtain ⟨w', e, hl, hwr⟩ := h.2.2 w hw
  exact ⟨w', e, by rw [hl, hw], hwr⟩
-- The premise is not vacuous: at `TPREL 2^24` the same field is out of range.
#guard !decide (RelocKind.tlsleAddTprelHi12.InRange (2 ^ 24) 0x10004) &&
  decide (RelocKind.tlsleAddTprelHi12.InRange (2 ^ 24 - 1) 0x10004)

open Link.LinkModel (sampleModel sampleModel_hyps) in
example (c : CheckedProgram) (hc : check (tgt .pic) (tlsRangeProg (desc "t")) = .ok c)
    (hsym : c.program.symbols = (tlsRangeProg []).symbols) :
    ∀ w : List UInt8, w.length = 4 → ∃ w',
      RelocKind.tlsdescAddLo12.apply (RelocKind.tlsdescAddLo12.value 0x30010 0x10008) w = .ok w' ∧
      w'.length = 4 ∧ RelocKind.tlsdescAddLo12.Writes (RelocKind.tlsdescAddLo12.value 0x30010 0x10008) w' := by
  obtain ⟨ht, hp⟩ := check_ok hc
  let add : Instr := ⟨.W64, .ADD_e .X0 .X0 (immE (.lo12 (tp .tlsdesc "t")))⟩
  have hi : Item.kraken (.instr add) ∈ ((tlsRangeProg (desc "t")).sections[0]'(by decide)).items :=
    List.getElem_mem (l := ((tlsRangeProg (desc "t")).sections[0]'(by decide)).items) (n := 2) (by decide)
  obtain ⟨s, hs, hsn, hit⟩ :=
    expand_keeps (tlsRangeProg (desc "t")) (Layout.relaxedAt (Layout.relaxFlags (tlsRangeProg (desc "t"))))
      (List.getElem_mem (by decide)) hi rfl
  rw [← Layout.relax] at hs; rw [← hp] at hs
  let f : VerifiedAsm.Encode.Fixup RelocKind :=
    { offset := 0, kind := .tlsdescAddLo12, symbol := "t", addend := 0 }
  have hf : f ∈ itemFixups (Item.kraken (.instr add)) := by decide
  have hag : sampleModel.Agrees c.target.codeModel c.program.symbols := by
    rw [ht, hsym]; exact sample_agrees _
  have hfaith : sampleModel.Faithful c.target.codeModel c.target.assumeCopyRelocs
      c.target.assumeCanonicalPlt c.program noFacts s.name.name f := by
    rw [ht]; exact faithful_noOptIn _ _ _ _ _
  have h := c.relocs_ok hs hit hf rfl sampleModel_hyps.1 hag hfaith
    (fun h => absurd h (by decide)) sampleModel_hyps.2.1 (fun _ _ _ => none) 0x10008 (S := 0x30010) rfl
    ⟨by rw [hsn]; rfl, by simp [Fixup.mayRelocate, f]⟩ (by decide)
    (fun h => absurd h (by decide))
  intro w hw
  obtain ⟨w', e, hl, hwr⟩ := h.2.2 w hw
  exact ⟨w', e, by rw [hl, hw], hwr⟩

open Link.LinkModel (sampleModel sampleModel_hyps) in
example (c : CheckedProgram) (hc : check (tgtIe .pic) (tlsRangeProg (ie "t")) = .ok c)
    (hsym : c.program.symbols = (tlsRangeProg []).symbols) :
    ∀ w : List UInt8, w.length = 4 → ∃ w',
      RelocKind.tlsieAdrGottprelPage21.apply (RelocKind.tlsieAdrGottprelPage21.value 0x30000 0x10000) w = .ok w' ∧
      w'.length = 4 ∧ RelocKind.tlsieAdrGottprelPage21.Writes (RelocKind.tlsieAdrGottprelPage21.value 0x30000 0x10000) w' := by
  obtain ⟨ht, hp⟩ := check_ok hc
  let add : Instr := ⟨.W64, .ADRP .X2 (.pg_hi21 (tp .gottprel "t"))⟩
  have hi : Item.kraken (.instr add) ∈ ((tlsRangeProg (ie "t")).sections[0]'(by decide)).items :=
    List.getElem_mem (l := ((tlsRangeProg (ie "t")).sections[0]'(by decide)).items) (n := 0) (by decide)
  obtain ⟨s, hs, hsn, hit⟩ :=
    expand_keeps (tlsRangeProg (ie "t")) (Layout.relaxedAt (Layout.relaxFlags (tlsRangeProg (ie "t"))))
      (List.getElem_mem (by decide)) hi rfl
  rw [← Layout.relax] at hs; rw [← hp] at hs
  let f : VerifiedAsm.Encode.Fixup RelocKind :=
    { offset := 0, kind := .tlsieAdrGottprelPage21, symbol := "t", addend := 0 }
  have hf : f ∈ itemFixups (Item.kraken (.instr add)) := by decide
  have hag : sampleModel.Agrees c.target.codeModel c.program.symbols := by
    rw [ht, hsym]; exact sample_agrees _
  have hfaith : sampleModel.Faithful c.target.codeModel c.target.assumeCopyRelocs
      c.target.assumeCanonicalPlt c.program noFacts s.name.name f := by
    rw [ht]; exact faithful_noOptIn _ _ _ _ _
  have h := c.relocs_ok hs hit hf rfl sampleModel_hyps.1 hag hfaith
    (fun h => absurd h (by decide)) sampleModel_hyps.2.1 (fun _ _ _ => none) 0x10000 (S := 0x30000) rfl
    ⟨by rw [hsn]; rfl, by simp [Fixup.mayRelocate, f]⟩ (by decide)
    (fun h => absurd h (by decide))
  intro w hw
  obtain ⟨w', e, hl, hwr⟩ := h.2.2 w hw
  exact ⟨w', e, by rw [hl, hw], hwr⟩

/-! The scaled TLS loads, `ldr x2, [x2, :gottprel_lo12:t]` (initial-exec, under `pic` with
`iePic`) and `ldr x1, [x0, :tlsdesc_lo12:t]` (the descriptor, under `pic`), through
`CheckedProgram.relocs_ok` too (Codex's review of step 20.9). Their alignment premise is the
slot's or the descriptor's, both 8-aligned in the model, not the TLS object's: here `t` is at
offset 4 of `.tdata`, at `0x20004` in `tlsM` (`sampleModel` but for that address), which is not
8-aligned. The placement premise `PlacedFor` holds (`t`'s address minus its offset is 8-aligned),
and `hext` is vacuous, since `t` is a label. -/

/-- `.tdata` with `t` at offset 4. -/
def tdOff4 : List AArch64Asm.Item := [Item.int 4 0, Item.label "t", Item.int 8 0]

/-- `sampleModel` with `t` defined at `0x20004`. -/
def tlsM : Link.LinkModel :=
  { Link.LinkModel.sampleModel with
    localDef := fun l => if l == "t" then some { Link.LinkModel.sampleDef with addr := 0x20004 } else none
    sel := fun l => if l == "t" then some { Link.LinkModel.sampleDef with addr := 0x20004 } else none }

theorem tlsM_hyps : tlsM.Wf ∧ LinkModel.SmallModel tlsM := by
  obtain ⟨_, hsm, _⟩ := Link.LinkModel.sampleModel_hyps
  exact ⟨⟨fun _ _ => rfl, fun _ h => by simp [tlsM, Link.LinkModel.sampleModel] at h,
      fun _ h => by simp [tlsM, Link.LinkModel.sampleModel] at h⟩,
    ⟨hsm.gotAlign, hsm.gottprelAlign, hsm.tlsdescAlign⟩⟩

-- The checker accepts both, keeps the symbols, and lays `t` out at offset 4; `t`'s address in
-- the model is not 8-aligned.
#guard [(tgtIe .pic, tlsRangeProg (ie "t") tdOff4), (tgt .pic, tlsRangeProg (desc "t") tdOff4)].all
  fun (t, p) => match check t p with
    | .ok c => c.program.symbols == p.symbols &&
        (Layout.finalLayout c.program).labels["t"]? == some (".tdata", 4)
    | .error _ => false
#guard (0x20004 : Int) % 8 != 0

example (c : CheckedProgram) (hc : check (tgtIe .pic) (tlsRangeProg (ie "t") tdOff4) = .ok c)
    (hsym : c.program.symbols = (tlsRangeProg []).symbols)
    (hlab : (Layout.finalLayout c.program).labels["t"]? = some (".tdata", 4)) :
    ∀ w : List UInt8, w.length = 4 → ∃ w',
      RelocKind.tlsieLd64GottprelLo12Nc.apply (RelocKind.tlsieLd64GottprelLo12Nc.value 0x30000 0x10004) w = .ok w' ∧
      w'.length = 4 ∧ RelocKind.tlsieLd64GottprelLo12Nc.Writes (RelocKind.tlsieLd64GottprelLo12Nc.value 0x30000 0x10004) w' := by
  obtain ⟨ht, hp⟩ := check_ok hc
  let ld : Instr := ⟨.W64, .LDR (.low (.reg .X2) .W64) (.addr (offE (.low (.reg .X2) .W64) (.lo12 (tp .gottprel "t"))))⟩
  have hi : Item.kraken (.instr ld) ∈ ((tlsRangeProg (ie "t") tdOff4).sections[0]'(by decide)).items :=
    List.getElem_mem (l := ((tlsRangeProg (ie "t") tdOff4).sections[0]'(by decide)).items) (n := 1) (by decide)
  obtain ⟨s, hs, hsn, hit⟩ :=
    expand_keeps (tlsRangeProg (ie "t") tdOff4) (Layout.relaxedAt (Layout.relaxFlags (tlsRangeProg (ie "t") tdOff4)))
      (List.getElem_mem (by decide)) hi rfl
  rw [← Layout.relax] at hs; rw [← hp] at hs
  let f : VerifiedAsm.Encode.Fixup RelocKind :=
    { offset := 0, kind := .tlsieLd64GottprelLo12Nc, symbol := "t", addend := 0 }
  have hf : f ∈ itemFixups (Item.kraken (.instr ld)) := by decide
  have hag : tlsM.Agrees c.target.codeModel c.program.symbols := by
    rw [ht, hsym]; exact sample_agrees _
  have hfaith : tlsM.Faithful c.target.codeModel c.target.assumeCopyRelocs
      c.target.assumeCanonicalPlt c.program noFacts s.name.name f := by
    rw [ht]; exact faithful_noOptIn _ _ _ _ _
  have hnone : (Layout.finalLayout c.program).labels["t"]? ≠ none := by rw [hlab]; simp
  have h := c.relocs_ok hs hit hf rfl tlsM_hyps.1 hag hfaith
    (fun _ => ⟨fun ls o x hl hx => by
        rw [hlab] at hl; cases hl
        simp only [Link.LinkCore.defAddr, tlsM] at hx; cases hx; decide,
      fun _ _ _ hl => absurd hl hnone⟩)
    tlsM_hyps.2 (fun _ _ _ => none) 0x10004 (S := 0x30000) rfl
    ⟨by rw [hsn]; rfl, by simp [Fixup.mayRelocate, f]⟩ (by decide)
    (fun _ hl => absurd hl hnone)
  intro w hw
  obtain ⟨w', e, hl, hwr⟩ := h.2.2 w hw
  exact ⟨w', e, by rw [hl, hw], hwr⟩

example (c : CheckedProgram) (hc : check (tgt .pic) (tlsRangeProg (desc "t") tdOff4) = .ok c)
    (hsym : c.program.symbols = (tlsRangeProg []).symbols)
    (hlab : (Layout.finalLayout c.program).labels["t"]? = some (".tdata", 4)) :
    ∀ w : List UInt8, w.length = 4 → ∃ w',
      RelocKind.tlsdescLd64Lo12.apply (RelocKind.tlsdescLd64Lo12.value 0x30010 0x10004) w = .ok w' ∧
      w'.length = 4 ∧ RelocKind.tlsdescLd64Lo12.Writes (RelocKind.tlsdescLd64Lo12.value 0x30010 0x10004) w' := by
  obtain ⟨ht, hp⟩ := check_ok hc
  let ld : Instr := ⟨.W64, .LDR (.low (.reg .X1) .W64) (.addr (offE .X0 (.lo12 (tp .tlsdesc "t"))))⟩
  have hi : Item.kraken (.instr ld) ∈ ((tlsRangeProg (desc "t") tdOff4).sections[0]'(by decide)).items :=
    List.getElem_mem (l := ((tlsRangeProg (desc "t") tdOff4).sections[0]'(by decide)).items) (n := 1) (by decide)
  obtain ⟨s, hs, hsn, hit⟩ :=
    expand_keeps (tlsRangeProg (desc "t") tdOff4) (Layout.relaxedAt (Layout.relaxFlags (tlsRangeProg (desc "t") tdOff4)))
      (List.getElem_mem (by decide)) hi rfl
  rw [← Layout.relax] at hs; rw [← hp] at hs
  let f : VerifiedAsm.Encode.Fixup RelocKind :=
    { offset := 0, kind := .tlsdescLd64Lo12, symbol := "t", addend := 0 }
  have hf : f ∈ itemFixups (Item.kraken (.instr ld)) := by decide
  have hag : tlsM.Agrees c.target.codeModel c.program.symbols := by
    rw [ht, hsym]; exact sample_agrees _
  have hfaith : tlsM.Faithful c.target.codeModel c.target.assumeCopyRelocs
      c.target.assumeCanonicalPlt c.program noFacts s.name.name f := by
    rw [ht]; exact faithful_noOptIn _ _ _ _ _
  have hnone : (Layout.finalLayout c.program).labels["t"]? ≠ none := by rw [hlab]; simp
  have h := c.relocs_ok hs hit hf rfl tlsM_hyps.1 hag hfaith
    (fun _ => ⟨fun ls o x hl hx => by
        rw [hlab] at hl; cases hl
        simp only [Link.LinkCore.defAddr, tlsM] at hx; cases hx; decide,
      fun _ _ _ hl => absurd hl hnone⟩)
    tlsM_hyps.2 (fun _ _ _ => none) 0x10004 (S := 0x30010) rfl
    ⟨by rw [hsn]; rfl, by simp [Fixup.mayRelocate, f]⟩ (by decide)
    (fun _ hl => absurd hl hnone)
  intro w hw
  obtain ⟨w', e, hl, hwr⟩ := h.2.2 w hw
  exact ⟨w', e, by rw [hl, hw], hwr⟩

-- The model's premises, for both: proved.
example : (rangeM ⟨0x30008⟩).Wf ∧ LinkModel.SmallModel (rangeM ⟨0x30008⟩) ∧
    (rangeM ⟨0x30004⟩).Wf ∧ LinkModel.SmallModel (rangeM ⟨0x30004⟩) :=
  ⟨rangeM_wf _, rangeM_small _, rangeM_wf _, rangeM_small _⟩
example : (optM true).Wf ∧ (optM false).Wf := ⟨optM_wf _, optM_wf _⟩

end Range

/-! ## Linked fragments and guarded runs (`AArch64Asm.Linked`, `AArch64Asm.Guarded`) -/

section Resolver

-- The syntactic resolver check: a `:got:` operand (in `adrp` and in the `ldr` offset) or a
-- data word with a modifier fails it; `bl` to a label or a resolved displacement passes.
#guard !resolverFreeB (Link.Seq.gotCall "f" ".Lskip")
#guard !resolverFreeB [.word 8 (.sym .got "f")]
#guard resolverFreeB (Link.Seq.blRel 8)
#guard resolverFreeB (Link.Seq.blRel (-4))
#guard resolverFreeB (Link.Seq.bl "f")
#guard resolverFreeB (Feasibility.Frame.prologue 16)

-- It is sound: the feasibility prologue, at a concrete size, is resolver-free.
example : ResolverFree machine (Feasibility.Frame.prologue 16) :=
  resolverFree_of_resolverFreeB (by decide)

example : ResolverFree machine (Link.Seq.blRel 8) := resolverFree_of_resolverFreeB (by decide)

-- The lookup interface (`ResolverMachine.Key`, `refs`): a directive's keys are the modifier and
-- symbol of each `ConstExpr.sym` in it, so a page and a low-12 reference of one symbol share a
-- key; a `BLR_tlsdesc` marker gives its descriptor's key; labels, plain constants and a plain
-- `blr` give none.
#guard (directiveRefs (.instr ⟨.W64, .ADRP .X0 (.pg_hi21 (.sym .gottprel "t"))⟩)) ==
    [(.gottprel, "t")] &&
  (directiveRefs (.instr ⟨.W64, .LDR .X0 (.addr ⟨.X0, .imm ⟨.lo12 (.sym .gottprel "t"), none⟩⟩)⟩))
    == [(.gottprel, "t")] &&
  (directiveRefs (.instr ⟨.W64, .ADD_e .X2 .X3
    (.imm ⟨.lo12 (.add (.sym .tprel "t") (.int64 16)), .S0⟩)⟩)) == [(.tprel, "t")] &&
  directiveRefs (.word 8 (.sym .got "f")) == [(.got, "f")] &&
  directiveRefs (.instr ⟨.W64, .BL (.label "f")⟩) == [] && directiveRefs (.label "f") == [] &&
  directiveRefs (.instr ⟨.W64, .BLR_tlsdesc "t" .X1⟩) == [(.tlsdesc, "t")] &&
  directiveRefs (.instr ⟨.W64, .BLR .X1⟩) == []
-- A descriptor sequence's four references, the marker's included, are all one key.
#guard (([.instr ⟨.W64, .ADRP .X0 (.pg_hi21 (.sym .tlsdesc "t"))⟩,
    .instr ⟨.W64, .LDR .X1 (.addr ⟨.X0, .imm ⟨.lo12 (.sym .tlsdesc "t"), none⟩⟩)⟩,
    .instr ⟨.W64, .ADD_e .X0 .X0 (.imm ⟨.lo12 (.sym .tlsdesc "t"), .S0⟩)⟩,
    .instr ⟨.W64, .BLR_tlsdesc "t" .X1⟩] : List Kraken.AArch64.Directive).flatMap directiveRefs) ==
  [(.tlsdesc, "t"), (.tlsdesc, "t"), (.tlsdesc, "t"), (.tlsdesc, "t")]
example : progRefs (M := machine) (Link.Seq.gotCall "f" ".Lskip") =
    (Link.Seq.gotCall "f" ".Lskip").flatMap directiveRefs := rfl
#guard (Link.Seq.gotCall "f" ".Lskip").flatMap directiveRefs == [(.got, "f"), (.got, "f")]

-- Agreement (`AgreesOn`) needs present lookups: `sampleModel`'s resolver agrees with itself on
-- `t`'s three TLS keys, which it has, and on nothing that it lacks.
example : AgreesOn (M := machine) Link.LinkModel.sampleModel.resolver
    Link.LinkModel.sampleModel.resolver [(.tprel, "t"), (.gottprel, "t"), (.tlsdesc, "t")] :=
  AgreesOn.of_eq rfl fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> rfl
example (R : Kraken.AArch64.SymbolResolver) :
    ¬ AgreesOn (M := machine) R Link.LinkModel.sampleModel.resolver [(.tprel, "u")] :=
  fun h => by
    have := (h _ List.mem_cons_self).1
    change (Link.LinkModel.sampleModel.tprel "u").isSome = true at this
    simp [Link.LinkModel.tprel, VerifiedAsm.Link.LinkCore.tpoff, Link.LinkModel.sampleModel] at this

-- Calls are `BL`, `BLR` and `BLR_tlsdesc`; not `B`, `BR` or `RET`.
#guard isCall (.instr ⟨.W64, .BL (.label "f")⟩)
#guard isCall (.instr ⟨.W64, .BLR (.low (.reg .X16) .W64)⟩)
#guard isCall (.instr ⟨.W64, .BLR_tlsdesc "x" (.low (.reg .X1) .W64)⟩)
#guard !isCall (.instr ⟨.W64, .B (.label "f")⟩)
#guard !isCall (.instr ⟨.W64, .BR (.low (.reg .X16) .W64)⟩)
#guard !isCall (.instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩)
#guard !isCall (.label "f")
#guard noCalls machine (Feasibility.Frame.prologue 16)
#guard noCalls machine (Feasibility.Frame.epilogue 16)
#guard !noCalls machine (Link.Seq.gotCall "f" ".Lskip")
#guard !noCalls machine (Link.Seq.blRel 8)

-- A verified fragment (the empty one of `A64ProgramTests`) as a linked one: no externs, and it
-- falls through.
def emptyL : AArch64Asm.Linked Unit := A64ProgramTests.emptyV.toLinked fun _ h => by cases h

example : emptyL.externs = [] ∧ emptyL.prog = [] := ⟨rfl, rfl⟩
example : emptyL.FallsThrough := A64ProgramTests.emptyV.toLinked_fallsThrough _

-- A call-free specification is a guarded one, for any guard.
example [l : Kraken.WellFormedLayout ([] : Kraken.AArch64.Program)] :
    GSpec machine (fun s => s.regs.SP % 16 = 0) [] (fun _ => True) (fun s s' => s' = s) :=
  GSpec.of_noCalls rfl _ (FragmentSpec.nil machine (l := l) _)

end Resolver

end A64LinkTests
