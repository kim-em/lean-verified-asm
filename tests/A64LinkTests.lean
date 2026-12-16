/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Interface
import AArch64Asm.Json.Program
import A64ProgramTests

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

-- `kindOk`: a remote name only through the GOT, a branch or `ABS64`; `ABS32` only `nonPic`.
#guard [Encode.RelocKind.adrGotPage, .ld64GotLo12Nc, .abs64, .call26, .jump26].all
  (CodeModel.kindOk .pic true)
#guard [Encode.RelocKind.adrPrelPgHi21, .addAbsLo12Nc, .ldst64AbsLo12Nc, .abs32, .prel32, .prel64,
    .condbr19, .tstbr14, .adrPrelLo21].all (!CodeModel.kindOk .nonPic true ·)
#guard CodeModel.kindOk .nonPic false .abs32 && !CodeModel.kindOk .pie false .abs32 &&
  CodeModel.kindOk .pie false .prel32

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
#guard (litLd.relocErrors .nonPic false false).map (·.2) == [.unencoded ".Ld"]
#guard !(checkErrors {} litLd).isEmpty

-- A data word naming a symbol outside the modelled shapes (`.2byte g`, for which GNU `as` emits
-- `R_AARCH64_ABS16`) is reported by the standalone link checker too; `check` refuses it
-- structurally.
def word2 : AArch64Asm.Program := prog [] [{ name := .data, items := [wordAt 2 (L "g")] }]
#guard (word2.relocErrors .pic false false).map (·.2) == [.unencoded "g"]
#guard (Interface.checkLink (tgt .pic) word2 (Interface.names word2)
  (Layout.finalLayout word2)).any (·.isUnencoded)
#guard !(checkErrors (tgt .pic) word2).isEmpty && !(checkErrors (tgt .pic) word2).any (·.isUnencoded)
-- So is every word outside the modelled shapes, whatever it names: `.4byte .` names no label (GNU
-- `as` emits `R_AARCH64_ABS32` against the section symbol).
def wordDot : AArch64Asm.Program :=
  prog [] [{ name := .data, items := [wordAt 4 .before_current_instruction] }]
#guard (wordDot.relocErrors .pic false false).map (·.2) == [.unencoded ""]
#guard !(checkErrors (tgt .pic) wordDot).isEmpty
-- A difference of labels, which `as` folds, is not.
#guard ((prog [] [{ name := .data, items := [wordAt 2 (.sub (L "h") (L "g"))] }]).relocErrors
  .pic false false).isEmpty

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
#guard ((prog [] [word nl 4 true "ef"]).relocErrors .nonPic false true).map (·.2) ==
  [.kind "ef" "R_AARCH64_PREL32"]
#guard ((prog [] [word nl 4 true "ef", word .data 8 false "ef"]).relocErrors .nonPic false true).isEmpty
#guard verdicts (prog [] [word nl 4 true "ef"]) (plt := true) == [false, false, false]

-- A checked program passes the link checker (`CheckedProgram.checkLink`), so its relocations
-- are allowed.
#guard match check (tgt .nonPic (copy := true) (plt := true))
    (prog (adrpAdd "eo" ++ adrpAdd "ef" ++ got "wk" ++ call "ef")) with
  | .ok c => (c.program.relocErrors .nonPic true true).isEmpty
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
#guard (errText (prog ([blAt "wf" 0, blAt "wf" 4] ++ wfBody) [] [wfn .weak]) (tgt .nonPic)).all
  fun e => e.endsWith "holding its address plus the addend)"
#guard (verdicts (prog ([blAt "wf" 0, blAt "wf" 4] ++ wfBody) [] [wfn .global])).take 2 ==
  [true, true]

end A64LinkTests
