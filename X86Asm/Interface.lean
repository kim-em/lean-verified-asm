/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Diagnostics
public import X86Asm.Check
public import X86Asm.Link.Relocs
public import X86Asm.Program.LandingPads
public import X86Asm.Json.Program
public import X86Asm.Program.Hardening
public import X86Asm.Frame.Code
public import X86Asm.Peephole.Pass
public import X86Asm.Elf.Object

/-!
# The phase-safe API

```
check        : Target → Program → Except (Array Error) CheckedProgram
print        : CheckedProgram → (opts : PrintOptions := {}) → String
emit         : Target → Program → (peephole : Bool := false) → (opts : PrintOptions := {}) →
                 Except (Array Error) String
emitJson     : Target → String → (peephole : Bool := false) → (opts : PrintOptions := {}) →
                 Except (Array String) String
encodeObject : CheckedProgram → Except Error ByteArray
emitObject   : Target → Program → (peephole : Bool := false) → Except (Array Error) ByteArray
peephole     : CheckedProgram → (cfg : Peephole.Config := {}) → CheckedProgram
```

A `Target` says what the output is for: the code model, the enabled CPU features, CET, and
the hardening options. `check` runs every checker the library has, and only a program that
passes them all becomes a `CheckedProgram` (which carries the proof that `checkErrors` found
nothing, so no other program can become one); `print` writes it as GNU `as` source. Decoded JSON
(`Program.fromJson`) goes through the same `check`.

`check` reuses the existing checkers, in this order, and reports every error it finds:

1. the structural checker `Program.check` (sections, items, labels, symbols, references, line
   information, CFI);
2. the instruction checker `checkInstr` on every instruction: encodable, with its CPU features
   enabled (`Target.features`);
3. the short-branch check `branchRangeErrors`: a `jrcxz` (the one branch with only an 8-bit
   displacement) to a label of its own section entry must reach it at any layout GNU `as` can
   choose (see below);
4. the link checker `Program.checkLink` under `Target.codeModel` (code-model rules and the
   emitted relocations; `Target.iePic` allows initial-exec TLS in shared libraries, and
   `Target.assumeCopyRelocs` direct references to copyable data under `nonPic`, and
   `Target.assumeCanonicalPlt` direct references to the addresses of extern functions);
5. under `Target.cet`, the landing-pad check `Program.checkLandingPads` for `cetLandingPads`;
6. under `Target.stackProtector`, the stack-protector shape check `Hardening.protectorIssues`:
   every `ret` is guarded by a canary check that branches to a call of `__stack_chk_fail`
   (`Error.stackProtector`). The library cannot add protection to code it is given; a Lean
   backend gets it by building its frames with `Target.frame` (which sets
   `FrameConfig.stackProtector`) and `Frame.functionWith` with `Target.fnOptions`.

`print` declares IBT in the `.note.gnu.property` note under `Target.cet`, and SHSTK as well
exactly when the shadow-stack check `Hardening.shstkCompatible` finds every function
compatible (`docs/ASM-x86_64.md`, "Hardening"; `CheckedProgram.ibt_bit_iff`, `shstk_bit_iff`;
an omitted SHSTK bit's reasons are `CheckedProgram.markNotes`, which the CLI prints as notes), and writes undefined functions `STT_FUNC`
(`typedImports`) exactly under `Target.typedImports` (`nonPic` with `assumeCanonicalPlt`). These
two `PrintOptions` fields (`featureAnd`, `typedImports`) are the target's: whatever `opts`
says for them is ignored; `encodeObject` writes the same. The caller controls the others
(`declsAtUse`, `docs/ASM.md`, "Printing").

**Short branches.** `as` picks the short or near form of every `jmp`/`jcc` to a label (it
relaxes them), but `jrcxz` has only the short form, and `as` rejects it when the target is out of
reach. `branchRangeErrors` bounds the distance from above: every item between the `jrcxz` and its
target counts with its largest size (`maxSize`, sharing `instrMaxSize` with the link checker):
an instruction as 15 bytes (`maxInstrLength`, the architectural limit, whatever encoding `as`
picks) except a `jrcxz`/`jecxz` in between, 2/3 bytes, data at its size, `.p2align k` as
`2 ^ k - 1` bytes of padding; the `jrcxz` itself counts at its own length (2 bytes, 3 for
`jecxz`). The bound must fit the displacement: at most 127 bytes forward
(from the end of the `jrcxz`), 128 backward. A target defined in another entry of the same
section (`as` concatenates them) has no bound here and is refused; a target in another section
is the link checker's (`narrowReference`).

**CET landing pads.** Under `Target.cet` the output declares IBT, so every place a tracked
(non-`notrack`) indirect `jmp`/`call` can reach must start with `endbr64`. The guarantee is
syntactic and limited: the checker cannot follow values through registers and memory, so it
refuses the address forms below and requires `endbr64` at address-taken code labels; the IBT
note means the program passed these checks. Of the inferred targets, only labels defined in
this program's executable sections (`codeLabels`) are checked: references to external symbols,
with or without an addend, are not. Explicit `Target.landingPads` entries are always required,
even when undefined or not in a code section (`missingLandingPad`). First,
`unnamedCodeAddresses` refuses the ways of forming a code address without naming its label: a
`%rip`-relative operand with a literal displacement, `label + k` (`k ≠ 0`) for a code label (in
an operand or an absolute data word), a PC-relative data word `l + k - .` to a code label unless
it is `k` bytes past the last label `L` before it (then it is the jump-table entry `l - L`), and
a tracked indirect branch through a numeric absolute address (not `%fs:`/`%gs:`-relative). Not
covered: destinations loaded from run-time state (a `%fs:`/`%gs:` callback slot, memory
written at run time), which name no label.
**Assumption:** a jump-table word `l - L` is dispatched as `L + word`, reaching `l`; the checker
cannot verify the dispatch code of a program given as JSON (a dispatch that added the word's own
address would reach `l + k`). `Jump.table` dispatches satisfy it by construction: its proved
contract `Jump.table_jumps` says the dispatch jumps to the indexed label. Integer constants are not
addresses: code that makes a code address out of a number, or by arithmetic on an address, is
outside the check. Then a landing pad is required at every label of a code section that could
be a target (`cetLandingPads`):

* `Target.landingPads`, the labels the caller knows its branches reach (none from the CLI);
* every global or weak symbol defined at a label of a code section (code elsewhere may branch to
  it indirectly);
* every label of a code section whose address the program takes: referred to by a data word, or
  by an instruction other than as a direct `call`/`jmp`/`jcc`/`jrcxz` target.

This over-approximates: the cases of a `notrack` jump table are address-taken, so they need
`endbr64` too under `Target.cet` (`Jump.Cet.endbr` provides it).

`encodeObject` writes the checked program as an ELF relocatable object directly
(`Program.encodeObject`, `X86Asm.Elf.Object`; `docs/ASM-x86_64.md`, "Direct ELF output"): the
object `as` makes from `print`'s source, with the same CET note. `emitObject` is `check`, then
`encodeObject`.

This file is not a `module`: the instruction and link checkers it calls are in files that are
not modules yet (`X86Asm.Check`, `X86Asm.Link.Relocs`).
-/

@[expose] public section
open VerifiedAsm

namespace X86Asm

/-- What the output is for. -/
structure Target where
  /-- Non-PIC executable, PIE, or shared library (`--pie`, `--pic`); always the small model. -/
  codeModel : CodeModel := .nonPic
  /-- The optional CPU features instructions may use (`--features=`). -/
  features : FeatureSet := []
  /-- Intel CET (`--cet`): emit the property note (IBT, and SHSTK when the shadow-stack check
  passes), and require landing pads (`cetLandingPads`). -/
  cet : Bool := false
  /-- Labels the program's tracked indirect branches reach (checked under `cet`). -/
  landingPads : List Kraken.Label := []
  /-- Allow initial-exec TLS in shared libraries (it needs static TLS space). -/
  iePic : Bool := false
  /-- Under `nonPic`, let direct references to extern data objects and common symbols rely on
  copy relocations, as GCC's `-no-pie` code does (`--assume-copy-relocs`; off by default).
  Whether `ld` makes the copy is a property of the whole link, which the checker cannot see:
  the user guarantees the contract of *Copy relocations* in `docs/ASM-x86_64.md`. -/
  assumeCopyRelocs : Bool := false
  /-- Under `nonPic`, let direct references to extern functions (their addresses, as in
  `movq $f, %rax`) rely on canonical PLT entries, as GCC's `-no-pie` code does
  (`--assume-canonical-plt`; off by default). Whether `ld` makes the function's PLT entry its
  address in every module is a property of the whole link, which the checker cannot see: the
  user guarantees the contract of *Canonical PLT entries* in `docs/ASM-x86_64.md`. -/
  assumeCanonicalPlt : Bool := false
  /-- Require stack-protector code (`--stack-protector`): every `ret` must be guarded by a
  canary check (`Hardening.protectorIssues`). -/
  stackProtector : Bool := false
  deriving Repr, Inhabited

/-- Why `check` refuses a program. -/
inductive Error where
  /-- An error of the structural, link or landing-pad checker. -/
  | program (e : CheckError)
  /-- An instruction the instruction checker rejects. -/
  | instr (pos : Pos) (e : InstrCheckError)
  /-- A `jrcxz` that may not reach its target: `bound` is the largest distance at any layout,
  `none` when the target is in another entry of the same section. -/
  | branchRange (pos : Pos) (target : Kraken.Label) (bound : Option Nat)
  /-- Under CET, an address in code the landing-pad check cannot name (`what` says which). -/
  | unnamedCodeAddress (pos : Pos) (what : String)
  /-- A target option the library does not support yet. -/
  | unsupported (what : String)
  /-- Under `Target.stackProtector`, code without the canary check (`what` says which). -/
  | stackProtector (pos : Pos) (what : String)
  /-- The object writer cannot write the program (`what` says why; not expected for a checked
  program). -/
  | object (what : String)
  deriving Repr

instance : ToString Error where
  toString
    | .program e => s!"{e.pos.describe}: {e.kind.describe}"
    | .instr p e => s!"{p.describe}: {e}"
    | .branchRange p l (some b) => s!"{p.describe}: jrcxz to {repr l}: the target may be {b} \
        bytes away, beyond the 8-bit displacement (127 forward, 128 backward)"
    | .branchRange p l none => s!"{p.describe}: jrcxz to {repr l}: the target is in another \
        entry of the same section, so its distance is not known"
    | .unnamedCodeAddress p w => s!"{p.describe}: under CET, {w}; the landing-pad check \
        cannot tell what a tracked indirect branch reaches through it"
    | .unsupported w => s!"not yet supported: {w}"
    | .stackProtector p w => s!"{p.describe}: under --stack-protector, {w}"
    | .object w => s!"cannot write the object: {w}"

namespace Interface

/-- Every instruction with its position. -/
def instrs (p : Program) : List (Pos × Instr) :=
  p.sections.zipIdx.flatMap fun (s, si) =>
    s.items.zipIdx.filterMap fun
      | (.kraken (.instr i), ii) => some (.item si ii, i)
      | _ => none

/-- The instruction checker's errors. -/
def instrErrors (fs : FeatureSet) (p : Program) : List Error :=
  (instrs p).filterMap fun (pos, i) =>
    match checkInstr fs i with
    | .ok _ => none
    | .error e => some (.instr pos e)

/-- The names an instruction refers to other than as a direct branch target. -/
def addressRefs (i : Instr) : List Kraken.Label :=
  match i with
  | .regular _ _ (.call (.rel _) _) _ | .regular _ _ (.jmp (.rel _) _) _
  | .regular _ _ (.jcc ..) _ | .regular _ _ (.jrcxz _) _ => []
  | _ => X86.instrRefs i

/-- The names whose address the program takes: referred to by a data word, or by an instruction
other than as a direct branch target. -/
def addressTaken (p : Program) : List Kraken.Label :=
  p.sections.flatMap fun s => s.items.flatMap fun
    | .kraken (.instr i) => addressRefs i
    | .kraken (.word _ e) => X86.constRefs e
    | _ => []

/-- The labels defined in code sections. -/
def codeLabels (p : Program) : Std.HashSet Kraken.Label :=
  p.sections.foldl (init := {}) fun m s =>
    if s.name.isCode then
      s.items.foldl (init := m) fun m it => match it with
        | .kraken (.label l) => m.insert l
        | _ => m
    else m

/-- The architectural maximum length of an instruction (SDM Vol. 2A, 2.3.11): whatever form GNU
`as` picks, an instruction is at most this long. -/
def maxInstrLength : Nat := 15

/-- The largest number of bytes an item can take (see the module documentation): an instruction
`instrMaxSize` (`maxInstrLength` = 15, a `jrcxz` 2 bytes and a `jecxz` 3, as in the link
checker's `Item.maxSize`), data exactly, `.p2align k` at most `2 ^ k - 1` bytes of padding (an alignment
beyond `maxLog2Align` is refused by the structural checker; it counts as `2 ^ maxLog2Align`, so
no huge power is computed). -/
def maxSize : Item → Nat
  | .kraken (.instr i) => instrMaxSize i
  | .kraken (.label _) | .loc .. | .cfi _ | .comment _ | .comm _ | .tlsdescCall _ => 0
  | .kraken (.byteArray b) => b.size
  | .kraken (.word n _) => n
  | .zero n => n
  | Item.align k _ => if k ≤ maxLog2Align then 2 ^ k - 1 else 2 ^ maxLog2Align

/-- The short-branch errors of one section entry (`si`); `defined l` is the section entry and
item index of `l`'s first definition. -/
def sectionBranchErrors (si : Nat) (sec : Section)
    (defined : Kraken.Label → Option (Nat × Nat)) (entryName : Nat → Option SectionName) :
    List Error :=
  -- The branch and its own length: `jrcxz` is `E3 rel8`, `jecxz` (32-bit address size)
  -- `67 E3 rel8`.
  let jumps := sec.items.zipIdx.filterMap fun
    | (.kraken (.instr (.regular aw _ (.jrcxz l) _)), ii) => some (ii, l, if aw == .W32 then 3 else 2)
    | _ => none
  if jumps.isEmpty then [] else
  -- `ends[k]` is the largest offset of the end of item `k - 1`.
  let ends := (sec.items.foldl (init := #[0]) fun a it => a.push (a.back! + maxSize it))
  jumps.filterMap fun (ii, l, len) =>
    match defined l with
    | some (sj, ti) =>
      if sj == si then
        if ii < ti then
          let d := ends[ti]! - ends[ii + 1]!
          if d ≤ 127 then none else some (.branchRange (.item si ii) l (some d))
        else
          -- From the target to the end of the branch, the branch at its own length.
          let d := ends[ii]! - ends[ti]! + len
          if d ≤ 128 then none else some (.branchRange (.item si ii) l (some d))
      else if entryName sj == some sec.name then some (.branchRange (.item si ii) l none)
      else none
    | none => none

/-- Every label's first definition: its section entry and item index. -/
def labelIndex (p : Program) : Std.HashMap Kraken.Label (Nat × Nat) :=
  p.sections.zipIdx.foldl (init := {}) fun m (s, si) =>
    s.items.zipIdx.foldl (init := m) fun m (it, ii) =>
      match it with
      | .kraken (.label l) => if m.contains l then m else m.insert l (si, ii)
      | _ => m

/-- The entry has a `jrcxz`. -/
def hasJrcxz (s : Section) : Bool :=
  s.items.any fun
    | .kraken (.instr (.regular _ _ (.jrcxz _) _)) => true
    | _ => false

/-- **The short-branch check** (see the module documentation). Linear when no entry has a
`jrcxz`; otherwise one label index, and one pass over each entry that has one. -/
def branchRangeErrors (p : Program) : List Error :=
  if !p.sections.any hasJrcxz then [] else
  let idx := labelIndex p
  let names := p.sections.toArray.map (·.name)
  p.sections.zipIdx.flatMap fun (s, si) =>
    if hasJrcxz s then sectionBranchErrors si s (idx[·]?) (names[·]?) else []

/-! ### Named code addresses under CET -/

/-- The tracked indirect `jmp`/`call` through a memory operand at a numeric absolute address
(not `%fs:`/`%gs:`-relative: a thread-local slot at a constant offset is not a fixed address). -/
def numericIndirect (i : Instr) : Bool :=
  match i with
  | .regular _ _ (.jmp (.mem a) false) _ | .regular _ _ (.call (.mem a) false) _ =>
    a.base.isNone && a.idx.isNone && a.seg.isNone && (X86.constValue a.disp).isSome
  | _ => false

/-- Why an instruction forms an address the landing-pad check cannot name (`code`: the labels
of code sections). -/
def instrUnnamed (code : Std.HashSet Kraken.Label) (i : Instr) : List String :=
  (if numericIndirect i then ["a tracked indirect branch through a numeric address"] else []) ++
  (X86.instrConsts i).filterMap fun (c, e) =>
    match c with
    | .branch | .imm8 => none
    | .rip =>
      if (X86.constRefs e).isEmpty then
        some "a %rip-relative operand with a literal displacement (an unnamed address)"
      else match e with
        | .sub t .after_current_instruction => offsetLabel t
        | t => offsetLabel t
    | _ => offsetLabel e
where
  offsetLabel (t : ConstExpr) : Option String :=
    match X86.labelAddend t with
    | some (l, a) => if a != 0 && code.contains l then
        some s!"the address {repr l} + {a} in code, not a label" else none
    | none => none

/-- The unnamed code addresses of one section entry. A PC-relative data word `l + k - .` to a
code label `l` (`k = 0` included) is allowed exactly when it is `k` bytes past the last label `L`
before it (nothing but data, zero-size items and `.p2align 0` in between): its value is then
`l - L`, the jump-table entry form `Jump.table` writes. That the dispatch adds `L` to it is an
assumption, not checked here (see the module documentation). -/
def sectionUnnamed (code : Std.HashSet Kraken.Label) (si : Nat) (sec : Section)
    (since₀ : Option Nat) : Option Nat × Array Error :=
  let step := fun (since : Option Nat) (it : Item) => match it with
    | .kraken (.label _) => some 0
    | .kraken (.byteArray b) => since.map (· + b.size)
    | .kraken (.word n _) => since.map (· + n)
    | .zero n => since.map (· + n)
    | .loc .. | .cfi _ | .comment _ | .comm _ | .tlsdescCall _ | Item.align 0 _ => since
    | .kraken (.instr _) | Item.align .. => none
  sec.items.zipIdx.foldl (init := (since₀, (#[] : Array Error)))
    fun (since, out) (it, ii) =>
      let errs : List String := match it with
        | .kraken (.instr i) => instrUnnamed code i
        | .kraken (.word n e) => match X86.wordShape n e with
          | some (.abs l a) => if a != 0 && code.contains l then
              [s!"the address {repr l} + {a} in code, not a label"] else []
          | some (.pcRel l a) => if code.contains l && (a < 0 || since != some a.toNat) then
              [s!"the relative address {repr l} + {a} - . in code, not a label"] else []
          | _ => []
        | _ => []
      (step since it, errs.foldl (init := out) fun o w => o.push (.unnamedCodeAddress (.item si ii) w))

/-- **Named code addresses** (under CET, see the module documentation). The distance from the
last label is carried from one entry of a section to the next of the same name: GNU `as`
concatenates them, so a table label ending one entry anchors the words starting the next. -/
def unnamedCodeAddresses (p : Program) : List Error :=
  let code := codeLabels p
  let (_, out) := p.sections.zipIdx.foldl
    (init := (({} : Std.HashMap String (Option Nat)), (#[] : Array Error)))
    fun (m, out) (s, si) =>
      let (since, errs) := sectionUnnamed code si s (m.getD s.name.name none)
      (m.insert s.name.name since, out ++ errs)
  out.toList

end Interface

open Interface in
/-- The labels that must be landing pads under CET (see the module documentation). -/
def Target.cetLandingPads (t : Target) (p : Program) : List Kraken.Label :=
  let code := codeLabels p
  let exported := p.symbols.filter fun s =>
    s.binding != .local && s.definition matches some (.atLabel ..) && code.contains s.name
  t.landingPads ++ exported.map (·.name) ++ (addressTaken p).filter code.contains

open Interface in
/-- Every error `check` reports (see the module documentation). -/
def checkErrors (t : Target) (p : Program) : Array Error :=
  let structural := p.check.map .program
  let instr := instrErrors t.features p
  let branch := branchRangeErrors p
  let link := (p.checkLink t.codeModel t.iePic t.assumeCopyRelocs t.assumeCanonicalPlt).map .program
  let pads := if t.cet then (p.checkLandingPads (t.cetLandingPads p)).map .program else []
  let unnamed := if t.cet then unnamedCodeAddresses p else []
  let sp := if t.stackProtector then
      (Hardening.protectorIssues p).map fun (pos, w) => Error.stackProtector pos w else []
  (structural ++ instr ++ branch ++ link ++ pads ++ unnamed ++ sp).toArray

/-- A program that passed `check` for its target: `valid`, the proof that the checkers found
nothing, is what makes one; `check` builds it. -/
structure CheckedProgram where
  target : Target
  program : Program
  /-- The proof that the checkers found nothing. -/
  valid : (checkErrors target program).isEmpty = true

/-- Run every checker (see the module documentation); the program is accepted when none
reports anything. -/
def check (t : Target) (p : Program) : Except (Array Error) CheckedProgram :=
  if h : (checkErrors t p).isEmpty = true then .ok ⟨t, p, h⟩ else .error (checkErrors t p)

/-- Whether undefined functions are written as `STT_FUNC` (`PrintOptions.typedImports`): under
`nonPic` with `assumeCanonicalPlt`, where a direct reference to a function relies on `ld` giving
it a canonical PLT entry, which it does for an `STT_FUNC` reference even when the provider's
symbol is untyped (`docs/ASM-x86_64.md`, "Canonical PLT entries"). -/
def Target.typedImports (t : Target) : Bool := t.codeModel == .nonPic && t.assumeCanonicalPlt

/-- The property-note mask of a checked program, the one `print` and `objOptions` both use:
under `Target.cet`, IBT, and SHSTK when `Hardening.shstkCompatible` holds (`X86.cetFeatureAnd`);
no note otherwise. -/
def CheckedProgram.featureAnd (c : CheckedProgram) : Option UInt32 :=
  X86.cetFeatureAnd c.target.cet (Hardening.shstkCompatible c.program c.target.codeModel)

/-- **The SHSTK bit**: under `Target.cet`, when the shadow-stack check finds nothing in the
checked program. -/
def CheckedProgram.shstkMarked (c : CheckedProgram) : Bool :=
  c.target.cet && Hardening.shstkCompatible c.program c.target.codeModel

/-- **The omitted SHSTK bit's reasons**, as note lines (`VerifiedAsm.reasonLines`, the format
AArch64's omitted BTI and PAC bits use): under `Target.cet`, the shadow-stack check's issues;
none when the bit is set or not asked for (`markNotes_eq_nil`). The CLI prints them on stderr
with exit 0 (`X86Asm.runProgram`). The positions are the checked program's: after `--peephole`,
the optimised program's. -/
def CheckedProgram.markNotes (c : CheckedProgram) : List String :=
  if c.target.cet then
    reasonLines "--cet" "SHSTK" (Hardening.shstkIssues c.program c.target.codeModel)
  else []

/-- Whether the printed note declares bit `k` (0 IBT, 1 SHSTK). -/
def CheckedProgram.noteBit (c : CheckedProgram) (k : Nat) : Prop :=
  ∃ m, c.featureAnd = some m ∧ m.toNat / 2 ^ k % 2 = 1

/-- The checked program as GNU `as` source, with the CET note under `Target.cet`: IBT, and
SHSTK when `Hardening.shstkCompatible` holds (`CheckedProgram.featureAnd`). `opts` gives the
other printing options (`PrintOptions.declsAtUse`); its `featureAnd` and `typedImports` are
ignored, since the target decides them (`typedImports`: `Target.typedImports`). -/
def print (c : CheckedProgram) (opts : PrintOptions := {}) : String :=
  c.program.print { opts with featureAnd := c.featureAnd, typedImports := c.target.typedImports }

/-- The object writer's options for a checked program: the CET note exactly as `print` writes
it (`CheckedProgram.featureAnd`), and the compilation directory recorded in the line
information. -/
def objOptions (c : CheckedProgram) (compDir : Option String := none) : Elf.ObjOptions :=
  { featureAnd := c.featureAnd, compDir, typedImports := c.target.typedImports }

/-- The checked program as an ELF relocatable object (`Program.encodeObject`), with the same
CET note as `print`. -/
def encodeObject (c : CheckedProgram) (compDir : Option String := none) :
    Except Error ByteArray :=
  match c.program.encodeObject (objOptions c compDir) with
  | .ok b => .ok b
  | .error e => .error (.object e)

/-- The CET note's mask of the shadow-stack check's result, `none` without `Target.cet`: IBT, and
SHSTK when the check found nothing (`CheckedProgram.featureAnd`). -/
def markMask (r : Option (List (Pos × String))) : Option UInt32 :=
  r.map fun is => X86.cetMask is.isEmpty

/-- The note lines of the shadow-stack check's result, `none` without `Target.cet`
(`CheckedProgram.markNotes`). -/
def markLines (r : Option (List (Pos × String))) : List String :=
  match r with
  | some is => reasonLines "--cet" "SHSTK" is
  | none => []

/-- A checked program with its CET note's mask and its omitted SHSTK bit's reasons, both from one
run of the shadow-stack check (`CheckedProgram.marked`): what the CLI writes, as source or as an
object, and prints. The fields are the mask and the notes `print`, `encodeObject` and `markNotes`
give (`featureAnd_eq`, `notes_eq`), so every theorem about those holds of them. -/
structure MarkedProgram where
  /-- The checked program. -/
  checked : CheckedProgram
  /-- The CET note's mask. -/
  featureAnd : Option UInt32
  /-- The omitted SHSTK bit's reasons, as note lines. -/
  notes : List String
  /-- The mask is `CheckedProgram.featureAnd`. -/
  featureAnd_eq : featureAnd = checked.featureAnd
  /-- The notes are `CheckedProgram.markNotes`. -/
  notes_eq : notes = checked.markNotes

/-- The checked program with its mask and notes, running the shadow-stack check once under
`Target.cet`. -/
def CheckedProgram.marked (c : CheckedProgram) : MarkedProgram :=
  let r := if c.target.cet then some (Hardening.shstkIssues c.program c.target.codeModel) else none
  { checked := c, featureAnd := markMask r, notes := markLines r,
    featureAnd_eq := by
      simp only [r, markMask, CheckedProgram.featureAnd, X86.cetFeatureAnd,
        Hardening.shstkCompatible]
      cases c.target.cet <;> rfl
    notes_eq := by
      simp only [r, markLines, CheckedProgram.markNotes]
      cases c.target.cet <;> rfl }

/-- `print` with the marked program's mask. -/
def MarkedProgram.print (m : MarkedProgram) (opts : PrintOptions := {}) : String :=
  m.checked.program.print { opts with featureAnd := m.featureAnd,
                                      typedImports := m.checked.target.typedImports }

/-- The marked program prints as its checked program does. -/
theorem MarkedProgram.print_eq (m : MarkedProgram) (opts : PrintOptions) :
    m.print opts = X86Asm.print m.checked opts := by
  unfold MarkedProgram.print X86Asm.print
  rw [m.featureAnd_eq]

/-- `encodeObject` with the marked program's mask. -/
def MarkedProgram.encodeObject (m : MarkedProgram) (compDir : Option String := none) :
    Except Error ByteArray :=
  match m.checked.program.encodeObject
      { featureAnd := m.featureAnd, compDir, typedImports := m.checked.target.typedImports } with
  | .ok b => .ok b
  | .error e => .error (.object e)

/-- The marked program's object is its checked program's. -/
theorem MarkedProgram.encodeObject_eq (m : MarkedProgram) (compDir : Option String) :
    m.encodeObject compDir = X86Asm.encodeObject m.checked compDir := by
  unfold MarkedProgram.encodeObject X86Asm.encodeObject objOptions
  rw [m.featureAnd_eq]

/-- A frame description for the target: protected under `Target.stackProtector`. -/
def Target.frame (t : Target) (cfg : Frame.FrameConfig) : Frame.FrameConfig :=
  { cfg with stackProtector := cfg.stackProtector || t.stackProtector }

/-- The function options for the target: `endbr64` under `Target.cet`, the target's code model
for the failure call. -/
def Target.fnOptions (t : Target) : Frame.FnOptions :=
  { endbr := t.cet, codeModel := t.codeModel }

/-! ## The peephole pass -/

open Interface in
/-- **Code whose numeric address escapes**, for which the peephole pass leaves the whole program
unchanged: the unnamed code addresses `unnamedCodeAddresses` reports, and `Peephole.refusesAll`:
any reference to a code label other than as the direct target of a `jmp`, `jcc` or `call` (data
words of every shape, jump tables, `lea`, immediates, memory operands, GOT references,
arithmetic), and opaque bytes in code. -/
def peepholeEscapes (p : Program) : Bool :=
  !(unnamedCodeAddresses p).isEmpty || Peephole.refusesAll p

/-- **The peephole pass** (`--peephole`; `docs/ASM-x86_64.md`, "The peephole pass"): the program
with every code chunk optimised (`Peephole.optimiseProgram`), checked again for the same
target. The program is returned unchanged when the whole program is refused
(`peepholeEscapes`) or when the optimised program does not pass `check` (a rewrite can, for
instance, change the shape the stack-protector check looks for). -/
def peephole (c : CheckedProgram) (cfg : Peephole.Config := {}) : CheckedProgram :=
  if peepholeEscapes c.program then c else
  match check c.target (Peephole.optimiseProgram cfg c.program c.target.codeModel) with
  | .ok c' => c'
  | .error _ => c

/-- **The peephole pass for the test harnesses**: under `LXA_PEEPHOLE` (`peepholeFromEnv`), the
program after `check` and `peephole`, the path `--peephole` takes; the program unchanged
otherwise. It is an error for the program not to pass `check`, unless `lenient` (then, as
`--peephole` would not see it, the program is returned unchanged). -/
def peepholeChecked (t : Target) (p : Program) (lenient : Bool := false) :
    IO Program := do
  match ← peepholeFromEnv with
  | none => return p
  | some cfg =>
    match check t p with
    | .ok c => return (peephole c cfg).program
    | .error es =>
      if lenient then return p else
      throw <| IO.userError s!"LXA_PEEPHOLE: the program does not pass check: {es.toList.take 3 |>.map toString}"

/-- `peepholeChecked` on the items of one function `name` (global, of type `function`), for the
harnesses that print functions on their own: the program has the items and the function's
symbol, and every name the items refer to without defining it is an external symbol (hidden, so
that direct references to it pass the code-model check, as they link in the harnesses). -/
def peepholeItems (t : Target) (name : String) (items : List Item) :
    IO (List Item) := do
  if (← peepholeFromEnv).isNone then return items
  let endL := s!".Lpeephole_end_{name}"
  let defined := items.filterMap fun it => match it with
    | .kraken (.label l) => some l
    | _ => none
  let refs := items.flatMap fun it => match it with
    | .kraken (.instr i) => X86.instrRefs i
    | .kraken (.word _ e) => X86.constRefs e
    | _ => []
  let ext := (refs.filter (!defined.contains ·)).eraseDups.map fun l =>
    ({ name := l, visibility := .hidden } : Symbol)
  let fn : Symbol := { name, type := .function, definition := some (.atLabel (.untilLabel endL)) }
  let p : Program :=
    { sections := [{ name := .text, items := items ++ [.kraken (.label endL)] }],
      symbols := fn :: ext }
  match (← peepholeChecked t p).sections with
  | [s] => return s.items.filter fun
    | .kraken (.label l) => l != endL
    | _ => true
  | _ => throw <| IO.userError "peepholeItems: the pass changed the sections"

/-- `check`, then `print` with `opts` (after the peephole pass under `peephole`). -/
def emit (t : Target) (p : Program) (peephole : Bool := false) (opts : PrintOptions := {}) :
    Except (Array Error) String :=
  (fun c => print (if peephole then X86Asm.peephole c else c) opts) <$> check t p

/-- `check`, then `encodeObject` (after the peephole pass under `peephole`). -/
def emitObject (t : Target) (p : Program) (compDir : Option String := none)
    (peephole : Bool := false) : Except (Array Error) ByteArray := do
  let c ← check t p
  let c := if peephole then X86Asm.peephole c else c
  match encodeObject c compDir with
  | .ok b => .ok b
  | .error e => .error #[e]

/-- Decode JSON text, then `emit`. Decoding errors are a single message. -/
def emitJson (t : Target) (s : String) (peephole : Bool := false) (opts : PrintOptions := {}) :
    Except (Array String) String :=
  match Program.fromJsonString s with
  | .error e => .error #[e]
  | .ok p => match emit t p peephole opts with
    | .ok out => .ok out
    | .error es => .error (es.map toString)

/-! ## What a checked program satisfies -/

/-- `check` accepts exactly the programs on which the checkers find nothing, and keeps the
target and program as given. -/
theorem check_ok_iff {t : Target} {p : Program} :
    (∃ c, check t p = .ok c) ↔ checkErrors t p = #[] := by
  unfold check
  split
  · rename_i h; simpa [Array.isEmpty_iff] using h
  · rename_i h; simp only [reduceCtorEq, exists_false, false_iff]; intro h'; simp [h'] at h

theorem check_ok {t : Target} {p : Program} {c : CheckedProgram} (h : check t p = .ok c) :
    c.target = t ∧ c.program = p := by
  unfold check at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- The pass keeps the target. -/
theorem peephole_target (c : CheckedProgram) (cfg : Peephole.Config) :
    (peephole c cfg).target = c.target := by
  unfold peephole
  split
  · rfl
  · split
    · rename_i hc
      exact (check_ok hc).1
    · rfl

/-- The pass returns the program, or the program optimised chunk by chunk, when the whole
program is not refused: each chunk's Kraken program is then the input's or a checked plan's
output (`Peephole.optimiseChunk_spec`), which simulates it (`Peephole.simulation`,
`Peephole.refines`). -/
theorem peephole_program (c : CheckedProgram) (cfg : Peephole.Config) :
    (peephole c cfg).program = c.program ∨
      (peepholeEscapes c.program = false ∧
        (peephole c cfg).program = Peephole.optimiseProgram cfg c.program c.target.codeModel) := by
  unfold peephole
  split
  · exact .inl rfl
  · split
    · rename_i hne _ _ hc
      exact .inr ⟨Bool.eq_false_iff.mpr hne, (check_ok hc).2⟩
    · exact .inl rfl


namespace CheckedProgram

variable (c : CheckedProgram)

theorem errors_empty : checkErrors c.target c.program = #[] := by
  have := c.valid
  simpa [Array.isEmpty_iff] using this

theorem parts : c.program.check = [] ∧
    Interface.instrErrors c.target.features c.program = [] ∧
    Interface.branchRangeErrors c.program = [] ∧
    c.program.checkLink c.target.codeModel c.target.iePic c.target.assumeCopyRelocs
      c.target.assumeCanonicalPlt = [] ∧
    (c.target.cet = true → c.program.checkLandingPads (c.target.cetLandingPads c.program) = [] ∧
      Interface.unnamedCodeAddresses c.program = []) ∧
    (c.target.stackProtector = true → Hardening.protectorIssues c.program = []) := by
  have h := c.errors_empty
  simp only [checkErrors, List.toArray_eq_iff, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hs, hi⟩, hb⟩, hl⟩, hp⟩, hu⟩, hsp⟩ := h
  refine ⟨hs, hi, hb, hl, fun hc => ⟨by simpa [hc] using hp, by simpa [hc] using hu⟩,
    fun h => by simpa [h] using hsp⟩

/-- A checked program passes the structural checker. -/
theorem wellFormed : c.program.check = [] := c.parts.1

/-- A checked program passes the link checker for its code model, so `Program.relocs_ok` and
`Program.encode_ok_of_checkLink` apply to it. -/
theorem checkLink : c.program.checkLink c.target.codeModel c.target.iePic c.target.assumeCopyRelocs
    c.target.assumeCanonicalPlt = [] :=
  c.parts.2.2.2.1

/-- Every `jrcxz` of a checked program to a label of its own section entry reaches it at the
largest layout (see the module documentation). -/
theorem branchRange : Interface.branchRangeErrors c.program = [] := c.parts.2.2.1

/-- Every instruction of a checked program is accepted by the instruction checker: it encodes,
and its CPU features are enabled. -/
theorem instr_ok {pos : Pos} {i : Instr} (h : (pos, i) ∈ Interface.instrs c.program) :
    ∃ frag, checkInstr c.target.features i = .ok frag := by
  have hn := c.parts.2.1
  simp only [Interface.instrErrors, List.filterMap_eq_nil_iff] at hn
  have := hn _ h
  revert this
  cases checkInstr c.target.features i with
  | ok frag => intro _; exact ⟨frag, rfl⟩
  | error e => simp

/-- Under CET, every required landing pad of a checked program starts with `endbr64`. -/
theorem landingPads (hc : c.target.cet = true) :
    c.program.checkLandingPads (c.target.cetLandingPads c.program) = [] := (c.parts.2.2.2.2.1 hc).1

/-- Under CET, the code addresses a checked program writes are all named: exactly the syntactic
property `unnamedCodeAddresses = []`, that is, no literal `%rip` displacement, no `label + k`
into code in an operand or an absolute data word, no tracked branch through a numeric absolute
address, and a PC-relative data word into code only as a jump-table entry `l - L` (`L` the last
label before it, `l - .` included). It does not say that every tracked destination is covered:
a destination loaded from run-time state (a `%fs:`/`%gs:` callback slot, memory written at run
time, arithmetic on an address) names no label and is not checked, and a word `l - L` reaches
`l` only if it is dispatched as `L + word`, which is not checked for a program given as JSON
(`Jump.table`'s dispatch does, by `Jump.table_jumps`). -/
theorem namedCodeAddresses (hc : c.target.cet = true) :
    Interface.unnamedCodeAddresses c.program = [] := (c.parts.2.2.2.2.1 hc).2

/-- Under `Target.stackProtector`, every `ret` of a checked program is guarded by a canary check
that branches to a call of `__stack_chk_fail` (`Hardening.protectorIssues`). -/
theorem stackProtected (h : c.target.stackProtector = true) :
    Hardening.protectorIssues c.program = [] := c.parts.2.2.2.2.2 h

/-! ### What the CET note says (milestone 21, step 21.12) -/

/-- No note exactly without `Target.cet`. -/
theorem featureAnd_eq_none : c.featureAnd = none ↔ c.target.cet = false := by
  unfold featureAnd X86.cetFeatureAnd
  cases c.target.cet <;> simp

/-- **The IBT bit is set exactly under `--cet`.** -/
theorem ibt_bit_iff : c.noteBit 0 ↔ c.target.cet = true := by
  unfold noteBit featureAnd X86.cetFeatureAnd X86.cetMask
  cases c.target.cet <;> cases Hardening.shstkCompatible c.program c.target.codeModel <;> decide

/-- **The SHSTK bit is set exactly under `--cet` with the shadow-stack check passing.** -/
theorem shstk_bit_iff :
    c.noteBit 1 ↔ c.target.cet = true ∧ Hardening.shstkIssues c.program c.target.codeModel = [] := by
  have : Hardening.shstkIssues c.program c.target.codeModel = [] ↔
      Hardening.shstkCompatible c.program c.target.codeModel = true := by
    simp [Hardening.shstkCompatible, List.isEmpty_iff]
  rw [this]
  unfold noteBit featureAnd X86.cetFeatureAnd X86.cetMask
  cases c.target.cet <;> cases Hardening.shstkCompatible c.program c.target.codeModel <;> decide

/-- The SHSTK bit is the mark. -/
theorem shstk_bit_iff_marked : c.noteBit 1 ↔ c.shstkMarked = true := by
  rw [shstk_bit_iff]
  simp [shstkMarked, Hardening.shstkCompatible, List.isEmpty_iff]

/-- **No reasons exactly when the SHSTK bit is set or not asked for.** -/
theorem markNotes_eq_nil : c.markNotes = [] ↔ (c.target.cet = true → c.shstkMarked = true) := by
  unfold markNotes shstkMarked
  cases hc : c.target.cet
  · simp
  · simp [reasonLines_eq_nil, Hardening.shstkCompatible, List.isEmpty_iff]

end CheckedProgram

end X86Asm
