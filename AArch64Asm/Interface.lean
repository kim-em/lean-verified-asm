/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Layout
public import AArch64Asm.Check
public import AArch64Asm.Link.Relocs
public import VerifiedAsm.Diagnostics
public import AArch64Asm.Program.LandingPads
public import AArch64Asm.Jump.Code
public import AArch64Asm.Frame.Reserved
public import AArch64Asm.Program.Protector

/-!
# The AArch64 phase-safe API

```
check : Target → Program → Except (Array Error) CheckedProgram
```

A `Target` says what the output is for: the code model (`--pie`, `--pic`), the enabled
features, and the hardening options (`bti`, `pacRet`, `stackProtector`; `--bti`, `--pac-ret`,
`--stack-protector`). `check` runs every AArch64 checker, relaxes the conditional branches that
do not reach their targets (`AArch64Asm.Layout`), and returns the *relaxed* program as a
`CheckedProgram`, which carries the proof that the checkers find nothing in it and that it
needs no further relaxation. `AArch64Asm.print` (`AArch64Asm.Marking`, which also has `emit`)
writes it as GNU `as` source, with the property note whose BTI and PAC bits the BTI and PAC
checks justify (`CheckedProgram.featureAnd`); those checks come after this module, since they
read the target, and they mark rather than refuse. So what is printed, and what a later object
writer encodes, is exactly the checked program.

`checkErrors` reports every error it finds, in this order, the layout ones at the layout after
relaxation (`Layout.finalLayout`):

1. the structural checker `Program.check`;
2. the instruction checker `checkInstr` on every instruction (encodable, its features enabled),
   without an error at an instruction that 1 refuses for its form when the form issues give
   its reason (`instrErrorsBeside`, `covered`);
3. mapping-symbol names (`AArch64.nameErrors`: no label or symbol `$x`, `$d`, `$x.…`, …);
4. **layout**: every instruction at a word (4-byte) offset in its section (GNU `as` pads before
   an instruction otherwise, with bytes the program does not have), and every CFI directive
   but `.cfi_endproc` too (`as` rounds a CFI address advance down to a multiple of the code alignment factor, 4);
5. **branch targets**: a `b.cond`, `cbz`/`cbnz`, `tbz`/`tbnz` or `adr` to a label goes to a
   local label (not a global or weak symbol: `as` keeps a relocation against those) defined in
   a section of the same name as the instruction's (`as` concatenates such entries and
   resolves the distance); `adr`'s distance is in `[-2^20, 2^20 - 1]` (it is not relaxed). A
   branch to a label of this program (resolved or relocated) goes to a multiple of 4 in a
   section that holds an instruction. A `b`/`bl` to a local label of its own section name is in
   `[-2^27, 2^27 - 4]` (the linker inserts no veneer within a section), and so is the `b` a
   relaxed conditional branch becomes, which also meets the `b`/`bl` rules of 7 (all reported at
   the conditional);
6. **relaxation**: where relaxation inserts code (a section name holding a relaxed branch that
   grows), no literal branch or `adr` displacement in that section name and no label plus a
   nonzero addend into it, since relaxation would move the address they mean, and no symbol of a
   literal size there whose extent ends inside an item (`relaxationErrors`; the others get the
   size of the same extent after relaxation, `Layout.expand`), except a declared jump table's
   entry (`Target.jumpTables`, `validSlots`);
7. **the link checker** `checkLink` under the target's code model (`Target.codeModel`) and opt-ins
   (`Target.assumeCopyRelocs`, `Target.assumeCanonicalPlt`): the code-model checker
   `checkCodeModel`, which applies the rules of `AArch64Asm.Program.CodeModel` to every reference
   (`Check.refError?`: GOT forms only to global or weak symbols, no `b`/`bl` and no direct reference
   to an undefined weak symbol, no direct reference to a preemptible name but one that relies on a
   copy relocation or canonical PLT entry the program forces, except an 8-byte absolute (`ABS64`)
   word in an allocated, writable section, a symbolic dynamic relocation, which needs neither opt-in
   (to an undefined weak symbol only with no addend, and under `nonPic` with the restrictions
   below), `ABS32` only under `nonPic` and to a name that may be in a shared library only relying on
   one, `ABS64` under `--pie` and `--pic` only in a writable section, and under `nonPic` in a
   writable section to a name that may be a shared library's function only with
   `--assume-canonical-plt` and not to an undefined weak one), and the rules that need the layout:
   from a non-allocated section no reference needs an entry the linker creates (a GOT form, an
   initial-exec or descriptor access: `entryIssue`); from an allocated section no reference, a GOT
   form included, names a label of a non-allocated one
   (`loadIssue`; for a symbol another object defines, such as a hidden import, that its section is
   allocated is a whole-link requirement, the user's); a relocated reference to a label of this
   program stays within the label's section (for a 4-byte PC-relative word to a section that is
   not mergeable, the label itself does), to a common symbol within the symbol, to another
   external name has an addend of at most `2 ^ 22`, and an `adrp` or a 4-byte word has an addend in
   `[-2^31, 2^31)` (`addendIssue`); a scaled `:lo12:` access is at a multiple of its size, at the
   final layout, in a section guaranteed that alignment, or within a common symbol or a canonical
   PLT entry aligned to it (`lo12AlignErrors`); a difference of labels, and a word relative to
   itself to a label of its own section name, which GNU `as` folds, name no weak or preemptible
   symbol and no label of a mergeable section (`foldIssue`). Then, at the items it does not report,
   every emitted relocation must be of a kind the code model allows for its symbol, given the same
   forcing evidence (`Program.relocErrors`, `Program.forced`, `CodeModel.kindOk`), and every
   instruction must encode and every data word have a modelled shape, so that `itemFixups` has every
   modelled relocation (`Error.unencoded`, reported only when 1 and 2 find nothing, since they give
   the reason). The branch rules of 5 are part of the reference rules too: a `b`/`bl` does not go to
   a data symbol (`object`, `tlsObject`), to a label of a non-executable section, or from allocated
   code to a label of a non-allocated one, and has no addend when it may go through the PLT
   (`bRuleErrors`);
8. **section size**: every executable section is at most 127 MiB, so that every branch within it
   reaches (PLAN.md, *Code models*), and every section is under `2 ^ 64` bytes (ELF64);
9. **jump tables and indirect branch targets**: every dispatch of `Jump.code`'s shape the
   program emits (found in the assembled sections, comments, zero-size labels and alignment that
   emits no bytes skipped) has exactly one declaration (`Target.jumpTables`) for the base it
   loads, with its registers, and every declaration such a dispatch; a declaration with a default
   is preceded by exactly `Jump.checkCode` for its case count and default, its `b.hs` unrelaxed,
   and one without may not follow a bounds check of its index; from the bounds check (or the
   `adrp`) to the `br` the program's items are those instructions and comments only (no label
   inside), and no direct branch or `adr` of the program goes past its first instruction; each
   declared base is non-replaceable, word-aligned in a read-only (neither writable nor
   executable) allocated section guaranteed that alignment, and followed by its exact
   entries (`tableErrors`); each of `Target.branchTargets` and the tables' cases and defaults is a
   non-replaceable label followed by an instruction in an allocated code section
   (`branchTargetErrors`);
10. under `Target.stackProtector`, the stack-protector check `Protector.protectorIssues`
   (`Error.stackProtector`; `CheckedProgram.stackProtected`, `protectorSpec`): every return is a
   protected procedure's exit after its canary check (`docs/ASM-aarch64.md`, "The
   stack-protector check"). The library cannot add protection to code it is given; a Lean backend
   gets it by building its frames with `Target.frame` (`AArch64Asm.Marking`).

A conditional branch to a local label of its own section name is relaxed when it does not reach
(`[-2^20, 2^20 - 4]` for `b.cond`/`cbz`/`cbnz`, `[-2^15, 2^15 - 4]` for `tbz`/`tbnz`), so it is
never an error; `CheckedProgram.condBranches_reach` says every one in a checked program reaches.
-/

@[expose] public section
open VerifiedAsm

namespace AArch64Asm

open Kraken.AArch64
open Layout (ItemPos)

/-- What the output is for. -/
structure Target where
  /-- Non-PIC executable, PIE, or shared library (`--pie`, `--pic`). -/
  codeModel : CodeModel := .nonPic
  /-- The optional features instructions may use (`--features=`). -/
  features : FeatureSet := []
  /-- Under `nonPic`, let direct references to extern data objects and common symbols rely on
  copy relocations, as GCC's `-no-pie` code does (`--assume-copy-relocs`; off by default).
  Whether `ld` makes the copy is a property of the whole link, which the checker cannot see:
  the user guarantees the contract of *Copy relocations* in `docs/ASM-aarch64.md`, including
  that the link keeps a forcing reference wherever it keeps a reference accepted on the strength
  of the forcing (no `--gc-sections` of it alone). -/
  assumeCopyRelocs : Bool := false
  /-- Under `nonPic`, let direct references to extern functions (their addresses, as in
  `adrp x0, f; add x0, x0, :lo12:f`) rely on canonical PLT entries, as GCC's `-no-pie` code does
  (`--assume-canonical-plt`; off by default). Whether `ld` makes the function's PLT entry its
  address in every module is a property of the whole link, which the checker cannot see: the
  user guarantees the contract of *Canonical PLT entries* in `docs/ASM-aarch64.md`, including
  that the link keeps a forcing reference wherever it keeps a reference accepted on the strength
  of the forcing. -/
  assumeCanonicalPlt : Bool := false
  /-- Under `pic`, allow initial-exec TLS (`:gottprel:`) besides the descriptors, as x86-64's
  `Target.iePic` does: a shared library using it needs static TLS, which the loader may refuse
  under `dlopen`. An API field, off by default; no CLI flag (`Check.tlsError?`,
  `CodeModel.kindOk`). -/
  iePic : Bool := false
  /-- Labels an indirect branch of the program reaches, besides the declared tables' cases: each
  must be followed by an instruction in an allocated code section and be a definition nothing
  can replace (`branchTargetErrors`), whatever BTI says. None from the CLI. -/
  branchTargets : List Kraken.Label := []
  /-- The program's jump tables (`Jump.decl`, `Jump.checkedDecl`): each table's base, ordered
  cases, dispatch registers and default (`tableErrors`, and the cases and default as branch
  targets). The checker finds the dispatches and matches each to its declaration, but cannot
  infer a declaration: a table word is a PC-relative word like any other, and the cases' order is
  the table's meaning. None from the CLI. -/
  jumpTables : List JumpTableDecl := []
  /-- **BTI** (`--bti`, milestone 21, step 21.12): set the property note's BTI bit when the BTI
  check passes (`AArch64Asm.Bti.btiIssues`, `CheckedProgram.btiMarked`), and have generated
  functions start with an entry pad (`Target.fnOptions`). The check does not refuse the program:
  without it the bit is omitted, with the reasons (`CheckedProgram.markNotes`). -/
  bti : Bool := false
  /-- **Return-address signing** (`--pac-ret`, step 21.12): set the property note's PAC bit when
  the PAC check passes (`AArch64Asm.Pac.pacIssues`, `CheckedProgram.pacMarked`), and have
  generated frames sign their return address with this authentication form (`Target.frame`).
  The check accepts both forms whichever is given; the CLI's `--pac-ret` gives `.adjacent`, the
  form that runs as hints on a processor without FEAT_PAuth. Signing without the bit is allowed:
  a frame may sign under a target without `pacRet`. -/
  pacRet : Option Frame.PacRet := none
  /-- **The stack protector** (`--stack-protector`, step 21.12): `check` requires every return to
  be guarded by the canary check (`Protector.protectorIssues`, `Error.stackProtector`), and
  generated frames have it (`Target.frame`). -/
  stackProtector : Bool := false
  deriving Repr, Inhabited

/-- Why `check` refuses a program. -/
inductive Error where
  /-- An error of the structural checker, or a mapping-symbol name. -/
  | program (e : CheckError)
  /-- An instruction the instruction checker rejects. -/
  | instr (pos : Pos) (e : InstrCheckError)
  /-- An instruction at a section offset that is not a multiple of 4. -/
  | instrOffset (pos : Pos) (offset : Nat)
  /-- A CFI directive at a section offset that is not a multiple of 4. -/
  | cfiOffset (pos : Pos) (offset : Nat)
  /-- A branch or `adr` target the rules refuse (`instr` is the instruction, `what` why). -/
  | branchTarget (pos : Pos) (instr what : String)
  /-- A resolved branch or `adr` whose distance is out of its range `[lo, hi]` after relaxation
  (for a relaxed conditional branch, the `b` it becomes). -/
  | branchRange (pos : Pos) (instr : String) (distance lo hi : Int)
  /-- A branch to `target`, a label of this program plus an addend, at `offset` in its section:
  not a multiple of 4 (the encoding, or the linker, drops the low bits). -/
  | misalignedTarget (pos : Pos) (instr target : String) (offset : Int)
  /-- An address relaxation would move: a literal branch displacement, or a label plus a nonzero
  addend, in or into a section name where a branch is relaxed. -/
  | relaxation (pos : Pos) (what : String)
  /-- A reference the code-model checker refuses (`checkCodeModel`). -/
  | reference (pos : Pos) (what : String)
  /-- An emitted relocation of kind `kind` against `sym` that the code model does not allow
  (`Program.relocErrors`; not expected beside `checkCodeModel`). -/
  | relocKind (pos : Pos) (sym kind : String)
  /-- An instruction that the encoder does not encode, or a data word outside the supported
  shapes (`AArch64.wordUnmodelled`), so its relocations are
  unknown (`Program.relocErrors`; reported only when no other check reports the program, since
  the instruction and structural checkers give the reason); `sym` is the first name it refers
  to (`""` if none). -/
  | unencoded (pos : Pos) (sym : String)
  /-- An executable section larger than 127 MiB. -/
  | sectionSize (name : String) (size : Nat)
  /-- A section of `2 ^ 64` bytes or more, which ELF64 cannot represent. -/
  | sectionOverflow (name : String) (size : Nat)
  /-- Under `Target.stackProtector`, code without the protector's shape (`what` says which;
  `Protector.protectorIssues`). -/
  | stackProtector (pos : Pos) (what : String)
  /-- The relaxed program did not pass the checks (not expected: a bug of the library). -/
  | internal (what : String)
  deriving Repr

/-- The text of a structural error kind on AArch64: the architecture's own form issues and
rules (`FormIssue.arch`, `ErrorKind.arch`) as their message, the shared form issues AArch64
gives as plain sentences, and every other kind as the core describes it (`ErrorKind.describe`,
as on x86-64). -/
def describeKind : ErrorKind → String
  | .form (.arch w) | .arch w => w
  | .form .unanchoredBranch => "a branch or adr target other than a label plus addend or a \
      literal displacement (Kraken reads any other integer expression as an absolute address)"
  | .form .operandShape => "an operand expression outside the shapes the printer renders \
      faithfully (a plain integer here)"
  | .form .wordShape => "a data word outside the supported shapes (1, 2, 4 or 8 bytes: an \
      integer expression or a - b, of any of those widths; sym + k or sym + k - ., of 4 or 8 \
      bytes; no relocation operators)"
  | .modifierSymbolType l true => s!"a TLS reference (a TLS operator or `.tlsdesccall`) to \
      {repr l}, which is not a TLS object (symbol type tlsObject; `as` rejects TLS access to \
      other symbols)"
  | .modifierSymbolType l false => s!"a GOT reference to {repr l}, a TLS object (its address \
      is per thread: use one of the TLS sequences)"
  | k => k.describe

/-- The text of an error, before escaping (`ToString Error`). -/
def Error.rawText : Error → String
    | .program e => s!"{e.pos.describe}: {describeKind e.kind}"
    | .instr p e => s!"{p.describe}: {e}"
    | .instrOffset p o => s!"{p.describe}: an instruction at section offset {o}, not a \
        multiple of 4 (GNU as would pad before it; align the data before it)"
    | .cfiOffset p o => s!"{p.describe}: a CFI directive at section offset {o}, not a \
        multiple of 4 (GNU as would move it to the word before)"
    | .branchTarget p i w => s!"{p.describe}: {i}: {w}"
    | .branchRange p i d lo hi => s!"{p.describe}: {i}: the target is {d} bytes away, outside \
        [{lo}, {hi}]"
    | .misalignedTarget p i t o => s!"{p.describe}: {i}: the target {t} is at offset {o} of its \
        section, not a multiple of 4"
    | .relaxation p w => s!"{p.describe}: {w}, where branch relaxation inserts code (so the \
        address would move; use a label)"
    | .reference p w => s!"{p.describe}: {w}"
    | .relocKind p l k => s!"{p.describe}: a relocation {k} against {repr l}, which the code \
        model does not allow"
    | .unencoded p l =>
      let names := if l.isEmpty then "" else s!" referring to {repr l}"
      s!"{p.describe}: an instruction or data word{names} whose relocations are unknown (the \
        encoder does not encode the instruction, or the word is outside the supported shapes)"
    | .sectionSize n s => s!"section {n}: {s} bytes of code, more than 127 MiB (133169152 bytes)"
    | .sectionOverflow n s => s!"section {n}: {s} bytes, more than ELF64 can represent \
        (2^64 - 1)"
    | .stackProtector p w => s!"{p.describe}: under --stack-protector, {w}"
    | .internal w => s!"internal error: {w}"

/-- An error's text, with each control character escaped (`Encode.escapeControl`): the names
and instructions it quotes may hold any character, and every diagnostic stays on one line. -/
instance : ToString Error where
  toString e := Encode.escapeControl e.rawText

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

/-- The items (section and item index) at which the structural checker reports a form issue. -/
def formItems (structural : List CheckError) : Std.HashSet (Nat × Nat) :=
  structural.foldl (init := {}) fun acc e =>
    match e.pos, e.kind with
    | .item si ii, .form _ => acc.insert (si, ii)
    | _, _ => acc

/-- Whether the structural checker's form issues for `i` already give the reason of the
instruction checker's error `e`. The encoder stops at its first error, so only errors whose
reason the form check states are covered: refusing a literal load as a whole (`unsupported`,
beside the `specialIssues` that refuse the instruction), an operand constant the encoder takes
in no field (`unsupportedExpr`, beside a `constIssues` of the instruction's one constant, but
only where that issue judges the constant's place as well as its parts refused everywhere,
`AArch64.placeJudged`: a relocation operator, or no such part; beside a part refused everywhere,
such as the current instruction's address, only the outer operator's place is judged, so the
encoder's error is kept unless that operator is out of place, `AArch64.operatorIssues`, which
the encoder refuses whatever its operand), and the missing addressing mode of a pair with a
register offset or an indexed `prfm` (`invalidOperands`, the encoder's first check of either,
beside the `specialIssues`). -/
def covered (i : Instr) : InstrCheckError → Bool
  | .unsupported (.unsupported _) | .unencodable (.invalidOperands _) =>
    !(AArch64.specialIssues i).isEmpty
  | .unsupported (.unsupportedExpr _) =>
    (AArch64.instrConsts i).any fun c =>
      !(AArch64.constIssues c).isEmpty &&
        (AArch64.placeJudged c.2 || !(AArch64.operatorIssues c).isEmpty)
  | _ => false

/-- The instruction checker's errors beside the structural checker's (`structural`): an error
at an instruction the structural checker refuses for its form is left out when the form issues
give its reason (`covered`), since they say the same, more precisely. The form issues' items
are collected once (`formItems`), so this is linear in the number of errors. -/
def instrErrorsBeside (structural : List CheckError) (fs : FeatureSet) (p : Program) :
    List Error :=
  let F := formItems structural
  (instrs p).filterMap fun (pos, i) =>
    match checkInstr fs i with
    | .ok _ => none
    | .error e =>
      match pos with
      | .item si ii => if F.contains (si, ii) && covered i e then none else some (.instr pos e)
      | _ => some (.instr pos e)

theorem instrErrorsBeside_nil (fs : FeatureSet) (p : Program) :
    instrErrorsBeside [] fs p = instrErrors fs p := by
  unfold instrErrorsBeside instrErrors formItems
  simp only [List.foldl_nil, Std.HashSet.contains_empty, Bool.false_and, Bool.false_eq_true,
    ite_false]
  congr 1
  funext x
  split <;> (try split) <;> (try split) <;> rfl

/-- Every item with its section entry, position and offset at the layout `L`. -/
def placed (p : Program) (L : Layout.Layout) : List (Section × ItemPos × Item × Nat) :=
  p.sections.zipIdx.flatMap fun (s, si) =>
    s.items.zipIdx.map fun (it, ii) => (s, (si, ii), it, L.offset (si, ii))

/-- Instructions and CFI directives at word offsets (but `.cfi_endproc`, which only ends the
FDE's address range, exactly). -/
def layoutErrors (p : Program) (L : Layout.Layout) : List Error :=
  (placed p L).filterMap fun (_, (si, ii), it, off) =>
    if off % 4 == 0 then none else match it with
    | .kraken (.instr _) => some (.instrOffset (.item si ii) off)
    | .cfi .endproc => none
    | .cfi _ => some (.cfiOffset (.item si ii) off)
    | _ => none

/-- What the program knows of its names: the section of each label, the exported names, and the
symbol table. -/
structure Names where
  secs : Std.HashMap Kraken.Label String
  /-- Whether each section name is executable. -/
  code : Std.HashMap String Bool
  ex : Std.HashSet Kraken.Label
  syms : Std.HashMap Kraken.Label Symbol
  /-- Whether each section name holds an instruction (then `as` aligns it to at least 4). -/
  hasInstr : Std.HashMap String Bool
  /-- Whether each section name is allocated (loaded at run time). -/
  alloc : Std.HashMap String Bool
  /-- Whether each section name is mergeable (`ld` may merge and move its entries). -/
  merge : Std.HashMap String Bool
  /-- Whether each section name is writable. -/
  write : Std.HashMap String Bool
  /-- The alignment each section name is guaranteed: its largest `.align`, and 4 if it holds an
  instruction (the section's address is a multiple of it). -/
  align : Std.HashMap String Nat

def names (p : Program) : Names where
  secs := Layout.labelSections p
  code := p.sections.foldl (init := {}) fun m s => m.insert s.name.name s.name.isCode
  ex := Layout.exported p
  syms := p.symbols.foldl (init := {}) fun m s => if m.contains s.name then m else m.insert s.name s
  hasInstr := p.sections.foldl (init := {}) fun m s =>
    if s.items.any (· matches .kraken (.instr _)) then m.insert s.name.name true else m
  alloc := p.sections.foldl (init := {}) fun m s => m.insert s.name.name s.name.flags.alloc
  merge := p.sections.foldl (init := {}) fun m s => m.insert s.name.name s.name.flags.merge
  write := p.sections.foldl (init := {}) fun m s => m.insert s.name.name s.name.flags.write
  align := p.sections.foldl (init := {}) fun m s =>
    let a := s.items.foldl (init := m.getD s.name.name 1) fun a it => match it with
      | .align k _ => max a (Layout.alignBytes k)
      | .kraken (.instr _) => max a 4
      | _ => a
    m.insert s.name.name a

/-- The target of a branch or `adr`, and what applies to it. -/
inductive TargetClass where
  /-- `b.cond`, `cbz`/`cbnz`, `tbz`/`tbnz` (`relaxable`) and `adr`: to a local label of the same
  section name only, reaching `[lo, hi]`; `branch` for the branches (a word-aligned target). -/
  | localOnly (t : ConstExpr) (lo hi : Int) (branch relaxable : Bool)
  /-- `b`, `bl`: to anything, range-checked when resolved. -/
  | any (t : ConstExpr)

def targetClass (i : Instr) : Option TargetClass :=
  match i with
  | ⟨_, .ADR _ t⟩ => some (.localOnly t (-2 ^ 20) (2 ^ 20 - 1) false false)
  | ⟨_, .B t⟩ | ⟨_, .BL t⟩ => some (.any t)
  | i => (Layout.condBranch? i).map fun (t, lo, hi) => .localOnly t lo hi true true

/-- The target expression of a branch or `adr`. -/
def TargetClass.target : TargetClass → ConstExpr
  | .localOnly t .. | .any t => t

/-- The distance from the item at `pos` to `l + a`, if `l` has a layout offset. -/
def distance (L : Layout.Layout) (pos : ItemPos) (l : Kraken.Label) (a : Int) : Option Int :=
  L.labels[l]?.map fun (_, o) => (o : Int) + a - L.offset pos

/-- The range error of a resolved branch. -/
def rangeErrors (pos : Pos) (txt : String) (d lo hi : Int) : List Error :=
  if decide (lo ≤ d ∧ d ≤ hi) then [] else [.branchRange pos txt d lo hi]

/-- A branch to `l + a`, `l` a label of this program, at a word: `l`'s section holds an
instruction (so `as` aligns it to 4) and `l + a` is a multiple of 4 in it. Whether the branch is
resolved by `as` or relocated, its encoding (or the linker) drops the low two bits. -/
def alignErrors (N : Names) (L : Layout.Layout) (pos : Pos) (txt : String) (l : Kraken.Label)
    (a : Int) : List Error :=
  match L.labels[l]? with
  | none => []
  | some (ls, o) =>
    if !(N.hasInstr.getD ls false) then
      [.branchTarget pos txt s!"the target {repr l} is in section {ls}, which holds no \
        instruction (its alignment may be below 4)"]
    else if ((o : Int) + a) % 4 != 0 then
      [.misalignedTarget pos txt (toString (repr l) ++ AArch64.addendText a) ((o : Int) + a)]
    else []

/-- Whether a branch to `l` may go through the PLT: `l` is not defined here, or is preemptible
under the code model (then `ld` may route the call to a PLT stub, and applies the addend to
the stub). -/
def maybePlt (cm : CodeModel) (N : Names) (l : Kraken.Label) : Bool :=
  !N.secs.contains l || (N.syms[l]?.map (·.preemptible cm)).getD false

/-- The rules on what a `b`/`bl` (in section `sec`) goes to, `l + a`: not a data symbol, not a
label of a non-executable section, from allocated code not a label of a non-allocated section
(it is not loaded), with no addend where the call may go through the PLT, and with no addend to
a weak definition. GNU `as` keeps a relocation against a weak symbol, and another object's strong
definition may replace it at static link time: `l + a` is then an offset into that definition,
which no rule of this unit sees (past the `mrs` of a local-exec sequence it starts, or into a
jump-table dispatch: the checks that a branch does not enter one, `tlsEntryErrors` and
`tableErrors`, compare the destination with this unit's definition). A preemptible name with an
addend is the PLT rule's. -/
def bRuleErrors (cm : CodeModel) (N : Names) (sec : Section) (pos : Pos) (txt : String)
    (l : Kraken.Label) (a : Int) : List Error :=
  let dataSym : Bool := match N.syms[l]? with
    | some sym => sym.type == .object || sym.type == .tlsObject
    | none => false
  let dataSec : Bool := match N.secs[l]? with
    | some ls => !(N.code.getD ls false)
    | none => false
  let unloaded : Bool := sec.name.flags.alloc && match N.secs[l]? with
    | some ls => !(N.alloc.getD ls true)
    | none => false
  if dataSym then
    [.reference pos s!"{txt}: a branch to the data symbol {repr l}"]
  else if dataSec then
    [.reference pos s!"{txt}: a branch to {repr l}, in the non-executable section \
      {N.secs[l]?.getD ""}"]
  else if unloaded then
    [.reference pos s!"{txt}: a branch from allocated code to {repr l}, in the non-allocated \
      section {N.secs[l]?.getD ""} (it is not loaded)"]
  else if a != 0 && maybePlt cm N l then
    [.reference pos s!"{txt}: a branch to {repr l}{AArch64.addendText a}, which may go through \
      the PLT (undefined, or preemptible under --pic), with a nonzero addend (the linker \
      would apply it to the PLT stub)"]
  else if a != 0 && (N.syms[l]?.any (·.binding == .weak)) && N.secs.contains l then
    [.reference pos s!"{txt}: a branch to {repr l}{AArch64.addendText a}, a weak definition, \
      with a nonzero addend (another object's strong definition may replace it, and the branch \
      would land at that offset into the replacement): branch to a local label instead"]
  else []

/-- **The section window of a destination the assembler resolves**: a direct branch or `adr` to a
local label `l` of its own section name plus `a`, or a literal displacement `d` from the
instruction at offset `off`, stays within that section, from its start to its end inclusive, at
the layout `L`. GNU `as` resolves it without a relocation, so past the end it reaches whatever
`ld` places next (black box, 2.42 and 2.46: `b .Lanchor+8` at the last word of `.text`, followed by
`.text.tls`, lands on that section's second instruction), which no rule of this unit sees: the
checks that a branch does not enter a jump-table dispatch or a TLS sequence past its start
(`tableErrors`, `tlsEntryErrors`) compare the destination with offsets of the label's section.
The end itself is allowed, as for the relocated references (`addendIssue`): it is at most the
start of what follows, never inside a dispatch or sequence. A relocated reference (to another
section, or to a global or weak symbol) is `addendIssue`'s. -/
def windowErrors (L : Layout.Layout) (pos : Pos) (txt sec : String) (off : Nat) (t : ConstExpr)
    (local? : Option (Kraken.Label × Int)) : List Error :=
  let dest : Option (String × Int) := match t, local? with
    | .int64 d, _ => some (sec, (off : Int) + d.toInt)
    | _, some (l, a) => L.labels[l]?.map fun (ls, o) => (ls, (o : Int) + a)
    | _, none => none
  match dest with
  | some (ls, o) =>
    let size := L.sizes.getD ls 0
    if 0 ≤ o && o ≤ size then [] else
    [.branchTarget pos txt s!"the destination is at offset {o} of section {ls}, outside it (0 to \
      {size}): GNU as resolves it without a relocation, so it would reach whatever ld places \
      next; a branch or adr stays within its section"]
  | none => []

/-- The branch-target rules (see the module documentation); `R` says which candidates are
relaxed. -/
def branchErrors (cm : CodeModel) (p : Program) (N : Names) (L : Layout.Layout)
    (R : ItemPos → Bool) : List Error :=
  (placed p L).flatMap fun (s, (si, ii), it, off) => match it with
  | .kraken (.instr i) =>
    let pos := Pos.item si ii
    let txt := Print.instr i
    let sec := s.name.name
    match targetClass i with
    | some c@(.localOnly (.int64 _) ..) | some c@(.any (.int64 _)) =>
      windowErrors L pos txt sec off c.target none
    | some (.localOnly t lo hi branch relaxable) =>
      match AArch64.labelAddend t with
      | none => []
      | some (l, a) =>
        if !N.secs.contains l then
          [.branchTarget pos txt s!"the target {repr l} is not defined here (only a local \
            label of a section named {sec} is resolved by the assembler)"]
        else if N.ex.contains l then
          [.branchTarget pos txt s!"the target {repr l} is a global or weak symbol (GNU as \
            keeps a relocation against it; branch to a local label)"]
        else if N.secs[l]? != some sec then
          [.branchTarget pos txt s!"the target {repr l} is in section {N.secs[l]?.getD ""}, \
            not {sec}"]
        else
          windowErrors L pos txt sec off t (some (l, a)) ++
          (if branch then alignErrors N L pos txt l a else []) ++
          match distance L (si, ii) l a with
          | some d =>
            if !relaxable then rangeErrors pos txt d lo hi
            -- An unrelaxed branch reaches (`Layout.relaxFlags_fixpoint`); a relaxed one becomes
            -- a `b`, 4 bytes after it (at it for `b.al`/`b.nv`), which must reach.
            else if R (si, ii) then
              let bAt : Int := if (Layout.relaxInstr i).length = 1 then 0 else 4
              let rtxt := s!"{txt} (relaxed to `b`)"
              bRuleErrors cm N s pos rtxt l a ++ rangeErrors pos rtxt (d - bAt) (-2 ^ 27) (2 ^ 27 - 4)
            else []
          | none => []
    | some (.any t) =>
      match AArch64.labelAddend t with
      | none => []
      | some (l, a) =>
        let es := bRuleErrors cm N s pos txt l a
        if !es.isEmpty then es else
          alignErrors N L pos txt l a ++
          if N.secs[l]? == some sec && !N.ex.contains l then
            windowErrors L pos txt sec off t (some (l, a)) ++
            match distance L (si, ii) l a with
            | some d => rangeErrors pos txt d (-2 ^ 27) (2 ^ 27 - 4)
            | none => []
          else []
    | none => []
  | _ => []

/-- **The assembled sections, indexed once** for the jump-table checks: the occupying items of
each section name (`Program.assembled`, `occupying`: comments, zero-size labels and alignment that
emits no bytes set aside), and for each label its first definition, its section name and the index
there of the next occupying item (where a table's slots start). -/
structure TableIndex where
  occ : Std.HashMap String (Array Placed)
  firstAt : Std.HashMap Kraken.Label (ItemPos × String × Nat)

/-- `TableIndex` of `p` at the layout: one pass over the assembled sections. -/
def tableIndex (p : Program) (L : Layout.Layout) (R : ItemPos → Bool) : TableIndex :=
  (p.assembled L R).fold (init := ⟨{}, {}⟩) fun ix n a =>
    let (occ, fa) := a.foldl (init := ((#[] : Array Placed), ix.firstAt)) fun (occ, fa) pl =>
      match pl.1 with
      | .kraken (.label l) =>
        (occ, if fa.contains l then fa else fa.insert l (pl.2.1, n, occ.size))
      | _ => (if pl.2.2 != 0 then occ.push pl else occ, fa)
    ⟨ix.occ.insert n occ, fa⟩

/-- **A jump-table dispatch** found in the program: `Jump.code base regs` (`adrp`/`add` of the
base, the entry's load, the add, the `br`), as consecutive occupying items of one assembled
section, `start` the index of its `adrp` there. -/
structure DispatchSite where
  base : Kraken.Label
  regs : Jump.Regs
  sec : String
  start : Nat
  brPos : ItemPos

/-- The Kraken directive of an item, if it is one. -/
def itemDirective : Item → Option (Kraken.Directive aarch64.Instr aarch64.Const)
  | .kraken d => some d
  | _ => none

/-- The directives of the items `a[i, i + n)` (`none` for an item that is not one). -/
def itemsAt (a : Array Placed) (i n : Nat) : List (Option (Kraken.Directive aarch64.Instr aarch64.Const)) :=
  ((a.extract i (i + n)).toList.map (itemDirective ·.1))

/-- The directive at index `i` of `a`. -/
def dirAt (a : Array Placed) (i : Nat) : Option (Kraken.Directive aarch64.Instr aarch64.Const) :=
  a[i]?.bind (itemDirective ·.1)

/-- **Every jump-table dispatch** in the occupying sections `O`: each `br xT` whose four occupying
predecessors and itself are exactly `Jump.code b ⟨xI, xT⟩`, `b` the `adrp`'s label and `xI` the
add's index register. -/
def dispatchSites (O : Std.HashMap String (Array Placed)) : List DispatchSite :=
  O.fold (init := []) fun acc sec a =>
    (List.range a.size).foldl (init := acc) fun acc q =>
      if q < 4 then acc else
      match dirAt a q, dirAt a (q - 1), dirAt a (q - 4) with
      | some (.instr ⟨_, .BR (.low (.reg t) _)⟩),
        some (.instr ⟨_, .ADD_s _ _ ⟨.low (.reg i) _, _, _⟩⟩),
        some (.instr ⟨_, .ADRP _ (.label b)⟩) =>
        match Jump.Regs.mk? i t with
        | some r =>
          if itemsAt a (q - 4) 5 == (Jump.code b r).map some then
            { base := b, regs := r, sec, start := q - 4,
              brPos := (a[q]?.map (·.2.1)).getD (0, 0) } :: acc
          else acc
        | none => acc
      | _, _, _ => acc

/-- Whether the dispatch starting at index `i` of `a` follows a bounds check of its index
register: `b.hs`, just after `cmp xI, #n` or `cmp xI, xT` (`Jump.cmpImm`, `Jump.cmpReg`), the
shape `Jump.checkCode` emits. Another conditional branch, or a `b.hs` after another comparison,
is not one. -/
def boundsCheckBefore (a : Array Placed) (i : Nat) (r : Jump.Regs) : Bool :=
  match dirAt a (i - 1), dirAt a (i - 2) with
  | some (.instr ⟨_, .B_cond .CS _⟩), some c@(.instr ⟨_, .SUBS_e _ _ (.imm ⟨.int64 v, _⟩)⟩) =>
    c == Jump.cmpImm r.idx v.toNatClampNeg
  | some (.instr ⟨_, .B_cond .CS _⟩), some c => c == Jump.cmpReg r.idx r.tmp
  | _, _ => false

/-- **Nothing to enter in the middle of a dispatch**: the program's own items from the first to
the last of the occupying items `a[i, i + n)` are in one section entry and are, comments aside,
exactly those items (`items`: each section entry's items, indexed). So no label, symbol
definition or other directive sits between them, and the dispatch is a contiguous run of the
entry's items. (Direct branches to an address inside are refused separately, in
`tableErrors`.) -/
def dispatchContiguous (items : Array (Array Item)) (a : Array Placed) (i n : Nat) : Bool :=
  match a[i]?, a[i + n - 1]? with
  | some (_, (s0, i0), _), some (_, (s1, i1), _) =>
    s0 == s1 && i0 ≤ i1 &&
    let raw := ((items.getD s0 #[]).extract i0 (i1 + 1)).toList.filter (!·.isComment)
    raw.map itemDirective == itemsAt a i n
  | _, _ => false

/-- The slots of the declared table `d`: the `d.cases.length` occupying items after its base
label in the base's assembled section (entries of one name in order), with the base's offset. -/
def tableSlots (ix : TableIndex) (L : Layout.Layout) (d : JumpTableDecl) :
    Option (Nat × List Placed) :=
  match L.labels[d.base]?, ix.firstAt[d.base]? with
  | some (_, o), some (_, ls, j) =>
    some (o, ((ix.occ.getD ls #[]).extract j (j + d.cases.length)).toList)
  | _, _ => none

/-- Whether the slot `pl` is entry `k` of a table at offset `o`, `c` its case: the 4-byte word
`c + 4k - .` at `o + 4k`. -/
def slotOk (L : Layout.Layout) (o : Nat) (k : Nat) (c : Kraken.Label) (pl : Placed) : Bool :=
  L.offset pl.2.1 == o + 4 * k && match pl.1 with
    | .kraken (.word 4 e) => AArch64.wordShape 4 e == some (.pcRel c (4 * k : Nat))
    | _ => false

/-- The positions of the declared tables' slots that are exactly their entries (`slotOk`):
relaxation keeps their addends (`relaxationErrors`). -/
def validSlots (p : Program) (L : Layout.Layout) (R : ItemPos → Bool) (ds : List JumpTableDecl) :
    Std.HashSet ItemPos :=
  if ds.isEmpty then {} else
  let ix := tableIndex p L R
  ds.foldl (init := {}) fun m d =>
    match tableSlots ix L d with
    | some (o, slots) =>
      (slots.zip d.cases).zipIdx.foldl (init := m) fun m ((pl, c), k) =>
        if slotOk L o k c pl then m.insert pl.2.1 else m
    | none => m

/-- **The jump tables** (`Target.jumpTables`), checked against the dispatches the program emits
(`dispatchSites`). Every dispatch of `Jump.code`'s shape has exactly one declaration, for the
base it loads, with its registers; for a declaration with a default (`Jump.tableChecked`), the
occupying items just before the dispatch are exactly `Jump.checkCode` for the declared cases'
count and default, and its `b.hs` is not relaxed (`Jump.checked_runs` covers the sequence as
written: a default within 1 MiB); a declaration without one may not follow a `b.hs`. From the
bounds check (or the `adrp`) to the `br`, the program's items are those instructions and
comments only (`dispatchContiguous`): no label inside; and no direct branch or `adr` of the
program (a label plus an addend, or a literal displacement) has a destination past the
dispatch's first instruction. A guard that is not `Jump.checkCode` (such as `cmp xI, xLimit`
with any register but the dispatch's scratch, or another comparison) is not recognized: with
`Jump.decl` the index's bounds are the caller's. Every declaration has a dispatch. Its base is a label that is not a global or weak symbol
(another definition could replace it: `adrp`/`add` would load the replacement's address while
the `PREL32` entries stay relative to this table), in an allocated section that is neither
executable nor writable (read-only: the dispatch reads the entries `check` verified, so nothing
of the program's may rewrite them), at a multiple of 4 in a section guaranteed a multiple of 4
(`ldrsw` of a misaligned entry faults under alignment checking), and slot `k` after it in the
assembled section is the word `case_k + 4k - .` at base `+ 4k` (`slotOk`), so that its linked value
is `case_k - base`. The cases and the default are checked as code targets by `branchTargetErrors`.
Linear in the program: the assembled sections are indexed once (`tableIndex`), each declaration's
case count computed once, and only the declared slots read. -/
def tableErrors (t : Target) (p : Program) (N : Names) (L : Layout.Layout) (R : ItemPos → Bool) :
    List Error :=
  let ds := t.jumpTables
  let ix := tableIndex p L R
  let O := ix.occ
  let sites := dispatchSites O
  if ds.isEmpty && sites.isEmpty then [] else
  let items : Array (Array Item) := p.sections.toArray.map (·.items.toArray)
  -- Each declaration with its case count, computed once.
  let byBase : Std.HashMap Kraken.Label (List (JumpTableDecl × Nat)) :=
    ds.foldl (init := {}) fun m d => m.insert d.base ((d, d.cases.length) :: m.getD d.base [])
  let siteBases : Std.HashSet Kraken.Label := sites.foldl (init := {}) fun m st => m.insert st.base
  let errAt (pos : Pos) (b : Kraken.Label) (m : String) : Error :=
    .program ⟨pos, .arch s!"jump table {repr b}: {m}"⟩
  let inside (pos : Pos) (b : Kraken.Label) (what : String) : Error :=
    errAt pos b s!"a label or other directive inside the {what}, which a branch could enter \
      past it: only the instructions (and comments) may be there"
  let siteErrs := sites.reverse.flatMap fun st =>
    let pos := Pos.item st.brPos.1 st.brPos.2
    let a := O.getD st.sec #[]
    match byBase.getD st.base [] with
    | [] => [errAt pos st.base "a dispatch loads this table, which has no declaration \
        (Target.jumpTables, Jump.decl or Jump.checkedDecl)"]
    | [(d, n)] =>
      if d.regs.idx != st.regs.idx || d.regs.tmp != st.regs.tmp then
        [errAt pos st.base "the dispatch's registers are not the declared ones"]
      else match d.dflt with
        | some dflt =>
          let h := (Jump.checkCode d.regs n dflt).map some
          if st.start < h.length || itemsAt a (st.start - h.length) h.length != h then
            [errAt pos st.base s!"the bounds check before the dispatch is not Jump.checkCode for \
              the {n} declared cases and the default {dflt}"]
          else
            (if dispatchContiguous items a (st.start - h.length) (h.length + 5) then []
             else [inside pos st.base "checked dispatch, from its bounds check to its br"]) ++
            match a[st.start - 1]? with
            | some (_, bpos, _) =>
              if R bpos then
                [errAt (Pos.item bpos.1 bpos.2) st.base "the bounds check's b.hs to the default \
                  does not reach it (more than 1 MiB away) and would be relaxed, which \
                  Jump.checked_runs does not cover: place the default nearer"]
              else []
            | none => []
        | none =>
          if st.start ≥ 2 && boundsCheckBefore a st.start st.regs then
            [errAt pos st.base "the dispatch follows a bounds check of its index (cmp, b.hs): \
              declare the table with its default (Jump.checkedDecl)"]
          else if dispatchContiguous items a st.start 5 then []
          else [inside pos st.base "dispatch, from its adrp to its br"]
    | _ => [errAt pos st.base "the table is declared more than once"]
  let declErrs := ds.flatMap fun d =>
    let err (pos : Pos) (m : String) : Error := errAt pos d.base m
    let noSite := if siteBases.contains d.base then []
      else [err (.section 0) "no dispatch of Jump.code's shape loads this table"]
    noSite ++ match ix.firstAt[d.base]?, L.labels[d.base]? with
    | some ((si, ii), _, _), some (ls, o) =>
      let pos := Pos.item si ii
      let place :=
        if !(N.alloc.getD ls false) || N.code.getD ls false || N.write.getD ls false then
          [err pos s!"the table is in section {ls}: it must be in an allocated section that is \
            neither executable nor writable (.rodata)"]
        else []
      let align :=
        if o % 4 != 0 || N.align.getD ls 1 % 4 != 0 then
          [err pos s!"the table is not word-aligned (offset {o} in {ls}, which is guaranteed an \
            alignment of {N.align.getD ls 1}): ldrsw of its entries would be misaligned; \
            .p2align 2 before it"]
        else []
      let repl :=
        if N.syms[d.base]?.any (·.binding != .local) then
          [err pos "the base is a global or weak symbol, which another definition could replace \
            (the dispatch would load the replacement's address, the entries stay relative to this \
            one): use a .L label"]
        else []
      let slots := match tableSlots ix L d with
        | some (o, slots) =>
          (if slots.length < d.cases.length then
            [err pos s!"{d.cases.length} entries are declared, {slots.length} follow the base"]
           else []) ++
          ((slots.zip d.cases).zipIdx.filterMap fun ((pl, c), k) =>
            if slotOk L o k c pl then none
            else some (err (Pos.item pl.2.1.1 pl.2.1.2) s!"slot {k} is not the word \
              .4byte {c}+{4 * k}-. at offset {4 * k} of the table"))
        | none => []
      place ++ align ++ repl ++ slots
    | _, _ => [err (.section 0) "the base is not defined"]
  -- The interior of each declared dispatch: the offsets of its instructions after the first
  -- (the bounds check's, or the `adrp`'s), in its section name.
  let interior : Std.HashSet (String × Nat) := sites.foldl (init := {}) fun m st =>
    let a := O.getD st.sec #[]
    let n := match (byBase.getD st.base []) with
      | [(d, k)] => match d.dflt with
        | some dflt => (Jump.checkCode d.regs k dflt).length
        | none => 0
      | _ => 0
    let first := if st.start ≥ n then st.start - n else st.start
    ((a.extract (first + 1) (st.start + 5)).foldl (init := m) fun m pl =>
      m.insert (st.sec, L.offset pl.2.1))
  let intoErrs := if interior.isEmpty then [] else
    (placed p L).flatMap fun (sec, (si, ii), it, off) => match it with
    | .kraken (.instr i) =>
      let dest : Option (String × Int) := (targetClass i).bind fun c => match c.target with
        | .int64 d => some (sec.name.name, (off : Int) + d.toInt)
        | t => (AArch64.labelAddend t).bind fun (l, a) =>
          L.labels[l]?.map fun (ls, o) => (ls, (o : Int) + a)
      match dest with
      | some (ls, o) =>
        if o ≥ 0 && interior.contains (ls, o.toNat) then
          [.program ⟨.item si ii, .arch s!"{Print.instr i} goes inside a \
            declared jump-table dispatch, past its first instruction (it would skip the bounds \
            check, or enter mid-sequence): branch to its start"⟩]
        else []
      | none => []
    | _ => []
  siteErrs ++ declErrs ++ intoErrs

/-- **The indirect branch targets** (`Target.branchTargets`, and the declared tables' cases and
defaults): each is a label of this program whose first definition is followed, in its assembled
section (`Program.labelNext`: entries of one name in order, an alignment that emits no bytes
skipped), by an instruction in an allocated code section, at a multiple of 4 once `check` accepts
the program (`instrOffset`); and its definition cannot be replaced, since the table's `PREL32`
word (or the address an indirect branch takes) would then reach the replacement: not weak, and
not a global of default visibility under `--pic` (preemptible). Nor may it have a prefix the frame
code reserves for its own labels (`Frame.isProbeName`, `Frame.isOkName`): no declared target or
case is a frame code's label (what `Bti.cases_of_branchTargetErrors` gives). Only the declared
targets are checked: direct branches of raw assembly are not, and the frame code itself branches
to its reserved labels. -/
def branchTargetErrors (t : Target) (p : Program) (N : Names) : List Error :=
  let ts := dedupLabels (t.branchTargets ++ t.jumpTables.flatMap fun d => d.cases ++ d.dflt.toList)
  if ts.isEmpty then [] else
  let idx := p.labelNext
  ts.filterMap fun l =>
    let err (pos : Pos) (m : String) : Error := .program ⟨pos, .arch s!"the branch target {repr l} {m}"⟩
    if Frame.isProbeName l || Frame.isOkName l then
      some (err (.section 0) s!"has a prefix reserved for the frame code's labels \
        ({Frame.probePrefix}, {Frame.okPrefix})")
    else match idx[l]? with
    | none => some (err (.section 0) "is not defined")
    | some ((si, ii), nx) =>
      if !(nx matches some (.kraken (.instr _))) then
        some (err (.item si ii) "is not followed by an instruction in an allocated code \
          section (an indirect branch to it would not land on code)")
      else match N.syms[l]? with
        | some sym =>
          if sym.binding == .weak then
            some (err (.item si ii) "is a weak symbol, which a strong definition elsewhere would \
              replace: branch to a local alias (a .L label at the same place)")
          else if sym.binding == .global && sym.visibility == .default && t.codeModel == .pic then
            some (err (.item si ii) "is preemptible under --pic (global, default visibility): \
              branch to a local alias (a .L label at the same place)")
          else none
        | none => none

/-- **Addresses relaxation would move**: where relaxation inserts
code, a literal branch or `adr` displacement in that section name, and a label plus a nonzero
addend into it (in a branch, `adr`, `adrp`, `:lo12:` or a data word), would no longer mean
the address it meant in the program as given. They are refused, so relaxation never moves an
address the program names: every label moves with its code. So is a symbol of a literal size
(`.atLabel (.bytes n)`) at a label of such a section name whose extent does not end where an
item ends (`Layout.newExtent`), since its size after relaxation would be unknown; one whose
extent does end at an item is given the size of the same extent after relaxation
(`Layout.expand`).

One addend is not refused: slot `k` of a declared jump table (`slots`, from `validSlots`: the
word `case_k + 4k - .` at base `+ 4k`, the table in a section that is not executable, so that
relaxation does not move it). Its value is `case_k - base`: the addend is the word's offset in the
table, not an offset into the case's code, so the case moving with its code is what the
relocation tracks. -/
def relaxationErrors (p : Program) (N : Names) (L : Layout.Layout) (R : ItemPos → Bool)
    (slots : Std.HashSet ItemPos) : List Error :=
  let G := Layout.growingSections p R
  if G.isEmpty then [] else
  let ends := Layout.itemEnds p R L
  let extents := p.symbols.zipIdx.filterMap fun (sym, k) => match sym.definition with
    | some (.atLabel (.bytes n) _) =>
      if (N.secs[sym.name]?.map G.contains).getD false &&
          (Layout.newExtent p ends L sym.name n).isNone then
        some (Error.relaxation (.symbol k) s!"the size {n} of symbol {repr sym.name} does not \
          end where an item ends (write it as `untilLabel`)")
      else none
    | _ => none
  extents ++
  let moved (l : Kraken.Label) (a : Int) : Bool :=
    a != 0 && match N.secs[l]? with | some ls => G.contains ls | none => false
  p.sections.zipIdx.flatMap fun (s, si) => s.items.zipIdx.flatMap fun (it, ii) =>
    let pos := Pos.item si ii
    match it with
    | .kraken (.instr i) =>
      let txt := Print.instr i
      let lit := match targetClass i with
        | some c => match c.target with
          | .int64 _ => if G.contains s.name.name then
              [Error.relaxation pos s!"{txt}: a literal displacement in section {s.name.name}"]
              else []
          | _ => []
        | none => []
      lit ++ (AArch64.instrConsts i).filterMap fun (_, e) =>
        let inner := match e with | .pg_hi21 x | .lo12 x => x | e => e
        match AArch64.labelAddend inner with
        | some (l, a) => if moved l a then
            some (.relaxation pos s!"{txt}: the address {repr l}{AArch64.addendText a}") else none
        | none => none
    | .kraken (.word n e) =>
      match AArch64.wordShape n e with
      | some (.abs l a) =>
        if moved l a then [.relaxation pos s!"a data word to {repr l}{AArch64.addendText a}"]
        else []
      | some (.pcRel l a) =>
        if moved l a && !(n == 4 && slots.contains (si, ii)) then
          [.relaxation pos s!"a data word to {repr l}{AArch64.addendText a}"]
        else []
      | _ => []
    | _ => []

/-- The text of an instruction, a data word or a `.tlsdesccall` marker, as the errors quote it. -/
def itemText : Item → String
  | .kraken (.instr i) => Print.instr i
  | .kraken (.word n e) => AArch64.printWord n e
  | .tlsdescCall l => s!".tlsdesccall {Names.quote l}"
  | _ => ""

/-- Why a reference to `l` may not be folded: `l` is not a label of this program, or it is
preemptible under the code model. -/
def refIssue (cm : CodeModel) (N : Names) (l : Kraken.Label) : Option String :=
  if !N.secs.contains l then
    some s!"{repr l} is not defined in this program"
  else match N.syms[l]? with
    | some sym => if sym.preemptible cm then
        some s!"{repr l} is preemptible under --pic (a global or weak symbol of default \
          visibility; make it hidden or local)" else none
    | none => none

/-- Why `l` may not be folded by the assembler (in a difference, or a word relative to itself):
`refIssue`, or `l` is weak (another object's strong definition replaces it, but the folded
value keeps this one; black-box `as` folds without a relocation), or in a mergeable section
(`ld` may merge and move its entries after `as` folded the distance). -/
def foldIssue (cm : CodeModel) (N : Names) (l : Kraken.Label) : Option String :=
  match refIssue cm N l with
  | some w => some w
  | none =>
    if (N.syms[l]?.map (·.binding == .weak)).getD false then
      some s!"{repr l} is weak (a strong definition elsewhere would replace it, but GNU as \
        folds the distance; use a local alias)"
    else match N.secs[l]? with
      | some ls => if N.merge.getD ls false then
          some s!"{repr l} is in the mergeable section {ls} (ld may move it after GNU as \
            folds the distance)" else none
      | none => none

/-- Why a reference from section `s` to `l` would not be loaded: `s` is allocated and `l`'s
section is not. Only labels of this program are judged: for a symbol another object of the link
defines (a hidden import, say), that its section is allocated is a whole-link requirement, the
user's. -/
def loadIssue (N : Names) (s : Section) (l : Kraken.Label) : Option String :=
  if !s.name.flags.alloc then none else match N.secs[l]? with
    | some ls => if N.alloc.getD ls true then none else
        some s!"{repr l} is in the non-allocated section {ls}, which is not loaded"
    | none => none

/-- **No linker-created entry from a non-allocated section.** GNU `ld` makes the GOT slots, the
initial-exec slots and the TLS descriptors from the relocations of allocated sections only
(`_bfd_elf_link_check_relocs` skips the others: "we don't allow them to create GOT or PLT
entries"), so a reference from a non-allocated section that needs one has none unless an
allocated reference of the link creates it. Black box, 2.46, with no such reference: a GOT load
there fails `ld` (an assertion, under `-shared`, `-pie` and `-no-pie`), and the initial-exec
and descriptor loads fail `ld -shared` (`relocation truncated to fit`, also 2.42). The checker
refuses each: a non-allocated section is never loaded, so its code never runs, and the theorems
cover allocated sections only (`Fixup.Loaded`); the refusal is conservative when another
reference would create the entry. `what` names the reference. -/
def entryIssue (s : Section) (what : String) : Option String :=
  if s.name.flags.alloc then none else
  some s!"{what} from the non-allocated section {s.name.name}: GNU ld creates GOT slots and TLS \
    descriptors only for allocated sections' relocations, so it links only if an allocated \
    reference creates the same entry (code there is never loaded, so it never runs; keep the \
    access in an allocated section)"

/-- The checker's bound on the addend of an `adrp` and a 4-byte data word: `[-2^31, 2^31)`. This
is the checker's policy, tighter than the tools: black box, `as` keeps a global `.4byte gx+A`
for `A` up to `2^32 - 8` and refuses `2^32`, and `ld` rejects `adrp x0, .Lx+2^32` at `.Lx`. -/
def addendOk (a : Int) : Bool := decide (-2 ^ 31 ≤ a ∧ a < 2 ^ 31)

/-- The value GNU `as` folds a 4-byte data word to a local name `l` of this program (a label not
in the symbol table or of local binding, or a local common symbol) into: `l`'s offset in its
section plus the addend, at the layout `L`, the addend of a relocation against the section
symbol. Black box (2.42, 2.45.1, 2.46): `as` refuses the word unless that value is in
`(-2^32, 2^32)` ("value of … too large for field of 4 bytes"), `ABS32` and `PREL32` alike; a
local common symbol at offset `o` of `.bss` is folded the same way (black box, for 2 bytes:
`.2byte x` with a local `x` at `2^16` of `.bss` is refused). A name `as` keeps in the
relocation is not folded, and `as` then checks only the addend against the field: a global one,
and a label of a mergeable section when the addend is nonzero or the word is PC-relative
(black box: with `.Lx` at `2^16` in `.rodata.cst8`, `.2byte .Lx+1` and `.2byte .Lx-.` are
relocations against `.Lx`, while `.2byte .Lx` is refused). The checker's own addend bound (`addendOk`) is tighter. `as` 2.46
also keeps a defined local function's symbol (`docs/ASM-aarch64.md`, `localfn.json`), so for
one the bound is stricter than `as`. Offsets past `2^63`, where `as`'s 64-bit arithmetic wraps,
are refused by this rule as a matter of policy, not because `as` refuses them, and the message
says so. A same-section word relative to itself is resolved by `as`, not folded; the structural
checker refuses it unless the section's size bound plus `|A|` is below `2^31`
(`wordMayOverflow`), so the value tested here is in range for it. -/
def foldedWordIssue (N : Names) (L : Layout.Layout) (r : Ref) : Option String :=
  if !(r.field matches .data _ 4) || N.ex.contains r.sym then none else
  let place : Option (String × Nat) := match L.labels[r.sym]? with
    | some (ls, o) =>
      if N.merge.getD ls false && (r.addend != 0 || r.field matches .data true _) then none
      else some (ls, o)
    | none => L.commons[r.sym]?.map (".bss", ·)
  match place with
  | none => none
  | some (ls, o) =>
    let v : Int := (o : Int) + r.addend
    if -2 ^ 32 < v && v < 2 ^ 32 then none
    else if v.natAbs < 2 ^ 63 then
      some s!"the 4-byte word to {repr r.sym}{AArch64.addendText r.addend}: GNU as folds it to \
        section {ls} plus {v} (the offset of {repr r.sym} plus the addend), which is not in \
        (-2^32, 2^32), and refuses it"
    else
      some s!"the 4-byte word to {repr r.sym}{AArch64.addendText r.addend}: folded, it is section \
        {ls} plus {v} (the offset of {repr r.sym} plus the addend), beyond 2^63, where GNU as's \
        64-bit arithmetic wraps: the checker refuses it as a matter of policy"

/-- The addend rules of a relocated reference `r` (an `adrp`, a `:lo12:` operand, a `b`/`bl`
the assembler does not resolve, or a data word): to a label of this program, `l + a` is within
`l`'s section at the layout `L` (from its start to its end, inclusive), so that it is in the
window the code model guarantees for the section (for a 4-byte PC-relative data word
`l + a - .`, `R_AARCH64_PREL32`, to a label of a section that is not mergeable, only `l` itself:
its value is a difference, whose signed 32-bit range `ld` checks, and a jump table's entry
`.Lcase_k + 4k - .` puts `l + a` past the end of `l`'s section when `.Lcase_k` is near it,
with `4k` cancelled by the place, `.LJT + 4k`; `ld` does not range-check `PREL64`, and a
mergeable section's label plus an addend is outside what the link model describes), and for a weak definition `|a|` is also at
most `Check.addendBound` (a strong definition in another object replaces it, and `as` writes the
relocation against the symbol, so the address follows that definition: black box); to a common
symbol (which has no label),
`l + a` is within it (from 0 to its size, inclusive); a 4-byte word to a local label has its
folded value in `(-2^32, 2^32)` (`foldedWordIssue`); to another name not defined here, `|a|`
is at most `Check.addendBound` (`2 ^ 22`); and an `adrp`'s and a 4-byte word's addend is in `[-2^31, 2^31)`
(`addendOk`). -/
def addendIssue (N : Names) (L : Layout.Layout) (r : Ref) : Option String :=
  let a := r.addend
  match L.labels[r.sym]? with
  | some (ls, o) =>
    let prel32 := r.field == .data true 4 && !N.merge.getD ls false
    let off : Int := if prel32 then (o : Int) else (o : Int) + a
    let size := L.sizes.getD ls 0
    if off < 0 || off > size then
      some s!"the address {repr r.sym}{AArch64.addendText a} is at offset {off} of section {ls}, \
        outside it (0 to {size}): a reference to a label of this program stays within the \
        label's section"
    else if (N.syms[r.sym]?.any (·.binding == .weak)) && a.natAbs > Check.addendBound then
      some s!"the addend {a} of a reference to the weak definition {repr r.sym} is beyond ±2^22 \
        (4194304), the code model's bound: a strong definition in another object would replace \
        it, so the address need not be in this section"
    else if (r.field == .page || r.field matches .data _ 4) && !addendOk a then
      some s!"the addend {a} is not in [-2^31, 2^31)"
    else foldedWordIssue N L r
  | none =>
    match N.syms[r.sym]?.bind (·.definition) with
    | some (.common size _) =>
      if a < 0 || a > size then
        some s!"the address {repr r.sym}{AArch64.addendText a} is outside the common symbol \
          {repr r.sym} (0 to {size}): a reference to a common symbol stays within it"
      else if (r.field == .page || r.field matches .data _ 4) && !addendOk a then
        some s!"the addend {a} is not in [-2^31, 2^31)"
      else foldedWordIssue N L r
    | _ =>
      if a.natAbs ≤ Check.addendBound then none else
      some s!"the addend {a} of a reference to {repr r.sym}, which is not defined in this \
        program, is beyond ±2^22 (4194304), the code model's bound"

/-- What `checkCodeModel` knows of `l` under `cm`, for a reference from `s` (`symInfo`). -/
def Names.info (N : Names) (cm : CodeModel) (s : Section) (l : Kraken.Label) : SymInfo :=
  symInfo cm N.secs N.syms s.name.name l

/-- Why the name `l` is preemptible under `cm`. -/
def preWhy (N : Names) (l : Kraken.Label) : String :=
  if N.syms[l]?.any (·.isCommon) then
    "is a common symbol of default visibility (another object's definition may take its place)"
  else if N.secs.contains l then
    "is preemptible under --pic (a global or weak symbol of default visibility: make it hidden, \
      or use a local alias)"
  else "is not defined in this program (it may be in a shared library)"

/-- The text of a code-model error at a reference to `l` from section `s` (`si` its symbol's
facts, with the evidence fields). -/
def _root_.AArch64Asm.RefIssue.text (t : Target) (N : Names) (s : Section) (si : SymInfo) (l : Kraken.Label) :
    RefIssue → String
  | .gotLocal => s!"a GOT reference to {repr l}, which has local binding (GNU as writes its \
      relocation against the section symbol plus an offset, and ld drops the offset, so the slot \
      would hold the section's start; refer to it directly)"
  | .nullableBranch => s!"a branch to the undefined weak symbol {repr l} (it may be absent: ld \
      turns the branch into a nop in a static link, and into a call through a PLT entry to \
      address 0 otherwise; load its address from its GOT slot and call it only if it is not 0: \
      adrp x16, :got:{l}; ldr x16, [x16, :got_lo12:{l}]; cbz x16, 1f; blr x16; 1:)"
  | .nullableDirect => s!"a direct reference to the undefined weak symbol {repr l} (it may be \
      absent, at address 0, but ld may resolve a direct reference to it elsewhere, silently: \
      load its address from its GOT slot, adrp Xd, :got:{l}; ldr Xd, [Xd, :got_lo12:{l}])"
  | .preemptibleDirect =>
    let hint := if t.codeModel != .nonPic then "" else
      (if si.copy && !t.assumeCopyRelocs then
        ", or, under the copy-relocation contract, opt in with --assume-copy-relocs" else "") ++
      (if si.cplt && !t.assumeCanonicalPlt then
        ", or, under the canonical-PLT contract, opt in with --assume-canonical-plt" else "")
    s!"a direct reference to {repr l}, which {preWhy N l}: reach it through its GOT slot \
      (adrp Xd, :got:{l}; ldr Xd, [Xd, :got_lo12:{l}]){hint}"
  | .abs32Shared => s!"a 4-byte absolute data word to {repr l}, which {preWhy N l}: ld refuses \
      R_AARCH64_ABS32 against it unless another reference of the program forces a copy \
      relocation or a canonical PLT entry (opted in, under the contract, with \
      --assume-copy-relocs or --assume-canonical-plt; the word itself forces neither); use 8 bytes"
  | .abs32Pic => s!"a 4-byte absolute data word to {repr l} under --pie or --pic (it cannot be \
      relocated at load time; use 8 bytes)"
  | .textReloc => s!"an absolute data word to {repr l} in the read-only section {s.name.name} \
      under --pie or --pic (its dynamic relocation would be a text relocation; put it in a \
      writable section)"
  | .functionWord => s!"an 8-byte data word to {repr l}, which may be a shared library's \
      function: in a non-PIE executable ld resolves the word to a canonical PLT entry, the \
      function's address only under the canonical-PLT contract (opt in with \
      --assume-canonical-plt; or give the symbol type object if it is a data object, or load \
      its address from its GOT slot, adrp Xd, :got:{l}; ldr Xd, [Xd, :got_lo12:{l}])"
  | .nullableAddend => s!"an 8-byte data word to the undefined weak symbol {repr l} with a \
      nonzero addend (ld resolves it to the symbol's address plus the addend, so when the symbol \
      is absent the word holds the addend, not 0; use the addend 0 and add it after testing the \
      word for 0)"
  | .nullableFunctionWord => s!"an 8-byte data word to the undefined weak symbol {repr l} in a \
      non-PIE executable: if a shared library defines it as a function, ld resolves the word to \
      a PLT entry that is not canonical, which is not 0 when the function is absent and is not \
      its address elsewhere, silently (load its address from its GOT slot, adrp Xd, :got:{l}; \
      ldr Xd, [Xd, :got_lo12:{l}], or give the symbol type object if it is a data object)"

/-- The error of one reference `r` from section `s` (`si` its symbol's facts), if any: the code
model's (`Check.refError?`), then, for a word relative to itself to a label of its own section
name (which `as` folds), the fold rules (`foldIssue`) and its addend; for any other relocated
reference but a local-only branch, the load rule (`loadIssue`, but for `b`/`bl`, whose branch
rules have it) and the addend rules (`addendIssue`); for a GOT form, the load rule (the slot of
a symbol of a non-allocated section would not hold a loaded address). -/
def refMessage? (t : Target) (N : Names) (L : Layout.Layout) (s : Section) (si : SymInfo)
    (r : Ref) : Option String :=
  let dsoFn := N.syms[r.sym]?.any fun y => y.type != .object && y.visibility == .default
  match Check.refError? t.codeModel t.assumeCanonicalPlt s.name si dsoFn r with
  | some k => some (k.text t N s si r.sym)
  | none =>
    if r.got then (entryIssue s s!"a GOT reference to {repr r.sym}").orElse fun _ =>
      loadIssue N s r.sym
    else if r.field matches .condbr19 | .tstbr14 | .adr then none
    else if r.field matches .data true _ && si.here then
      (foldIssue t.codeModel N r.sym).orElse fun _ =>
        if r.field == .data true 4 && !addendOk r.addend then
          some s!"the addend {r.addend} is not in [-2^31, 2^31)" else none
    else if r.resolvedByAs si then none
    else
      let load := if r.field matches .branch26 _ then none else loadIssue N s r.sym
      load.orElse fun _ => addendIssue N L r

/-- A scaled `:lo12:` access (`LDST16`, `LDST32`, `LDST64_ABS_LO12_NC`: a load, store or `prfm` of
`2`, `4` or `8` bytes) to `l + a`, `l` a label of this program, at a multiple of its size: the
section is guaranteed that alignment and `l + a` is at a multiple of it at the layout `L` (the
linker refuses the relocation otherwise). For a weak definition, a strong definition in another
object replaces it; that the replacement's address plus `a` is a multiple of the access size is a
link requirement, the user's (its alignment alone is not enough when `a` is not a multiple of the
size: black box, an 8-aligned replacement makes `w+4` misaligned, and `ld` refuses the access,
"relocation truncated to fit"; it does not mislink). For a common symbol `l` (which has no label),
the alignment is the symbol's, and `a` is a multiple of the size: `as` places a local one at a
multiple of its alignment, and `ld` a global one, unless a strong definition elsewhere in the link
replaces it; that definition's alignment (and size) at least the common's is then a link
requirement, the user's (black box: with a smaller one `ld` warns, and refuses an access it
misaligns; it does not mislink). For a function that relies on a canonical PLT entry (`plt`: its
`SymInfo.cpltForced`), the entry is at a multiple of 8 (black box: `.plt` is aligned to 16, its
entries are 16 bytes, and 24 under `-z force-bti` or `-z pac-plt`), and `a` is a multiple of the
size; if another object of the link defines the function, `ld` resolves the reference to it and
makes no entry, and that definition's address plus `a` a multiple of the size is a link requirement,
the user's (black box: `ld` refuses an access it misaligns). A copied object's alignment is `ld`'s
choice and another object's label's is that object's: those are the user's contract (`ld` refuses a
misaligned access, it does not mislink). -/
def lo12AlignErrors (N : Names) (L : Layout.Layout) (plt : Kraken.Label → Bool) (pos : Pos)
    (i : Instr) : List Error :=
  match Encode.encode i with
  | .error _ => []
  | .ok frag => frag.fixups.filterMap fun f =>
    let scale : Nat := match f.kind with
      | .ldst16AbsLo12Nc => 2 | .ldst32AbsLo12Nc => 4 | .ldst64AbsLo12Nc => 8 | _ => 1
    if scale == 1 then none else
    match (L.labels[f.symbol]? : Option (String × Nat)) with
    | none => match N.syms[f.symbol]?.bind (·.definition) with
      | some (Definition.common _ al) =>
        if al % scale == 0 && f.addend % (scale : Int) == 0 then none else
        some (.reference pos s!"{Print.instr i}: a {scale}-byte :lo12: access to \
          {repr f.symbol}{AArch64.addendText f.addend}, at offset {f.addend} of the common symbol \
          {repr f.symbol} (aligned to {al}), not a multiple of {scale}")
      | _ =>
        if !plt f.symbol || f.addend % (scale : Int) == 0 then none else
        some (.reference pos s!"{Print.instr i}: a {scale}-byte :lo12: access to \
          {repr f.symbol}{AArch64.addendText f.addend}, at offset {f.addend} of its canonical PLT \
          entry (aligned to 8), not a multiple of {scale}")
    | some (ls, o) =>
      let al := N.align.getD ls 1
      let off := (o : Int) + f.addend
      if al % scale == 0 && off % scale == 0 then none else
      some (.reference pos s!"{Print.instr i}: a {scale}-byte :lo12: access to \
        {repr f.symbol}{AArch64.addendText f.addend}, at offset {off} of section {ls} (aligned to \
        {al}), not a multiple of {scale}")

/-- Whether the loader may relocate an 8-byte absolute word `r` in section `s` under `cm`
(`R_AARCH64_ABS64` or `R_AARCH64_RELATIVE`), conservatively: in any allocated section, writable or
not, under `pie` or `pic` for every symbol, and under `nonPic` for a name that may bind outside the
executable, `preempt` (`Symbol.preemptible`: of default visibility, and undefined or common), unless
it is not nullable and the program forces a copy relocation or a canonical PLT entry for it
(`SymInfo.copyForced`, `cpltForced`). A word exempted so relies on the forcing evidence: that a
forcing reference survives the link whenever the word does (is not in a section `--gc-sections`
discards while it keeps the word) is the opt-ins' whole-link contract, which `kindOk` assumes too
for the references it accepts on that evidence (*Forcing references must survive the link* in
`docs/ASM-aarch64.md`). With one forced, `ld` resolves the word at link time to the copy or the
entry (black box, 2.42, 2.45.1, 2.46: in a non-PIE executable, `.8byte` at offset 1 or 4 of `.data`
or `.rodata` to a shared library's object with an `adrp` to it, or to its function, gets no dynamic
relocation, and the word holds the address the library sees; without the `adrp`, the word in `.data`
to the object gets an `R_AARCH64_ABS64`). Nullability alone does not make a word dynamic: an
undefined hidden weak name is resolved at link time, to a definition in the executable or to 0
(black box, the same versions: `.8byte hw` at offset 1 of `.data`, `hw` hidden and weak, absent,
defined in another object, or defined only by a shared library of the link, gets no dynamic
relocation and holds 0, the definition's address, and 0). Any other name under `nonPic` (a local
label, a defined non-preemptible symbol, a hidden undefined one) is resolved statically into the
executable, and a non-allocated section's words are resolved statically too. -/
def dynWord (cm : CodeModel) (s : Section) (si : SymInfo) (preempt : Bool) (r : Ref) : Bool :=
  r.field == .data false 8 && !r.got && s.name.flags.alloc &&
    (cm != .nonPic || (preempt && (si.nullable || !(si.copyForced || si.cpltForced))))

/-- A dynamic 8-byte word (`dynWord`) at offset `off` of section `s` must be at a multiple of 8:
the AAELF64 dynamic relocations need an aligned place, and GNU `ld` emits one at any place
without a diagnostic (black box, 2.42, 2.45.1, 2.46: `.8byte` at offset 1, 2 or 4 of an 8-aligned
`.data` gives an unaligned `R_AARCH64_RELATIVE` or `R_AARCH64_ABS64`). The place is known to be
aligned only when the section is guaranteed an alignment of 8 (`Names.align`) and `off` is a
multiple of 8. -/
def dynWordAlignIssue (N : Names) (s : Section) (off : Nat) : Option String :=
  let al := N.align.getD s.name.name 1
  if al % 8 == 0 && off % 8 == 0 then none
  else if al % 8 != 0 then
    some s!"an 8-byte word that may be a dynamic relocation must be 8-aligned, but section \
      {s.name.name} is guaranteed an alignment of {al} only, so its place's alignment is not \
      known (GNU ld would emit an unaligned dynamic relocation without a diagnostic; align the \
      word itself: .p2align 3 before it and before any label that names it)"
  else
    some s!"an 8-byte word that may be a dynamic relocation must be 8-aligned, but it is at \
      offset {off} of section {s.name.name} (GNU ld would emit an unaligned dynamic relocation \
      without a diagnostic; align the word: .p2align 3 before it and before any label that names \
      it)"

/-- Whether the `b`/`bl` reference `r` in section `s` may need a veneer that it shares with another
branch to its symbol: `as` leaves it to the linker (not `Ref.resolvedByAs`, given the symbol's facts
`si`), its symbol is a label of this program exported to the symbol table (which `as` keeps in the
relocation), its addend passes the addend rules (`addendIssue`; a branch that fails them is refused
on its own and implicates no other), and the branch is not guaranteed in reach. A target that may go
through the PLT (`maybePlt`: undefined, or preemptible under `--pic`) is left out: a branch to it
with an addend is refused on its own (`bRuleErrors`), so the valid ones all have addend 0. A branch
is in reach when its target is a label of `s` itself that is not weak: the addend rules keep the
target, addend included, in `s` (`addendIssue`), and an executable section is at most 127 MiB, so
the branch reaches wherever `ld` places `s`. A weak definition may be replaced at static link time
by a strong one anywhere (black box, 2.42, 2.45.1, 2.46: `bl w` and `bl w+4` to a weak `w` beside
them in `.text`, replaced by a strong `w` 512 MiB away in another object, both reach `w` through one
veneer). Only this program's branches are seen: a conflict between them and another object's
branches to the same symbol (two checked objects, say, one defining `f` and branching to `f+4`, the
other branching to its import `f`) is the caller's, a whole-link requirement. -/
def veneerShared (cm : CodeModel) (N : Names) (L : Layout.Layout) (s : Section) (si : SymInfo)
    (r : Ref) : Bool :=
  (r.field matches .branch26 _) && !r.resolvedByAs si && !maybePlt cm N r.sym &&
    (addendIssue N L r).isNone &&
    match L.labels[r.sym]? with
    | some (ls, _) => N.ex.contains r.sym && (ls != s.name.name || si.weak)
    | none => false

/-- The symbols that two `b`/`bl` of the program that may need a veneer (`veneerShared`) name
with different addends. GNU `ld` routes every such branch out of reach through one veneer,
which goes to the symbol plus one of the addends, so the other branch reaches the wrong address
without a diagnostic (black box, 2.42, 2.45.1, 2.46: `bl f` and `bl f+4` to a global or hidden
`f` 512 MiB away both reach `f`; `tests/aarch64/veneer.sh`). A local label, written against its
section symbol (or, by `as` 2.46, a local function's own symbol), gets a veneer per addend.
Whether a branch to another section or another object is out of reach is not known here, so
every such pair is refused. One pass: the first addend per symbol, and `none` once a second
one is seen. -/
def sharedVeneers (t : Target) (p : Program) (N : Names) (L : Layout.Layout) :
    Std.HashSet Kraken.Label :=
  let adds : Std.HashMap Kraken.Label (Option Int) := p.sections.foldl (init := {}) fun m s =>
    s.items.foldl (init := m) fun m it => (itemRefs it).foldl (init := m) fun m r =>
      if !veneerShared t.codeModel N L s (N.info t.codeModel s r.sym) r then m
      else match m[r.sym]? with
        | none => m.insert r.sym (some r.addend)
        | some (some a) => if a == r.addend then m else m.insert r.sym none
        | some none => m
  adds.fold (init := {}) fun S l a => if a.isNone then S.insert l else S

/-! ### Thread-local access (milestone 20, step 20.9) -/

/-- The text of a code-model error at a TLS reference to `l` (`AArch64Asm.Program.CodeModel`,
"Thread-local access"). -/
def _root_.AArch64Asm.TlsIssue.text (N : Names) (l : Kraken.Label) : TlsIssue → String
  | .nullable => s!"a TLS reference to the undefined weak symbol {repr l} (it may be absent, and \
      an absent symbol has no thread-local storage: GNU ld keeps an unrelaxed TLS descriptor for \
      it even in an executable; define it, or declare it strong)"
  | .localExecPic => s!"a local-exec TLS reference to {repr l} under --pic (a shared library's \
      thread-local storage is not at a link-time offset from the thread pointer, and GNU ld \
      -shared accepts the relocations silently; use the TLS descriptor sequence)"
  | .localExecPreemptible => s!"a local-exec TLS reference to {repr l}, which {preWhy N l}: only \
      a definition in the executable is at a link-time offset from the thread pointer (use the \
      initial-exec sequence)"
  | .initialExecPic => s!"an initial-exec TLS reference to {repr l} under --pic, without the \
      initial-exec opt-in (`Target.iePic`, an API field): it needs static TLS space in every \
      process that loads the library (use the TLS descriptor sequence)"
  | .descriptorExe => s!"a TLS descriptor sequence for {repr l} outside --pic (GNU ld relaxes a \
      descriptor in an executable, so the linked words are not the sequence's; use the local-exec \
      or initial-exec sequence)"

/-- The sequence a TLS reference of model `m` must be in, in words. -/
def tlsSeqText : TlsModel → String
  | .localExec => "a local-exec sequence, `mrs xT, tpidr_el0; add xH, xT, :tprel_hi12:s+a, lsl \
      #12; add xD, xH, :tprel_lo12_nc:s+a` (64-bit general-purpose registers, consecutive but for \
      comments, with the same symbol and addend in both relocations)"
  | .initialExec => "an initial-exec sequence, `adrp xA, :gottprel:s; ldr xA, [xA, \
      :gottprel_lo12:s]` with `mrs xT, tpidr_el0` before, between or after them, then `add xD, \
      xA, xT` or `add xD, xT, xA` (64-bit general-purpose registers, consecutive but for \
      comments, xT not xA: GNU ld rewrites the `adrp` and the `ldr` in an executable, register by \
      register)"
  | _ => "a TLS descriptor sequence, `adrp x0, :tlsdesc:s; ldr x1, [x0, :tlsdesc_lo12:s]; add \
      x0, x0, :tlsdesc_lo12:s; .tlsdesccall s; blr x1; mrs xT, tpidr_el0; add xD, x0, xT` or \
      `add xD, xT, x0` (consecutive but for comments, xT not x0: the resolver's convention fixes \
      x0 and x1, and GNU ld rewrites the first four instructions)"

/-- The symbol and addend of a local-exec operator, `:tprel_hi12:s+a` (`hi`) or
`:tprel_lo12_nc:s+a`. -/
def tprelOperand? (hi : Bool) : ConstExpr → Option (Kraken.Label × Int)
  | .tprel_hi12 l a => if hi then some (l, a.toInt) else none
  | .tprel_lo12_nc l a => if hi then none else some (l, a.toInt)
  | _ => none

/-- The symbol and addend of a local-exec operator in the `add` at index `j` of `items`, if it is
one: `add xD, xN, :tprel_hi12:s+a, lsl #12` (`hi`) or `add xD, xN, :tprel_lo12_nc:s+a`. -/
def tprelAt (items : Array Item) (hi : Bool) (j : Option Nat) : Option (Kraken.Label × Int) := do
  let .kraken (.instr x) ← items[← j]? | none
  let (_, _, e) ← AArch64.addImm? (if hi then .S12 else .S0) x
  tprelOperand? hi e

/-- Why a TLS item at index `ii` of `items` (an assembled section, `streams`) is in no TLS
access sequence (`TlsSeq`): for a local-exec `add` next to the other one with another symbol or
addend, that; otherwise the sequence it must be in (`tlsSeqText`). -/
def tlsSeqIssue (items : Array Item) (ii : Nat) (it : Item) (m : TlsModel) : String :=
  let consts := match it with
    | .kraken (.instr i) => (AArch64.instrConsts i).map Prod.snd
    | _ => []
  let other := match consts.findSome? (tprelOperand? true), consts.findSome? (tprelOperand? false)
    with
    | some (l, k), _ =>
      (tprelAt items false (AArch64.nextNonComment items (ii + 1))).bind fun (l', k') =>
        if (l', k') != (l, k) then some ((l, k), (l', k')) else none
    | none, some (l, k) =>
      (tprelAt items true (AArch64.prevNonComment items ii)).bind fun (l', k') =>
        if (l', k') != (l, k) then some ((l', k'), (l, k)) else none
    | none, none => none
  match other with
  | some ((l, k), (l', k')) =>
    s!"the :tprel_hi12: and :tprel_lo12_nc: of a local-exec access name \
      {repr l}{AArch64.addendText k} and {repr l'}{AArch64.addendText k'}: both relocations must \
      carry the same symbol and addend"
  | none => s!"not in {tlsSeqText m}"

/-- **The program's sections as GNU `as` assembles them**, for the TLS sequences: for each
section name, in the order of its first entry, the items of its entries concatenated in order,
each with its position in `p` (section and item index); and for each section entry, its name's
index and the index there of the entry's first item. GNU `as` continues a section where its
previous entry ended, so a sequence may span two entries of one name (black box, 2.46: the
initial-exec sequence split after its `adrp`, with a `.tdata` entry between the two `.text`
ones, assembles to the same object as the unsplit one). Unlike `Program.assembled`, it needs no
layout. -/
structure Streams where
  names : Array String
  items : Array (Array Item)
  pos : Array (Array (Nat × Nat))
  base : Array (Nat × Nat)

/-- `Streams` of `p`: one pass over its sections. -/
def streams (p : Program) : Streams := Id.run do
  let mut idx : Std.HashMap String Nat := {}
  let mut S : Streams := ⟨#[], #[], #[], #[]⟩
  for (s, si) in p.sections.zipIdx do
    let k := idx.getD s.name.name S.items.size
    if k == S.items.size then
      idx := idx.insert s.name.name k
      S := { S with names := S.names.push s.name.name, items := S.items.push #[],
                    pos := S.pos.push #[] }
    S := { S with
      base := S.base.push (k, (S.items.getD k #[]).size)
      items := S.items.modify k (· ++ s.items.toArray)
      pos := S.pos.modify k (· ++ ((List.range s.items.length).map ((si, ·))).toArray) }
  return S

/-- Every TLS access sequence of the program (`AArch64.tlsSeqs` of each assembled section,
`streams`), with its section name and the positions in `p` of its items, in order: by section
name in the order of its first entry, then in assembled order. -/
def tlsSeqPos (p : Program) : List (String × AArch64.TlsSeq × List (Nat × Nat)) :=
  let S := streams p
  S.items.zipIdx.toList.flatMap fun (a, k) =>
    (AArch64.tlsSeqs a).map fun q =>
      (S.names.getD k "", q, q.items.map fun j => (S.pos.getD k #[]).getD j (0, 0))

/-- The items of a program (section and item index) that are in a TLS access sequence
(`tlsSeqPos`). -/
def tlsSeqItems (p : Program) : Std.HashSet (Nat × Nat) :=
  (tlsSeqPos p).foldl (init := {}) fun S (_, _, ps) => ps.foldl (init := S) (·.insert ·)

/-- The names some instruction of the program reaches by initial-exec (`:gottprel:` or
`:gottprel_lo12:`). -/
def ieNames (p : Program) : Std.HashSet Kraken.Label :=
  p.sections.foldl (init := {}) fun S s => s.items.foldl (init := S) fun S it => match it with
    | .kraken (.instr i) => match AArch64.instrTlsRef i with
      | some (.initialExec, l) => S.insert l
      | _ => S
    | _ => S

/-- Why a descriptor access to `l` is refused when the unit also reaches `l` by initial-exec
(`ieNames`): GNU `ld -shared` then relaxes the descriptor sequence to initial-exec, even with
`--no-relax` (black box, 2.45.1 and 2.46: the descriptor's `ldr` becomes the initial-exec slot's
load and its `add` and `blr` become `nop`s; the same sequence alone keeps its `blr`), so the linked words are not the sequence's (the plan's shared-library exception,
milestone 20's finding 8: `ld -shared` keeps descriptors except alongside an initial-exec
access). -/
def descWithIeIssue (l : Kraken.Label) : String :=
  s!"a TLS descriptor sequence for {repr l}, which this unit also reaches by initial-exec: GNU ld \
    -shared then relaxes the descriptor to initial-exec (even with --no-relax), so the linked \
    words are not the sequence's; use one model for {repr l}"

/-- **No branch into a TLS access sequence**: no direct branch or `adr` of the program (a label
plus an addend, or a literal displacement) has a destination inside a TLS sequence, from its
second instruction's first byte to its last instruction's last, at the layout `L` (a label inside one already breaks it,
`AArch64.tlsSeqs`; but `b .Lt+4`, `.Lt` before the `mrs`, enters past it). As `tableErrors`
does for the jump-table dispatches: GNU `ld` rewrites the initial-exec and descriptor sequences
as wholes, and the local-exec one's registers are set by its first instruction. -/
def tlsEntryErrors (p : Program) (L : Layout.Layout) : List Error :=
  -- Every byte from the second instruction's start to the sequence's end (an `adr` addresses
  -- bytes: `adr x5, .Lq+5` is inside the second instruction too; Codex's round 15).
  let interior : Std.HashSet (String × Nat) :=
    (tlsSeqPos p).foldl (init := {}) fun m (n, _, ps) => match ps.drop 1, ps.getLast? with
      | second :: _, some last =>
        let lo := L.offset second
        (List.range (L.offset last + 4 - lo)).foldl (init := m) fun m d => m.insert (n, lo + d)
      | _, _ => m
  if interior.isEmpty then [] else
  (placed p L).flatMap fun (sec, (si, ii), it, off) => match it with
    | .kraken (.instr i) =>
      let dest : Option (String × Int) := (targetClass i).bind fun c => match c.target with
        | .int64 d => some (sec.name.name, (off : Int) + d.toInt)
        | t => (AArch64.labelAddend t).bind fun (l, a) =>
          L.labels[l]?.map fun (ls, o) => (ls, (o : Int) + a)
      match dest with
      | some (ls, o) =>
        if o ≥ 0 && interior.contains (ls, o.toNat) then
          [.reference (.item si ii) s!"{Print.instr i}: goes inside a TLS access sequence, past \
            its first instruction (GNU ld rewrites the sequence as a whole, and its first \
            instruction sets the registers the rest read): branch to its start"]
        else []
      | none => []
    | _ => []

/-- **No line row inside a TLS access sequence**: no `.loc` is consumed by an instruction of a TLS
sequence after its first (Codex's round 13). GNU `as` attaches a pending `.loc` to the next
instruction in program order, in whatever section (`Check.locErrors`), so with a sequence split
across two entries of its section, a `.loc` at the end of an intervening code entry annotates
the second entry's first instruction, inside the sequence (black box, 2.46: `.loc 1 7 0` at the
end of a `.text.other` entry between the two `.text` ones gives a row at the `ldr`, `.text+4`).
Within an entry, a `.loc` already breaks the sequence (`AArch64.tlsSeqs`). The error is at the
`.loc`. -/
def tlsLocErrors (p : Program) : List Error := Id.run do
  let interior : Std.HashSet (Nat × Nat) :=
    (tlsSeqPos p).foldl (init := {}) fun m (_, _, ps) => ps.drop 1 |>.foldl (init := m) (·.insert ·)
  if interior.isEmpty then return []
  let mut errs : Array Error := #[]
  let mut pending : Option (Nat × Nat) := none
  for (s, si) in p.sections.zipIdx do
    for (it, ii) in s.items.zipIdx do
      match it with
      | .loc .. => pending := some (si, ii)
      | .kraken (.instr i) =>
        if let some (ls, li) := pending then
          if interior.contains (si, ii) then
            errs := errs.push (.reference (.item ls li) s!"a .loc that GNU as attaches to the \
              next instruction in program order, {Print.instr i} at sections[{si}].items[{ii}], \
              inside a TLS access sequence past its first instruction (the sequence continues \
              there from an earlier entry of {s.name.name}): its line row would annotate the \
              sequence's interior; give the .loc an instruction of its own section entry, or \
              keep the sequence in one entry")
        pending := none
      | _ => pure ()
  return errs.toList

/-- The lower bound the unit shows on `TPREL(S + A)` for a strong or local definition of `l` here
(at offset `o` of its section at the layout `L`): `max(16, a_s) + o + A`, where `a_s` is the
alignment the program guarantees the section (`Names.align`). AArch64's TLS block starts 16 bytes
after the thread pointer (SYSVABI64's variant I, its TCB), GNU `ld` places the segment's first
byte at `TPREL` `max(16, p_align)` with `p_align` at least `a_s` (black box, 2.42, 2.45.1, 2.46),
and the section is at or after the segment's start, at a multiple of `a_s`. It is exact only when
the section starts the segment and nothing else raises its alignment.
For a definition in a mergeable section, only `16 + A`: `ld` may merge its entries, so its input
offset is not kept (black box, a `.tdata.m` with `SHF_MERGE` whose two equal entries `ld`
merged, `TPREL` 16 for the second), but the TLS block still starts 16 bytes past the thread
pointer. None for a weak definition (a strong one elsewhere may replace it) or a name not defined
here. -/
def tprelBound (N : Names) (L : Layout.Layout) (l : Kraken.Label) (a : Int) : Option Int :=
  if N.syms[l]?.any (fun y : Symbol => y.binding == Binding.weak) then none else
  L.labels[l]?.bind fun (ls, o) =>
    if N.merge.getD ls false then some (16 + a) else
    some ((max 16 (N.align.getD ls 1) : Nat) + (o : Int) + a)

/-- Why the TLS object `l`, a definition of this program, is not within its section's contents
at the layout `L` (its bytes from its label's offset), if it is not. A TLS section is never
mergeable (`tlsSectionName`: the core gives `.tdata.*` and `.tbss.*` exactly `.tdata`'s and
`.tbss`'s flags), so its input offsets are kept. -/
def tlsExtentIssue (N : Names) (L : Layout.Layout) (l : Kraken.Label) : Option String := do
  let (ls, o) ← L.labels[l]?
  let n ← match N.syms[l]?.bind (·.definition) with
    | some (.atLabel (.bytes n) _) => some n
    | some (.atLabel (.untilLabel e) _) => L.labels[e]?.map fun (_, oe) => oe - o
    | _ => none
  let size := L.sizes.getD ls 0
  if o + n > size then
    some s!"the TLS object {repr l} ({n} bytes at offset {o} of {ls}) is not within the {size} \
      bytes of its section: GNU ld allocates thread-local storage only for the TLS segment's \
      contents (an empty .tbss gives no PT_TLS, and the access is to storage never allocated)"
  else none

/-- Whether GNU `ld`'s default linker scripts put an input section of this name in the TLS
segment: `.tdata` and `.tdata.*` in the output `.tdata`, `.tbss` and `.tbss.*` in the output
`.tbss`, its `NOBITS` tail. They list `.gnu.linkonce.td.*` and `.gnu.linkonce.tb.*` there too
(and `.tcommon`), names a custom section cannot take (`Check.reservedPrefixes` has `.gnu`); the
lists are the same in the `-no-pie`, `-pie` and `-shared` scripts of 2.42 and 2.46
(`ld --verbose`). Any other `SHF_TLS` name is either matched by an earlier rule of the script
and mapped outside the segment (Codex's round 7: `.stub` goes in the output `.text`, which then
has `SHF_TLS`, and with a `.rodata` between it and `.tdata` the link fails, black box 2.42 and
2.46) or an orphan, which `ld` places after `.tdata` in link order (Codex's round 6: a `NOBITS`
one before one with contents shares its addresses, or gives the `PT_TLS` `p_filesz >
p_memsz`). The structural checker gives `.tdata.*` and `.tbss.*` exactly `.tdata`'s and
`.tbss`'s flags (`familyFlagsOk`), so every TLS section is allocated and writable, has no merge
or execute flag, and is `NOBITS` exactly when it is in `.tbss`. -/
def tlsSectionName (n : String) : Bool :=
  [".tdata", ".tbss"].any fun f => n == f || n.startsWith (f ++ ".")

/-- Why a TLS section whose name is not in the TLS families is refused (`tlsSectionName`). -/
def tlsNameIssue (n : String) : String :=
  s!"the TLS section {n} is not named .tdata.* or .tbss.*: GNU ld's default scripts put only \
    those in the TLS segment, and map other names elsewhere (.stub goes in .text) or place them \
    by link order, so the link may fail, the PT_TLS be malformed or objects share storage; name \
    it .tdata.* (contents) or .tbss.* (NOBITS)"

/-- Why a section named `.tcommon` is refused, whatever its flags (`tlsDefErrors`; Codex's round
8). The converse of `tlsSectionName`: every input-section pattern the default scripts (2.42 and
2.46, `-no-pie`, `-pie` and `-shared`, `ld --verbose`) place in the TLS output sections must be TLS.
Those are `.tdata : { *(.tdata .tdata.* .gnu.linkonce.td.*) }` and
`.tbss : { *(.tbss .tbss.* .gnu.linkonce.tb.*) *(.tcommon) }`. `.tdata` and `.tbss` are standard
names, whose flags are fixed; the core's family rule gives `.tdata.*` and `.tbss.*` exactly their
flags, TLS among them (`familyFlagsOk`); and `.gnu.linkonce.*` is a reserved prefix
(`Check.reservedPrefixes`). Only the exact name `.tcommon` remains: GNU `ld` folds it into the
output `.tbss`, so an ordinary object there gets a TLS address. Black box, 2.42 and 2.46: a
writable `NOBITS` `.tcommon` beside a nonempty `.tbss` puts its object outside every `PT_LOAD`
under `-no-pie` (Codex's repro faults reading it under QEMU), and a `PROGBITS` one turns the
output `.tbss` into `PROGBITS`. A TLS `.tcommon` is refused by this rule alone. -/
def tcommonIssue : String :=
  "a section named .tcommon: GNU ld's default scripts fold it into the TLS .tbss whatever its \
    flags, so its objects get TLS addresses (an ordinary one may be outside every loaded \
    segment); use another name (.bss.* for zero-initialised data, .tbss.* for TLS)"

/-- The names GNU `ld` defines itself, each with how it treats a global or weak definition of the
program (`linkerNameErrors`). `_TLS_MODULE_BASE_`, `_DYNAMIC` and `__GNU_EH_FRAME_HDR` are `ld`'s
own (black box, 2.42 and 2.46, `-no-pie`, `-pie` and `-shared`, each with and without
`--eh-frame-hdr`): it replaces a weak definition of each; a strong `_TLS_MODULE_BASE_` is a
multiple definition; a strong `_DYNAMIC` is one in a `-pie` or `-shared` link and is replaced
without a diagnostic in a dynamically linked `-no-pie` one; and `__GNU_EH_FRAME_HDR` is `ld`'s
only under `--eh-frame-hdr`, which GCC's driver passes to every dynamic link, a strong one then a
multiple definition. The other names `ld` synthesises outside `PROVIDE` keep the program's
definition, weak or strong, in every one of those links: `__ehdr_start`, and `__start_X` and
`__stop_X` for a section `X` (probed with `foo`); their imports are refused by
`reservedNamespace`. AArch64's `ld` never defines `_PROCEDURE_LINKAGE_TABLE_`, whose string the
binaries hold for other targets (its import is an undefined reference, even with a PLT). The others are the symbols the default executable scripts, `-no-pie`
and `-pie`, of 2.42 and 2.46 (`ld --verbose`) assign unconditionally, not by `PROVIDE` or
`PROVIDE_HIDDEN`; the assignment replaces a definition of the program, weak or strong, without
a diagnostic (black box, both versions and both modes; `-shared` scripts only `PROVIDE` them).
The `PROVIDE` names yield to a definition (`providedNames`). The core reserves
`_GLOBAL_OFFSET_TABLE_` (`Check.reservedNames`). -/
def linkerNames : List (String × String) :=
  [("_TLS_MODULE_BASE_", "at the TLS segment's start (it replaces a weak definition, and a strong \
      one is a multiple definition)"),
   ("_DYNAMIC", "at .dynamic in a dynamically linked output (it replaces a weak definition; a \
      strong one is a multiple definition in a PIE or shared object, and replaced in a non-PIE \
      executable)"),
   ("__GNU_EH_FRAME_HDR", "at .eh_frame_hdr under --eh-frame-hdr, which GCC's driver passes to \
      every dynamic link (it replaces a weak definition, and a strong one is a multiple \
      definition)")] ++
  ["_edata", "__bss_start", "__bss_start__", "_bss_end__", "__bss_end__", "__end__", "_end"].map
    fun n => (n, "in its default executable linker scripts, unconditionally (the assignment \
      replaces a definition, weak or strong)")

/-- The names GNU `ld`'s default scripts define only by `PROVIDE` or `PROVIDE_HIDDEN`, beyond
`linkerNames`: the union, over the `-no-pie`, `-pie` and `-shared` scripts of 2.42 and 2.46
(`ld --verbose`), of the provided names that no executable script assigns unconditionally (the
`-shared` scripts also `PROVIDE` `linkerNames`' script names). Such a name yields to any
definition, so a definition of the program, global, weak or local, stays accepted (black box,
2.42 and 2.46). But an import that no input defines binds to the script's non-TLS address, so
only a TLS reference to an import of one is refused (`linkerTlsIssue`; Codex's round 10). -/
def providedNames : List String :=
  ["end", "edata", "etext", "_etext", "__etext", "__data_start", "__executable_start",
   "__tdata_start", "__preinit_array_start", "__preinit_array_end", "__init_array_start",
   "__init_array_end", "__fini_array_start", "__fini_array_end", "__rela_iplt_start",
   "__rela_iplt_end"]

/-- Whether `l` starts with `__`: the part of the C implementation's reserved namespace (C11 7.1.3)
in which GNU `ld` defines names of its own, as an open family, so that a TLS import of one may
bind silently to `ld`'s non-TLS address (`linkerTlsIssue`). Black box, 2.42 and 2.46: an
initial-exec access to an imported hidden TLS `__ehdr_start`, or `__start_foo`/`__stop_foo`
beside a section `foo`, links and reads outside the TLS block; and `ld` makes `__start_X` and
`__stop_X` for every section `X` with a C identifier's name (the binaries' `__start_%s`).

Not `_` and an uppercase letter (Codex's round 14; C++'s `_Z…` and Rust v0's `_R…` mangled names
are ordinary TLS objects). There a TLS import risks no silently wrong binary but for the names in
the tables: every `_` and uppercase string of the 2.42 and 2.46 binaries (295, BFD linked in
statically), taken as an initial-exec import that no input defines, beside `.tdata` and unwind
data, linked `-no-pie`, `-pie` (both `--eh-frame-hdr`) and `-shared`, statically and against a
shared library with a PLT call, gives an undefined-reference error in the executables, and an
undefined dynamic import in the shared object, except for `_GLOBAL_OFFSET_TABLE_` (the core
reserves it), and `_DYNAMIC` and `_TLS_MODULE_BASE_` (`linkerNames`). Another input's non-TLS
definition is an error too ("TLS reference … mismatches non-TLS definition", both versions), and
the only `ld` name format with one `_` is `_binary_%s_%s`, for `-b binary` inputs, lowercase. -/
def reservedNamespace (l : Kraken.Label) : Bool :=
  match l.toList with
  | '_' :: '_' :: _ => true
  | _ => false

/-- Whether `l` is a name GNU `ld` gives a raw binary input (`-b binary f`, Codex's round 15):
`_binary_`, then the file's name as given with every character but an ASCII letter or digit made
`_`, then `_start`, `_end` or `_size` (black box, 2.42 and 2.46: `a-b.c` gives
`_binary_a_b_c_start`). `ld` defines them as it reads the input, as ordinary symbols, so like
`linkerNames` it replaces a weak definition of the program (a TLS one too, its references then
reaching the input's bytes) and a strong one is a multiple definition (`-no-pie`, `-pie` and
`-shared`), and it binds a TLS import to them silently: a hidden initial-exec import of
`_binary_foo_start` beside a 4-byte `.tdata` and a raw `foo` links to `TP + 20`, outside the TLS
block. Refused as `linkerNames` are (`linkerName?`).

This closes the names `ld` synthesises from its inputs. Of the input formats AArch64's `ld`
accepts (`ld --help`: ELF, PE COFF, `srec`, `symbolsrec`, `verilog`, `tekhex`, `binary`, `ihex`
and `plugin`), only `binary` makes names (black box, 2.46, each format made with `objcopy -O`
from an object defining `named`): `srec` and `ihex` inputs carry no symbols, `verilog` is
output-only, and `symbolsrec`, `tekhex` and PE COFF ones carry their own symbols, under the
input's names (`plugin` inputs are compiled to ELF before the final link). Those foreign
symbols are a stated link-time assumption ("Thread-local access" in `docs/ASM-aarch64.md`): `ld`
checks a TLS reference against an ELF input's definition ("TLS reference … mismatches non-TLS
definition"), but not against theirs (black box, 2.42 and 2.46: a TLS import of `named` links
against a PE COFF input, and against `tekhex` and `symbolsrec` ones with
`--accept-unknown-input-arch`). `--defsym`, a linker script's assignments and the like are
the link's own choices, outside the unit. -/
def binaryInputName (l : Kraken.Label) : Bool :=
  let cs := l.toList
  let pre := "_binary_".toList
  cs.take pre.length == pre && ["_start", "_end", "_size"].any fun suf =>
    let x := suf.toList
    cs.length > pre.length + x.length && cs.drop (cs.length - x.length) == x &&
      ((cs.drop pre.length).take (cs.length - pre.length - x.length)).all
        fun c => (c.isAlphanum && c.toNat < 128) || c == '_'

/-- How GNU `ld` defines `l` itself, if it does, replacing a weak definition of the program and
refusing a strong one, or replacing either: `linkerNames`, then `binaryInputName`. -/
def linkerName? (l : Kraken.Label) : Option String :=
  (linkerNames.lookup l).orElse fun _ =>
    if binaryInputName l then
      some "for a raw binary input (-b binary), as _binary_ and the file's name then _start, \
        _end or _size (it replaces a weak definition, and a strong one is a multiple definition)"
    else none

/-- Why a TLS reference to `l` is refused (Codex's rounds 9 to 11), the reference binding to a
definition by GNU `ld` that is not a TLS object of another input:

* `l` is defined here, global or weak, but `ld` replaces that definition (`linkerNames`; refused
  at the symbol too, `linkerNameErrors`). A local definition is the unit's own, and its
  references bind to it.
* `l` is an import, not defined here, starting with `__` (`reservedNamespace`) or in one of the
  tables (`linkerNames`, `providedNames`; `_DYNAMIC`, `_TLS_MODULE_BASE_`, `_end`, `_edata`,
  `_etext`, `_bss_end__`, `end`, `edata` and `etext` do not start with `__`): when no input defines it as a TLS object, `ld` may define it
  itself, as a non-TLS address, and the reference binds to that. Black box, 2.42 and 2.46: an
  initial-exec access to an imported hidden TLS `__ehdr_start`, or `__start_foo`/`__stop_foo`
  beside a section `foo`, links and reads outside the TLS block; a local-exec access to an
  imported hidden `end` beside 8 bytes of `.tdata` reads `TP + 0x18`, past the block; to an
  imported `_end` beside another input's TLS `_end`, `TP + 0x20`, the script's. The unit cannot
  see whether another input defines it, so the refusal is conservative then; a definition here
  takes precedence (over `PROVIDE` and `ld`'s synthesised names alike) and stays accepted, but
  for `linkerNames`.

Non-TLS references to all these names stay accepted (C code reads `_end` and `__bss_start`). -/
def linkerTlsIssue (N : Names) (l : Kraken.Label) : Option String :=
  match N.syms[l]?.filter (·.definition.isSome) with
  | some y =>
    if y.binding == .local then none else
    (linkerName? l).map fun why =>
      s!"a TLS reference to {repr l}, which GNU ld defines itself {why}: the reference binds \
        to ld's definition, not to this one; use another name"
  | none =>
    if !reservedNamespace l && !providedNames.contains l && (linkerName? l).isNone then
      none else
    some s!"a TLS reference to the import {repr l}, a name GNU ld may define itself as a non-TLS \
      address when no input defines it (a name starting with __, or one ld defines itself or its \
      default scripts assign or PROVIDE): the reference then binds to that \
      address, not to a TLS object; define it in this unit or use another name"

/-- A global or weak definition of a name GNU `ld` defines itself (`linkerNames`), at the symbol,
whatever its type, referenced or not: a reference, here or in another unit, then reaches `ld`'s
definition. A local one is the unit's own. -/
def linkerNameErrors (p : Program) : List Error :=
  p.symbols.zipIdx.filterMap fun (y, k) =>
    if y.binding == .local || y.definition.isNone then none else
    (linkerName? y.name).map fun why =>
      .program ⟨.symbol k, .arch s!"a global or weak definition of {y.name}, which GNU ld defines \
        itself {why}: use another name"⟩

/-- The TLS names some item of the program references (any TLS operator, or a `.tlsdesccall`
marker). -/
def tlsRefNames (p : Program) : Std.HashSet Kraken.Label :=
  p.sections.foldl (init := {}) fun S s => s.items.foldl (init := S) fun S it => match it with
    | .kraken (.instr i) => match AArch64.instrTlsRef i with
      | some (_, l) => S.insert l
      | none => S
    | .tlsdescCall l => S.insert l
    | _ => S

/-- **The TLS storage** (see the module documentation and docs/ASM-aarch64.md, "Thread-local
access"), checked at its definitions, whether or not the unit references them, since another
unit may (an exported definition, which that unit's checker cannot see):

* every TLS section (`SHF_TLS`) is named `.tdata`, `.tdata.*`, `.tbss` or `.tbss.*`
  (`tlsSectionName`, `tlsNameIssue`), at its first fragment, labels or none: with the core's
  family flags, it is then allocated, and in the segment's `NOBITS` tail exactly when it is
  `NOBITS`; conversely no section, TLS or not, is named `.tcommon` (`tcommonIssue`), the one
  other name the scripts put in the TLS segment that the core does not already make TLS;
* every TLS object this program defines (a `tlsObject` symbol with an `atLabel` definition), at
  its first label, is within its section's contents (`tlsExtentIssue`);
* a zero-size TLS object that is referenced or not local needs its own section to have TLS
  bytes: when the linked TLS sections are all empty, GNU `ld` emits no `PT_TLS`, so there is no
  module block for its address (black box: a descriptor for a lone zero-size `tv` returned
  `0x1`). Only its own section is sure to survive `--gc-sections` with the reference (black box:
  an unreferenced `.tdata.support` holding the unit's only TLS bytes is dropped, and the
  descriptor returned `0x1`), so storage elsewhere, in this unit or another input, does not count:
  a conservative refusal when another input supplies it.

The names GNU `ld` defines itself, `_TLS_MODULE_BASE_` among them, are checked for every symbol
(`linkerNameErrors`). -/
def tlsDefErrors (p : Program) (N : Names) (L : Layout.Layout) : List Error :=
  let tlsSec := p.sections.zipIdx.filter (·.1.name.flags.tls)
  let secErrs := (p.sections.zipIdx.foldl (init := (({} : Std.HashSet String), ([] : List Error)))
    fun (seen, es) (s, si) =>
      if seen.contains s.name.name then (seen, es) else
      (seen.insert s.name.name,
        if s.name.name == ".tcommon" then es ++ [.program ⟨.section si, .arch tcommonIssue⟩]
        else if !s.name.flags.tls || tlsSectionName s.name.name then es
        else es ++ [.program ⟨.section si, .arch (tlsNameIssue s.name.name)⟩])).2
  let tls : Std.HashMap Kraken.Label Symbol := p.symbols.foldl (init := {}) fun S y =>
    if y.type == .tlsObject && (y.definition matches some (.atLabel _ _)) && !S.contains y.name
    then S.insert y.name y else S
  if tls.isEmpty then secErrs else
  let emptyTls := tlsSec.any fun (s, _) => L.sizes.getD s.name.name 0 == 0
  let refs := if emptyTls then tlsRefNames p else {}
  let objErrs := (p.sections.zipIdx.foldl (init := (({} : Std.HashSet Kraken.Label), ([] : List Error)))
    fun acc (s, si) => s.items.zipIdx.foldl (init := acc) fun (seen, es) (it, ii) =>
      match it with
      | .kraken (.label l) =>
        match tls[l]? with
        | none => (seen, es)
        | some y =>
          if seen.contains l || !s.name.flags.alloc then (seen.insert l, es) else
          let pos := Pos.item si ii
          let w := (tlsExtentIssue N L l).orElse fun _ =>
            if L.sizes.getD s.name.name 0 == 0 && (y.binding != .local || refs.contains l) then
              some s!"the TLS object {repr l} is referenced or exported, but its section \
                {s.name.name} is empty: if no other TLS bytes are linked (another section may be \
                dropped by --gc-sections), GNU ld emits no PT_TLS, so there is no module block for \
                its address (give its section at least one byte)"
            else none
          (seen.insert l, es ++ (w.map fun m => Error.program ⟨pos, .arch m⟩).toList)
      | _ => (seen, es)).2
  secErrs ++ objErrs

/-- Why an initial-exec access to `l` is refused when the unit shows its `TPREL` at least
`2 ^ 32` (`tprelBound`, a lower bound): in an executable GNU `ld` rewrites the GOT load to
`movz`/`movk` of the offset's low 32 bits, even with `--no-relax`, and does not diagnose the
truncation (black box, 2.45.1 and 2.46: `tv` after 4 GiB of `.tbss` reads at `TP + 0x10`). -/
def ieOverflowIssue (l : Kraken.Label) (b : Int) : String :=
  s!"an initial-exec TLS reference to {repr l}, whose offset from the thread pointer is at least \
    {b}, not below 2^32: GNU ld rewrites the sequence in an executable to movz/movk of the low \
    32 bits (even with --no-relax), silently truncating it"

/-- The TLS reference of an item: an instruction's TLS operator (`AArch64.instrTlsRef`), or a
`.tlsdesccall` marker's, a descriptor's. -/
def itemTlsRef : Item → Option (TlsModel × Kraken.Label)
  | .kraken (.instr i) => AArch64.instrTlsRef i
  | .tlsdescCall l => some (.generalDynamic, l)
  | _ => none

/-- The TLS errors at the item `it` (an instruction or a `.tlsdesccall` marker), at index `ii` of
section `s` (index `si`; `items`, its body): the code-model rule on its reference
(`Check.tlsError?`), else, for initial-exec, that the offset the unit shows is below `2 ^ 32`
(`tprelBound`, `ieOverflowIssue`), else, for a descriptor, that the unit does not also reach its
name by initial-exec (`IE`, `ieNames`; `descWithIeIssue`), and that it is in a TLS access sequence
(`C`, `tlsSeqItems`); `items` is its assembled section (`streams`) and `j` its index there, for
`tlsSeqIssue`. `iePic` allows initial-exec under `pic`. The storage of the TLS objects this program
defines is checked at their definitions, referenced or not (`tlsDefErrors`). -/
def tlsErrors (t : Target) (iePic : Bool) (N : Names) (L : Layout.Layout)
    (C : Std.HashSet (Nat × Nat)) (IE : Std.HashSet Kraken.Label) (s : Section)
    (items : Array Item) (j si ii : Nat) (it : Item) : List Error :=
  let pos := Pos.item si ii
  let txt := itemText it
  match itemTlsRef it with
  | none => []
  | some (m, l) =>
    let cm := (linkerTlsIssue N l).map fun w => Error.reference pos s!"{txt}: {w}"
    let cm := cm.orElse fun _ =>
      (Check.tlsError? t.codeModel iePic (N.info t.codeModel s l) m).map fun k =>
        Error.reference pos s!"{txt}: {k.text N l}"
    let cm := cm.orElse fun _ =>
      if m != .initialExec then none else
      (tprelBound N L l 0).bind fun b =>
        if b ≥ 2 ^ 32 then some (Error.reference pos s!"{txt}: {ieOverflowIssue l b}") else none
    let cm := cm.orElse fun _ =>
      if m == .localExec then none else
      (entryIssue s s!"{if m == .initialExec then "an initial-exec" else "a TLS descriptor"} \
        reference to {repr l}").map fun w => Error.reference pos s!"{txt}: {w}"
    let cm := cm.orElse fun _ =>
      if m == .generalDynamic && IE.contains l then
        some (Error.reference pos s!"{txt}: {descWithIeIssue l}")
      else none
    let sq := if C.contains (si, ii) then [] else
      [Error.reference pos s!"{txt}: {tlsSeqIssue items j it m}"]
    cm.toList ++ sq

/-- **The code-model checker** (see the module documentation and `AArch64Asm.Program.CodeModel`):
every reference of every item by `refMessage?`, with the evidence of copy relocations and
canonical PLT entries (`SymInfo.copyForced`, `cpltForced`: under `nonPic`, opted in, and some
reference of the program forces it, `Program.forced`, which the link check shares); an
instruction none of whose references is refused also has its scaled `:lo12:` accesses checked
(`lo12AlignErrors`); and a difference of labels, which `as` folds, names labels of this program
that `foldIssue` allows. -/
def checkCodeModel (t : Target) (p : Program) (N : Names) (L : Layout.Layout) : List Error :=
  let cm := t.codeModel
  let F := p.forced cm t.assumeCopyRelocs t.assumeCanonicalPlt
  let V := sharedVeneers t p N L
  let C := tlsSeqItems p
  let IE := ieNames p
  let iePic := t.iePic
  let S := streams p
  p.sections.zipIdx.flatMap fun (s, si) =>
    -- The entry's assembled section and the index there of its first item.
    let kb := S.base.getD si (0, 0)
    let items := S.items.getD kb.1 #[]
    s.items.zipIdx.flatMap fun (it, ii) =>
    let pos := Pos.item si ii
    let info (l : Kraken.Label) : SymInfo := withForced F l (N.info cm s l)
    let txt := itemText it
    let refs := (itemRefs it).filterMap fun r =>
      let w := (refMessage? t N L s (info r.sym) r).orElse fun _ =>
        if V.contains r.sym && veneerShared cm N L s (info r.sym) r then
          some s!"a branch to {repr r.sym}{AArch64.addendText r.addend}, which another branch \
            names with a different addend: GNU ld routes both through one veneer when they are \
            out of reach, so one would reach the wrong address (use one addend; or a local label \
            beside the definition, but only if no other object's definition may replace the \
            symbol, since a branch to the label bypasses that; or, to keep the symbol's binding, \
            an indirect branch through a register holding its address plus the addend)"
        else if dynWord cm s (info r.sym) (N.syms[r.sym]?.any (·.preemptible cm)) r then
          dynWordAlignIssue N s (L.offset (si, ii))
        else none
      w.map fun w => Error.reference pos s!"{txt}: {w}"
    match it with
    | .kraken (.instr i) =>
      let tls := tlsErrors t iePic N L C IE s items (kb.2 + ii) si ii it
      if !refs.isEmpty || !tls.isEmpty then refs ++ tls
      else lo12AlignErrors N L (fun l => (info l).cpltForced) pos i
    | .tlsdescCall _ => tlsErrors t iePic N L C IE s items (kb.2 + ii) si ii it
    | .kraken (.word n e) =>
      match AArch64.wordShape n e with
      | some (.diff a b) =>
        ([a, b].filterMap (foldIssue cm N)).take 1 |>.map fun w =>
          Error.reference pos s!"{txt}: a difference of labels: {w}"
      | _ => refs
    | _ => []

/-- The link checker's errors from `Program.relocErrors`, as `Error`s. -/
def relocError : Pos × RelocIssue → Error
  | (pos, .kind l k) => .relocKind pos l k
  | (pos, .unencoded l) => .unencoded pos l

/-- The position an error is at, if it has one. -/
def _root_.AArch64Asm.Error.itemPos? : Error → Option Pos
  | .program e => some e.pos
  | .instr p _ | .instrOffset p _ | .cfiOffset p _ | .branchTarget p .. | .branchRange p ..
  | .misalignedTarget p .. | .relaxation p _ | .reference p _ | .relocKind p .. | .unencoded p _
  | .stackProtector p _ =>
    some p
  | .sectionSize .. | .sectionOverflow .. | .internal _ => none

/-- The items (section and item index) some error of `es` is at, collected once, so that
filtering by them is linear (as `formItems`). -/
def reportedItems (es : List Error) : Std.HashSet (Nat × Nat) :=
  es.foldl (init := {}) fun acc e => match e.itemPos? with
    | some (.item si ii) => acc.insert (si, ii)
    | _ => acc

/-- Whether `pos` is an item of `S` (`reportedItems`). -/
def atItem (S : Std.HashSet (Nat × Nat)) : Pos → Bool
  | .item si ii => S.contains (si, ii)
  | _ => false

theorem atItem_nil (pos : Pos) : atItem (reportedItems []) pos = false := by
  cases pos <;> simp [atItem, reportedItems]

/-- **The link checker**, stage 7 of `check`: the code-model checker, and, at the items it does
not report, the emitted relocations the code model does not allow and the items whose
relocations are unknown (`Program.relocErrors`), as on x86-64 (`X86Asm.Program.checkLink`). It
assumes stages 1 to 6 passed: on a program the structural checker refuses (an undeclared name,
a label difference across sections, an operand outside the supported shapes) it may find
nothing, since it works on the references and fixups those stages make the program's. The
guarantee is `CheckedProgram.fixups_allowed`. -/
def checkLink (t : Target) (p : Program) (N : Names) (L : Layout.Layout) : List Error :=
  let e := checkCodeModel t p N L
  let S := reportedItems e
  e ++ ((p.relocErrors t.codeModel t.iePic t.assumeCopyRelocs t.assumeCanonicalPlt).filter
    fun (pos, _) => !atItem S pos).map relocError

theorem relocErrors_of_checkLink {t : Target} {p : Program} {N : Names} {L : Layout.Layout}
    (h : checkLink t p N L = []) :
    p.relocErrors t.codeModel t.iePic t.assumeCopyRelocs t.assumeCanonicalPlt = [] := by
  simp only [checkLink, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2
  rw [List.filter_eq_nil_iff] at h2
  exact List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
    have := h2 x hx
    simp [atItem_nil] at this

/-- If the link checker finds nothing, every instruction of the program is encoded, so
`itemFixups` has all its modelled relocations. -/
theorem encode_ok_of_checkLink {t : Target} {p : Program} {N : Names} {L : Layout.Layout}
    (h : checkLink t p N L = []) {s : Section} (hs : s ∈ p.sections) {i : Instr}
    (hit : Item.kraken (.instr i) ∈ s.items) :
    ∃ frag, Encode.encode i = .ok frag :=
  Program.encode_ok_of_relocErrors (relocErrors_of_checkLink h) hs hit

/-- If the link checker finds nothing, every data word of the program has a modelled shape, so
`itemFixups` has all its modelled relocations. -/
theorem word_modelled_of_checkLink {t : Target} {p : Program} {N : Names} {L : Layout.Layout}
    (h : checkLink t p N L = []) {s : Section} (hs : s ∈ p.sections) {n : Nat} {e : ConstExpr}
    (hit : Item.kraken (.word n e) ∈ s.items) : AArch64.wordUnmodelled n e = false :=
  Program.word_modelled_of_relocErrors (relocErrors_of_checkLink h) hs hit


/-- The largest executable section, 127 MiB. -/
def maxCodeSection : Nat := 127 * 2 ^ 20

/-- Executable sections larger than `maxCodeSection`, and sections (local commons in `.bss`
included) of `2 ^ 64` bytes or more, in order of first appearance. Every offset in a section is
at most its size, so then every offset is representable too. -/
def sizeErrors (p : Program) (L : Layout.Layout) : List Error :=
  let names := p.sections.map (·.name.name) ++ (if L.sizes.contains ".bss" then [".bss"] else [])
  names.eraseDups.filterMap fun n =>
    let size := L.sizes.getD n 0
    if size ≥ 2 ^ 64 then some (.sectionOverflow n size)
    else if size ≤ maxCodeSection || !(p.sections.any fun s => s.name.name == n && s.name.isCode)
    then none
    else some (.sectionSize n size)

/-! ### The local-exec note -/

/-- A local-exec reference of a program (`AArch64.TlsSeq`): the position of its
`add :tprel_hi12:`, its symbol and addend, and the lower bound the unit shows on
`TPREL(S + A)`, if any (`tprelBound`). -/
structure TprelRef where
  pos : Pos
  sym : Kraken.Label
  addend : Int
  bound : Option Int
  deriving DecidableEq, Repr

/-- Every local-exec reference of `p`, in order, with the bounds at the final layout (after
relaxation, `Layout.relaxFlags`), and the positions of `p` as given. The sites are collected
first, and the program laid out only if there is one. -/
def tprelRefs (p : Program) : List TprelRef :=
  let sites := (tlsSeqPos p).filter (·.2.1.model == .localExec)
  if sites.isEmpty then [] else
  let N := names p
  let L := Layout.finalLayout p
  sites.map fun (_, q, ps) =>
    let (si, ii) := ps[1]?.getD (0, 0)
    { pos := .item si ii, sym := q.sym, addend := q.addend,
      bound := tprelBound N L q.sym q.addend }

/-- **The local-exec note** (milestone 20, step 20.9): one informational note for the unit,
listing every local-exec reference (`tprelRefs`), since none can be shown in range from one
unit: whether `TPREL(S + A)` is in `[0, 2 ^ 24)` depends on the whole link (where the other
inputs' TLS goes, which definition of a weak symbol wins, what `--gc-sections` drops), and GNU
`ld` refuses one out of range. For a strong or local definition it gives the lower bound the
unit shows (`tprelBound`), and flags one that already reaches `2 ^ 24`. Its lines, `[]` when
the program makes no local-exec reference. It does not refuse the program: `check` accepts
such references (`Backend.run` returns the note, and the driver prints it with exit 0). -/
def tprelNote (p : Program) : List String :=
  let N := names p
  let rs := tprelRefs p
  if rs.isEmpty then [] else
  s!"note: {rs.length} local-exec TLS reference(s), not checked for range: TPREL(S + A) must be \
    in [0, 2^24), which depends on the whole link (GNU ld refuses an offset out of range); the \
    lower bounds the unit shows, max(16, the section's alignment) + the symbol's offset in \
    its section + A, are exact only when its section starts the TLS segment:" ::
  rs.map fun r =>
    let target := s!"{repr r.sym}{AArch64.addendText r.addend}"
    let what := match r.bound with
      | some b =>
        if b ≥ 2 ^ 24 then s!"at least {b}, out of range if linked as written" else s!"at least {b}"
      | none =>
        let weak := N.syms[r.sym]?.any fun y : Symbol => y.binding == Binding.weak
        if weak && N.secs.contains r.sym then
          "no bound (a weak definition: a strong one elsewhere may replace it)"
        else "no bound (not defined here)"
    Encode.escapeControl s!"note:   {r.pos.describe}: {target}: {what}"

end Interface

namespace Interface

/-- Whether an error is `Error.unencoded`. -/
def _root_.AArch64Asm.Error.isUnencoded : Error → Bool
  | .unencoded .. => true
  | _ => false

/-- Whether an error is `Error.relocKind`. -/
def _root_.AArch64Asm.Error.isRelocKind : Error → Bool
  | .relocKind .. => true
  | _ => false

/-- The link checker's errors as `check` reports them, after the errors `prior` of the earlier
checks: all of them when there are none, and otherwise without `Error.unencoded` (whose
instruction the instruction checker, or a form issue at it, already reports with its reason) and
without an `Error.relocKind` at an item `prior` reports (a local-only branch to a name defined
elsewhere, say, whose branch-target error gives the reason). -/
def linkErrors (prior : List Error) (t : Target) (p : Program) (N : Names) (L : Layout.Layout) :
    List Error :=
  if prior.isEmpty then checkLink t p N L else
  let S := reportedItems prior
  (checkLink t p N L).filter fun e =>
    !(e.isUnencoded || (e.isRelocKind && (e.itemPos?.map (atItem S)).getD false))

end Interface

open Interface in
/-- Every error `check` reports for `p` with the relaxation flags `F` (see the module
documentation). -/
def checkErrorsWith (t : Target) (p : Program) (F : Layout.Flags) : Array Error :=
  let L := Layout.layoutWith p F
  let N := names p
  let structural := p.check.map .program
  let instr := instrErrorsBeside p.check t.features p
  let nm := (AArch64.nameErrors p).map .program
  let lay := layoutErrors p L
  let R := Layout.relaxedAt F
  let br := branchErrors t.codeModel p N L R
  let rel := relaxationErrors p N L R (validSlots p L R t.jumpTables)
  let link := linkErrors (structural ++ instr ++ nm ++ lay ++ br ++ rel) t p N L
  let size := sizeErrors p L
  let tables := tableErrors t p N L R ++ branchTargetErrors t p N ++ tlsEntryErrors p L ++ tlsLocErrors p ++
    tlsDefErrors p N L ++ linkerNameErrors p
  let sp := if t.stackProtector then
      (Protector.protectorIssues p).map fun (pos, w) => Error.stackProtector pos w else []
  (structural ++ instr ++ nm ++ lay ++ br ++ rel ++ link ++ size ++ tables ++ sp).toArray

/-- Every error `check` reports (see the module documentation), at the layout after relaxation. -/
def checkErrors (t : Target) (p : Program) : Array Error :=
  checkErrorsWith t p (Layout.relaxFlags p)

/-- A program that passed `check` for its target: the checkers find nothing in it, and it needs
no relaxation (every conditional branch reaches its target as it is: `condBranches_reach`).
`check` builds it, from the relaxed program. -/
structure CheckedProgram where
  target : Target
  program : Program
  valid : (checkErrors target program).isEmpty = true ∧
    (Layout.relaxFlags program).all (!·.2) = true

/-- Run every checker and relax (see the module documentation). The errors are those of the
program as given, with its positions; the result is the relaxed program `Layout.relax p`. -/
def check (t : Target) (p : Program) : Except (Array Error) CheckedProgram :=
  let F := Layout.relaxFlags p
  let es := checkErrorsWith t p F
  if !es.isEmpty then .error es else
  let q := Layout.expand p (Layout.relaxedAt F)
  if h : (checkErrors t q).isEmpty = true ∧ (Layout.relaxFlags q).all (!·.2) = true then
    .ok ⟨t, q, h⟩
  else .error (#[.internal "the relaxed program does not pass the checks"] ++ checkErrors t q)

/-- Whether undefined functions are written as `STT_FUNC` (`PrintOptions.typedImports`): under
`nonPic` with `assumeCanonicalPlt`, where a direct reference to a function relies on `ld` giving
it a canonical PLT entry. `ld` gives one for an `STT_FUNC` reference even when the provider's
symbol is untyped, but for an untyped reference to an untyped provider's symbol it copies the
function's bytes into the executable's data instead (`R_AARCH64_COPY`; black box, 2.42,
2.45.1, 2.46: a call through the address then faults). As on x86-64
(`X86Asm.Target.typedImports`). -/
def Target.typedImports (t : Target) : Bool := t.codeModel == .nonPic && t.assumeCanonicalPlt

/-- The `.arch_extension` directives of the enabled features, one line each, in `Feature.all`'s
order: `as` needs `pauth` for `retaa`/`retab`, `lse` for the atomic memory operations, `cas` and
`casp`, and `rcpc` for `ldapr`. -/
def archExtensions (fs : FeatureSet) : String :=
  String.join (Feature.all.filterMap fun f =>
    if fs.contains f then some s!"\t.arch_extension {f.name}\n" else none)

/-- The informational notes on a program `check` accepts, each a line: the local-exec note
(`Interface.tprelNote`; none when the program makes no local-exec reference). They do not refuse
the program; the CLI prints them on stderr and exits 0 (`AArch64Asm.runProgram`). -/
def notes (p : Program) : List String := Interface.tprelNote p

/-! ## What a checked program satisfies -/

/-- A checked program is the relaxed program, for the given target. -/
theorem check_ok {t : Target} {p : Program} {c : CheckedProgram} (h : check t p = .ok c) :
    c.target = t ∧ c.program = Layout.relax p := by
  unfold check at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h

/-- `check` accepts only programs on which the checkers find nothing. -/
theorem checkErrors_of_ok {t : Target} {p : Program} {c : CheckedProgram}
    (h : check t p = .ok c) : checkErrors t p = #[] := by
  unfold check at h
  simp only at h
  split at h
  · cases h
  · rename_i hne
    simpa [checkErrors, Array.isEmpty_iff] using hne

namespace CheckedProgram

variable (c : CheckedProgram)

theorem errors_empty : checkErrors c.target c.program = #[] := by
  simpa [Array.isEmpty_iff] using c.valid.1

theorem parts : c.program.check = [] ∧
    Interface.instrErrors c.target.features c.program = [] ∧
    AArch64.nameErrors c.program = [] ∧
    Interface.layoutErrors c.program (Layout.finalLayout c.program) = [] ∧
    Interface.branchErrors c.target.codeModel c.program (Interface.names c.program)
      (Layout.finalLayout c.program) (Layout.relaxedAt (Layout.relaxFlags c.program)) = [] ∧
    Interface.relaxationErrors c.program (Interface.names c.program)
      (Layout.finalLayout c.program) (Layout.relaxedAt (Layout.relaxFlags c.program))
      (Interface.validSlots c.program (Layout.finalLayout c.program)
        (Layout.relaxedAt (Layout.relaxFlags c.program)) c.target.jumpTables) = [] ∧
    Interface.checkLink c.target c.program (Interface.names c.program)
      (Layout.finalLayout c.program) = [] ∧
    Interface.sizeErrors c.program (Layout.finalLayout c.program) = [] := by
  have h := c.errors_empty
  simp only [checkErrors, checkErrorsWith, List.toArray_eq_iff, List.append_eq_nil_iff,
    List.map_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hi⟩, hn⟩, hl⟩, hb⟩, hx⟩, hr⟩, hz⟩, _⟩, _⟩ := h
  have hs' : c.program.check = [] := by simpa using hs
  rw [hs', Interface.instrErrorsBeside_nil] at hi
  rw [hs', Interface.instrErrorsBeside_nil, hi] at hr
  simp only [hn, hl, hb, hx, List.map_nil, List.append_nil, Interface.linkErrors,
    List.isEmpty_nil, ite_true] at hr
  exact ⟨hs', hi, hn, hl, hb, hx, hr, hz⟩

/-- **What a passing check gives the jump-table theorems.** In a checked program, every dispatch
of `Jump.code`'s shape (`dispatchSites`) is matched by base to exactly one declaration with its
registers, and every declaration to a dispatch (`tableErrors`). For each declaration `d`, with
respect to the premises of `Jump.checked_runs` and `Jump.table_jumps_placed`:

* *guaranteed, of the program's items*: from the first instruction of the bounds check (for
  `Jump.checkedDecl`; the `adrp` otherwise) to the `br`, one section entry holds exactly
  `d.dispatch`'s directives, in order, with only comments between them (`dispatchContiguous`):
  no label or symbol definition inside, and no zero-size directive shifts the raw index of an
  instruction; no direct branch or `adr` of the program (a label plus an addend, or a literal
  displacement) goes past the dispatch's first instruction; the `b.hs` is
  unrelaxed (the default is within 1 MiB, the form `checked_runs` covers); the base is a label
  nothing can replace, at a multiple of 4 in an allocated, read-only section guaranteed that
  alignment, and slot `k` after it in the assembled section is the word `case_k + 4k - .` at base
  `+ 4k`, so the table's `DataImage` is `Jump.entries`; every case and the default is defined,
  not replaceable, and followed by an instruction in an allocated code section at a multiple of 4
  (`branchTargetErrors`), its first definition being the one `Program.labelNext` finds;
* *not guaranteed*: the `hget` premise itself, which indexes the linked unit's `Code` (`W`), not
  the program's items: the bridge from a checked program to `W` (dropping comments and keeping
  instruction order, label addresses and resolution) is not established here, nor that the
  linked unit's `findIdx?` of a label is the program's first definition (`Link.A64Layout`);
  that control enters at the dispatch's first instruction (`checked_runs` starts at the first
  instruction of `Jump.checkCode`, `table_jumps_placed` at the `adrp`): every other entry, by a
  computed branch, a return or another module's code, is the caller's obligation; for
  `Jump.decl`, the index's bounds (a guard that is not `Jump.checkCode`, such as
  `cmp xI, xLimit` with another register, is not recognized, and the caller must show the index
  is below the declared case count); `Prel32Fits` and `AdrpFits` (the link's
  distances; `ld` refuses an entry or `adrp` that overflows); that the loaded image is the
  assembled one and stays read-only at run time (the loader's); the index value and the `Regs`
  invariants at the dispatch (the caller's); and BTI enforcement (`bti j` pads are
  `checkLandingPads`'s, under `--bti`).
-/
theorem tables_ok :
    Interface.tableErrors c.target c.program (Interface.names c.program) (Layout.finalLayout c.program)
        (Layout.relaxedAt (Layout.relaxFlags c.program)) = [] ∧
      Interface.branchTargetErrors c.target c.program (Interface.names c.program) = [] := by
  have h := c.errors_empty
  simp only [checkErrors, checkErrorsWith, List.toArray_eq_iff, List.append_eq_nil_iff,
    List.map_eq_nil_iff] at h
  exact h.1.2.1.1.1.1

/-- A checked program passes the structural checker. -/
theorem wellFormed : c.program.check = [] := c.parts.1

/-- **Under `Target.stackProtector`, a checked program has the protector's shape**: the
stack-protector check finds nothing (`Protector.protectorIssues`), so the program meets its
specification (`Protector.ProtectorSpec`, by `protectorIssues_sound`): every return of a code
section is a protected procedure's exit after its canary check, no item names a skip label
other than by its check, and, if some section calls `__stack_chk_fail`, it is an imported
global function (`ProtectorSpec.fail`; a program that never calls it need not declare it). The
semantic claim is step 21.7's (`function_correct_sp`) and assumption A7. -/
theorem stackProtected (h : c.target.stackProtector = true) :
    Protector.protectorIssues c.program = [] := by
  have he := c.errors_empty
  simp only [checkErrors, checkErrorsWith, h, ite_true, List.toArray_eq_iff,
    List.append_eq_nil_iff, List.map_eq_nil_iff] at he
  exact he.2

/-- Under `Target.stackProtector`, a checked program meets `Protector.ProtectorSpec`. -/
theorem protectorSpec (h : c.target.stackProtector = true) : Protector.ProtectorSpec c.program :=
  Protector.protectorIssues_sound (c.stackProtected h)

/-- A checked program passes the link checker for its target (the code model, and the opt-ins
`assumeCopyRelocs` and `assumeCanonicalPlt`), at its own layout, so `Interface.encode_ok_of_checkLink`
and `Program.allowed_of_relocErrors` (through `Interface.relocErrors_of_checkLink`) apply to it. -/
theorem checkLink : Interface.checkLink c.target c.program (Interface.names c.program)
    (Layout.finalLayout c.program) = [] :=
  c.parts.2.2.2.2.2.2.1

/-! The link checker's guarantee. `Interface.checkLink` is stage 7: it assumes stages 1 to 6
passed (the structural checker above all: every name declared or defined, every data word of a
supported shape, a label difference within one section, every operand of a supported shape),
since only then do `itemFixups` model all of an item's relocations. A checked program passes
all of them (`wellFormed`, `parts`), so the guarantee is stated here, about `itemFixups`; that
they are what GNU `as` emits is a separate assumption, checked by the encoding oracle. -/

/-- **Every modelled relocation of a checked program is allowed**: each fixup of each item
(`itemFixups`: the encoder's of an instruction, `AArch64.wordFixup` of a data word) is of a kind
the code model allows for its symbol, given the forcing evidence (`fixupAllowed`,
`Program.relocInfo`), or one `as` resolves itself. That these are the relocations GNU `as`
emits is a separate assumption, which the encoding oracle checks for instructions, its
folding of a local label into its section symbol plus an offset included
(`docs/ASM-aarch64.md`, "The link check"). Not covered: the relocations `as` generates for
metadata, such as the `R_AARCH64_PREL32` from `.eh_frame` to the code that the CFI directives
(`.cfi_startproc` …) make; `itemFixups` has none for a CFI item. -/
theorem fixups_allowed {s : Section} (hs : s ∈ c.program.sections) {it : Item}
    (hit : it ∈ s.items) {f : VerifiedAsm.Encode.Fixup Encode.RelocKind} (hf : f ∈ itemFixups it) :
    fixupAllowed c.target.codeModel c.target.iePic it.isInstr
      (c.program.relocInfo c.target.codeModel c.target.assumeCopyRelocs c.target.assumeCanonicalPlt
        s.name.name f.symbol) f = true :=
  Program.allowed_of_relocErrors (Interface.relocErrors_of_checkLink c.checkLink) hs hit hf

/-- Every instruction of a checked program encodes (`Encode.encode`), so `itemFixups` has its
modelled relocations. -/
theorem encode_ok {s : Section} (hs : s ∈ c.program.sections) {i : Instr}
    (hit : Item.kraken (.instr i) ∈ s.items) : ∃ frag, Encode.encode i = .ok frag :=
  Interface.encode_ok_of_checkLink c.checkLink hs hit

/-- Every data word of a checked program has a modelled shape (`AArch64.wordShape`), so
`itemFixups` has its modelled relocation. This is about the shape only: that `as` folds a
difference of labels, which has none, needs both labels in one section and labels it may fold,
which `check` also requires (stages 1 and 6: `diffSections`, `foldIssue`) but this theorem does
not state. -/
theorem word_modelled {s : Section} (hs : s ∈ c.program.sections) {n : Nat} {e : ConstExpr}
    (hit : Item.kraken (.word n e) ∈ s.items) : AArch64.wordUnmodelled n e = false :=
  Interface.word_modelled_of_checkLink c.checkLink hs hit

/-- Every instruction of a checked program encodes, with its features enabled. -/
theorem instr_ok {pos : Pos} {i : Instr} (h : (pos, i) ∈ Interface.instrs c.program) :
    ∃ frag, checkInstr c.target.features i = .ok frag := by
  have hn := c.parts.2.1
  simp only [Interface.instrErrors, List.filterMap_eq_nil_iff] at hn
  have := hn _ h
  revert this
  cases checkInstr c.target.features i with
  | ok frag => intro _; exact ⟨frag, rfl⟩
  | error e => simp

/-- **Every conditional branch of a checked program reaches.** Each `b.cond`, `cbz`/`cbnz` and
`tbz`/`tbnz` to a local label of its own section name reaches its target at the program's own
layout (every instruction 4 bytes): the checked program needs no relaxation. -/
theorem condBranches_reach :
    ∀ x ∈ Layout.candidates c.program, x.reaches (Layout.layout c.program fun _ => false) = true :=
  Layout.reaches_of_unrelaxed _ c.valid.2

/-- The layout the checks of a checked program use is its own layout, with nothing relaxed. -/
theorem finalLayout_eq : Layout.finalLayout c.program = Layout.layout c.program fun _ => false := by
  rw [Layout.finalLayout, Layout.layoutWith, Layout.relaxedAt_none _ c.valid.2]

end CheckedProgram

/-! ## Range -/

/-- The placement a scaled `:lo12:` fixup against `l` needs, for an access of `n` bytes, as a
consistency condition on the addresses the model has (not a lookup guarantee): if `l` is a label
of the program, at offset `o` of its section's contribution at the final layout, its definition in
the model, if any, is at an address congruent to `o` modulo `n`; if it is a common symbol (and no
label), its binding, if any, is at a multiple of `n`. Only the fixup's own name is constrained, and
only modulo the access size: a label in a mergeable section (`.rodata.cst8`) that `ld` deduplicates
moves to another entry's address, which keeps the entry alignment (the range theorem takes no addend
to such a label, `LinkModel.Faithful`'s mergeability fact), and a common symbol that another object's definition of a
lower alignment replaces still serves an access it is aligned for. `LinkModel.Placed` gives it for
every name of the program whose alignment the access size divides (`Placed.placedFor`).
**Assumption**: a weak label of the program that another object's strong definition overrides at
static link time is not bound to its label. -/
structure _root_.AArch64Asm.Link.LinkModel.PlacedFor (M : Link.LinkModel) (p : Program)
    (l : Kraken.Label) (n : Nat) : Prop where
  label : ∀ (ls : String) (o : Nat) (x : Int64),
    (Layout.finalLayout p).labels[l]? = some (ls, o) → M.defAddr l = some x →
    (x.toInt - o) % (n : Int) = 0
  common : ∀ (size al : Nat) (x : Int64), (Layout.finalLayout p).labels[l]? = none →
    ((Interface.names p).syms[l]?.bind (·.definition)) = some (.common size al) →
    M.bind l = some x → x.toInt % (n : Int) = 0

/-- A whole-image placement, as a **consistency condition on the addresses the model has**: each
section name's contribution (`as` concatenates a name's entries into one section of the object)
is at an address `base ls` that is a multiple of the alignment the program guarantees it
(`Names.align`, its largest `.align` and 4 if it holds an instruction, which `as` records as
`sh_addralign` and `ld` honours); a label of the program that has a definition in the model
(`M.defAddr`) has it at `base ls` plus its offset at the final layout; and a common symbol the
model binds is bound at a multiple of its alignment. It says nothing of a label the model has no
definition for, and nothing of where a preemptible label's references bind at run time
(`M.bind`, which may be another module's definition): it is not a lookup or binding guarantee.
It implies `LinkModel.PlacedFor` for a name and an access size `n` (`Placed.placedFor`) when `n`
divides the alignment of the name's section, or of its common symbol: a label at offset 0 of a
4-aligned section based at 4 is placed, but not for an 8-byte access. For a checked program's
scaled `:lo12:` fixup to a label or common symbol the checker supplies that divisibility
(`Interface.lo12Align_of_checkLink`). It fails for a section whose entries `ld` merges. -/
structure _root_.AArch64Asm.Link.LinkModel.Placed (M : Link.LinkModel) (p : Program)
    (base : String → Int) : Prop where
  align : ∀ ls, base ls % ((Interface.names p).align.getD ls 1 : Int) = 0
  label : ∀ (l : Kraken.Label) (ls : String) (o : Nat) (x : Int64),
    (Layout.finalLayout p).labels[l]? = some (ls, o) → M.defAddr l = some x →
    x.toInt = base ls + o
  common : ∀ (l : Kraken.Label) (size al : Nat) (x : Int64),
    ((Interface.names p).syms[l]?.bind (·.definition)) = some (.common size al) →
    M.bind l = some x → x.toInt % (al : Int) = 0

/-- A whole-image placement places each name for an access size that divides the alignment of
its label's section, or of its common symbol. -/
theorem _root_.AArch64Asm.Link.LinkModel.Placed.placedFor {M : Link.LinkModel} {p : Program}
    {base : String → Int} (h : M.Placed p base) (l : Kraken.Label) (n : Nat)
    (hn : ∀ ls o, (Layout.finalLayout p).labels[l]? = some (ls, o) →
      (Interface.names p).align.getD ls 1 % n = 0)
    (hc : ∀ size al, (Layout.finalLayout p).labels[l]? = none →
      ((Interface.names p).syms[l]?.bind (·.definition)) = some (.common size al) →
      al % n = 0) : M.PlacedFor p l n where
  label ls o x hl hx := by
    rw [h.label l ls o x hl hx]
    have h1 : (n : Int) ∣ (((Interface.names p).align.getD ls 1 : Nat) : Int) :=
      Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero (hn ls o hl))
    have h2 := Int.dvd_trans h1 (Int.dvd_of_emod_eq_zero (h.align ls))
    rw [show base ls + (o : Int) - o = base ls by omega]
    exact Int.emod_eq_zero_of_dvd h2
  common size al x hl hd hx := by
    have h1 : (n : Int) ∣ (al : Int) :=
      Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero (hc size al hl hd))
    exact Int.emod_eq_zero_of_dvd
      (Int.dvd_trans h1 (Int.dvd_of_emod_eq_zero (h.common l size al x hd hx)))

namespace Interface

/-- What the link checker guarantees of a scaled `:lo12:` fixup of an instruction (from
`lo12AlignErrors`): to a label of the program, the label's section is guaranteed the access
size's alignment and the label plus the addend is at a multiple of it; to a common symbol (no
label), the symbol's alignment and the addend are multiples of it. -/
theorem lo12Align_of_checkLink {t : Target} {p : Program} {N : Names} {L : Layout.Layout}
    (h : checkLink t p N L = []) {s : Section} (hs : s ∈ p.sections) {i : Instr}
    (hit : Item.kraken (.instr i) ∈ s.items) {frag : VerifiedAsm.Encode.Fragment Encode.RelocKind}
    (he : Encode.encode i = .ok frag) {f : VerifiedAsm.Encode.Fixup Encode.RelocKind}
    (hf : f ∈ frag.fixups) (hk : f.kind.ldstScaled = true) :
    match L.labels[f.symbol]? with
    | some (ls, o) => N.align.getD ls 1 % f.kind.lo12Scale = 0 ∧
        ((o : Int) + f.addend) % (f.kind.lo12Scale : Int) = 0
    | none => match N.syms[f.symbol]?.bind (·.definition) with
      | some (.common _ al) => al % f.kind.lo12Scale = 0 ∧ f.addend % (f.kind.lo12Scale : Int) = 0
      | _ => True := by
  have h1 : checkCodeModel t p N L = [] := by
    simp only [checkLink, List.append_eq_nil_iff] at h; exact h.1
  unfold checkCodeModel at h1
  simp only at h1
  obtain ⟨si, h1⟩ := List.zipIdx_flatMap_eq_nil h1 hs
  obtain ⟨ii, h1⟩ := List.zipIdx_flatMap_eq_nil h1 hit
  simp only at h1
  split at h1
  · rename_i hne
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hne
    simp only [List.append_eq_nil_iff] at h1
    rcases hne with hne | hne
    · exact absurd h1.1 hne
    · exact absurd h1.2 hne
  unfold lo12AlignErrors at h1
  rw [he] at h1
  have h2 := List.filterMap_eq_nil_iff.mp h1 f hf
  clear h1 h
  obtain ⟨offset, kind, sym, addend⟩ := f
  cases kind <;> simp only [Encode.RelocKind.ldstScaled, Bool.false_eq_true] at hk <;>
    simp only [Encode.RelocKind.lo12Scale] <;> dsimp only at h2 ⊢ <;>
    simp only [beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte] at h2 <;>
    revert h2 <;> generalize L.labels[sym]? = ol <;> rcases ol with _ | ⟨ls, o⟩ <;>
    dsimp only <;>
    (try generalize N.syms[sym]?.bind (·.definition) = od) <;>
    (try rcases od with _ | ⟨_⟩ | ⟨_⟩) <;> (try dsimp only) <;>
    simp

end Interface

namespace CheckedProgram

/-- **Range, for a checked program**: every fixup of a checked program that `as` does not resolve
(an encoder fixup of an instruction, or a data word's relocation) has a kind the code model allows
for its name and resolves to the linker's value (in 64-bit arithmetic), which its field takes and
holds (`RelocKind.Writes`; `Program.relocs_ok`), under the small model, for a well-formed link
model that agrees with the symbol table on which names are indirect, given the per-fixup premises
of `Fixup.value_ok`: **the lookup succeeds** (`hS`: the link model has the name's binding, GOT slot
or site destination, or 0 for an `ABS64` to a nullable name nothing binds, `LinkModel.absValue`;
nothing here derives it from the model) and the kind's range (`hR`). The scaled `:lo12:` alignment
is discharged by the checker's layout facts, given the fixup's placement (`hplace`,
`LinkModel.PlacedFor`, which a whole-image `LinkModel.Placed` gives,
`CheckedProgram.placedFor_of_placed`), for the program's labels and common symbols; for another name
(an object `ld` copies, whose alignment `ld` chooses; another object's hidden definition; a
function's canonical PLT entry, 8-aligned, to which the checker allows only an addend that is a
multiple of the access size) it is the hypothesis `hext` (GNU `ld` refuses a misaligned access,
black box, so it is a link error, not a mislink).

**Thread-local fixups**, for every value of the opt-in `iePic` (`Target.iePic`): the lookup is
the selected definition's `TPREL` (local-exec), its initial-exec slot or its descriptor
(`LinkModel.relocSym`); the scaled `ldr` forms of `:gottprel_lo12:` and `:tlsdesc_lo12:` take
their alignment from that slot or descriptor (`SmallModel.gottprelAlign`, `tlsdescAlign`), not
from the thread-local object; and for local-exec `hR` is the bound on `TPREL(S) + A`, addend
included, which depends on the link, so it is the caller's premise. (The checker accepts such
fixups only in the access sequences of its TLS rules, `Check.tlsError?`; `tests/A64LinkTests.lean`
applies this theorem to a checked local-exec sequence.)

**Arithmetic relative to the model.** The conclusion is about the model at the caller's place
`pc` and branch targets `T`; it is not a guarantee about the linked image's values. That `M` and
`pc` are the image's is the image assumption (`AArch64Asm.Link.Relocs`), which is not formalised
and is tested empirically (`tests/aarch64/veneer.sh`; the AArch64 link oracle, 16.9). `hfaith`
(`LinkModel.Faithful`) is the decidable link facts at this fixup (the opt-ins' contracts, from
which `kindOk` is derived; the winning definition's mergeability),
and `hload` (`Fixup.Loaded`: an allocated section, an 8-aligned place for an `ABS64` the loader
might relocate) scopes the run-time reading. -/
theorem relocs_ok (c : CheckedProgram) {s : Section} (hs : s ∈ c.program.sections)
    {it : Item} (hit : it ∈ s.items) {f : VerifiedAsm.Encode.Fixup Encode.RelocKind}
    (hf : f ∈ itemFixups it)
    (hres : fixupResolvedByAs f it.isInstr (c.program.relocInfo c.target.codeModel
      c.target.assumeCopyRelocs c.target.assumeCanonicalPlt s.name.name f.symbol) = false)
    {M : Link.LinkModel} (hwf : M.Wf) (hag : M.Agrees c.target.codeModel c.program.symbols)
    {F : Link.ImageFacts} (hfaith : M.Faithful c.target.codeModel c.target.assumeCopyRelocs
      c.target.assumeCanonicalPlt c.program F s.name.name f)
    (hplace : f.kind.ldstScaled = true → M.PlacedFor c.program f.symbol f.kind.lo12Scale)
    (hsm : LinkModel.SmallModel M) (T : Kraken.Label → Int → Int → Option Int)
    (pc : Int) {S : Int}
    (hS : M.relocSym (nullableName c.program.symbols) T f.addend (pc + f.offset) f.kind
      f.symbol = some S)
    (hload : Fixup.Loaded c.target.codeModel c.program.symbols
      (c.program.relocInfo c.target.codeModel c.target.assumeCopyRelocs
        c.target.assumeCanonicalPlt s.name.name f.symbol) s.name pc f)
    (hR : f.kind.InRange (S + f.addend) (pc + f.offset))
    (hext : f.kind.ldstScaled = true →
      (Layout.finalLayout c.program).labels[f.symbol]? = none →
      (∀ size al, ((Interface.names c.program).syms[f.symbol]?.bind (·.definition)) ≠
        some (.common size al)) →
      (S + f.addend) % f.kind.lo12Scale = 0) :
    CodeModel.kindOk c.target.codeModel c.target.iePic (M.remote f.symbol) f.kind = true ∧
      f.valueWith (M.relocSym (nullableName c.program.symbols) T f.addend (pc + f.offset))
          pc =
        .ok (f.kind.value (S + f.addend) (pc + f.offset)) ∧
      ∀ w : List UInt8, w.length = f.kind.bytes →
        ∃ w', f.kind.apply (f.kind.value (S + f.addend) (pc + f.offset)) w = .ok w' ∧
          w'.length = w.length ∧
          f.kind.Writes (f.kind.value (S + f.addend) (pc + f.offset)) w' := by
  have hl := c.checkLink
  have hr := Interface.relocErrors_of_checkLink hl
  refine Program.relocs_ok hr hs hit hf hres hag hfaith hsm T pc hS hload hR ?_
  intro hg
  cases hsc : f.kind.ldstScaled
  · -- Every other `plain` kind has scale 1.
    have : f.kind.lo12Scale = 1 := by
      cases e : f.kind <;> rw [e] at hsc hg <;>
        simp_all [Encode.RelocKind.ldstScaled, Encode.RelocKind.lo12Scale,
          Encode.RelocKind.targetClass]
    rw [this]; omega
  -- A scaled `:lo12:` fixup is an instruction's.
  have hinstr : ∃ i frag, it = .kraken (.instr i) ∧ Encode.encode i = .ok frag ∧
      f ∈ frag.fixups := by
    unfold itemFixups at hf
    split at hf
    · rename_i i; split at hf
      · rename_i frag he; exact ⟨i, frag, rfl, he, hf⟩
      · cases hf
    · rename_i n e
      cases hw : AArch64.wordFixup n e with
      | none => simp [hw] at hf
      | some g =>
        simp only [hw, Option.toList, List.mem_cons, List.not_mem_nil, or_false] at hf
        subst hf
        have := AArch64.wordFixup_ldstScaled hw
        rw [this] at hsc; cases hsc
    · simp only [List.mem_singleton] at hf
      subst hf; cases hsc
    · cases hf
  obtain ⟨i, frag, rfl, he, hff⟩ := hinstr
  have hal := Interface.lo12Align_of_checkLink hl hs hit he hff hsc
  have hpl := hplace hsc
  have hk : CodeModel.kindOk c.target.codeModel c.target.iePic (M.remote f.symbol) f.kind = true :=
    Program.kindOk_of_relocErrors hr hs hit hf hres hag hfaith.copy
      hfaith.cplt
  have hd : f.kind.direct = true ∧ f.kind.veneered = false ∧ f.kind.targetClass = .plain := by
    cases e : f.kind <;> rw [e] at hsc <;>
      simp_all [Encode.RelocKind.ldstScaled, Encode.RelocKind.direct,
        Encode.RelocKind.veneered, Encode.RelocKind.targetClass]
  have hrem : M.remote f.symbol = false := by
    cases hm : M.remote f.symbol
    · rfl
    · simp [hm, CodeModel.kindOk_true_of_dep _ _ (show f.kind.remoteDep = true by
        simp [Encode.RelocKind.remoteDep, hd.1])] at hk
  have hab : (f.kind == .abs64) = false := by
    cases e : f.kind <;> rw [e] at hsc <;> simp_all [Encode.RelocKind.ldstScaled]
  simp only [Link.LinkModel.relocSym, hd.2.2, hd.2.1, hab, Bool.false_eq_true, ↓reduceIte,
    Link.LinkModel.symValue, Option.map_eq_some_iff] at hS
  obtain ⟨x, hx, rfl⟩ := hS
  have hsc8 : f.kind.lo12Scale = 2 ∨ f.kind.lo12Scale = 4 ∨ f.kind.lo12Scale = 8 := by
    cases e : f.kind <;> rw [e] at hsc <;>
      simp_all [Encode.RelocKind.ldstScaled, Encode.RelocKind.lo12Scale]
  revert hal
  cases hlab : (Layout.finalLayout c.program).labels[f.symbol]? with
  | some lo' =>
    obtain ⟨ls, o⟩ := lo'
    intro ⟨_, h2⟩
    have hb := hwf.bind_of_not_remote f.symbol hrem
    rw [hb] at hx
    have hxv := hpl.label _ _ _ hlab hx
    rcases hsc8 with e | e | e <;> rw [e] at h2 hxv ⊢ <;> omega
  | none =>
    intro hc
    revert hc
    cases hcm : ((Interface.names c.program).syms[f.symbol]?.bind (·.definition)) with
    | some d =>
      cases d with
      | common size al =>
        intro ⟨_, h2⟩
        have hxa := hpl.common _ _ _ hlab hcm hx
        rcases hsc8 with e | e | e <;> rw [e] at h2 hxa ⊢ <;> omega
      | _ =>
        intro _
        exact hext hsc hlab (fun size al h => by rw [hcm] at h; cases h)
    | none =>
      intro _
      exact hext hsc hlab (fun size al h => by rw [hcm] at h; cases h)

/-- A whole-image placement (`LinkModel.Placed`) gives the placement every scaled `:lo12:` fixup
of an instruction of a checked program needs (`LinkModel.PlacedFor`): the checker guarantees its
label's section the access size's alignment (`Interface.lo12Align_of_checkLink`). -/
theorem placedFor_of_placed (c : CheckedProgram) {s : Section} (hs : s ∈ c.program.sections)
    {i : Instr} (hit : Item.kraken (.instr i) ∈ s.items)
    {frag : VerifiedAsm.Encode.Fragment Encode.RelocKind} (he : Encode.encode i = .ok frag)
    {f : VerifiedAsm.Encode.Fixup Encode.RelocKind} (hf : f ∈ frag.fixups)
    {M : Link.LinkModel} {base : String → Int} (hplace : M.Placed c.program base)
    (hsc : f.kind.ldstScaled = true) : M.PlacedFor c.program f.symbol f.kind.lo12Scale := by
  have hal := Interface.lo12Align_of_checkLink c.checkLink hs hit he hf hsc
  refine hplace.placedFor _ _ (fun ls o hlab => ?_) (fun size al hlab hd => ?_)
  · rw [hlab] at hal
    exact hal.1
  · rw [hlab] at hal
    dsimp only at hal
    rw [hd] at hal
    exact hal.1

end CheckedProgram

end AArch64Asm
