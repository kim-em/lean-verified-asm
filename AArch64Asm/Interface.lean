/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Layout
public import AArch64Asm.Check
public import VerifiedAsm.Diagnostics

/-!
# The AArch64 phase-safe API

```
check : Target → Program → Except (Array Error) CheckedProgram
print : CheckedProgram → (opts : PrintOptions := {}) → String
emit  : Target → Program → (opts : PrintOptions := {}) → Except (Array Error) String
```

A `Target` says what the output is for: the code model (`--pie`, `--pic`) and the enabled
features. `check` runs every AArch64 checker, relaxes the conditional branches that do not
reach their targets (`AArch64Asm.Layout`), and returns the *relaxed* program as a
`CheckedProgram`, which carries the proof that the checkers find nothing in it and that it
needs no further relaxation. `print` writes it as GNU `as` source (after
`.arch_extension pauth` when the `pauth` feature is enabled, which `as` needs for
`retaa`/`retab`), so what is printed, and what a later object writer encodes, is exactly the
checked program.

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
   size of the same extent after relaxation, `Layout.expand`);
7. **references**, conservative until milestone 16 (step 16.4): no GOT form (`adrp Xd, :got:s`,
   `ldr Xt, [Xn, :got_lo12:s]`; the encoder, decoder and printer's rules take them from step
   16.3, and the code-model rules will say when a program may use them), and an `adrp` target or
   a `:lo12:` operand names a label defined in this program (no undefined or common symbol) that is
   not preemptible under the code model (`Symbol.preemptible`: under `--pic`, a global or weak
   symbol of default visibility); so does an absolute or PC-relative data word, and under
   `--pie` and `--pic` an absolute data word has 8 bytes (a 4-byte one cannot be relocated at
   load time) and is in a writable section (no text relocation); a scaled `:lo12:` access is at
   a multiple of its size, at the final layout, in a section guaranteed that alignment
   (`lo12AlignErrors`); from an allocated section no address reference names a label of a
   non-allocated one (`loadIssue`); an `adrp` and a 4-byte data word have an addend in
   `[-2^31, 2^31)` (`addendOk`); a difference of labels, and a word relative to itself to a label
   of its own section name, which GNU `as` folds, name no weak or preemptible symbol and no
   label of a mergeable section (`foldIssue`); a `b`/`bl` does not go to a data symbol (`object`, `tlsObject`), to a
   label of a non-executable section, or from allocated code to a label of a non-allocated one,
   and has no addend when it may go through the PLT (`bRuleErrors`);
8. **section size**: every executable section is at most 127 MiB, so that every branch within it
   reaches (PLAN.md, *Code models*), and every section is under `2 ^ 64` bytes (ELF64).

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
  /-- A reference the milestone-15 reference rule refuses. -/
  | reference (pos : Pos) (what : String)
  /-- An executable section larger than 127 MiB. -/
  | sectionSize (name : String) (size : Nat)
  /-- A section of `2 ^ 64` bytes or more, which ELF64 cannot represent. -/
  | sectionOverflow (name : String) (size : Nat)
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
    | .sectionSize n s => s!"section {n}: {s} bytes of code, more than 127 MiB (133169152 bytes)"
    | .sectionOverflow n s => s!"section {n}: {s} bytes, more than ELF64 can represent \
        (2^64 - 1)"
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
reason the form check states are covered: refusing a literal load or `.tlsdesccall` as a whole
(`unsupported`, beside the `specialIssues` that refuse the instruction), an operand constant
the encoder takes in no field (`unsupportedExpr`, beside a `constIssues` of the instruction's
one constant, but only where that issue judges the constant's place as well as its parts
refused everywhere, `AArch64.placeJudged`; beside `:hi12:` and the current instruction's address
only the outer operator's place is judged, so the encoder's error is kept unless that operator
is out of place, `AArch64.operatorIssues`, which the encoder refuses whatever its operand), and
the
missing addressing mode of a pair with a register offset or an indexed `prfm`
(`invalidOperands`, the encoder's first check of either, beside the `specialIssues`). -/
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
(it is not loaded), and with no addend where the call may go through the PLT. -/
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
  else []

/-- The branch-target rules (see the module documentation); `R` says which candidates are
relaxed. -/
def branchErrors (cm : CodeModel) (p : Program) (N : Names) (L : Layout.Layout)
    (R : ItemPos → Bool) : List Error :=
  (placed p L).flatMap fun (s, (si, ii), it, _) => match it with
  | .kraken (.instr i) =>
    let pos := Pos.item si ii
    let txt := Kraken.AArch64.Print.instr i
    let sec := s.name.name
    match targetClass i with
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
            match distance L (si, ii) l a with
            | some d => rangeErrors pos txt d (-2 ^ 27) (2 ^ 27 - 4)
            | none => []
          else []
    | none => []
  | _ => []

/-- **Addresses relaxation would move**: where relaxation inserts
code, a literal branch or `adr` displacement in that section name, and a label plus a nonzero
addend into it (in a branch, `adr`, `adrp`, `:lo12:` or a data word), would no longer mean
the address it meant in the program as given. They are refused, so relaxation never moves an
address the program names: every label moves with its code. So is a symbol of a literal size
(`.atLabel (.bytes n)`) at a label of such a section name whose extent does not end where an
item ends (`Layout.newExtent`), since its size after relaxation would be unknown; one whose
extent does end at an item is given the size of the same extent after relaxation
(`Layout.expand`). -/
def relaxationErrors (p : Program) (N : Names) (L : Layout.Layout) (R : ItemPos → Bool) :
    List Error :=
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
      let txt := Kraken.AArch64.Print.instr i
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
      | some (.abs l a) | some (.pcRel l a) =>
        if moved l a then [.relaxation pos s!"a data word to {repr l}{AArch64.addendText a}"]
        else []
      | _ => []
    | _ => []

/-- The names an instruction refers to by `adrp` (`true`) or `:lo12:` (`false`), with their
addends. -/
def pageRefs (i : Instr) : List (Bool × Kraken.Label × Int) :=
  (AArch64.instrConsts i).filterMap fun
    | (.adrp, .pg_hi21 x) | (.adrp, x) => (AArch64.labelAddend x).map (true, ·)
    | (.lo12Imm, .lo12 x) | (.ldr64, .lo12 x) => (AArch64.labelAddend x).map (false, ·)
    | _ => none

/-- Why a reference to `l` is refused: not a label of this program, or preemptible. -/
def refIssue (cm : CodeModel) (N : Names) (l : Kraken.Label) : Option String :=
  if !N.secs.contains l then
    some s!"{repr l} is not defined in this program (references to other objects' symbols \
      need the GOT or the PLT: milestone 16)"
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
section is not. -/
def loadIssue (N : Names) (s : Section) (l : Kraken.Label) : Option String :=
  if !s.name.flags.alloc then none else match N.secs[l]? with
    | some ls => if N.alloc.getD ls true then none else
        some s!"{repr l} is in the non-allocated section {ls}, which is not loaded"
    | none => none

/-- The largest addend of an `adrp` or 4-byte data word, in absolute value, below `2 ^ 31`: with
the 127 MiB section limit and the small code model, the page displacement then fits
`ADR_PREL_PG_HI21`'s `[-2^32, 2^32)`, and the value `ABS32`/`PREL32` (conservative until
milestone 16). -/
def addendOk (a : Int) : Bool := decide (-2 ^ 31 ≤ a ∧ a < 2 ^ 31)

/-- A scaled `:lo12:` access (`LDST16`, `LDST32`, `LDST64_ABS_LO12_NC`: a load, store or `prfm`
of `2`, `4` or `8` bytes) to `l + a`, `l` a label of this program, at a multiple of its size:
the section is guaranteed that alignment and `l + a` is at a multiple of it at the layout `L`
(the linker refuses the relocation otherwise). -/
def lo12AlignErrors (N : Names) (L : Layout.Layout) (pos : Pos) (i : Instr) : List Error :=
  match Encode.encode i with
  | .error _ => []
  | .ok frag => frag.fixups.filterMap fun f =>
    let scale : Nat := match f.kind with
      | .ldst16AbsLo12Nc => 2 | .ldst32AbsLo12Nc => 4 | .ldst64AbsLo12Nc => 8 | _ => 1
    if scale == 1 then none else
    match (L.labels[f.symbol]? : Option (String × Nat)) with
    | none => none
    | some (ls, o) =>
      let al := N.align.getD ls 1
      let off := (o : Int) + f.addend
      if al % scale == 0 && off % scale == 0 then none else
      some (.reference pos s!"{Kraken.AArch64.Print.instr i}: a {scale}-byte :lo12: access to \
        {repr f.symbol}{AArch64.addendText f.addend}, at offset {off} of section {ls} (aligned to \
        {al}), not a multiple of {scale}")

/-- The symbols of an instruction's GOT forms (`adrp Xd, :got:s`, the unsigned offset of a 64-bit
`ldr Xt, [Xn, :got_lo12:s]`), which `instrIssues` accepts in their places. -/
def gotRefs (i : Instr) : List Kraken.Label :=
  (AArch64.instrConsts i).filterMap fun
    | (.adrp, .pg_hi21 (.sym .got l)) | (.ldr64, .lo12 (.sym .got l)) => some l
    | _ => none

/-- The milestone-15 reference rule (see the module documentation). -/
def referenceErrors (cm : CodeModel) (p : Program) (N : Names) (L : Layout.Layout) :
    List Error :=
  p.sections.zipIdx.flatMap fun (s, si) => s.items.zipIdx.flatMap fun (it, ii) =>
    let pos := Pos.item si ii
    match it with
    | .kraken (.instr i) =>
      let txt := Kraken.AArch64.Print.instr i
      let got := (gotRefs i).map fun l =>
        Error.reference pos s!"{txt}: a GOT reference to {repr l}, not accepted yet (the \
          code-model rules of milestone 16, step 16.4, replace the conservative reference rule)"
      let refs := got ++ (pageRefs i).flatMap fun (isAdrp, l, a) =>
        (((refIssue cm N l).orElse fun _ => loadIssue N s l).map fun w =>
          Error.reference pos s!"{txt}: {w}").toList ++
        (if isAdrp && !addendOk a then
          [.reference pos s!"{txt}: the addend {a} is not in [-2^31, 2^31)"] else [])
      if !refs.isEmpty then refs else lo12AlignErrors N L pos i
    | .kraken (.word n e) =>
      match AArch64.wordShape n e with
      | some (.abs l a) =>
        (((refIssue cm N l).orElse fun _ => loadIssue N s l).map fun w =>
          Error.reference pos s!"a data word to {w}").toList ++
        (if n == 4 && !addendOk a then
          [.reference pos s!"a 4-byte data word to {repr l} with the addend {a}, not in \
            [-2^31, 2^31)"] else []) ++
        (if n == 4 && cm != .nonPic then
          [.reference pos s!"a 4-byte absolute data word to {repr l} under --pie or --pic \
            (it cannot be relocated at load time; use 8 bytes)"] else []) ++
        (if cm != .nonPic && !s.name.flags.write then
          [.reference pos s!"an absolute data word to {repr l} in the read-only section \
            {s.name.name} under --pie or --pic (its dynamic relocation would be a text \
            relocation; put it in a writable section)"] else [])
      | some (.pcRel l a) =>
        let fold := if N.secs[l]? == some s.name.name then foldIssue cm N l else refIssue cm N l
        ((fold.orElse fun _ => loadIssue N s l).map fun w =>
          Error.reference pos s!"a data word to {w}").toList ++
        (if n == 4 && !addendOk a then
          [.reference pos s!"a 4-byte data word to {repr l} with the addend {a}, not in \
            [-2^31, 2^31)"] else [])
      | some (.diff a b) =>
        ([a, b].filterMap (foldIssue cm N)).take 1 |>.map fun w =>
          Error.reference pos s!"a difference of labels: {w}"
      | _ => []
    | _ => []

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
  let rel := relaxationErrors p N L R
  let refs := referenceErrors t.codeModel p N L
  let size := sizeErrors p L
  (structural ++ instr ++ nm ++ lay ++ br ++ rel ++ refs ++ size).toArray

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

/-- The checked program as GNU `as` source: `.arch_extension pauth` first when the `pauth`
feature is enabled (`as` needs it for `retaa`/`retab`), then `Program.print`. -/
def print (c : CheckedProgram) (opts : PrintOptions := {}) : String :=
  (if c.target.features.contains .pauth then "\t.arch_extension pauth\n" else "") ++
    c.program.print opts

/-- `check`, then `print`. -/
def emit (t : Target) (p : Program) (opts : PrintOptions := {}) : Except (Array Error) String :=
  (print · opts) <$> check t p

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
      (Layout.finalLayout c.program) (Layout.relaxedAt (Layout.relaxFlags c.program)) = [] ∧
    Interface.referenceErrors c.target.codeModel c.program (Interface.names c.program)
      (Layout.finalLayout c.program) = [] ∧
    Interface.sizeErrors c.program (Layout.finalLayout c.program) = [] := by
  have h := c.errors_empty
  simp only [checkErrors, checkErrorsWith, List.toArray_eq_iff, List.append_eq_nil_iff,
    List.map_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hi⟩, hn⟩, hl⟩, hb⟩, hx⟩, hr⟩, hz⟩ := h
  rw [hs, Interface.instrErrorsBeside_nil] at hi
  exact ⟨hs, hi, hn, hl, hb, hx, hr, hz⟩

/-- A checked program passes the structural checker. -/
theorem wellFormed : c.program.check = [] := c.parts.1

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

end AArch64Asm
