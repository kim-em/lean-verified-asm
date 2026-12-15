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
2. the instruction checker `checkInstr` on every instruction (encodable, its features enabled);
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
   relaxed conditional branch becomes (reported at the conditional);
6. **relaxation**: where relaxation inserts code (a section name holding a relaxed branch that
   grows), no literal branch or `adr` displacement in that section name and no label plus a
   nonzero addend into it, since relaxation would move the address they mean
   (`relaxationErrors`);
7. **references**, conservative until milestone 16: an `adrp` target or a `:lo12:` operand
   names a label defined in this program (no undefined or common symbol: no GOT yet) that is
   not preemptible under the code model (`Symbol.preemptible`: under `--pic`, a global or weak
   symbol of default visibility); so does an absolute or PC-relative data word, and under
   `--pie` and `--pic` an absolute data word has 8 bytes (a 4-byte one cannot be relocated at
   load time); a `b`/`bl` does not go to a data symbol (`object`, `tlsObject`) or to a label of
   a non-executable section;
8. **section size**: every executable section is at most 127 MiB, so that every branch within it
   reaches (PLAN.md, *Code models*).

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
  /-- The relaxed program did not pass the checks (not expected: a bug of the library). -/
  | internal (what : String)
  deriving Repr

instance : ToString Error where
  toString
    | .program e => s!"{e.pos.describe}: {e.kind.describe}"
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
    | .internal w => s!"internal error: {w}"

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

def names (p : Program) : Names where
  secs := Layout.labelSections p
  code := p.sections.foldl (init := {}) fun m s => m.insert s.name.name s.name.isCode
  ex := Layout.exported p
  syms := p.symbols.foldl (init := {}) fun m s => if m.contains s.name then m else m.insert s.name s
  hasInstr := p.sections.foldl (init := {}) fun m s =>
    if s.items.any (· matches .kraken (.instr _)) then m.insert s.name.name true else m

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

/-- The branch-target rules (see the module documentation); `R` says which candidates are
relaxed. -/
def branchErrors (p : Program) (N : Names) (L : Layout.Layout) (R : ItemPos → Bool) :
    List Error :=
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
              rangeErrors pos s!"{txt} (relaxed to `b`)" (d - bAt) (-2 ^ 27) (2 ^ 27 - 4)
            else []
          | none => []
    | some (.any t) =>
      match AArch64.labelAddend t with
      | none => []
      | some (l, a) =>
        let dataSym : Bool := match N.syms[l]? with
          | some sym => sym.type == .object || sym.type == .tlsObject
          | none => false
        let dataSec : Bool := match N.secs[l]? with
          | some ls => !(N.code.getD ls false)
          | none => false
        if dataSym then
          [.reference pos s!"{txt}: a branch to the data symbol {repr l}"]
        else if dataSec then
          [.reference pos s!"{txt}: a branch to {repr l}, in the non-executable section \
            {N.secs[l]?.getD ""}"]
        else
          alignErrors N L pos txt l a ++
          if N.secs[l]? == some sec && !N.ex.contains l then
            match distance L (si, ii) l a with
            | some d => rangeErrors pos txt d (-2 ^ 27) (2 ^ 27 - 4)
            | none => []
          else []
    | none => []
  | _ => []

/-- The section names where relaxation inserts code: those holding a relaxed candidate that
grows (`b.al`/`b.nv` relaxed stay 4 bytes). -/
def growingSections (p : Program) (R : ItemPos → Bool) : Std.HashSet String :=
  p.sections.zipIdx.foldl (init := {}) fun m (s, si) =>
    if s.items.zipIdx.any fun
      | (.kraken (.instr i), ii) => R (si, ii) && (Layout.relaxInstr i).length > 1
      | _ => false
    then m.insert s.name.name else m

/-- **Addresses relaxation would move**: where relaxation inserts
code, a literal branch or `adr` displacement in that section name, and a label plus a nonzero
addend into it (in a branch, `adr`, `adrp`, `:lo12:` or a data word), would no longer mean
the address it meant in the program as given. They are refused, so relaxation never moves an
address the program names: every label moves with its code. -/
def relaxationErrors (p : Program) (N : Names) (R : ItemPos → Bool) : List Error :=
  let G := growingSections p R
  if G.isEmpty then [] else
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

/-- The names an instruction refers to by `adrp` or `:lo12:`. -/
def pageRefs (i : Instr) : List Kraken.Label :=
  (AArch64.instrConsts i).filterMap fun
    | (.adrp, .pg_hi21 x) | (.adrp, x) | (.lo12Imm, .lo12 x) => (AArch64.labelAddend x).map (·.1)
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

/-- The milestone-15 reference rule (see the module documentation). -/
def referenceErrors (cm : CodeModel) (p : Program) (N : Names) : List Error :=
  p.sections.zipIdx.flatMap fun (s, si) => s.items.zipIdx.flatMap fun (it, ii) =>
    let pos := Pos.item si ii
    match it with
    | .kraken (.instr i) =>
      (pageRefs i).filterMap fun l => (refIssue cm N l).map fun w =>
        .reference pos s!"{Kraken.AArch64.Print.instr i}: {w}"
    | .kraken (.word n e) =>
      match AArch64.wordShape n e with
      | some (.abs l _) =>
        ((refIssue cm N l).map fun w => Error.reference pos s!"a data word to {w}").toList ++
        (if n == 4 && cm != .nonPic then
          [.reference pos s!"a 4-byte absolute data word to {repr l} under --pie or --pic \
            (it cannot be relocated at load time; use 8 bytes)"] else [])
      | some (.pcRel l _) =>
        ((refIssue cm N l).map fun w => Error.reference pos s!"a data word to {w}").toList
      | _ => []
    | _ => []

/-- The largest executable section, 127 MiB. -/
def maxCodeSection : Nat := 127 * 2 ^ 20

/-- Executable sections larger than `maxCodeSection`, in order of first appearance. -/
def sizeErrors (p : Program) (L : Layout.Layout) : List Error :=
  let names := (p.sections.filter (·.name.isCode)).map (·.name.name) |>.eraseDups
  names.filterMap fun n =>
    let size := L.sizes.getD n 0
    if size ≤ maxCodeSection then none else some (.sectionSize n size)

end Interface

open Interface in
/-- Every error `check` reports for `p` with the relaxation flags `F` (see the module
documentation). -/
def checkErrorsWith (t : Target) (p : Program) (F : Layout.Flags) : Array Error :=
  let L := Layout.layoutWith p F
  let N := names p
  let structural := p.check.map .program
  let instr := instrErrors t.features p
  let nm := (AArch64.nameErrors p).map .program
  let lay := layoutErrors p L
  let R := Layout.relaxedAt F
  let br := branchErrors p N L R
  let rel := relaxationErrors p N R
  let refs := referenceErrors t.codeModel p N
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
    Interface.branchErrors c.program (Interface.names c.program)
      (Layout.finalLayout c.program) (Layout.relaxedAt (Layout.relaxFlags c.program)) = [] ∧
    Interface.relaxationErrors c.program (Interface.names c.program)
      (Layout.relaxedAt (Layout.relaxFlags c.program)) = [] ∧
    Interface.referenceErrors c.target.codeModel c.program (Interface.names c.program) = [] ∧
    Interface.sizeErrors c.program (Layout.finalLayout c.program) = [] := by
  have h := c.errors_empty
  simp only [checkErrors, checkErrorsWith, List.toArray_eq_iff, List.append_eq_nil_iff,
    List.map_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hi⟩, hn⟩, hl⟩, hb⟩, hx⟩, hr⟩, hz⟩ := h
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
