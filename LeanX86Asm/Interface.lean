/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Check
import LeanX86Asm.Link.Relocs
import LeanX86Asm.Program.LandingPads
import LeanX86Asm.Json.Program

/-!
# The phase-safe API

```
check : Target → Program x86_64 → Except (Array Error) CheckedProgram
print : CheckedProgram → String
emit  : Target → Program x86_64 → Except (Array Error) String
```

A `Target` says what the output is for: the code model, the enabled CPU features, CET, and
the hardening options. `check` runs every checker the library has, and only a program that
passes them all becomes a `CheckedProgram` (whose constructor is private and which carries the
proof that `checkErrors` found nothing); `print` writes it as GNU `as` source. Decoded JSON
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
   emitted relocations; `Target.iePic` allows initial-exec TLS in shared libraries);
5. under `Target.cet`, the landing-pad check `Program.checkLandingPads` for `cetLandingPads`;
6. `Target.stackProtector` is refused (`Error.unsupported`): the stack protector is milestone 11,
   and silently emitting unprotected code would be wrong.

**Short branches.** `as` picks the short or near form of every `jmp`/`jcc` to a label (it
relaxes them), but `jrcxz` has only the short form, and `as` rejects it when the target is out of
reach. `branchRangeErrors` bounds the distance from above: every item between the `jrcxz` and its
target counts with its largest size, an instruction as `encode` gives it with near branches (the
size `as` gives it, or more for a `jmp`/`jcc` it makes short), data at its size, `.p2align k`
as `2 ^ k - 1` bytes of padding. The bound must fit the displacement: at most 127 bytes forward
(from the end of the `jrcxz`), 128 backward. A target defined in another entry of the same
section (`as` concatenates them) has no bound here and is refused; a target in another section
is the link checker's (`narrowReference`).

**CET landing pads.** Under `Target.cet` the output declares IBT, so every place a tracked
(non-`notrack`) indirect `jmp`/`call` can reach must start with `endbr64`. The checker cannot
follow values through registers and memory, so it requires a landing pad at every label of a
code section that could be such a target (`cetLandingPads`):

* `Target.landingPads`, the labels the caller knows its branches reach (none from the CLI);
* every global or weak symbol defined at a label of a code section (code elsewhere may branch to
  it indirectly);
* every label of a code section whose address the program takes: referred to by a data word, or
  by an instruction other than as a direct `call`/`jmp`/`jcc`/`jrcxz` target.

This over-approximates: the cases of a `notrack` jump table are address-taken, so they need
`endbr64` too under `Target.cet` (`Jump.Cet.endbr` provides it). A target computed by
arithmetic on an address (`lea .La+16(%rip)`) is not a label and is not checked.

`encodeObject` (direct ELF output) is milestone 12.

This file is not a `module`: the instruction and link checkers it calls are in files that are
not modules yet (`LeanX86Asm.Check`, `LeanX86Asm.Link.Relocs`).
-/

namespace LeanX86Asm

/-- What the output is for. -/
structure Target where
  /-- Non-PIC executable, PIE, or shared library (`--pie`, `--pic`); always the small model. -/
  codeModel : CodeModel := .nonPic
  /-- The optional CPU features instructions may use (`--features=`). -/
  features : FeatureSet := []
  /-- Intel CET (`--cet`): emit the IBT property note, and require landing pads
  (`cetLandingPads`). Shadow-stack compatibility is never declared (milestone 11). -/
  cet : Bool := false
  /-- Labels the program's tracked indirect branches reach (checked under `cet`). -/
  landingPads : List Kraken.Label := []
  /-- Allow initial-exec TLS in shared libraries (it needs static TLS space). -/
  iePic : Bool := false
  /-- Require stack-protector code (`--stack-protector`). Not supported yet: `check` refuses it. -/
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
  /-- A target option the library does not support yet. -/
  | unsupported (what : String)
  deriving Repr

/-- A position as a JSON path (`sections[2].items[5]`, `symbols[0]`, `files[1]`). -/
def Pos.describe : Pos → String
  | .section s => s!"sections[{s}]"
  | .item s i => s!"sections[{s}].items[{i}]"
  | .symbol i => s!"symbols[{i}]"
  | .file i => s!"files[{i}]"

/-- Apply `f` to the parts of `s` outside string literals (`"..."`, with `\\` escapes). -/
def mapOutsideStrings (f : String → String) (s : String) : String :=
  let (segs, cur, inStr, _) := s.foldl (init := ((#[] : Array (Bool × String)), "", false, false))
    fun (segs, cur, inStr, esc) c =>
      if inStr then
        if esc then (segs, cur.push c, true, false)
        else if c == '\\' then (segs, cur.push c, true, true)
        else if c == '"' then (segs.push (true, cur.push c), "", false, false)
        else (segs, cur.push c, true, false)
      else if c == '"' then (segs.push (false, cur), "\"", true, false)
      else (segs, cur.push c, false, false)
  String.join ((segs.push (inStr, cur)).toList.map fun (lit, t) => if lit then t else f t)

/-- An error kind, as its constructor and arguments (`undefinedReference ".Lx"`): the namespace
qualifiers are dropped, but not inside the quoted names the program gave. -/
def ErrorKind.describe (k : ErrorKind) : String :=
  mapOutsideStrings (fun t => (t.replace "LeanX86Asm.ErrorKind." "").replace "LeanX86Asm." "")
    (toString (repr k))

instance : ToString Error where
  toString
    | .program e => s!"{e.pos.describe}: {e.kind.describe}"
    | .instr p e => s!"{p.describe}: {e}"
    | .branchRange p l (some b) => s!"{p.describe}: jrcxz to \"{l}\": the target may be {b} \
        bytes away, beyond the 8-bit displacement (127 forward, 128 backward)"
    | .branchRange p l none => s!"{p.describe}: jrcxz to \"{l}\": the target is in another \
        entry of the same section, so its distance is not known"
    | .unsupported w => s!"not yet supported: {w}"

namespace Interface

/-- Every instruction with its position. -/
def instrs (p : Program x86_64) : List (Pos × Instr) :=
  p.sections.zipIdx.flatMap fun (s, si) =>
    s.items.zipIdx.filterMap fun
      | (.kraken (.instr i), ii) => some (.item si ii, i)
      | _ => none

/-- The instruction checker's errors. -/
def instrErrors (fs : FeatureSet) (p : Program x86_64) : List Error :=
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
def addressTaken (p : Program x86_64) : List Kraken.Label :=
  p.sections.flatMap fun s => s.items.flatMap fun
    | .kraken (.instr i) => addressRefs i
    | .kraken (.word _ e) => X86.constRefs e
    | _ => []

/-- The labels defined in code sections. -/
def codeLabels (p : Program x86_64) : Std.HashSet Kraken.Label :=
  p.sections.foldl (init := {}) fun m s =>
    if s.name.isCode then
      s.items.foldl (init := m) fun m it => match it with
        | .kraken (.label l) => m.insert l
        | _ => m
    else m

/-- The largest number of bytes `as` can give an item (see the module documentation). -/
def maxSize : Item x86_64 → Nat
  | .kraken (.instr i) => match Encode.encode i .near with
    | .ok f => f.size
    | .error _ => 0  -- reported by the instruction checker
  | .kraken (.label _) | .loc .. | .cfi _ => 0
  | .kraken (.byteArray b) => b.size
  | .kraken (.word n _) => n
  | .zero n => n
  | .align k => 2 ^ k - 1

/-- The short-branch errors of one section entry (`si`), given the labels defined in other
entries of the same section. -/
def sectionBranchErrors (si : Nat) (items : List (Item x86_64)) (elsewhere : Kraken.Label → Bool) :
    List Error :=
  let jumps := items.zipIdx.filterMap fun
    | (.kraken (.instr (.regular _ _ (.jrcxz l) _)), ii) => some (ii, l)
    | _ => none
  if jumps.isEmpty then [] else
  -- `ends[k]` is the largest offset of the end of item `k - 1`.
  let ends := (items.foldl (init := #[0]) fun a it => a.push (a.back! + maxSize it))
  let labels : Std.HashMap Kraken.Label Nat := items.zipIdx.foldl (init := {}) fun m p =>
    match p with
    | (.kraken (.label l), ii) => if m.contains l then m else m.insert l ii
    | _ => m
  jumps.filterMap fun (ii, l) =>
    match labels[l]? with
    | some ti =>
      if ii < ti then
        let d := ends[ti]! - ends[ii + 1]!
        if d ≤ 127 then none else some (.branchRange (.item si ii) l (some d))
      else
        let d := ends[ii + 1]! - ends[ti]!
        if d ≤ 128 then none else some (.branchRange (.item si ii) l (some d))
    | none => if elsewhere l then some (.branchRange (.item si ii) l none) else none

/-- **The short-branch check** (see the module documentation). -/
def branchRangeErrors (p : Program x86_64) : List Error :=
  p.sections.zipIdx.flatMap fun (s, si) =>
    let others := p.sections.zipIdx.filter fun (s', sj) => sj != si && s'.name == s.name
    sectionBranchErrors si s.items fun l =>
      others.any fun (s', _) => s'.items.any fun
        | .kraken (.label l') => l' == l
        | _ => false

end Interface

open Interface in
/-- The labels that must be landing pads under CET (see the module documentation). -/
def Target.cetLandingPads (t : Target) (p : Program x86_64) : List Kraken.Label :=
  let code := codeLabels p
  let exported := p.symbols.filter fun s =>
    s.binding != .local && s.definition matches some (.atLabel ..) && code.contains s.name
  t.landingPads ++ exported.map (·.name) ++ (addressTaken p).filter code.contains

open Interface in
/-- Every error `check` reports (see the module documentation). -/
def checkErrors (t : Target) (p : Program x86_64) : Array Error :=
  let structural := p.check.map .program
  let instr := instrErrors t.features p
  let branch := branchRangeErrors p
  let link := (p.checkLink t.codeModel t.iePic).map .program
  let pads := if t.cet then (p.checkLandingPads (t.cetLandingPads p)).map .program else []
  let sp := if t.stackProtector then
      [.unsupported "--stack-protector (the stack protector is milestone 11)"] else []
  (sp ++ structural ++ instr ++ branch ++ link ++ pads).toArray

/-- A program that passed `check` for its target. Only `check` builds one. -/
structure CheckedProgram where
  private mk ::
  target : Target
  program : Program x86_64
  /-- The proof that the checkers found nothing. -/
  valid : (checkErrors target program).isEmpty = true

/-- Run every checker (see the module documentation); the program is accepted when none
reports anything. -/
def check (t : Target) (p : Program x86_64) : Except (Array Error) CheckedProgram :=
  if h : (checkErrors t p).isEmpty = true then .ok ⟨t, p, h⟩ else .error (checkErrors t p)

/-- The checked program as GNU `as` source, with the CET note under `Target.cet`. -/
def print (c : CheckedProgram) : String :=
  c.program.print { cet := c.target.cet }

/-- `check`, then `print`. -/
def emit (t : Target) (p : Program x86_64) : Except (Array Error) String :=
  print <$> check t p

/-- Decode JSON text, then `emit`. Decoding errors are a single message. -/
def emitJson (t : Target) (s : String) : Except (Array String) String :=
  match Program.fromJsonString s with
  | .error e => .error #[e]
  | .ok p => match emit t p with
    | .ok out => .ok out
    | .error es => .error (es.map toString)

/-! ## What a checked program satisfies -/

/-- `check` accepts exactly the programs on which the checkers find nothing, and keeps the
target and program as given. -/
theorem check_ok_iff {t : Target} {p : Program x86_64} :
    (∃ c, check t p = .ok c) ↔ checkErrors t p = #[] := by
  unfold check
  split
  · rename_i h; simpa [Array.isEmpty_iff] using h
  · rename_i h; simp only [reduceCtorEq, exists_false, false_iff]; intro h'; simp [h'] at h

theorem check_ok {t : Target} {p : Program x86_64} {c : CheckedProgram} (h : check t p = .ok c) :
    c.target = t ∧ c.program = p := by
  unfold check at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

namespace CheckedProgram

variable (c : CheckedProgram)

theorem errors_empty : checkErrors c.target c.program = #[] := by
  have := c.valid
  simpa [Array.isEmpty_iff] using this

theorem parts : c.target.stackProtector = false ∧ c.program.check = [] ∧
    Interface.instrErrors c.target.features c.program = [] ∧
    Interface.branchRangeErrors c.program = [] ∧
    c.program.checkLink c.target.codeModel c.target.iePic = [] ∧
    (c.target.cet = true → c.program.checkLandingPads (c.target.cetLandingPads c.program) = []) := by
  have h := c.errors_empty
  simp only [checkErrors, List.toArray_eq_iff, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨hsp, hs⟩, hi⟩, hb⟩, hl⟩, hp⟩ := h
  refine ⟨?_, hs, hi, hb, hl, fun hc => by simpa [hc] using hp⟩
  cases h : c.target.stackProtector <;> simp_all

/-- A checked program passes the structural checker. -/
theorem wellFormed : c.program.check = [] := c.parts.2.1

/-- A checked program passes the link checker for its code model, so `Program.relocs_ok` and
`Program.encode_ok_of_checkLink` apply to it. -/
theorem checkLink : c.program.checkLink c.target.codeModel c.target.iePic = [] :=
  c.parts.2.2.2.2.1

/-- Every `jrcxz` of a checked program to a label of its own section entry reaches it at the
largest layout (see the module documentation). -/
theorem branchRange : Interface.branchRangeErrors c.program = [] := c.parts.2.2.2.1

/-- Every instruction of a checked program is accepted by the instruction checker: it encodes,
and its CPU features are enabled. -/
theorem instr_ok {pos : Pos} {i : Instr} (h : (pos, i) ∈ Interface.instrs c.program) :
    ∃ frag, checkInstr c.target.features i = .ok frag := by
  have hn := c.parts.2.2.1
  simp only [Interface.instrErrors, List.filterMap_eq_nil_iff] at hn
  have := hn _ h
  revert this
  cases checkInstr c.target.features i with
  | ok frag => intro _; exact ⟨frag, rfl⟩
  | error e => simp

/-- Under CET, every required landing pad of a checked program starts with `endbr64`. -/
theorem landingPads (hc : c.target.cet = true) :
    c.program.checkLandingPads (c.target.cetLandingPads c.program) = [] := c.parts.2.2.2.2.2 hc

/-- A checked program was not asked for a stack protector. -/
theorem noStackProtector : c.target.stackProtector = false := c.parts.1

end CheckedProgram

end LeanX86Asm
