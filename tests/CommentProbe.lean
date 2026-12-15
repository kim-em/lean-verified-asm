/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Interface

/-!
# Comments change nothing

A comment item occupies no bytes and means nothing (`Item.comment`), so a program with comments
inserted anywhere must be accepted exactly when the program without them is, with the same
errors, and give the same bytes. `insertComments p` puts a comment before every item of every
section entry and one at its end (so an empty entry gets one too); item `i` of an entry
becomes item `2 i + 1`. `probe p` then compares, for `p` and `insertComments p`:

* the printed source, with every comment line removed (`Program.print`);
* when `Program.check` accepts `p`, the direct objects (`Program.encodeObject`, without the
  other checks; plain and with `keepLocals`), or the writer's refusal message;
* for every target given: every error of `checkErrors`, as text, with the positions of the
  commented program mapped back (an error at a comment's position is a failure); and when the
  program passes, `print` (comment lines removed) and `encodeObject` of the checked program,
  and the same after `peephole`.

The harness generators run it on every program they write when `LXA_COMMENT_PROBE` is set
(`hook`, from `ElfOut`), with the generator's own target if it checks the program and the
`grid` of targets otherwise, and write the commented source next to the program's
(`BASE.commented.s`); `tests/comment-probe.sh` runs them and the JSON corpus (`comment-probe`)
and assembles both sources of every program with `as`, which must give identical objects.
-/

open X86Asm VerifiedAsm

namespace CommentProbe

/-- The comment texts, in turn: plain, empty, a line marker's shape (`# 5 "file"` at the start
of a line), and comment-like and statement-separator characters. -/
def texts : Array String :=
  #["probe", "", "5 \"probe.c\"", "; nop # /* not code */ // ;", "ünïcödé ~ \\ \""]

/-- A comment before every item and one at the end of the entry. -/
def insertSection (si : Nat) (items : List Item) : List Item :=
  (items.zipIdx.flatMap fun (it, ii) => [Item.comment (texts[(si + ii) % texts.size]!), it]) ++
    [Item.comment "probe: end of the section entry"]

/-- The program with a comment before every item of every section entry and at its end. -/
def insertComments (p : X86Asm.Program) : X86Asm.Program :=
  { p with sections := p.sections.zipIdx.map fun (s, si) =>
      { s with items := insertSection si s.items } }

/-- A position of `insertComments p` as one of `p`; `none` for a comment's. -/
def unmapPos : Pos → Option Pos
  | .item si j => if j % 2 == 1 then some (.item si (j / 2)) else none
  | p => some p

/-- An error of `insertComments p` as text, with its position as one of `p`'s. -/
def unmapError (e : Error) : String :=
  let at_ (pos : Pos) (f : Pos → Error) : String :=
    match unmapPos pos with
    | some q => toString (f q)
    | none => s!"AT A COMMENT ({repr pos}): {e}"
  match e with
  | .program ce => at_ ce.pos fun q => .program { ce with pos := q }
  | .instr pos x => at_ pos fun q => .instr q x
  | .branchRange pos l b => at_ pos fun q => .branchRange q l b
  | .unnamedCodeAddress pos w => at_ pos fun q => .unnamedCodeAddress q w
  | .stackProtector pos w => at_ pos fun q => .stackProtector q w
  | .unsupported _ | .object _ => toString e

/-- The source without its comment lines (the printer writes a comment as a tab and `#`). -/
def dropCommentLines (s : String) : String :=
  "\n".intercalate ((s.splitOn "\n").filter fun l => !(l == "\t#" || l.startsWith "\t# "))

/-- Every optional feature. -/
def allFeatures : FeatureSet := [.popcnt, .lzcnt, .bmi1, .cx16, .adx, .bmi2]

/-- The targets the golden corpus uses: each code model, with and without `--cet` and
`--stack-protector`, and `nonPic` with `--assume-copy-relocs` and with `--assume-canonical-plt`. -/
def grid (features : FeatureSet := allFeatures) : List Target := Id.run do
  let mut out := []
  for cm in [CodeModel.nonPic, .pie, .pic] do
    for cet in [false, true] do
      for sp in [false, true] do
        out := out ++ [{ codeModel := cm, cet, stackProtector := sp, features }]
  return out ++ [{ codeModel := .nonPic, assumeCopyRelocs := true, features },
    { codeModel := .nonPic, assumeCanonicalPlt := true, features }]

def describeTarget (t : Target) : String :=
  s!"{repr t.codeModel}{if t.cet then " --cet" else ""}\
    {if t.stackProtector then " --stack-protector" else ""}\
    {if t.assumeCopyRelocs then " --assume-copy-relocs" else ""}\
    {if t.assumeCanonicalPlt then " --assume-canonical-plt" else ""}"

/-- An object or its refusal, for comparison. -/
def objText {ε} [ToString ε] : Except ε ByteArray → String
  | .ok b => s!"object of {b.size} bytes, hash {hash b.data}"
  | .error e => s!"refused: {e}"

def sameObj {ε} [ToString ε] (a b : Except ε ByteArray) : Bool :=
  match a, b with
  | .ok x, .ok y => x.data == y.data
  | .error x, .error y => toString x == toString y
  | _, _ => false

/-- Compare `c` and `c'` (the commented program, checked for the same target): the source
without comments (printed with `opts`; the target sets its own `cet` and `shstk`) and the object. -/
def compareChecked (what : String) (opts : PrintOptions) (c c' : CheckedProgram) :
    Array String := Id.run do
  let mut out := #[]
  if dropCommentLines (print c opts) != dropCommentLines (print c' opts) then
    out := out.push s!"{what}: the printed source differs (comments aside)"
  let o := encodeObject c
  let o' := encodeObject c'
  if !sameObj o o' then out := out.push s!"{what}: the object differs: {objText o} vs {objText o'}"
  return out

/-- The probe (see the module documentation): the differences found, as messages. -/
def probe (p : X86Asm.Program) (opts : PrintOptions) (targets : List Target) : Array String := Id.run do
  let p' := insertComments p
  let mut out := #[]
  if dropCommentLines (p.print opts) != dropCommentLines (p'.print opts) then
    out := out.push "the printed source differs (comments aside)"
  -- The writer is meant for programs the structural checker accepts (an alignment beyond
  -- `maxLog2Align` would be written out).
  for keepLocals in (if p.wellFormed then [false, true] else []) do
    let o : Elf.ObjOptions := { cet := opts.cet, shstk := opts.shstk, keepLocals }
    let a := p.encodeObject o
    let b := p'.encodeObject o
    if !sameObj a b then
      out := out.push s!"the direct object (keepLocals {keepLocals}) differs: {objText a} vs {objText b}"
  for t in targets do
    let what := describeTarget t
    let r := check t p
    let r' := check t p'
    let errs (r : Except (Array Error) CheckedProgram) := match r with
      | .ok _ => [] | .error es => es.toList
    let e := (errs r).map toString
    let e' := (errs r').map unmapError
    if e != e' then
      let d := (e'.filter (!e.contains ·)).take 3 ++ (e.filter (!e'.contains ·)).take 3
      out := out.push s!"{what}: the errors differ ({e.length} vs {e'.length}): {d}"
    match r, r' with
    | .ok c, .ok c' =>
      out := out ++ compareChecked what opts c c'
      out := out ++ compareChecked s!"{what} --peephole" opts (peephole c) (peephole c')
    | _, _ => pure ()
  return out

/-- The probe is on (`LXA_COMMENT_PROBE` set and not empty). -/
def enabled : IO Bool := return !((← IO.getEnv "LXA_COMMENT_PROBE").getD "").isEmpty

/-- For the harnesses: under `LXA_COMMENT_PROBE`, probe `p` (printed with `opts`) for `targets`
(the grid when empty), write the commented source to `base.commented.s`, and fail on any
difference. -/
def hook (base : String) (p : X86Asm.Program) (opts : PrintOptions := {}) (targets : List Target := [])
    : IO Unit := do
  unless ← enabled do return
  let targets := if targets.isEmpty then grid else targets
  let diffs := probe p opts targets
  unless diffs.isEmpty do
    throw <| IO.userError s!"{base}: comments change the result: {diffs.toList.take 5}"
  IO.FS.writeFile (base ++ ".commented.s") ((insertComments p).print opts)

/-- `hook` for a checked program: its own target and the grid, the commented source printed
from the commented program checked for that target. -/
def hookChecked (base : String) (c : CheckedProgram) : IO Unit := do
  unless ← enabled do return
  let diffs := probe c.program {} (c.target :: grid c.target.features)
  unless diffs.isEmpty do
    throw <| IO.userError s!"{base}: comments change the result: {diffs.toList.take 5}"
  match check c.target (insertComments c.program) with
  | .ok c' => IO.FS.writeFile (base ++ ".commented.s") (print c')
  | .error es => throw <| IO.userError s!"{base}: the commented program is rejected: {es.toList.take 3}"

end CommentProbe
