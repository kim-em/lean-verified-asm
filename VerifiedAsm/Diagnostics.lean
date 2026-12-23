/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Program.Check

/-!
# Diagnostics

The text of the structural checker's errors, as the command-line tool prints them: a position
as a JSON path, and an error kind as its constructor and arguments, without the namespace
qualifiers that `repr` writes (`VerifiedAsm.ErrorKind.`, `VerifiedAsm.`) but keeping every
quoted name of the program as it is, and with the line breaks of the namespace's former name.

`reasonLines` is the note both targets print when a property-note bit the target asks for is
omitted because its check found issues (x86-64's SHSTK under `--cet`, AArch64's BTI and PAC
under `--bti` and `--pac-ret`): a line naming the option, the bit and the count, then one line
per issue with its position and reason.
-/

@[expose] public section

namespace VerifiedAsm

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

/-- Apply `f` to every text of a format, keeping its structure (groups, nesting, breaks). -/
def mapFormatText (f : String → String) : Std.Format → Std.Format
  | .text s => .text (f s)
  | .nest n g => .nest n (mapFormatText f g)
  | .append a b => .append (mapFormatText f a) (mapFormatText f b)
  | .group g b => .group (mapFormatText f g) b
  | .tag t g => .tag t (mapFormatText f g)
  | g => g

/-- An error kind, as its constructor and arguments (`undefinedReference ".Lx"`): the namespace
qualifiers are dropped, but not inside the quoted names the program gave.

The line breaks are those the command-line tool has always printed: `repr` is laid out (at the
default width) with the qualifiers of the namespace's former name, `X86Asm.` for `VerifiedAsm.`,
and the qualifiers are dropped after the layout, so that the 5 more characters of
`VerifiedAsm.` don't move a break (a label of 78 characters, say, stays on the line of
its constructor). Each text of the format is a constructor name or a whole quoted string, so the
replacement, like the dropping, leaves the quoted names alone. -/
def ErrorKind.describe (k : ErrorKind) : String :=
  mapOutsideStrings (fun t => (t.replace "X86Asm.ErrorKind." "").replace "X86Asm." "")
    (toString (mapFormatText (mapOutsideStrings (·.replace "VerifiedAsm." "X86Asm.")) (repr k)))

/-- **An omitted bit's reasons**, as note lines: under the option `opt`, the issues `is` of the
check for the bit `bit`, every line (the first one too) passed through `esc` (the target's
escaping of control characters); none when there are none. The CLI prints them on stderr after the program name and
the input, with exit 0. -/
def reasonLines (opt bit : String) (is : List (Pos × String)) (esc : String → String := id) :
    List String :=
  if is.isEmpty then [] else
  (s!"note: {opt}: the {bit} bit of the property note is not set; {is.length} reason(s):" ::
    is.map fun (pos, w) => s!"note:   {pos.describe}: {w}").map esc

/-- **Every line is escaped**, the first one too: the lines are the unescaped ones under `esc`. -/
theorem reasonLines_esc (opt bit : String) (is : List (Pos × String)) (esc : String → String) :
    reasonLines opt bit is esc = (reasonLines opt bit is).map esc := by
  unfold reasonLines
  split <;> simp

/-- No reasons exactly when there are no issues. -/
theorem reasonLines_eq_nil (opt bit : String) (is : List (Pos × String)) (esc : String → String) :
    reasonLines opt bit is esc = [] ↔ is = [] := by
  unfold reasonLines
  cases is <;> simp

end VerifiedAsm
