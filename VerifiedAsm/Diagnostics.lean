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
quoted name of the program as it is.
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

/-- An error kind, as its constructor and arguments (`undefinedReference ".Lx"`): the namespace
qualifiers are dropped, but not inside the quoted names the program gave. -/
def ErrorKind.describe (k : ErrorKind) : String :=
  mapOutsideStrings (fun t => (t.replace "VerifiedAsm.ErrorKind." "").replace "VerifiedAsm." "")
    (toString (repr k))

end VerifiedAsm
