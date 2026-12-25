/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.InlineAsm
import Lean.Data.Json

/-!
# `inline-asm-gen CORPUS OUT`

Runs `InlineAsm.parseTemplate` on every template of the corpus
`CORPUS` (a JSON array of `{name, template, clobbers?, features?, outputs?, implicitCc?, …}`), and
`checkClobbers` on the accepted ones (with the register `outputs`, and `implicitCc` when the
entry has `"implicitCc": true`), and writes `OUT`: for each entry, `{name, ok, printed, sizes}`
(the items as `Program.print` writes them: a tab, then `itemText?`; and the size of each, as
`InlineAsm.itemSize?` lays it out for the flag analysis and `jumpTargetIssues`, or `null`;
`offsets`, each printed item's offset and then the block's size in that layout, or `null` when
it is not fixed; `refs`, the symbols the template names) or `{name, ok: false, kind, message, line, column}`, and `clobbers` (`"ok"` or
the check's message). `tests/inline-asm/run.py` assembles both texts with GNU `as` and compares.
-/

open Lean X86Asm X86Asm.InlineAsm

def strings (j : Json) (k : String) : List String :=
  match j.getObjValAs? (Array String) k with
  | .ok a => a.toList
  | .error _ => []

def main (args : List String) : IO UInt32 := do
  let [corpus, out] := args | IO.eprintln "usage: inline-asm-gen CORPUS OUT"; return 1
  let .ok (.arr entries) := Json.parse (← IO.FS.readFile corpus)
    | IO.eprintln "inline-asm-gen: the corpus is not a JSON array"; return 1
  let mut res := #[]
  for e in entries do
    let .ok name := e.getObjValAs? String "name" | IO.eprintln "inline-asm-gen: entry without a name"; return 1
    let .ok template := e.getObjValAs? String "template"
      | IO.eprintln s!"inline-asm-gen: {name}: no template"; return 1
    let clobbers := strings e "clobbers"
    let features := (strings e "features").filterMap Feature.parse?
    let outputs := (strings e "outputs").filterMap fun n => match Clobber.ofName? n with
      | some (.gpr r) => some (Output.gpr r)
      | some (.vec k) => some (Output.vec k)
      | _ => none
    match parseTemplate template clobbers features with
    | .ok items =>
      let printed := items.toList.filterMap fun it => (itemText? it).map ("\t" ++ ·)
      -- The size `checkClobbers` lays each printed item out with (`itemSize?`; `null`: not fixed).
      let sizes : List Json := items.toList.filterMap fun it =>
        (itemText? it).map fun _ => match itemSize? it with
          | some n => toJson n
          | none => Json.null
      let implicitCc := (e.getObjValAs? Bool "implicitCc").toOption.getD false
      let cl := match checkClobbers items outputs clobbers implicitCc with
        | .ok () => "ok"
        | .error err => toString err
      -- The offset of each printed item, and the block's size, in that layout (`null`: not
      -- fixed), and the symbols the template names.
      let offsets : Json := match itemStarts? items with
        | some st =>
          toJson (items.toList.zipIdx.filterMap (fun (it, k) =>
            (itemText? it).map fun _ => st[k]!) ++ [st.back!])
        | none => Json.null
      let refs := (items.toList.flatMap fun
        | .kraken (.instr i) => X86.instrRefs i
        | _ => []).eraseDups
      res := res.push <| Json.mkObj [("name", name), ("ok", true), ("printed", toJson printed),
        ("sizes", Json.arr sizes.toArray), ("offsets", offsets), ("refs", toJson refs),
        ("clobbers", cl)]
    | .error err =>
      let (line, col) := match err.pos with
        | some p => (p.line, p.column)
        | none => (0, 0)
      res := res.push <| Json.mkObj [("name", name), ("ok", false),
        ("kind", err.refusal.kind), ("message", toString err), ("line", line), ("column", col)]
  IO.FS.writeFile out ((Json.arr res).pretty ++ "\n")
  return 0
