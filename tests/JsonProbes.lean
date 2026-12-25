/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean.Data.Json

/-!
# Register probes for a JSON instruction decoder

`tests/json/run.py` checks that the JSON Schema accepts exactly the register names the Lean
decoder accepts, in every register position of every instruction, by running it on *register
probes*: instructions whose verdict the decoder gives. This module builds them for a target
described by a `Spec` (its decoder, its register names and its width fields), so that both
targets (`JsonTests` for x86-64, `A64JsonTests` for AArch64) build them the same way:

* `seedsOf`: the target's instructions, each at every other width (`rewidths`), each of those
  with keys the decoder defaults left out, at any depth (`omissions`: forms the encoder never
  writes), and the operand forms these lack that the decoder accepts (`missingFormsOf`, found
  by trying each seed's operands in every other seed's fields: the decoder decides which forms
  each field takes, so no table of forms is needed). Each target's `failures` requires
  `missingFormsOf` of the seeds to be empty;
* `probesOf`: for each operand field of a seed in each context (the widths, the optional fields
  present, the operand's form and fields), the seed with one register name of the operand
  changed to one of the target's `probeNames`, or one width field changed to another of its
  values, each probe once, with whether the decoder decodes it.
-/

open Lean

namespace JsonProbes

/-- What the probes need of a target. -/
structure Spec where
  /-- Whether the decoder decodes an instruction. -/
  decodes : Json → Bool
  /-- Whether a string names a register in some position (of some width or class). -/
  isRegName : String → Bool
  /-- A register name's class: names of one class are accepted in the same positions. -/
  regClass : String → String
  /-- The names a probe writes into a register position: some of each class, and a name of no
  register. -/
  probeNames : List String
  /-- The keys that are not operands: the mnemonic and the width fields, by which
  `missingFormsOf` and `probesOf` tell contexts apart. -/
  fixedKeys : List String
  /-- The width fields a probe changes, each with every value it takes. -/
  widths : List (String × List Nat)
  /-- A string that names no register, which `form` writes into a register position. -/
  noReg : String := "q"
  /-- The width a register name has, if a width field gives it (`rewidths`). -/
  widthOf : String → Option Nat := fun _ => none
  /-- The same register at another width, if it has one there (`rewidths`). -/
  rename : String → Nat → Option String := fun _ _ => none

variable (spec : Spec)

/-- Every change of one register name in `j`, at any depth but the fixed keys, to another of
`probeNames`. -/
partial def regMutants : Json → List Json
  | .str s => if spec.isRegName s then (spec.probeNames.filter (· != s)).map .str else []
  | .arr a => (List.range a.size).flatMap fun i => (regMutants a[i]!).map (.arr <| a.set! i ·)
  | j@(.obj kvs) => kvs.toList.flatMap fun (k, v) =>
      if spec.fixedKeys.contains k then [] else (regMutants v).map (j.setObjVal! k ·)
  | _ => []

/-- `j` with one of its width fields changed to each other value that field takes. -/
def widthFlips (j : Json) : List Json :=
  spec.widths.flatMap fun (k, vs) =>
    match j.getObjValAs? Nat k with
    | .ok v => (vs.filter (· != v)).map fun v' => j.setObjVal! k (toJson v')
    | .error _ => []

/-- The form of an operand of the instruction `m`, as the register probes see it: where its
register positions are, each a register name the decoder needs (`m` with it replaced by
`noReg` does not decode: so not a symbol named like a register). A register position becomes
`mark` of its name (`"reg"` for the probes, which try every class of name in each), and every
part without one is dropped (an object's field) or `null`. `rebuild` puts a value back in `m` at
the operand's place. -/
partial def form (rebuild : Json → Json) (mark : String → String) : Json → Json
  | .str s =>
    if spec.isRegName s && !spec.decodes (rebuild (.str spec.noReg)) then .str (mark s) else .null
  | .arr a =>
    let fs := (List.range a.size).map fun i =>
      form (fun x => rebuild (.arr (a.set! i x))) mark a[i]!
    if fs.all (· == .null) then .null else .arr fs.toArray
  | j@(.obj kvs) =>
    let fs := kvs.toList.filterMap fun (k, v) =>
      match form (fun x => rebuild (j.setObjVal! k x)) mark v with
      | .null => none
      | f => some (k, f)
    if fs.isEmpty then .null else Json.mkObj fs
  | _ => .null

/-- The fields of an instruction's encoding but its fixed keys. -/
def operands (j : Json) : List (String × Json) :=
  match j with
  | .obj kvs => kvs.toList.filter fun (k, _) => !spec.fixedKeys.contains k
  | _ => []

/-- The subsets of `l`. -/
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: l => let s := subsets l; s ++ s.map (x :: ·)

/-- Each object in `j` (`j` itself first, if it is one), with the function that puts an object
back in its place. -/
partial def objectsIn (rebuild : Json → Json) : Json → List (List (String × Json) × (Json → Json))
  | .obj kvs =>
    let o := kvs.toList
    (o, rebuild) :: o.flatMap fun (k, v) =>
      objectsIn (fun x => rebuild (Json.mkObj (o.map fun (k', v') => (k', if k' == k then x else v')))) v
  | .arr a => (List.range a.size).flatMap fun i =>
      objectsIn (fun x => rebuild (.arr (a.set! i x))) a[i]!
  | _ => []

/-- `j` with some keys of one of its objects left out (of the instruction itself, only operand
keys), each way that the decoder still decodes: the decoder's defaults, which the encoder never
leaves out. -/
def omissions (j : Json) : List Json :=
  let drop (o : List (String × Json)) (ks : List String) :=
    Json.mkObj (o.filter fun (k, _) => !ks.contains k)
  let objs := (objectsIn id j).mapIdx fun i (or : List (String × Json) × (Json → Json)) =>
    (or.1, or.2, if i == 0 then (operands spec j).map (·.1) else or.1.map (·.1))
  objs.flatMap fun (o, rebuild, keys) =>
    (subsets keys).filterMap fun ks =>
      let m := rebuild (drop o ks)
      if !ks.isEmpty && spec.decodes m then some m else none

/-- `j` with some of its register names (at any depth but the fixed keys) changed by `rn`, each
way: every subset of the names `rn` changes. -/
partial def renamings (rn : String → Option String) : Json → List Json
  | .str s => match rn s with
    | some s' => [.str s, .str s']
    | none => [.str s]
  | .arr a => (a.toList.foldr (fun x acc => (renamings rn x).flatMap fun y => acc.map (y :: ·))
      [[]]).map fun l => .arr l.toArray
  | .obj kvs => (kvs.toList.foldr (fun (k, v) acc =>
        let vs := if spec.fixedKeys.contains k then [v] else renamings rn v
        vs.flatMap fun y => acc.map ((k, y) :: ·)) [[]]).map Json.mkObj
  | j => [j]

/-- `j` at another width: one width field changed to another value it takes, and some of the
registers of the old width (`widthOf`) renamed to the same register at the new one (`rename`),
each way the decoder decodes. The encoder's instructions have most operations at one width;
these give every operation every width it takes, with its registers. -/
def rewidths (j : Json) : List Json :=
  spec.widths.flatMap fun (k, vs) =>
    match j.getObjValAs? Nat k with
    | .ok v => (vs.filter (· != v)).flatMap fun v' =>
        let rn (s : String) := if spec.widthOf s == some v then spec.rename s v' else none
        (renamings spec rn (j.setObjVal! k (toJson v'))).filter spec.decodes
    | .error _ => []

/-- `base`, each at every other width (`rewidths`), and each of those with keys the decoder
defaults left out (`omissions`), each once. -/
def variantsOf (base : List Json) : List Json := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  let base := base ++ base.flatMap (rewidths spec)
  for j in base ++ base.flatMap (omissions spec) do
    unless seen.contains j.compress do
      seen := seen.insert j.compress
      out := out.push j
  return out.toList

/-- The operand forms the decoder accepts that `seeds` lack: for each seed, each operand field
(of any seed) and each form of operand (of any seed's field), the seed with that field set to
an operand of that form, if the decoder decodes it and no seed of the same fixed keys has an
operand of that form in that field. The operands tried are one per form with each register
position's class of name (`regClass`), not one per form: a form's first operand may name a
register of a width a seed lacks, so the other widths' operands are kept until the decoder has
judged them. -/
def missingFormsOf (seeds : List Json) : List Json := Id.run do
  -- An instruction's fixed keys, a field, and the form of `m`'s operand there.
  let key (m : Json) (k : String) : String :=
    let f := form spec (m.setObjVal! k ·) (fun _ => "reg") (m.getObjValD k)
    let fixed := spec.fixedKeys.map fun k' => (m.getObjValD k').compress
    s!"{fixed}/{k}/{f.compress}"
  let mut present : Std.HashSet String := {}
  let mut forms : Std.HashSet String := {}
  let mut pool : Array Json := #[]
  let mut fields : Array String := #[]
  for j in seeds do
    for (k, v) in operands spec j do
      present := present.insert (key j k)
      unless fields.contains k do fields := fields.push k
      let f := (form spec (j.setObjVal! k ·) spec.regClass v).compress
      unless forms.contains f do
        forms := forms.insert f
        pool := pool.push v
  let mut out := #[]
  for j in seeds do
    for k in fields do
      for v in pool do
        let m := j.setObjVal! k v
        if spec.decodes m then
          unless present.contains (key m k) do
            present := present.insert (key m k)
            out := out.push m
  return out.toList

/-- `j` with every scalar erased: its keys and the lengths of its arrays. -/
partial def shape : Json → Json
  | .obj kvs => Json.mkObj (kvs.toList.map fun (k, v) => (k, shape v))
  | .arr a => .arr (a.map shape)
  | _ => .null

/-- The instructions the probes start from: `variantsOf base`, and the operand forms it lacks
that the decoder accepts (`missingFormsOf`), so that every operation has every operand form in
every field at every width without the target listing them: the decoder decides. `missingFormsOf`
of the result is empty (each target's `failures` checks it). -/
def seedsOf (base : List Json) : List Json :=
  let s := variantsOf spec base
  s ++ missingFormsOf spec s

/-- The register probes of `seeds`, each probe once, with whether each decodes. For each seed
and operand field, unless a seed already gave it with the same fixed keys, the same set of
top-level keys, and an operand there of the same `shape` and the same form with classes
(`form`, `regClass`): the seed with one register name of that operand changed to each other
of `probeNames` (`regMutants`), and the seed with one width field changed (`widthFlips`). So a
register position is probed in every context that could change its verdict: the instruction's
widths, which optional fields it has, and the operand's own form and fields. -/
def probesOf (seeds : List Json) : List (Json × Bool) := Id.run do
  let mut classes : Std.HashSet String := {}
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  for j in seeds do
    let fixed := spec.fixedKeys.map fun k => (j.getObjValD k).compress
    let keys := match j with
      | .obj kvs => kvs.toList.map (fun (p : String × Json) => p.1)
      | _ => []
    for (k, v) in operands spec j do
      let f := form spec (j.setObjVal! k ·) spec.regClass v
      let c := s!"{fixed}/{keys}/{k}/{(shape v).compress}/{f.compress}"
      if classes.contains c then continue
      classes := classes.insert c
      for m in widthFlips spec j ++ (regMutants spec v).map (j.setObjVal! k ·) do
        let key := m.compress
        unless seen.contains key do
          seen := seen.insert key
          out := out.push (m, spec.decodes m)
  return out.toList

/-- Probes as `json-gen` writes them: `[{"instr": …, "decodes": …}, …]`. -/
def probesJson (probes : List (Json × Bool)) : Json :=
  .arr (probes.map fun (m, ok) => Json.mkObj [("instr", m), ("decodes", ok)]).toArray

end JsonProbes
