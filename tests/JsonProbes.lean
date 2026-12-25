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

* `seedsOf`: the target's instructions, each at every other combination of its width fields'
  values, with registers the decoder accepts there (`rewidths`), each of those with keys the
  decoder defaults left out, at any depth (`omissions`: forms the encoder never writes), and the
  operand forms these lack that the decoder accepts (`missingFormsOf`, found by trying each
  seed's operands in every other seed's fields: the decoder decides which forms each field
  takes, so no table of forms is needed). A form is the operand's full shape (`form`): its JSON
  kinds, keys, register positions and enumeration values. Each target's `failures` requires
  `missingFormsOf` of the seeds to be empty;
* `probesOf`: for each operand field of a seed in each context (the widths, the optional fields
  present, the operand's form), the seed itself, the seed with one register name of the operand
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

/-- The register positions of `j` (at any depth but the fixed keys): each register name, with
the function that puts a name in its place. -/
partial def regSlots (rebuild : Json → Json) : Json → List (String × (String → Json))
  | .str s => if spec.isRegName s then [(s, fun t => rebuild (.str t))] else []
  | .arr a => (List.range a.size).flatMap fun i =>
      regSlots (fun x => rebuild (.arr (a.set! i x))) a[i]!
  | j@(.obj kvs) => kvs.toList.flatMap fun (k, v) =>
      if spec.fixedKeys.contains k then [] else regSlots (fun x => rebuild (j.setObjVal! k x)) v
  | _ => []

/-- The form of an operand of the instruction `m`, as the probes and the missing-forms check see
it: the operand's full shape, with
* each part without a register name that the decoder accepts the number 0 in place of (a
  constant expression, a number) as `"#value"`;
* each register position (a register name the decoder needs: `m` with `noReg` there does not
  decode, so not a symbol named like a register) as `mark` of its name (`"reg"` for coverage,
  its `regClass` for the operands tried);
* each other string that the decoder needs (with `noReg` there it does not decode: an
  enumeration value such as `"post"` or `"cl"`) as itself, and every other string (a label or
  symbol name) as `"#string"`;
* Booleans and `null` as themselves, and every other array and object with all its items and
  keys (its JSON kind and variant keys).

`rebuild` puts a value back in `m` at the operand's place. -/
partial def form (rebuild : Json → Json) (mark : String → String) (j : Json) : Json :=
  if (regSlots spec id j).isEmpty && spec.decodes (rebuild (.num 0)) then .str "#value" else
  match j with
  | .str s =>
    if spec.decodes (rebuild (.str spec.noReg)) then .str "#string"
    else if spec.isRegName s then .str (mark s) else .str s
  | .arr a => .arr <| (List.range a.size).toArray.map fun i =>
      form (fun x => rebuild (.arr (a.set! i x))) mark a[i]!
  | j@(.obj kvs) => Json.mkObj <| kvs.toList.map fun (k, v) =>
      (k, form (fun x => rebuild (j.setObjVal! k x)) mark v)
  | .num _ => .str "#number"
  | j => j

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

/-- One register of each class (`regClass`) of `probeNames`. -/
def representatives : List String :=
  (spec.probeNames.filter spec.isRegName).foldl (fun acc r =>
    if acc.any (spec.regClass · == spec.regClass r) then acc else acc ++ [r]) []

/-- The first assignment of names to the register positions of `j`, one of `cands` each, in
order, that the decoder decodes, if one does. -/
partial def assign (cands : String → List String) (j : Json) (i : Nat := 0) : Option Json :=
  -- The positions are filled left to right (`regSlots` of a partly filled `j` keeps the order).
  match (regSlots spec id j)[i]? with
  | none => if spec.decodes j then some j else none
  | some (s, put) => (cands s).findSome? fun t => assign cands (put t) (i + 1)

/-- The products of the lists of `l`. -/
def product {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: l => xs.flatMap fun x => (product l).map (x :: ·)

/-- `j` at every other combination of the values of its width fields (all the fields it has,
together: `movIn`'s `vsize` and `srcSize`, `movsx`'s `size` and `srcSize`), with register names
the decoder accepts there: each position the same register at one of the combination's widths
(`rename`), its own name, or a representative of each class (`representatives`), the first
assignment, in that order, that decodes (`assign`). A combination no assignment decodes at is
left out. The encoder's instructions have most operations at one width; these give every
operation every combination of widths it takes, with registers of the widths it needs. -/
def rewidths (j : Json) : List Json :=
  let fields := spec.widths.filter fun (k, _) => (j.getObjValAs? Nat k).toBool
  let current := fields.map fun (k, _) => (j.getObjValAs? Nat k).toOption
  (product (fields.map (·.2))).filterMap fun c =>
    if c.map some == current then none else
    let j' := (fields.zip c).foldl (fun j ((k, _), v) => j.setObjVal! k (toJson v)) j
    let cands (s : String) := (c.filterMap (spec.rename s ·) ++ s :: representatives spec).eraseDups
    assign spec cands j'

/-- `base`, each at every other combination of widths (`rewidths`), and each of those with keys
the decoder defaults left out (`omissions`), each once. -/
def variantsOf (base : List Json) : List Json := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  let base := base ++ base.flatMap (rewidths spec)
  for j in base ++ base.flatMap (omissions spec) do
    unless seen.contains j.compress do
      seen := seen.insert j.compress
      out := out.push j
  return out.toList

/-- An instruction's context: the values of its fixed keys (the mnemonic and every width
field). -/
def context (j : Json) : String := (spec.fixedKeys.map fun k => (j.getObjValD k).compress).toString

/-- The contexts and operand forms the decoder accepts that `seeds` lack: each seed at each
combination of widths that no seed has, if some registers decode there (`rewidths`); and for one
seed of each context (`context`), each operand field (of any seed) and each form of operand (of any seed's field,
`form` with classes), the seed with that field set to an operand of that form, if the decoder
decodes it and no seed of the same context has an operand of that form (`form`, register
positions as `"reg"`) in that field. The operands tried are one per form with each register
position's class of name (`regClass`): a form's first operand may name a register of a width a
seed lacks, so the other widths' operands are kept until the decoder has judged them. -/
def missingFormsOf (seeds : List Json) : List Json := Id.run do
  let key (m : Json) (k : String) : String :=
    let f := form spec (m.setObjVal! k ·) (fun _ => "reg") (m.getObjValD k)
    s!"{context spec m}/{k}/{f.compress}"
  let mut present : Std.HashSet String := {}
  let mut forms : Std.HashSet String := {}
  let mut contexts : Std.HashSet String := {}
  let mut reps : Array Json := #[]
  let mut pool : Array Json := #[]
  let mut fields : Array String := #[]
  for j in seeds do
    unless contexts.contains (context spec j) do
      contexts := contexts.insert (context spec j)
      reps := reps.push j
    for (k, v) in operands spec j do
      present := present.insert (key j k)
      unless fields.contains k do fields := fields.push k
      let f := (form spec (j.setObjVal! k ·) spec.regClass v).compress
      unless forms.contains f do
        forms := forms.insert f
        pool := pool.push v
  let mut out := #[]
  -- The contexts the seeds lack: each seed at another combination of widths, if the decoder
  -- decodes it there with some registers (`rewidths`).
  for j in reps do
    for m in rewidths spec j do
      unless contexts.contains (context spec m) do
        contexts := contexts.insert (context spec m)
        out := out.push m
  for j in reps do
    for k in fields do
      for v in pool do
        let m := j.setObjVal! k v
        if spec.decodes m then
          unless present.contains (key m k) do
            present := present.insert (key m k)
            out := out.push m
  return out.toList

/-- The instructions the probes start from: `variantsOf base`, and the operand forms it lacks
that the decoder accepts (`missingFormsOf`), so that every operation has every operand form in
every field at every combination of widths without the target listing them: the decoder
decides. `missingFormsOf` of the result is empty (each target's `failures` checks it). -/
def seedsOf (base : List Json) : List Json :=
  let s := variantsOf spec base
  s ++ missingFormsOf spec s

/-- The register probes of `seeds`, each probe once, with whether each decodes. For each seed
and operand field, unless a seed already gave it with the same context, the same set of
top-level keys, and an operand there of the same form with classes (`form`, `regClass`: its
full shape, enumeration values such as a writeback mode included): the seed itself, which
decodes, the seed with one register name of that operand changed to each other of
`probeNames` (`regMutants`), and the seed with one width field changed (`widthFlips`). So a
register position is probed in every context that could change its verdict: the instruction's
widths, which optional fields it has, and the operand's own form, fields and enumeration
values. -/
def probesOf (seeds : List Json) : List (Json × Bool) := Id.run do
  let mut classes : Std.HashSet String := {}
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  for j in seeds do
    let keys := match j with
      | .obj kvs => kvs.toList.map (fun (p : String × Json) => p.1)
      | _ => []
    for (k, v) in operands spec j do
      let f := form spec (j.setObjVal! k ·) spec.regClass v
      let c := s!"{context spec j}/{keys}/{k}/{f.compress}"
      if classes.contains c then continue
      classes := classes.insert c
      for m in j :: widthFlips spec j ++ (regMutants spec v).map (j.setObjVal! k ·) do
        let key := m.compress
        unless seen.contains key do
          seen := seen.insert key
          out := out.push (m, spec.decodes m)
  return out.toList

/-- Probes as `json-gen` writes them: `[{"instr": …, "decodes": …}, …]`. -/
def probesJson (probes : List (Json × Bool)) : Json :=
  .arr (probes.map fun (m, ok) => Json.mkObj [("instr", m), ("decodes", ok)]).toArray

end JsonProbes
