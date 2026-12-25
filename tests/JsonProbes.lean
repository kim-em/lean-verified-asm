/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean.Data.Json
import VerifiedAsm.Json.Program

/-!
# Probes for a JSON decoder

`tests/json/run.py` checks that the JSON Schema accepts exactly what the Lean decoder accepts,
by running it on *probes*: instructions, and whole documents, whose verdict the decoder gives.
This module builds them for a target described by a `Spec` (its decoder, its register names and
its width fields), so that both targets (`JsonTests` for x86-64, `A64JsonTests` for AArch64)
build them the same way: a fixed set of mutation operators applied to every seed, one per probe,
each probe judged by the decoder, so that no target lists the axes its schema may get wrong. The
test is sampled: it tries each operator on its own, not their combinations (in particular not
omissions of defaults combined across object levels, beyond all of them at once).

The seeds (`seedsOf`): the target's instructions, each at every other combination of its width
fields' values, with registers the decoder accepts there (`rewidths`), and the operand forms
these lack that the decoder accepts (`missingFormsOf`, found by trying each seed's operands in
every other seed's fields: the decoder decides which forms each field takes, so no table of forms
is needed). A form is the operand's full shape (`form`): its JSON kinds, keys, register positions
and enumeration values. Each target's `failures` requires `missingFormsOf` of the seeds to be
empty.

The operators (`probesOf`), each applied once per probe:
1. a register name changed, at any depth, to each other of the target's `probeNames`
   (`regMutants`), or a width field changed to each other value it takes (`widthFlips`);
2. a key removed, at any depth;
3. a key added, at any depth: each key an object at that level has in some seed, with a value it
   has there and each other value of its domain but the integers, and one key no seed has;
4. a scalar that is not a register name set to each other value of its key's domain (`corpusOf`):
   the enumeration values, Booleans and `null` the key has in the seeds, and the integers the
   decoder accepts there, from `-1` to `intRange` (a shift, an amount, a scale, a bit number),
   with one below the least and one above the greatest;
5. an array or object replaced by an empty one of the other kind, and by a number;
6. the decoder's default omissions (`withOmissions`): the seeds, after the transplanted operands,
   with keys of one object left out each way the decoder still decodes, and with every key it can
   leave out left out at once, at both levels (the instruction's and its operands'), so that each
   of operators 1 to 5 meets the omitted defaults too, without a product of operators.

Besides, once each, not in every context (`memberProbes`, `Corpus.gaps`): every value of every
enumeration the decoder reads (its tables, `Spec.members`), every register name it accepts
(`Spec.regNames`: `zmm23` as well as `zmm0` and `zmm31`), and each integer it refuses between
two it accepts at a key (a scale of 3).

The document probes (`documentProbes`) apply the same kinds of operator to a small document of
each target, outside its instructions: the header, sections, items, symbols and constants.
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
  /-- Every value of each enumeration the decoder reads, by the key it is read at: the
  decoder's own tables (condition codes, segments, prefetch operations, …), for
  `memberProbes`. -/
  members : List (String × List Json) := []
  /-- Every register name the decoder accepts in some position, for `memberProbes`. -/
  regNames : List String := []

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

/-- An instruction's context: the values of its fixed keys (the mnemonic and every width
field). -/
def context (j : Json) : String := (spec.fixedKeys.map fun k => (j.getObjValD k).compress).toString

/-- `j` at every other combination of the values of its width fields (all the fields it has,
together: `movIn`'s `vsize` and `srcSize`, `movsx`'s `size` and `srcSize`), with register names
the decoder accepts there: each position the same register at one of the combination's widths
(`rename`), its own name, or a representative of each class (`representatives`), the first
assignment, in that order, that decodes (`assign`). A combination no assignment decodes at is
left out, and so is one whose context (`context`) `wanted` refuses. The encoder's instructions
have most operations at one width; these give every operation every combination of widths it
takes, with registers of the widths it needs. -/
def rewidths (wanted : String → Bool := fun _ => true) (j : Json) : List Json :=
  let fields := spec.widths.filter fun (k, _) => (j.getObjValAs? Nat k).toBool
  let current := fields.map fun (k, _) => (j.getObjValAs? Nat k).toOption
  (product (fields.map (·.2))).filterMap fun c =>
    if c.map some == current then none else
    let j' := (fields.zip c).foldl (fun j ((k, _), v) => j.setObjVal! k (toJson v)) j
    if !wanted (context spec j') then none else
    let cands (s : String) := (c.filterMap (spec.rename s ·) ++ s :: representatives spec).eraseDups
    assign spec cands j'

/-- `base` and each at every other combination of widths (`rewidths`), each once. -/
def variantsOf (base : List Json) : List Json := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  for j in base ++ base.flatMap (rewidths spec (fun _ => true)) do
    unless seen.contains j.compress do
      seen := seen.insert j.compress
      out := out.push j
  return out.toList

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
  -- The contexts the seeds lack: each seed (every one, not one per context: another seed of
  -- the same context may reach a combination the first cannot) at another combination of
  -- widths that no seed has, if the decoder decodes it there with some registers (`rewidths`).
  for j in seeds do
    for m in rewidths spec (fun c => !contexts.contains c) j do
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

/-- An instruction's class: its context, its keys and the form of each operand with register
classes (`form`, `regClass`). Seeds of one class are the same to the schema and the decoder
but for register numbers and the values of constants, so the probes take one of each. -/
def classOf (j : Json) : String :=
  let ops := (operands spec j).map fun (k, v) =>
    (k, form spec (j.setObjVal! k ·) spec.regClass v)
  s!"{context spec j}/{(Json.mkObj ops).compress}"

/-- One instruction of each class among `l`, in order. -/
def byClass (l : List Json) : List Json := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  for j in l do
    unless seen.contains (classOf spec j) do
      seen := seen.insert (classOf spec j)
      out := out.push j
  return out.toList

/-- `j` with every key the decoder lets it leave out left out, at every level at once (the
instruction's own defaults with its operands'): keys are dropped one at a time, outermost first,
each while the decoder still decodes the result. -/
partial def leastOf (j : Json) : Json :=
  let drops := (objectsIn id j).mapIdx fun i (o, put) =>
    let keys := if i == 0 then (operands spec j).map (·.1) else o.map (·.1)
    keys.map fun k => put (Json.mkObj (o.filter (·.1 != k)))
  match drops.flatten.find? spec.decodes with
  | some m => leastOf m
  | none => j

/-- The default omissions of `l`: each instruction with keys of one of its objects left out,
each way the decoder decodes (`omissions`), and with every key it can leave out left out at
every level at once (`leastOf`), so a transplanted operand (`missingFormsOf`) meets the
instruction's omitted defaults too; one of each class (`classOf`). -/
def withOmissions (l : List Json) : List Json :=
  byClass spec (l ++ l.flatMap (omissions spec) ++ l.map (leastOf spec))

/-- The instructions the probes start from: `variantsOf base`, the operand forms and contexts
it lacks that the decoder accepts (`missingFormsOf`), and all of these with the decoder's
defaults left out (`withOmissions`: those of each object, and all at once), one of each class
(`classOf`). So every operation has every operand form in every field at every combination of
widths, with and without its defaults, without the target listing them: the decoder decides.
`missingFormsOf` of the result is empty (each target's `failures` checks it). -/
def seedsOf (base : List Json) : List Json :=
  let s := byClass spec (variantsOf spec base)
  withOmissions spec (s ++ missingFormsOf spec s)

/-- What the probes need of a set of seeds, beyond the target: the keys each instruction or
operand object has somewhere (with a value of each, not `null` where one is not), and each
key's small domain of scalars. -/
structure Corpus where
  /-- The instruction keys, but `op`, each with a value. -/
  top : List (String × Json)
  /-- The keys of operand objects, each with a value. -/
  nested : List (String × Json)
  /-- For each key, its small domain of scalars (not register names): see `corpusOf`. -/
  domains : List (String × List Json)
  /-- For each integer key and each integer the decoder refuses there between two it accepts
  (a scale of 3, a move-wide shift of 17), one instruction with it, in the first object context
  that shows the gap. -/
  gaps : List Json

/-- The most values a key's scalars other than integers may have to be enumerated
(`Corpus.domains`): an enumeration (condition codes, AArch64's prefetch operations), a Boolean
or `null`, not a symbol or label name. -/
def domainMax : Nat := 32

/-- The integers the decoder is asked about at each integer key (`intDomain`): `-1` to this.
Every bounded field (a shift, an amount, a scale, a bit number, an address size, `nzcv`) is
within it, and so is a value just past each end. -/
def intRange : Nat := 65

/-- The object `o` (put back in its instruction by `put`) with the integer `n` at the key `k`. -/
def setInt (o : List (String × Json)) (put : Json → Json) (k : String) (n : Int) : Json :=
  put (Json.mkObj (o.map fun (k', y) => (k', if k' == k then toJson n else y)))

/-- The integers of `-1 … intRange` the decoder accepts at the key `k` of the object `o` (put
back in its instruction by `put`). -/
def intAccepted (o : List (String × Json)) (put : Json → Json) (k : String) : List Int :=
  ((List.range (intRange + 2)).map fun (i : Nat) => (i : Int) - 1).filter
    (spec.decodes ∘ setInt o put k)

/-- The values of the domain that the accepted integers `ok` show: all of them if at most
`domainMax`, else the least and the greatest; with the integers one below the least and one
above the greatest (just out of range). -/
def intDomain (ok : List Int) : List Int :=
  match ok.head?, ok.getLast? with
  | some lo, some hi => (if ok.length ≤ domainMax then ok else [lo, hi]) ++ [lo - 1, hi + 1]
  | _, _ => []

/-- The least integer refused between each two consecutive accepted integers of `ok` that are
not adjacent: `[1, 2, 4, 8]` gives `[3, 5]`. -/
def intGaps (ok : List Int) : List Int :=
  (ok.zip ok.tail).filterMap fun (a, b) => if b > a + 1 then some (a + 1) else none

/-- The corpus of `seeds`. A key's domain is its scalars in the seeds that are not integers, if at
most `domainMax`, with the integers the decoder accepts there (`intAccepted`, `intDomain`) in one seed of each
object context (the instruction's context, the object's place in it and its keys) that has an
integer at that key: so a value one context accepts is tried in each other (a move-wide's `shift`
of 48, which the 64-bit seeds take, in the 32-bit ones). -/
def corpusOf (seeds : List Json) : Corpus := Id.run do
  let mut top : Array (String × Json) := #[]
  let mut nested : Array (String × Json) := #[]
  let mut doms : Std.HashMap String (Array Json) := {}
  let mut ints : Std.HashMap String (Std.HashSet Int) := {}
  let mut gaps : Array Json := #[]
  let mut gapSeen : Std.HashSet (String × Int) := {}
  let mut classes : Std.HashSet String := {}
  let add (l : Array (String × Json)) (k : String) (v : Json) :=
    match l.findIdx? (·.1 == k) with
    | none => l.push (k, v)
    | some i => if l[i]!.2 == .null && v != .null then l.set! i (k, v) else l
  for j in seeds do
    let ctx := context spec j
    let objs := objectsIn id j
    for h : i in [:objs.length] do
      let (o, put) := objs[i]
      let cl := s!"{ctx}{i}/{o.map (·.1)}"
      let fresh := !classes.contains cl
      classes := classes.insert cl
      for (k, v) in o do
        if k == "op" then continue
        if i == 0 then top := add top k v else nested := add nested k v
        let other := match v with
          | .arr _ | .obj _ | .num _ => false
          | .str s => !spec.isRegName s
          | _ => true
        if other then
          let d := doms.getD k #[]
          unless d.contains v || d.size > domainMax do doms := doms.insert k (d.push v)
        if v matches .num _ && fresh && !spec.fixedKeys.contains k then
          let ok := intAccepted spec o put k
          ints := ints.insert k ((intDomain ok).foldl (·.insert ·) (ints.getD k {}))
          for g in intGaps ok do
            unless gapSeen.contains (k, g) do
              gapSeen := gapSeen.insert (k, g)
              gaps := gaps.push (setInt o put k g)
  let keys := (doms.toList.map (·.1) ++ ints.toList.map (·.1)).eraseDups
  let domains := keys.map fun k =>
    let d := doms.getD k #[]
    let other := if d.size > domainMax then [] else d.toList
    let is := ((ints.getD k {}).toList.mergeSort (· ≤ ·)).map toJson
    (k, other ++ is)
  return { top := top.toList, nested := nested.toList, domains, gaps := gaps.toList }

/-- The path of keys and indices from an instruction to each of its objects (`objectsIn`'s
order). -/
partial def objectPaths (path : String) : Json → List String
  | .obj kvs => path :: kvs.toList.flatMap fun (k, v) => objectPaths (path ++ "/" ++ k) v
  | .arr a => (List.range a.size).flatMap fun i => objectPaths (path ++ "/" ++ toString i) a[i]!
  | _ => []

/-- The key mutations of the object `o` (put back in its instruction by `put`) at level `top` or
nested (operators 2 to 5 of `probesOf`). -/
def keyMutations (c : Corpus) (top : Bool) (o : List (String × Json)) (put : Json → Json) :
    List Json :=
  let set (k : String) (x : Json) :=
    put (Json.mkObj (o.map fun (k', y) => (k', if k' == k then x else y)))
  -- 2. a key removed.
  let removed := o.filterMap fun (k, _) =>
    if k == "op" then none else some (put (Json.mkObj (o.filter (·.1 != k))))
  -- 3. a key added: each key an object of this level has somewhere, with a value it has and
  -- each other value of its domain but the integers (`null`, a Boolean, an enumeration value);
  -- and one key no object has.
  let added := ((if top then c.top else c.nested) ++ [("unknownKey", (Json.num 0 : Json))]).flatMap
    fun (k, v) => if o.any (·.1 == k) then [] else
      (v :: ((c.domains.lookup k).getD []).filter (!· matches .num _)).eraseDups.map fun x =>
        put (Json.mkObj (o ++ [(k, x)]))
  -- 4. a scalar (not a register name) set to each other value of its key's domain.
  let values := o.flatMap fun (k, v) =>
    let isScalar := match v with
      | .arr _ | .obj _ => false
      | .str s => !spec.isRegName s
      | _ => true
    if spec.fixedKeys.contains k || !isScalar then [] else
    ((c.domains.lookup k).getD []).filterMap fun x => if x == v then none else some (set k x)
  -- 5. a container (an array or an object) replaced by an empty one of the other kind, and by
  -- a number.
  let kinds := o.flatMap fun (k, v) => match v with
    | .obj _ => [set k (.arr #[]), set k (Json.num 0)]
    | .arr _ => [set k (Json.mkObj []), set k (Json.num 0)]
    | _ => []
  removed ++ added ++ values ++ kinds

/-- The member probes of `seeds`: each value of each of the decoder's enumerations
(`Spec.members`) at its key, and each register name (`Spec.regNames`) in a register position
of its class (`regClass`), once each, in the first place among the seeds where the decoder
decodes it (else the first place it can go): every member of every finite enumeration and
register class is tried in one context, not in all. -/
def memberProbes (seeds : List Json) : List Json :=
  let objs := seeds.flatMap (objectsIn id)
  let slots := seeds.flatMap (regSlots spec id)
  let members := spec.members.flatMap fun (k, vs) =>
    let places := objs.filter fun (o, _) => o.any (·.1 == k)
    vs.filterMap fun x =>
      let put (p : List (String × Json) × (Json → Json)) :=
        p.2 (Json.mkObj (p.1.map fun (k', y) => (k', if k' == k then x else y)))
      match places.find? (spec.decodes ∘ put) with
      | some p => some (put p)
      | none => places.head?.map put
  let regs := spec.regNames.filterMap fun r =>
    let places := slots.filter fun (s, _) => spec.regClass s == spec.regClass r
    match places.find? (fun (_, put) => spec.decodes (put r)) with
    | some (_, put) => some (put r)
    | none => places.head?.map fun (_, put) => put r
  members ++ regs

/-- The probes of `seeds` (`seedsOf`), each probe once, with whether each decodes: the seeds
themselves, the results of operators 1 to 5 of the module's list (operator 6 is in the seeds),
and the member and gap probes (`memberProbes`, `Corpus.gaps`).
Operator 1 is applied to the first seed of each register context (its context, its top-level
keys, the field and the form of the operand there, with register classes, `form`), and operators
2 to 5 to each object of the first seed of each object context (the instruction's context, the
object's path from the instruction, and its keys): so every register position, key and domain
value is tried in every context that could change its verdict, and the probes are not a product of
contexts and operators. -/
def probesOf (seeds : List Json) : List (Json × Bool) := Id.run do
  let c := corpusOf spec seeds
  let mut regClasses : Std.HashSet String := {}
  let mut objClasses : Std.HashSet String := {}
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  for j in seeds do
    let ctx := context spec j
    let keys := match j with
      | .obj kvs => kvs.toList.map (fun (p : String × Json) => p.1)
      | _ => []
    let mut ms : Array Json := #[]
    for (k, v) in operands spec j do
      let cl := s!"{ctx}/{keys}/{k}/{(form spec (j.setObjVal! k ·) spec.regClass v).compress}"
      unless regClasses.contains cl do
        regClasses := regClasses.insert cl
        ms := ms ++ (j :: widthFlips spec j ++ (regMutants spec v).map (j.setObjVal! k ·)).toArray
    let objs := objectsIn id j
    for (path, (o, put)) in (objectPaths "" j).zip objs do
      let cl := s!"{ctx}{path}/{o.map (·.1)}"
      unless objClasses.contains cl do
        objClasses := objClasses.insert cl
        ms := ms ++ (keyMutations spec c (path == "") o put).toArray
    for m in ms do
      let key := m.compress
      unless seen.contains key do
        seen := seen.insert key
        out := out.push (m, spec.decodes m)
  for m in c.gaps ++ memberProbes spec seeds do
    let key := m.compress
    unless seen.contains key do
      seen := seen.insert key
      out := out.push (m, spec.decodes m)
  return out.toList

/-! ## Document probes

The instruction probes check the instruction schemas; these check the rest of a document (its
header, sections, items, symbols and constants, which the targets share), by the same operators
applied to a small document of each target, judged by the target's program decoder. -/

/-- Every position of the document `j` (the whole of it, every array item and every key's
value), with the key it is at (if any) and the function that puts a value there; an
instruction (an `instr` key's value) is a position, but not its insides, which the instruction
probes cover. -/
partial def docPositions (rebuild : Json → Json) (key : Option String) (j : Json) :
    List (Option String × Json × (Json → Json)) :=
  (key, j, rebuild) :: match j with
  | .obj kvs =>
    if key == some "instr" then [] else
    kvs.toList.flatMap fun (k, v) => docPositions (fun x => rebuild (j.setObjVal! k x)) (some k) v
  | .arr a => (List.range a.size).flatMap fun i =>
      docPositions (fun x => rebuild (.arr (a.set! i x))) none a[i]!
  | _ => []

/-- The integers a document probe writes into an integer position: the bounds of the signed
and unsigned 8-, 16-, 32- and 64-bit ranges with their neighbours, and the small numbers (an
item's size, an alignment). -/
def docInts : List Int :=
  let bounds := [8, 16, 32, 64].flatMap fun (b : Nat) =>
    [-(2 ^ (b - 1) : Int), (2 ^ (b - 1) : Int) - 1, (2 ^ b : Int) - 1]
  ((bounds.flatMap fun n => [n - 1, n, n + 1]) ++ (List.range 18).map (fun (i : Nat) => (i : Int) - 1)).eraseDups

/-- The values of the enumerations a document has outside its instructions, from the shared
decoder's tables (`VerifiedAsm.JsonFmt`), by key: a symbol's binding, visibility and type, and a
section's name. -/
def docMembers : List (String × List Json) :=
  let strs {α} (t : List (String × α)) : List Json := t.map (.str ·.1)
  open VerifiedAsm.JsonFmt in
  [("binding", strs bindingTable), ("visibility", strs visibilityTable),
   ("type", strs symTypeTable), ("name", strs sectionTable)]

/-- `doc` with a section of the items the decoder reads but the encoder never writes (an
`int` of each size, `float32`, `float64`, `string`, and a `loc` without its column), so that
the document probes reach their fields too. -/
def withDecoderItems (doc : Json) : Json :=
  let items : List Json :=
    ([1, 2, 4, 8].map fun (n : Nat) => Json.mkObj [("int", Json.mkObj [("size", toJson n),
        ("value", toJson (-1 : Int))])]) ++
    [Json.mkObj [("float32", Json.num 0)], Json.mkObj [("float64", Json.num 0)],
     Json.mkObj [("string", Json.str "s")],
     Json.mkObj [("loc", Json.mkObj [("file", Json.num 1), ("line", Json.num 2)])]]
  let sec := Json.mkObj [("name", Json.str ".data"), ("items", .arr items.toArray)]
  match doc.getObjValAs? (Array Json) "sections" with
  | .ok ss => doc.setObjVal! "sections" (.arr (ss.push sec))
  | .error _ => doc.setObjVal! "sections" (.arr #[sec])

/-- The probes of the document `base`, each once, with whether `decodes` (the target's program
decoder) decodes it. At each position (`docPositions`): a scalar replaced by one of each other
JSON kind, an integer by each of `docInts`, and a string at a key of `members` (the decoder's
tables: a section name, a binding, …) by each value there; an object or array replaced by an
empty one of the other kind and by a number; each key of an object removed, and an unknown key
added; an array with an item more (a copy of its last) and an item fewer. -/
def documentProbes (decodes : Json → Bool) (members : List (String × List Json)) (base : Json) :
    List (Json × Bool) := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  let kinds : List Json := [.str "q", Json.num 0, .null, .bool true]
  let kindOf : Json → Nat
    | .str _ => 0 | .num _ => 1 | .null => 2 | .bool _ => 3 | .arr _ => 4 | .obj _ => 5
  for (key, v, put) in docPositions id none base do
    let ms : List Json := match v with
      | .obj kvs =>
        let o := kvs.toList
        [put (.arr #[]), put (Json.num 0), put (Json.mkObj (o ++ [("unknownKey", Json.num 0)]))] ++
          o.map fun (k, _) => put (Json.mkObj (o.filter (·.1 != k)))
      | .arr a =>
        [put (Json.mkObj []), put (Json.num 0)] ++
          (if a.isEmpty then [] else [put (.arr (a.push a.back!)), put (.arr a.pop)])
      | _ =>
        (kinds.filter (kindOf · != kindOf v)).map put ++
          (if v matches .num _ then docInts.map (put ∘ toJson) else []) ++
          (match key with
            | some k => ((members.lookup k).getD []).map put
            | none => [])
    for m in base :: ms do
      unless seen.contains m.compress do
        seen := seen.insert m.compress
        out := out.push (m, decodes m)
  return out.toList

/-- Probes as `json-gen` writes them: `[{"instr": …, "decodes": …}, …]`. -/
def probesJson (probes : List (Json × Bool)) (key : String := "instr") : Json :=
  .arr (probes.map fun (m, ok) => Json.mkObj [(key, m), ("decodes", ok)]).toArray

end JsonProbes
