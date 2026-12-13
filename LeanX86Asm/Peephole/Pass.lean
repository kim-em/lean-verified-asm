/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Peephole.Refines
public import LeanX86Asm.Program.X86

/-!
# Peephole: the pass on a program

`optimiseProgram cfg p` runs the pass (`Peephole.optimise`) on every **chunk** of every code
section entry: a maximal run of Kraken directives, `.loc` and `.cfi` items. `.zero` and `.align`
items end chunks (their bytes are not Kraken directives), and so do the ends of section entries.
Each chunk is a Kraken program of its own (`chunkProgram`): a jump to a label outside it is a
stop, and its end is an exit where every flag is observed, so `Peephole.refines` applies to it as
it stands.

`.loc` and `.cfi` items are not Kraken directives. They stay where they are: no window contains
one (the planner is told so through `noJoin`, and `reassemble` refuses a plan that would), and
they are put back before the directive they preceded (a deleted window's ones before the next
directive). A `.cfi` item describes the frame at its address; since a window starts and ends at
the same frame state as its replacement (they agree on every register at their boundaries) and
contains no `.cfi`, the frame descriptions stay right.

`optimiseChunk_spec`: the Kraken directives of the new chunk are those of the old one, or the
output of a plan the checker accepted.
-/

@[expose] public section

namespace LeanX86Asm.Peephole

/-- The Kraken directive of an item, if it is one. -/
def krakenOf : Item x86_64 → Option Directive
  | .kraken d => some d
  | _ => none

/-- The Kraken program of a chunk. -/
def chunkProgram (items : List (Item x86_64)) : _root_.Program := items.filterMap krakenOf

/-- The items other than Kraken directives before each directive of a chunk, and those after
the last one. -/
def annotate (items : List (Item x86_64)) : Array (List (Item x86_64)) × List (Item x86_64) :=
  let (pres, cur) := items.foldl (init := (#[], [])) fun (pres, cur) it =>
    match it with
    | .kraken _ => (pres.push cur.reverse, [])
    | it => (pres, it :: cur)
  (pres, cur.reverse)

/-- The annotations of a list of items (its items other than Kraken directives). -/
def annotations (items : List (Item x86_64)) : List (Item x86_64) :=
  items.filter fun it => (krakenOf it).isNone

/-- The items of a plan's blocks, with the annotations `pres` put back; `none` if a window would
contain one. -/
def reassemble (pres : Array (List (Item x86_64))) : Nat → List Block → Option (List (Item x86_64))
  | _, [] => some []
  | o, .keep d :: bs =>
    (fun r => annotations (pres.getD o []) ++ .kraken d :: r) <$> reassemble pres (o + 1) bs
  | o, .rw old new :: bs =>
    if (List.range' (o + 1) (old.length - 1)).all fun i => (pres.getD i []).isEmpty then
      (fun r => annotations (pres.getD o []) ++ new.map (fun K => .kraken K.toDirective) ++ r) <$>
        reassemble pres (o + old.length) bs
    else none

/-- **The pass on a chunk.** -/
def optimiseChunk (cfg : Config) (items : List (Item x86_64)) : List (Item x86_64) :=
  let ds := chunkProgram items
  let (pres, trail) := annotate items
  let noJoin := fun i => !(pres.getD i []).isEmpty
  let pl := plan cfg ds noJoin
  if pl.ok cfg ds then
    match reassemble pres 0 pl.blocks with
    | some out => out ++ annotations trail
    | none => items
  else items

/-- The items of a code section entry, chunk by chunk (`acc`: the current chunk, reversed). -/
def optimiseItems (cfg : Config) (acc : List (Item x86_64)) :
    List (Item x86_64) → List (Item x86_64)
  | [] => optimiseChunk cfg acc.reverse
  | it :: rest =>
    match it with
    | .zero _ | .align _ => optimiseChunk cfg acc.reverse ++ it :: optimiseItems cfg [] rest
    | _ => optimiseItems cfg (it :: acc) rest

/-- **The pass on a program**: every chunk of every code section entry. -/
def optimiseProgram (cfg : Config) (p : Program x86_64) : Program x86_64 :=
  { p with sections := p.sections.map fun s =>
      if s.name.isCode then { s with items := optimiseItems cfg [] s.items } else s }

/-! ## The chunks' Kraken programs -/

theorem annotations_krakenOf (items : List (Item x86_64)) :
    (annotations items).filterMap krakenOf = [] := by
  simp only [annotations, List.filterMap_eq_nil_iff, List.mem_filter, Option.isNone_iff_eq_none]
  intro it ⟨_, h⟩
  exact h

theorem reassemble_krakenOf (pres : Array (List (Item x86_64))) :
    ∀ (o : Nat) (bs : List Block) (out : List (Item x86_64)), reassemble pres o bs = some out →
      out.filterMap krakenOf = bs.flatMap Block.tgt
  | _, [], out, h => by
    simp only [reassemble, Option.some.injEq] at h
    subst h; rfl
  | o, .keep d :: bs, out, h => by
    simp only [reassemble, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    simp [List.filterMap_append, annotations_krakenOf, krakenOf, Block.tgt,
      reassemble_krakenOf pres _ bs r hr]
  | o, .rw old new :: bs, out, h => by
    simp only [reassemble] at h
    split at h
    · simp only [Option.map_eq_map, Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      simp [List.filterMap_append, annotations_krakenOf, krakenOf, Block.tgt,
        reassemble_krakenOf pres _ bs r hr, List.filterMap_map, Function.comp_def]
    · cases h

/-- **The pass on a chunk** leaves its Kraken program as it is, or replaces it by the output of a
plan the checker accepted (to which `refines` applies). -/
theorem optimiseChunk_spec (cfg : Config) (items : List (Item x86_64)) :
    optimiseChunk cfg items = items ∨
      ∃ pl : Plan, pl.ok cfg (chunkProgram items) = true ∧
        chunkProgram (optimiseChunk cfg items) = pl.output := by
  unfold optimiseChunk
  dsimp only
  split
  · rename_i hok
    split
    · rename_i out hout
      refine .inr ⟨_, hok, ?_⟩
      simp only [chunkProgram, List.filterMap_append, annotations_krakenOf, List.append_nil]
      exact reassemble_krakenOf _ 0 _ out hout
    · exact .inl rfl
  · exact .inl rfl

end LeanX86Asm.Peephole
