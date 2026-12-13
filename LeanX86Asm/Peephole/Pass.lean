/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Peephole.Planner
public import LeanX86Asm.Program.X86

/-!
# Peephole: the pass on a program

`optimiseProgram cfg p` runs the pass (`Peephole.optimise`) on every **chunk** of every code
region the analysis does not refuse (see "Regions, references and refusals" below): a maximal run
of Kraken directives, `.loc` and `.cfi` items. `.align` items end chunks (their bytes are not
Kraken directives), and so do the ends of regions.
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

/-- The items of a code region, chunk by chunk (`acc`: the current chunk, reversed); `cfgOf`
gives each chunk's configuration. -/
def optimiseItems (cfgOf : List (Item x86_64) → Config) (acc : List (Item x86_64)) :
    List (Item x86_64) → List (Item x86_64)
  | [] => optimiseChunk (cfgOf acc.reverse) acc.reverse
  | it :: rest =>
    match it with
    | .zero _ | .align _ =>
      optimiseChunk (cfgOf acc.reverse) acc.reverse ++ it :: optimiseItems cfgOf [] rest
    | _ => optimiseItems cfgOf (it :: acc) rest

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

/-! ## Regions, references and refusals

The pass works on a program **region** by region: every code section entry is cut at each label
that defines a symbol, so a region is a function (from its symbol's label to the next symbol's)
or the code before the entry's first symbol. Chunks never cross regions.

**Code labels are referred to only as branch targets** in the regions the pass changes. The only
reference to a code label it follows is a direct `jmp`, `jcc` or `call` to it (`l - .` as the
branch's relative target, or `l@PLT - .`, with no addend). Every other reference (`Use`) is
refused, wherever it is in the program:

* a code label whose address is formed (`lea`, an immediate, a memory operand, `@GOTPCREL`, a data
  word, a PC-relative word) refuses its region;
* a difference of labels with a code label in it refuses the whole program (a refused region's
  own distances change too when the code before it moves across an alignment);
* a code address the pass does not follow (an addend, other arithmetic, `.` outside a branch, a
  literal `%rip` displacement, a branch to a numeric offset) refuses the whole program.

A label's address names the bytes that follow it: a label at the end of a region (an alias
just before the next symbol's label) names the next region's bytes, so forming its address
refuses that region too. **Opaque bytes** in code (`.byte`/`.ascii` data, a data word or `.zero`)
refuse the whole program: they may encode a branch into any region. A refused region is left
unchanged, and a refused program is returned unchanged. So a function with a jump table (whose
entries name its labels) is not optimised.

**The status flags at calls and returns** (`Config.abiFlags`): they are dead at a `call` of a
global function or of a symbol defined elsewhere (`abiCallee`), and at a `ret` of a region that
is a global function (its entry label is a global or weak symbol of type `function`) which only
its entry is called by and which nothing else enters: no label in it is the target of a `call`
other than its entry, none is the target of a jump from outside it, and nothing before it in its
section can fall into it (`Region.clean`: the code before it ends with a `jmp`, `ret`, `ud2` or
`hlt`, followed by nothing but labels nothing refers to and that are not global or weak symbols,
alignment, `.loc` and `.cfi`). Every other `call` and `ret` keeps every flag live.
-/

/-- The labels that define symbols. -/
def symbolLabels (p : Program x86_64) : Std.HashSet Label :=
  p.symbols.foldl (init := {}) fun m s =>
    if s.definition matches some (.atLabel ..) then m.insert s.name else m

/-- A code section entry's items cut into regions at the labels in `syms`. -/
def regionsOf (syms : Std.HashSet Label) (items : List (Item x86_64)) :
    List (List (Item x86_64)) :=
  let (done, cur) := items.foldl (init := ((#[] : Array (List (Item x86_64))), ([] : List (Item x86_64))))
    fun (done, cur) it =>
      match it with
      | .kraken (.label l) =>
        if syms.contains l && !cur.isEmpty then (done.push cur.reverse, [it]) else (done, it :: cur)
      | _ => (done, it :: cur)
  (if cur.isEmpty then done else done.push cur.reverse).toList

/-- A code region. -/
structure Region where
  items : List (Item x86_64)
  /-- The symbol whose label starts it. -/
  entry : Option Label
  /-- Nothing before it in its section can fall into it. -/
  clean : Bool
  deriving Inhabited

/-- An instruction that never falls through. -/
def noFall : Instr → Bool
  | .regular _ _ (.jmp _ _) _ | .regular _ _ .ret _ | .regular _ _ .ud2 _
  | .regular _ _ .hlt _ => true
  | _ => false

/-- Whether execution can fall through the end of `items`, given whether it can fall into their
start. A label something refers to (`referenced`) can be jumped to, so execution can fall through
one; a label nothing refers to (the end label of a function's `.size`) cannot. -/
def fallsOut (referenced : Std.HashSet Label) (fall : Bool) (items : List (Item x86_64)) : Bool :=
  items.foldl (init := fall) fun f it => match it with
    | .kraken (.instr i) => !noFall i
    | .kraken (.label l) => f || referenced.contains l
    | .kraken (.byteArray b) => f || b.size != 0
    | .kraken (.word n _) => f || n != 0
    | .zero n => f || n != 0
    | .align _ | .loc .. | .cfi _ => f

/-- The regions of every section (`none` for a data section), numbered in program order.
Whether execution can fall into a region is carried from one entry of a section to the next of
the same name, as GNU `as` concatenates them. -/
def sectionRegions (p : Program x86_64) : List (Option (List (Nat × Region))) :=
  let syms := symbolLabels p
  -- Labels execution may enter at: every label something here refers to, and every label of a
  -- global or weak symbol (another object may call it, whatever its type).
  let exported : Std.HashSet Label := p.symbols.foldl (init := {}) fun m s =>
    if s.binding != .local && s.definition matches some (.atLabel ..) then m.insert s.name else m
  let referenced : Std.HashSet Label := p.sections.foldl (init := exported) fun m s =>
    s.items.foldl (init := m) fun m it => match it with
      | .kraken (.instr i) => (X86.instrRefs i).foldl (·.insert ·) m
      | .kraken (.word _ e) => (X86.constRefs e).foldl (·.insert ·) m
      | _ => m
  let step := fun (st : Std.HashMap String Bool × Nat) (s : Section x86_64) =>
    let (m, n) := st
    if !s.name.isCode then ((m, n), none) else
    let ((fall, n), rs) := (regionsOf syms s.items).foldl
      (init := ((m.getD s.name.name false, n), (#[] : Array (Nat × Region))))
      fun ((fall, n), rs) items =>
        let entry := match items with
          | .kraken (.label l) :: _ => if syms.contains l then some l else none
          | _ => none
        ((fallsOut referenced fall items, n + 1), rs.push (n, { items, entry, clean := !fall }))
    ((m.insert s.name.name fall, n), some rs.toList)
  (p.sections.foldl (init := (((∅ : Std.HashMap String Bool), 0), (#[] : Array _)))
    fun (st, out) s => let (st, r) := step st s; (st, out.push r)).2.toList

/-- How an instruction or data word refers to labels (see the section documentation). -/
inductive Use where
  /-- A direct `call` of the label. -/
  | call (l : Label)
  /-- A direct jump to the label. -/
  | jump (l : Label)
  /-- The label's address is formed. -/
  | addr (l : Label)
  /-- The distance between two labels. -/
  | diff (a b : Label)
  /-- A code address formed in a way the pass does not follow. -/
  | opaque
  deriving Repr, Inhabited

/-- A constant with `.` in it. -/
def hasDot : ConstExpr → Bool
  | .before_current_instruction | .after_current_instruction => true
  | .add a b | .sub a b => hasDot a || hasDot b
  | _ => false

/-- The uses of a constant whose value is an address or a number (`code`: the code labels). -/
def valueUses (code : Std.HashMap Label Nat) (e : ConstExpr) : List Use :=
  if !hasDot e && !(X86.constRefs e).any code.contains then [] else
  match e with
  | .label l | .sym _ l => [.addr l]
  | .sub (.label a) (.label b) => [.diff a b]
  | _ => [.opaque]

/-- A `call`. -/
def isCall : Instr → Bool
  | .regular _ _ (.call _ _) _ => true
  | _ => false

/-- The uses of an instruction. -/
def instrUses (code : Std.HashMap Label Nat) (i : Instr) : List Use :=
  (X86.branchLabels i).map .jump ++
  (X86.instrConsts i).flatMap fun (c, e) =>
    match c with
    | .branch =>
      match e with
      | .sub (.label l) .after_current_instruction
      | .sub (.sym .plt l) .after_current_instruction =>
        [if isCall i then .call l else .jump l]
      | _ => [.opaque]
    | .rip =>
      if (X86.constRefs e).isEmpty then [.opaque] else
      match e with
      | .sub t .after_current_instruction => valueUses code t
      | _ => [.opaque]
    | _ => valueUses code e

/-- The uses of a data word of `n` bytes, `since` bytes after the last label (`none`: not
known). A PC-relative word `l + a - .` whose addend is its distance from the last label `T` is
the jump-table entry `l - T`: it forms `l`'s address (with `T`'s). -/
def wordUses (code : Std.HashMap Label Nat) (since : Option Nat) (n : Nat) (e : ConstExpr) :
    List Use :=
  match X86.wordShape n e with
  | some (.constant _) => []
  | some (.pcRel l a) =>
    if code.contains l then [if a ≥ 0 && since == some a.toNat then .addr l else .opaque] else []
  | some (.abs l a) | some (.modified _ _ l a) =>
    if code.contains l then [if a == 0 then .addr l else .opaque] else []
  | some (.diff a b) => [.diff a b]
  | none => if hasDot e || (X86.constRefs e).any code.contains then [.opaque] else []

/-- The uses of an item, `since` bytes after the last label. -/
def itemUses (code : Std.HashMap Label Nat) (since : Option Nat) : Item x86_64 → List Use
  | .kraken (.instr i) => instrUses code i
  | .kraken (.word n e) => wordUses code since n e
  | _ => []

/-- The distance from the last label after an item (`none`: not known; instructions and
alignment in code have no fixed size). -/
def sinceAfter (since : Option Nat) : Item x86_64 → Option Nat
  | .kraken (.label _) => some 0
  | .kraken (.byteArray b) => since.map (· + b.size)
  | .kraken (.word n _) => since.map (· + n)
  | .zero n => since.map (· + n)
  | .loc .. | .cfi _ | .align 0 => since
  | .kraken (.instr _) | .align _ => none

/-- Bytes the pass cannot see as instructions. -/
def opaqueItem : Item x86_64 → Bool
  | .kraken (.byteArray b) => b.size != 0
  | .kraken (.word ..) => true
  | .zero n => n != 0
  | _ => false

/-- What the pass decides about a program's regions. -/
structure Analysis where
  /-- Every region, numbered. -/
  regions : Array Region
  /-- The region of every code label. -/
  regionOf : Std.HashMap Label Nat
  /-- The program is left unchanged. -/
  refuseAll : Bool
  /-- The regions left unchanged. -/
  refused : Array Bool
  /-- The regions whose `ret`s may ignore the status flags (before `Config.abiFlags`). -/
  abiRet : Array Bool
  /-- The callees at whose `call` the status flags are dead (before `Config.abiFlags`). -/
  abiCallee : Label → Bool

/-- **The analysis** (see the section documentation). -/
def analyse (p : Program x86_64) : Analysis :=
  let regions : Array Region := ((sectionRegions p).filterMap id).flatten.map (·.2) |>.toArray
  let regionOf : Std.HashMap Label Nat := regions.zipIdx.foldl (init := {}) fun m (r, n) =>
    r.items.foldl (init := m) fun m it => match it with
      | .kraken (.label l) => m.insert l n
      | _ => m
  -- Every item with its region (`none`: a data section); the distance from the last label is
  -- carried from one entry of a section to the next of the same name.
  let sited : List (List (Option Nat × Item x86_64) × String) :=
    (p.sections.zip (sectionRegions p)).map fun (s, rs) => (match rs with
      | none => s.items.map ((none, ·))
      | some rs => rs.flatMap fun (n, r) => r.items.map ((some n, ·)), s.name.name)
  let uses : Array (Option Nat × Use) := (sited.foldl
    (init := (((∅ : Std.HashMap String (Option Nat))), (#[] : Array (Option Nat × Use))))
    fun (m, acc) (its, name) =>
      let (since, acc) := its.foldl (init := (m.getD name none, acc)) fun (since, acc) (site, it) =>
        (sinceAfter since it, acc ++ ((itemUses regionOf since it).map ((site, ·))))
      (m.insert name since, acc)).2
  let refuseAll := regions.any (·.items.any opaqueItem) || uses.any fun (_, u) => match u with
    | .opaque => true
    | .diff a b => regionOf.contains a || regionOf.contains b
    | _ => false
  -- The regions whose bytes a label's address can name: its own, and when no byte follows it in
  -- its region (an alias before the next symbol's label), the next regions up to the first with
  -- bytes.
  let hasBytes := fun (it : Item x86_64) => match it with
    | .kraken (.label _) | .loc .. | .cfi _ => false
    | .kraken (.byteArray b) => b.size != 0
    | .kraken (.word n _) => n != 0
    | .zero n => n != 0
    | _ => true
  let bytesAfter : Std.HashSet Label := regions.foldl (init := {}) fun m r =>
    (r.items.foldr (init := (m, false)) fun it (m, later) =>
      match it with
      | .kraken (.label l) => (if later then m.insert l else m, later)
      | it => (m, later || hasBytes it)).1
  let rec markFrom (arr : Array Bool) (n : Nat) : Nat → Array Bool
    | 0 => arr
    | fuel + 1 =>
      if h : n < regions.size then
        let arr := arr.set! n true
        if regions[n].items.any hasBytes then arr else markFrom arr (n + 1) fuel
      else arr
  let mark := fun (arr : Array Bool) (l : Label) => match regionOf[l]? with
    | some n => if bytesAfter.contains l then arr.set! n true
      else markFrom (arr.set! n true) (n + 1) regions.size
    | none => arr
  let refused := uses.foldl (init := regions.map fun _ => false) fun arr (_, u) => match u with
    | .addr l => mark arr l
    | .diff a b => mark (mark arr a) b
    | _ => arr
  let entered := uses.foldl (init := regions.map fun _ => false) fun arr (site, u) =>
    match u with
    | .call l => match regionOf[l]? with
      | some n => if regions[n]!.entry == some l then arr else arr.set! n true
      | none => arr
    | .jump l => match regionOf[l]? with
      | some n => if site == some n then arr else arr.set! n true
      | none => arr
    | _ => arr
  let syms : Std.HashMap Label Symbol := p.symbols.foldl (init := {}) fun m s => m.insert s.name s
  let defined : Std.HashSet Label := p.sections.foldl (init := {}) fun m s =>
    s.items.foldl (init := m) fun m it => match it with
      | .kraken (.label l) => m.insert l
      | _ => m
  let globalFn := fun (l : Label) => match syms[l]? with
    | some s => s.binding != .local && s.type == .function
    | none => false
  let abiRet := regions.zipIdx.map fun (r, n) =>
    r.clean && !entered[n]! && (r.entry.map globalFn).getD false
  let abiCallee := fun (l : Label) => match syms[l]? with
    | some s => s.definition.isNone || (s.binding != .local && s.type == .function)
    | none => !defined.contains l
  { regions, regionOf, refuseAll, refused, abiRet, abiCallee }

/-- A chunk's configuration: the user's, with the ABI's dead flags at its `call`s and `ret`s. -/
def chunkConfig (an : Analysis) (cfg : Config) (abiRet : Bool) (items : List (Item x86_64)) :
    Config :=
  { cfg with
    abiRet := cfg.abiFlags && abiRet
    abiCallees := if !cfg.abiFlags then [] else
      (chunkProgram items).filterMap fun d => match d with
        | .instr i => (callTarget? i).filter an.abiCallee
        | _ => none }

/-- **The pass on a program**: every chunk of every code region the analysis does not refuse. -/
def optimiseProgram (cfg : Config) (p : Program x86_64) : Program x86_64 :=
  let an := analyse p
  if an.refuseAll then p else
  { p with sections := (p.sections.zip (sectionRegions p)).map fun (s, rs) =>
      match rs with
      | none => s
      | some rs =>
        let items := rs.flatMap fun (n, r) =>
          if an.refused[n]! then r.items
          else optimiseItems (chunkConfig an cfg an.abiRet[n]!) [] r.items
        { s with items } }

/-- The whole program is refused (see the section documentation). -/
def refusesAll (p : Program x86_64) : Bool := (analyse p).refuseAll

end LeanX86Asm.Peephole

namespace LeanX86Asm

/-- Whether, and how, the environment asks the test harnesses to run the peephole pass:
`LXA_PEEPHOLE=1` for the default configuration (`--peephole`), `LXA_PEEPHOLE=noabi` without
`Config.abiFlags` (for harnesses that check more than the System V ABI asks: that a function
keeps the status flags). The harnesses run the pass through `peephole`, as `--peephole` does. -/
def peepholeFromEnv : IO (Option Peephole.Config) := do
  match ← IO.getEnv "LXA_PEEPHOLE" with
  | some "1" => return some {}
  | some "noabi" => return some { abiFlags := false }
  | _ => return none

end LeanX86Asm
