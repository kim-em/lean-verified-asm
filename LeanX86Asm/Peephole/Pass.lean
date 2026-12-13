/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import LeanX86Asm.Peephole.Planner
public import LeanX86Asm.Program.X86

/-!
# Peephole: the pass on a program

`optimiseProgram cfg p` runs the pass (`Peephole.optimise`) on every **chunk** of every code
region, unless the analysis refuses the program (see "Regions, references and refusals" below):
a maximal run of Kraken directives, `.loc` and `.cfi` items. `.align` items end chunks (their
bytes are not Kraken directives), and so do the ends of regions.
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

Every code section entry is cut at each label that defines a symbol into **regions**: a region is
a function (from its symbol's label to the next symbol's) or the code before the entry's first
symbol. Chunks never cross regions.

**Refusal is whole-program.** The only reference to a code label the pass follows is a direct
`jmp`, `jcc` or `call` to it (`l - .` as the branch's relative target, or `l@PLT - .`, with no
addend). The pass returns the program unchanged (`Analysis.refuseAll`) when anything else refers
to a code label anywhere in it: a data word of any shape (absolute, PC-relative, a difference, a
jump-table entry), `lea`, an immediate, a memory operand, `@GOTPCREL`, an addend or other
arithmetic, `.` outside a branch, a literal `%rip` displacement, a branch to a numeric offset; or
when code contains opaque bytes (`.byte`/`.ascii` data, a data word or `.zero`). So a program
with a jump table, or whose code addresses are taken, is not optimised at all. Regions remain
only for the status flags below.

The program is refused as well where a computed address may be in code and the analysis can
tell cheaply: an absolute memory operand with no label (`movzbl 0x401000, %eax`; not a
`%fs:`/`%gs:`-relative one with a number or `@tpoff` displacement, `segRelative` and
`tlsOffset`, a heuristic; any other symbol under a modifier, `%gs:x@dtpoff` say, refuses it,
`hasSym`), and an address
with an offset from a data label, or from `.` in a data word, that may leave the label's section
fragment (`.quad .Lslot-256`, `$arr+k`, `arr+k(%rip)`; `Value.of` and `placed`, which bound each
label's offset in its fragment and the fragment's size), a distance whose two ends are not both
in one data section (`.quad .Ldata - .` in `.rodata` with `.Ldata` in `.data`: the linker may
move `.rodata` with the code's size and not `.data`), or an address expression of another shape.

**Preconditions.** The correctness claim assumes, and the pass does not check, that

* the program never reads its own code bytes, and never observes any address as a number
  except the difference of two addresses in the same data section: code addresses (a return
  address read from the stack and compared, subtracted or returned, say), distances between
  sections (two `lea`s of `.rodata` and `.data` subtracted: the linker may move `.rodata` with
  the code's size) and absolute values are excluded, symbolic or computed at run time; a code
  address may only be passed back, opaque, to a branch or call;
* every `ret` returns to the instruction after the `call` that pushed its return address (the
  shadow-stack discipline);
* every code address that comes from outside the program is the address of a label of the
  program (the pass rewrites only instructions, so every label stays; a linker-defined
  `entry = g+3` names the middle of `g`'s code, which a deletion may move);
* any alignment the program relies on for data is declared with `.align` in its section (and so
  by the section's alignment): an aligned access such as `movaps .Lvec(%rip)` to undeclared
  alignment may hold only by the accident of the code's size;
* other linked objects enter this program's code only through ABI edges (a `call` of a global
  function, a return to one of its `call`s), not by falling through into its first section or
  jumping into a function from code whose caller reads the flags afterwards: the analysis sees
  only this program's sections, and the theorems take `Config.abiRet` as given; and
* every call target `abiCallee` accepts (a global or weak function, helpers of this program
  included, or a name defined elsewhere) follows the ABI's flag convention: it does not read the
  status flags on entry, and its callers elsewhere do not observe the flags it returns, even
  when forwarded (the calls in this program the analysis checks, `refineAbiRet`). The theorems
  take `Config.abiCallees` as given.

None can be decided statically in general (a function may read the bytes at, or the value
of, its saved return address, or compute an address at run time), so the refusals here are only
the cases that are cheap to tell, a best effort. Kraken's model makes the same split: instructions are fetched
from the program by address (`directivesAtAddress`), loads and stores use the data memory
`dmem`, and nothing ties `dmem` at a code address to the code's encoding; `simulation` relates
memories by `AgreeD`, which lets them differ (so the stacks may hold different return
addresses), and stops at every instruction that reads memory, so it says nothing about the bytes
at code addresses or about addresses read as numbers. Labels are symbolic in each layout, but
only the direct `jmp`/`jcc` within the chunk that `classify` recognises are followed; every
other branch and every `call` is a stop, and `simulation` relates the states before it. It
requires equal registers, so it cannot relate states whose pointer values differ (a code pointer
in `%rdi`, for `call *%rdi`, to code the pass moved); that such a pointer, used only as a branch
or call target and naming a label, reaches the corresponding code is argued informally, not
proved.

**The status flags at calls and returns** (`Config.abiFlags`): they are dead at a `call` of a
global function or of a symbol defined elsewhere (`abiCallee`), and at a `ret` of a region that
is a global function (its entry label is a global or weak symbol of type `function`) which only
its entry is called by and which nothing else enters: no label in it is the target of a `call`
other than its entry, none is the target of a jump from outside it, and nothing before it in its
section can fall into it (`Region.clean`: the code before it ends with a `jmp`, `ret`, `ud2` or
`hlt`, followed by nothing but labels nothing refers to and that are not global or weak symbols,
alignment, `.loc` and `.cfi`; at the start of a section, nothing before it at all if any code
section of the program can fall through its end, since the linker may place one code section
right after another). If the program contains an indirect `jmp` or `call` anywhere (a `jmp`
through a name's GOT slot, or a direct `jmp` to a name that does not bind locally, included:
not a code label here, weak, or preemptible under the code model (`bindsLocallyIn`), since the
linker may bind the name to any function of the program; and a `call` of such a name that is
not an `abiCallee`, a weak `.notype` `h`, whose caller may read the flags after the return; not
a `call` of one that is, an ABI call of whatever it binds to), no region's `ret` ignores the flags: the
indirect branch may enter any region, from code that did not call it under the ABI. Likewise if a `ret` may return to a pushed value (`pushedRet`:
`pushq %rdi; ret`); other ways of forging a return address are excluded by the second
precondition. The single rule: a region's `ret` ignores the flags only if every edge that can
reach it from outside the program's locally bound control flow is an ABI call whose caller
does not observe the returned flags, even when forwarded. The analysis checks the entry label
only for the calls it resolves by name (`regionOf`; a resolved `call` of another label marks
the region `entered`): an unresolved ABI call, of a name that does not bind locally, may be
bound under another name to an interior label, which the analysis does not see; it relies on
that call not observing the returned flags (checked for the program's own calls, which clear
every region otherwise, and precondition 6 for callers elsewhere). For the program's own calls
the analysis checks the returned flags with the planner's liveness (`refineAbiRet`, a fixed
point, so a `call g; ret` in a private helper clears `g`), with an ABI callee after a `call` of
which flags are live treated as forwarding them (`dropForwarding`). A `ret` to a pushed value is
detected only as a defensive check of the second precondition.
Every other `call` and `ret` keeps every flag live.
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
the same name, as GNU `as` concatenates them. The linker may place code sections next to each
other in any order (`.text`, then `.text.*`), so if any code section can fall through its end,
the first region of every code section is one execution may fall into (`crossFall`). -/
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
  -- Some code section can fall through its end (read from a start execution may fall into,
  -- with its same-named entries concatenated).
  let crossFall := (p.sections.foldl (init := (∅ : Std.HashMap String Bool)) fun m s =>
    if s.name.isCode then m.insert s.name.name (fallsOut referenced (m.getD s.name.name true) s.items)
    else m).fold (fun b _ f => b || f) false
  let step := fun (st : Std.HashMap String Bool × Nat) (s : Section x86_64) =>
    let (m, n) := st
    if !s.name.isCode then ((m, n), none) else
    let ((fall, n), rs) := (regionsOf syms s.items).foldl
      (init := ((m.getD s.name.name crossFall, n), (#[] : Array (Nat × Region))))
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

/-- A `call` or `jmp` through a name's GOT slot (`*l@GOTPCREL(%rip)`, `gotSlot?`): the name, and
whether it is a call. -/
def gotBranch? : Instr → Option (Label × Bool)
  | .regular aw _ (.call t _) _ => (gotSlot? aw t).map (·, true)
  | .regular aw _ (.jmp t _) _ => (gotSlot? aw t).map (·, false)
  | _ => none

/-- The uses of an instruction. A branch through a name's GOT slot is a branch to that name. -/
def instrUses (code : Std.HashMap Label Nat) (i : Instr) : List Use :=
  match gotBranch? i with
  | some (l, c) => [if c then .call l else .jump l]
  | none =>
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

/-- The uses of a data word: every code label it names forms that label's address (whatever
its shape: absolute, PC-relative, a difference, under a modifier). -/
def wordUses (code : Std.HashMap Label Nat) (e : ConstExpr) : List Use :=
  ((X86.constRefs e).filter code.contains).map .addr

/-- The uses of an item. -/
def itemUses (code : Std.HashMap Label Nat) : Item x86_64 → List Use
  | .kraken (.instr i) => instrUses code i
  | .kraken (.word _ e) => wordUses code e
  | _ => []

/-! ### Addresses with an offset -/

/-- A term of a constant: a label, a symbol under a modifier, or `.` (the item's address). -/
inductive Atom where
  | label (l : Label)
  | sym (e : ConstExpr)
  | dot
  deriving BEq, Inhabited

/-- A constant as a sum of atoms with coefficients, and a number (`size`: the item's size, for
`after_current_instruction`, which is `.` plus that). -/
def linear (size : Int) : ConstExpr → List (Atom × Int) × Int
  | .label l => ([(.label l, 1)], 0)
  | e@(.sym ..) => ([(.sym e, 1)], 0)
  | .int64 i => ([], i.toInt)
  | .before_current_instruction => ([(.dot, 1)], 0)
  | .after_current_instruction => ([(.dot, 1)], size)
  | .add a b =>
    let (x, i) := linear size a
    let (y, j) := linear size b
    (x ++ y, i + j)
  | .sub a b =>
    let (x, i) := linear size a
    let (y, j) := linear size b
    (x ++ y.map fun (t, c) => (t, -c), i - j)

/-- The terms with their coefficients added up, without those that cancel. -/
def mergeTerms (ts : List (Atom × Int)) : List (Atom × Int) :=
  (ts.foldl (init := ([] : List (Atom × Int))) fun acc (a, c) =>
    if acc.any (·.1 == a) then acc.map fun (b, d) => if b == a then (b, d + c) else (b, d)
    else acc ++ [(a, c)]).filter (·.2 != 0)

/-- What a constant's value is (`Value.of`). -/
inductive Value where
  /-- A number. -/
  | number
  /-- The address of `a` plus `k`. -/
  | addr (a : Atom) (k : Int)
  /-- The distance from `b` to `a`, plus `k` (a difference, a PC-relative word). -/
  | diff (a b : Atom) (k : Int)
  /-- Anything else. -/
  | other

/-- What a constant's value is (see `Value`). -/
def Value.of (size : Int) (e : ConstExpr) : Value :=
  let (ts, k) := linear size e
  match mergeTerms ts with
  | [] => .number
  | [(a, c)] => if c == 1 then .addr a k else .other
  | [(a, c), (b, d)] =>
    if c == 1 && d == -1 then .diff a b k
    else if c == -1 && d == 1 then .diff b a k else .other
  | _ => .other

/-- The least and greatest size of an item (an instruction outside code: 1 to 15 bytes; an
`.align`: 0 to `2 ^ log2 - 1`, since a fragment's start need not be aligned). -/
def itemRange : Item x86_64 → Int × Int
  | .kraken (.byteArray b) => (b.size, b.size)
  | .kraken (.word n _) => (n, n)
  | .kraken (.instr _) => (1, 15)
  | .kraken (.label _) | .loc .. | .cfi _ => (0, 0)
  | .zero n => (n, n)
  | .align k => (0, 2 ^ k - 1)

/-- A section fragment's items with the least and greatest offset of each, and the least size
of the fragment. -/
def placed (items : List (Item x86_64)) : List (Item x86_64 × Int × Int) × Int :=
  let (out, lo, _) := items.foldl (init := (([] : List (Item x86_64 × Int × Int)), (0 : Int), (0 : Int)))
    fun (out, lo, hi) it =>
      let (a, b) := itemRange it
      ((it, lo, hi) :: out, lo + a, hi + b)
  (out.reverse, lo)

/-- An indirect `jmp` or `call`. A `call` through a name's GOT slot is not: it is an ABI call of
whatever the name binds to, which returns to the caller. A `jmp` through one is: the linker
may bind the name to any function of the program (an alias `h = g`, or a preemptible name), so
it may enter a region from a caller that did not call it. (A GOT slot is only used for
preemptible or undefined names, `CodeModel.call`, so no GOT `jmp` has a known target.) -/
def isIndirect (i : Instr) : Bool :=
  match i with
  | .regular _ _ (.jmp (.rel _) _) _ | .regular _ _ (.call (.rel _) _) _ => false
  | .regular _ _ (.call ..) _ => (gotBranch? i).isNone
  | .regular _ _ (.jmp ..) _ => true
  | _ => false

/-- A `ret` reached, in a straight-line reading of a code section's items, with more `push`es
than `pop`s since the last `ret`, `jmp` or `leave`: it may return to a pushed value rather than
to a `call`'s return address (`pushq %rdi; ret`). -/
def pushedRet (items : List (Item x86_64)) : Bool :=
  (items.foldl (init := ((0 : Int), false)) fun (n, bad) it => match it with
    | .kraken (.instr (.regular _ _ op _)) => match op with
      | .push _ => (n + 1, bad)
      | .pop _ => (n - 1, bad)
      | .leave | .jmp .. => (0, bad)
      | .ret => (0, bad || n > 0)
      | _ => (n, bad)
    | _ => (n, bad)).2

/-- An instruction whose memory operand is `%fs:`/`%gs:`-relative (an x86 instruction has at
most one explicit memory operand, and the AT&T printer writes its segment override so). -/
def segRelative (i : Instr) : Bool :=
  let t := Kraken.X64.ATT.instr i
  (t.splitOn "%fs:").length > 1 || (t.splitOn "%gs:").length > 1

/-- A displacement the pass takes for an offset from a thread's segment base: numbers and
`@tpoff` symbols (the thread-pointer offsets of local-exec TLS) only, no plain label and no `.`.
Under a `%fs:`/`%gs:` segment that is the stack protector's `%fs:40` or local-exec
`%fs:x@tpoff`. This is a heuristic resting on the documented contract, not a guarantee: the
address is the segment base plus the displacement, so it is outside the image only if the base
is a nonzero thread pointer, not in the image (with a zero `%gs` base, `%gs:0x401000` addresses
`0x401000`); a program that reads code that way breaks the first precondition. A plain label
(`%gs:.Lanchor-256`) is treated as an image address and bounds-checked. (`@gottpoff` and the
dynamic models' modifiers name GOT slots or module offsets, not thread-pointer offsets; an
absolute operand with one, `%gs:x@dtpoff`, which `check` accepts, refuses the program, as does
any symbol under a modifier in the fallback, `hasSym`.) -/
def tlsOffset : ConstExpr → Bool
  | .int64 _ => true
  | .sym .tpoff _ => true
  | .add a b | .sub a b => tlsOffset a && tlsOffset b
  | _ => false

/-- A constant with a symbol under a modifier. -/
def hasSym : ConstExpr → Bool
  | .sym .. => true
  | .add a b | .sub a b => hasSym a || hasSym b
  | _ => false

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
  /-- The regions whose `ret`s may ignore the status flags (before `Config.abiFlags`). -/
  abiRet : Array Bool
  /-- The callees at whose `call` the status flags are dead (before `Config.abiFlags`). -/
  abiCallee : Label → Bool
  /-- The names that bind to their label here (`bindsLocally`). -/
  bindsLocally : Label → Bool

/-- **Whether a name binds to its label in this program**: it is a code label here, and nothing
can replace or preempt its definition at link or load time: a label that is not a symbol, or a
symbol that is not weak and not preemptible under the code model `cm`
(`Symbol.preemptible`: local, hidden, protected or internal, or default visibility in an
executable). Every name the analysis resolves to a region goes through this: any other name is
unresolved (a branch to it may reach any function of the program). -/
def bindsLocallyIn (cm : CodeModel) (syms : Std.HashMap Label Symbol)
    (regionOf : Std.HashMap Label Nat) (l : Label) : Bool :=
  regionOf.contains l && match syms[l]? with
    | none => true
    | some s => s.binding != .weak && !s.preemptible cm

/-- A direct `jmp`/`jcc` to a plain label (not `@PLT`), the form `classify` resolves to the
chunk's own label. -/
def plainBranch? : Instr → Option Label
  | .regular _ _ (.jcc _ l) _ => some l
  | .regular _ _ (.jmp (.rel (.sub (.label l) .after_current_instruction)) _) _ => some l
  | _ => none

/-- The analysis before the flags at in-program call sites (`analyse`). -/
def analyseRegions (p : Program x86_64) (cm : CodeModel := .pic) : Analysis :=
  let regions : Array Region := ((sectionRegions p).filterMap id).flatten.map (·.2) |>.toArray
  let regionOf : Std.HashMap Label Nat := regions.zipIdx.foldl (init := {}) fun m (r, n) =>
    r.items.foldl (init := m) fun m it => match it with
      | .kraken (.label l) => m.insert l n
      | _ => m
  let syms : Std.HashMap Label Symbol := p.symbols.foldl (init := {}) fun m s => m.insert s.name s
  let bindsLocally := bindsLocallyIn cm syms regionOf
  -- Every item's uses, with its region (`none`: a data section).
  let uses : Array (Option Nat × Use) := ((p.sections.zip (sectionRegions p)).flatMap fun (s, rs) =>
    match rs with
    | none => s.items.flatMap fun it => (itemUses regionOf it).map ((none, ·))
    | some rs => rs.flatMap fun (n, r) =>
      r.items.flatMap fun it => (itemUses regionOf it).map ((some n, ·))).toArray
  -- The only references to code labels the pass follows are direct branches and calls.
  let refuseAll := regions.any (·.items.any opaqueItem) || uses.any fun (_, u) => match u with
    | .opaque => true
    | .addr l => regionOf.contains l
    | .diff a b => regionOf.contains a || regionOf.contains b
    | .call _ | .jump _ => false
  -- Addresses with an offset from a data label (or `.` in a data word) must stay inside the
  -- label's section fragment, and an absolute memory operand must name a label: otherwise the
  -- address may be in code. A distance must be between two places in the same data section
  -- (the code's size may move one data section against another). `dataAt`: a data label's
  -- least and greatest offset in its fragment, the fragment's least size, and its section.
  let frags := (p.sections.zip (sectionRegions p)).filterMap fun (s, rs) =>
    if rs.isNone then some (s.name.name, placed s.items) else none
  let dataAt : Std.HashMap Label (Int × Int × Int × String) := frags.foldl (init := {})
    fun m (sec, its, n) => its.foldl (init := m) fun m (it, lo, hi) => match it with
      | .kraken (.label l) => m.insert l (lo, hi, n, sec)
      | _ => m
  let inside := fun (k : Int) ((lo, hi, n, _) : Int × Int × Int × String) =>
    0 ≤ lo + k && hi + k < n
  let stays := fun (here : Option (Int × Int × Int × String)) (size : Int) (number : Bool)
      (e : ConstExpr) =>
    let place := fun (a : Atom) => match a with
      | .dot => here
      | .label l => dataAt[l]?
      | .sym _ => none
    match Value.of size e with
    | .other => false
    | .number => number
    | .addr a k => k == 0 || match a with
      | .label l => (dataAt[l]?.map (inside k)).getD true
      | a => (place a).any (inside k)
    | .diff a b k => match place a, place b with
      | some pa, some pb => pa.2.2.2 == pb.2.2.2 && (k == 0 || inside k pa)
      | _, _ => false
  let wordsStay := frags.all fun (sec, its, n) => its.all fun (it, lo, hi) => match it with
    | .kraken (.word w e) => stays (some (lo, hi, n, sec)) w true e
    | _ => true
  let instrsStay := p.sections.all fun s => s.items.all fun it => match it with
    | .kraken (.instr i) => (X86.instrConsts i).all fun (c, e) => match c with
      | .branch | .disp => true
      | .absMem => (segRelative i && tlsOffset e) || (!hasSym e && stays none 0 false e)
      | .rip => match e with
        | .sub t .after_current_instruction => stays none 0 true t
        | _ => true
      | _ => stays none 0 true e
    | _ => true
  let refuseAll := refuseAll || !wordsStay || !instrsStay
  let defined : Std.HashSet Label := p.sections.foldl (init := {}) fun m s =>
    s.items.foldl (init := m) fun m it => match it with
      | .kraken (.label l) => m.insert l
      | _ => m
  let abiCallee := fun (l : Label) => match syms[l]? with
    | some s => s.definition.isNone || (s.binding != .local && s.type == .function)
    | none => !defined.contains l
  -- The invariant behind `abiRet`: a region's `ret` may ignore the flags only if every edge that
  -- may reach it from outside the program's locally bound control flow is an ABI call. An
  -- indirect `jmp` or `call` may enter any region, from a caller that is not an ABI call. So may
  -- a `ret` to a pushed value (see `pushedRet`), a direct or GOT jump to a name that does not
  -- bind locally (`jmp h@PLT`: the linker may bind `h` to one of the program's functions, an
  -- alias `h = g`), and a call of such a name that is not an ABI call (`abiCallee`: a weak
  -- `.notype` `h` bound to `g`, whose caller may read the flags after the return). A call of a
  -- name that does not bind locally but is an `abiCallee` is an ABI call of whatever it binds to.
  let indirect := regions.any (fun r => r.items.any fun it => match it with
    | .kraken (.instr i) => isIndirect i
    | _ => false) ||
    (p.sections.zip (sectionRegions p)).any (fun (s, rs) => rs.isSome && pushedRet s.items) ||
    uses.any fun (_, u) => match u with
      | .jump l => !bindsLocally l
      | .call l => !bindsLocally l && !abiCallee l
      | _ => false
  let entered := uses.foldl (init := regions.map fun _ => false) fun arr (site, u) =>
    match u with
    | .call l => match regionOf[l]? with
      | some n => if regions[n]!.entry == some l then arr else arr.set! n true
      | none => arr
    | .jump l => match regionOf[l]? with
      | some n => if site == some n then arr else arr.set! n true
      | none => arr
    | _ => arr
  let globalFn := fun (l : Label) => match syms[l]? with
    | some s => s.binding != .local && s.type == .function
    | none => false
  let abiRet := regions.zipIdx.map fun (r, n) =>
    !indirect && r.clean && !entered[n]! && (r.entry.map globalFn).getD false
  { regions, regionOf, refuseAll, abiRet, abiCallee, bindsLocally }

/-- The targets of a chunk's `call`s (direct or through the GOT, `callTarget?`) after which some
status flag is live, by the planner's own liveness under `cfg` (`liveness`): a `call` followed
by a `ret` that observes the flags, or by a flag read, forwards or reads the callee's returned
flags. The liveness is the planner's (`Planner.plan` passes the same `liveRounds`). -/
def liveAfterCalls (cfg : Config) (items : List (Item x86_64)) : List Label :=
  let ds := chunkProgram items
  let a := ds.toArray
  let mem := (labelSet ds).contains
  let kinds := a.map (classify mem)
  let index := labelIndex a
  let live := liveness cfg a kinds (fun l => index.getD l a.size) (liveRounds a.size)
  a.toList.zipIdx.filterMap fun (d, k) => match d with
    | .instr i => match callTarget? i with
      | some l => if liveAt live a.size (k + 1) != Flags.none then some l else none
      | none => none
    | _ => none

/-- The ABI callees of `cfg` with a `call` in the chunk after which some flag is live are
dropped, until none is (`fuel`: one more than the callees; each round drops at least one).
Those flags may be the callee's returned flags, and the callee may have forwarded them from
before the `call` (`h: ret`, or a function the linker binds the name to), so the `call` of a
dropped callee observes every flag (`stopLive`): what is live after it is live before it. -/
def dropForwarding (items : List (Item x86_64)) : Nat → Config → Config
  | 0, cfg => { cfg with abiCallees := [] }
  | fuel + 1, cfg =>
    let live := liveAfterCalls cfg items
    if cfg.abiCallees.any live.contains then
      dropForwarding items fuel { cfg with abiCallees := cfg.abiCallees.filter (!live.contains ·) }
    else cfg

/-- A chunk's configuration: the user's, with the ABI's dead flags at its `call`s and `ret`s:
the `abiCallee` targets of its `call`s, but not those after a `call` of which a flag is live
(`dropForwarding`). Refinement (`refineAbiRet`) and optimisation use this one configuration. -/
def chunkConfig (an : Analysis) (cfg : Config) (abiRet : Bool) (items : List (Item x86_64)) :
    Config :=
  let base := { cfg with
    abiRet := cfg.abiFlags && abiRet
    abiCallees := if !cfg.abiFlags then [] else
      (chunkProgram items).filterMap fun d => match d with
        | .instr i => (callTarget? i).filter an.abiCallee
        | _ => none }
  dropForwarding items (base.abiCallees.length + 1) base

/-- The chunks of a code region's items, cut as `optimiseItems` cuts them (`acc`: the current
chunk, reversed). -/
def chunksOf (acc : List (Item x86_64)) : List (Item x86_64) → List (List (Item x86_64))
  | [] => [acc.reverse]
  | it :: rest =>
    match it with
    | .zero _ | .align _ => acc.reverse :: chunksOf [] rest
    | _ => chunksOf (it :: acc) rest

/-- One round of `refineAbiRet`: a region whose entry some `call` of the program reaches with
flags live after the return loses `abiRet`; every region does when the callee's name does not
bind locally (it may be bound to any of them). -/
def refineStep (an : Analysis) (regs : List (Nat × Region)) (abiRet : Array Bool) : Array Bool :=
  let targets := regs.flatMap fun (n, r) =>
    (chunksOf [] r.items).flatMap fun c => liveAfterCalls (chunkConfig an {} abiRet[n]! c) c
  -- One live `call` of a name that does not bind locally clears every region: stop there.
  if targets.any (!an.bindsLocally ·) then abiRet.map fun _ => false else
  targets.foldl (init := abiRet) fun acc l =>
    match an.regionOf[l]? with
    | some m => acc.set! m false
    | none => acc

/-- **The flags at in-program call sites**: `abiRet` only for regions every `call` of which in
the program has the status flags dead at the return point, by the pass's own liveness under the
current `abiRet` (so a `call` followed by the `ret` of a region without `abiRet` counts as
live). Clearing `abiRet` only makes more flags live, so this iterates to the greatest fixed
point below the analysis's `abiRet`, at most once per region (with no `abiRet` left if the
fuel runs out). -/
def refineAbiRet (an : Analysis) (regs : List (Nat × Region)) : Nat → Array Bool → Array Bool
  | 0, abiRet => abiRet.map fun _ => false
  | fuel + 1, abiRet =>
    let next := refineStep an regs abiRet
    if next == abiRet then abiRet else refineAbiRet an regs fuel next

/-- **The analysis** (see the section documentation), for the code model `cm` (`.pic`, the
default, assumes every default-visibility definition may be preempted). -/
def analyse (p : Program x86_64) (cm : CodeModel := .pic) : Analysis :=
  let an := analyseRegions p cm
  let regs := ((sectionRegions p).filterMap id).flatten
  { an with abiRet := refineAbiRet an regs (an.regions.size + 1) an.abiRet }

/-- **The pass on a program** for the code model `cm`: every chunk of every code region, unless
the analysis refuses the program. A region with a plain `jmp`/`jcc` to a name that does not bind
locally is left as it is: `classify` would take the branch to the region's own label, which the
linker may replace. -/
def optimiseProgram (cfg : Config) (p : Program x86_64) (cm : CodeModel := .pic) :
    Program x86_64 :=
  let an := analyse p cm
  if an.refuseAll then p else
  { p with sections := (p.sections.zip (sectionRegions p)).map fun (s, rs) =>
      match rs with
      | none => s
      | some rs =>
        let items := rs.flatMap fun (n, r) =>
          if r.items.any (fun it => match it with
              | .kraken (.instr i) => (plainBranch? i).any (!an.bindsLocally ·)
              | _ => false) then r.items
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
