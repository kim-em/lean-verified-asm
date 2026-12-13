/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Frame.Code
import LeanX86Asm.Program.Hardening
import Kraken.X64.Parser
import LeanX86Asm.Interface

/-!
# Frames harness: generator

`frames-gen SEED COUNT OUTDIR` writes `OUTDIR/frames.s` (COUNT functions `gen_f0`, ... with
random `FrameConfig`s, built with `Frame.function`) and `OUTDIR/frames_cases.h` (the table the C
driver `tests/frames/driver.c` runs).

Each body:
* records the deepest stack address it uses in `frames_low` (at entry, the red-zone frame
  included, and after each dynamic allocation), for the driver's probe checks;
* overwrites every callee-saved register the prologue saved;
* writes a distinct byte pattern to every slot (both ends of a big one), through the layout's
  offsets, and checks each slot's address is aligned;
* in some functions, contains a never-taken early epilogue (`epilogue (last := false)`), so the
  remember/restore CFI is exercised;
* in a dynamic frame, saves `%rsp` in `frames_sp`, then runs one to three cycles: `Frame.mark`,
  `Frame.dynAlloc` (sometimes over a page, at alignments up to 4096), an alignment check, writes
  to the block's ends, a helper call (or a trap in a leaf), a check of the block's ends,
  `Frame.release`, and a check that `%rsp` equals `frames_sp` again;
* executes a `ud2` trap (the driver's `SIGILL` handler unwinds from it and skips it), then
  checks the slot patterns, so a signal frame over the red zone would be caught;
* if not a leaf, calls `frames_helper{n}(id, ...)`, which takes exactly the `n` stack arguments
  written at `%rsp` (it checks them, the call-site alignment, and unwinds with
  `_Unwind_Backtrace`);
* checks the slot patterns again.

After the random cases come directed ones (`directedCases`): quiet dynamic leaf frames of about
a page, whose allocations are where a skipped probe shows. Then `gen_ovf0` and `gen_ovf1` ask
`Frame.dynAlloc` for sizes that would wrap `%rsp` (all ones, and `%rsp - 8` with a 32-byte
offset); they must trap before `%rsp` moves.

A quarter of the random frames are protected (`FrameConfig.stackProtector`: the canary is
stored in the prologue and checked by every epilogue, the early ones included, so a body that
wrote outside its slots would abort in `__stack_chk_fail`), half start with `endbr64`
(`FnOptions.endbr`), and a third of the dynamic allocations take a constant size
(`DynSize.imm`). The generator itself checks every function with the hardening checks: each
must be shadow-stack compatible (`Hardening.shstkIssues` empty) except those with a
`Frame.release` after a call (a call forgets every mark, since the callee may write the
caller's outgoing arguments, so the release restores an unknown depth: those must be refused),
and
`Hardening.protectorIssues` must be empty exactly for the protected ones; it exits with status 1
otherwise.

Failures are recorded by `orb`-ing into the C byte `frames_bad`. Printing uses Kraken's
`toATT` plus `.cfi_*` lines (the program printer is separate work).
-/

open Kraken.X64.Parser
open LeanX86Asm LeanX86Asm.Frame

namespace FramesGen

/-! ## Random numbers (xorshift64) -/

abbrev Rand := StateM UInt64

def next : Rand UInt64 := do
  let mut x ← get
  x := x ^^^ (x <<< 13)
  x := x ^^^ (x >>> 7)
  x := x ^^^ (x <<< 17)
  set x
  return x

/-- Uniform-ish in `[0, n)`. -/
def below (n : Nat) : Rand Nat := do
  if n == 0 then return 0
  return (← next).toNat % n

def chance (num den : Nat) : Rand Bool := do return (← below den) < num

def pick {α : Type} [Inhabited α] (xs : List α) : Rand α := do
  return xs[← below xs.length]!

def shuffle {α : Type} [Inhabited α] (xs : List α) : Rand (List α) := do
  let mut arr := xs.toArray
  for i in [0:arr.size] do
    let j := i + (← below (arr.size - i))
    let a := arr[i]!
    arr := (arr.set! i arr[j]!).set! j a
  return arr.toList

/-! ## Random frame descriptions -/

structure Cycle where
  size : Nat
  log2Align : Nat
  /-- Pass the size as a constant (`DynSize.imm`) rather than in `%r10`. -/
  imm : Bool := false

structure Case where
  cfg : FrameConfig
  /-- The slot used as the dynamic-area mark. -/
  markSlot : Option Nat
  /-- The mark/allocate/release cycles of a dynamic frame. -/
  cycles : List Cycle
  early : Bool
  /-- Write and check no slots (directed probe cases). -/
  quiet : Bool := false
  /-- Keep two blocks live (the first two cycles' sizes) across the call or trap, and return
  without releasing them. -/
  live : Bool := false
  /-- Start with `endbr64`. -/
  endbr : Bool := false

def genCase : Rand Case := do
  let leaf ← chance 1 3
  let dynamic ← chance 1 6
  let nslots ← below 6
  let mut slots : List SlotSpec := []
  for _ in [0:nslots] do
    let size ← pick [1, 2, 3, 4, 7, 8, 12, 16, 24, 32, 40]
    let over ← if dynamic then pure false else chance 1 12
    let log2Align ← if over then pick [5, 6, 8, 12] else below 5
    let purpose : SlotPurpose ← if (← chance 1 8) then pure .outgoingArgs
      else pick [SlotPurpose.local, .spill, .regSaveArea]
    slots := slots ++ [({ size, log2Align, purpose } : SlotSpec)]
  -- Stack arguments for the helper.
  if !leaf && (← chance 1 2) then
    slots := slots ++ [({ size := ← pick [8, 16, 24, 32], purpose := .outgoingArgs } : SlotSpec)]
  -- Frames of more than a page, so the prologue probes.
  if ← chance 1 (if dynamic then 3 else 10) then
    -- Sometimes page-aligned too (unless dynamic), so the realignment gap is large.
    let log2Align ← if dynamic then pure 3 else pick [3, 3, 10, 11, 12]
    slots := slots ++ [({ size := ← pick [3000, 4090, 5000, 9000, 20000], log2Align } : SlotSpec)]
  let markSlot := if dynamic then some slots.length else none
  if dynamic then slots := slots ++ [({ size := 8, log2Align := 3, purpose := .spill } : SlotSpec)]
  let mut saved : List CalleeSaved := []
  for r in CalleeSaved.all do
    if ← chance 1 2 then saved := saved ++ [r]
  saved ← shuffle saved
  if (← chance 1 10) && !saved.isEmpty then saved := saved ++ [saved.head!]
  let cfg : FrameConfig := {
    slots, saved, leaf, dynamic
    framePointer := ← chance 1 3
    redZone := ← chance 4 5
    stackProtector := ← chance 1 4 }
  let mut cycles : List Cycle := []
  if dynamic then
    for _ in [0:1 + (← below 3)] do
      let size ← if (← chance 1 2) then pick [5000, 9000, 13000] else pick [1, 8, 17, 100, 333]
      cycles := cycles ++ [{ size, log2Align := ← pick [0, 4, 5, 6, 12], imm := ← chance 1 3 }]
  let live ← if dynamic then chance 1 3 else pure false
  if live && cycles.length < 2 then
    cycles := cycles ++ [{ size := ← pick [1, 24, 4100, 9000], log2Align := ← pick [0, 4, 6] }]
  return { cfg, markSlot, cycles, early := ← chance 1 4, live, endbr := ← chance 1 2 }

/-! ## Bodies -/

def imm (n : Int) : ConstExpr := .int64 (.ofInt n)

def pattern (id i j : Nat) : Nat := (id * 7 + i * 37 + j * 11) % 251 + 1

/-- The value of stack argument `i` of the helper call in case `id`. -/
def argValue (id i : Nat) : Nat := 0x5a000000 + id * 16 + i

/-- `orb %al, frames_bad(%rip)` after a `setne %al`. -/
def recordNe : _root_.Program := ⸨prog|
  setne %al
  orb %al, frames_bad(%rip)
⸩

/-- Where slot `i` is addressed from: `%rbp` in dynamic frames (except outgoing arguments),
`%rsp` otherwise. -/
def slotBase (c : Case) (i : Nat) : Reg64 × Int :=
  if c.cfg.dynamic && (slotAt c.cfg.slots i).purpose != .outgoingArgs then
    (.rbp, c.cfg.rbpOffset i)
  else (.rsp, c.cfg.spOffset i)

/-- The bytes of a slot that are written and checked: all of a small slot, the ends of a big
one. -/
def slotBytes (s : SlotSpec) : List Nat :=
  if s.size ≤ 64 then List.range s.size
  else List.range 8 ++ (List.range 8).map (s.size - 8 + ·)

def writeSlots (c : Case) (id : Nat) : _root_.Program := Id.run do
  let mut p : _root_.Program := []
  if c.quiet then return p
  for i in [0:c.cfg.slots.length] do
    if some i == c.markSlot then continue
    let s := slotAt c.cfg.slots i
    let (b, off) := slotBase c i
    for j in slotBytes s do
      p := p ++ ⸨prog| movb $❰imm (pattern id i j)❱, ❰imm (off + j)❱(%❰b❱) ⸩
    p := p ++ ⸨prog|
      leaq ❰imm off❱(%❰b❱), %rax
      testq $❰imm (s.align - 1)❱, %rax
    ⸩ ++ recordNe
  return p

def checkSlots (c : Case) (id : Nat) (afterCall : Bool) : _root_.Program := Id.run do
  let mut p : _root_.Program := []
  if c.quiet then return p
  for i in [0:c.cfg.slots.length] do
    if some i == c.markSlot then continue
    let s := slotAt c.cfg.slots i
    -- A callee may overwrite its stack arguments, and a dynamic allocation moves them.
    if (afterCall || c.cfg.dynamic) && s.purpose == .outgoingArgs then continue
    let (b, off) := slotBase c i
    for j in slotBytes s do
      p := p ++ ⸨prog| cmpb $❰imm (pattern id i j)❱, ❰imm (off + j)❱(%❰b❱) ⸩ ++ recordNe
  return p

def clobber (c : Case) : _root_.Program :=
  (c.cfg.pushes.zipIdx).flatMap fun (r, k) =>
    ⸨prog| movq $❰imm (0x5eed0000 + k)❱, %❰r.reg❱ ⸩

/-- The number of stack arguments passed to the helper: as many 8-byte words as the first
outgoing-argument slot (at `%rsp`) holds, up to 4. -/
def nStackArgs (c : Case) : Nat :=
  match (List.range c.cfg.slots.length).find? (fun i =>
      (slotAt c.cfg.slots i).purpose == .outgoingArgs) with
  | some i => min 4 ((slotAt c.cfg.slots i).size / 8)
  | none => 0

/-- `frames_helper{n}(id, 0, 0, 0, 0, 0, s0, ..., s{n-1})`: the helper with exactly `n` stack
parameters, with the `n` stack
arguments written at `%rsp`. -/
def callHelper (c : Case) (id : Nat) : _root_.Program :=
  let n := nStackArgs c
  ((List.range n).flatMap fun i =>
    ⸨prog| movq $❰imm (argValue id i)❱, ❰imm (8 * i)❱(%rsp) ⸩) ++ ⸨prog|
    movl $❰imm id❱, %edi
    call ❰RelRegOrMem.rel (.sub (.label s!"frames_helper{n}") .after_current_instruction)❱
  ⸩

/-- A trap: the driver's `SIGILL` handler unwinds from it and resumes after it (so leaves,
including red-zone frames, are unwound at run time). It is preceded by a scratch instruction,
so it is never a function's first instruction: with the trap first, libgcc's unwinder found
the previous function's FDE for the trapping frame (an address-minus-one lookup at a function's
entry is outside the function), which is an artefact of the trap, not of the CFI. -/
def trap : _root_.Program := ⸨prog|
  xorl %eax, %eax
  ud2
⸩

def throwE {α : Type} [Inhabited α] (e : Except String α) : α :=
  match e with
  | .ok a => a
  | .error _ => panic! "frames-gen: a Frame operation rejected its arguments"

instance : Inhabited Fragment := ⟨{ prog := [] }⟩

def orFail (e : Except String Fragment) : Fragment := throwE e

def checked (cfg : FrameConfig) : CheckedFrameConfig := throwE cfg.checked

/-- Record `%rsp - below` in `frames_low` if it is lower than the value there: the deepest
stack address the function itself uses (the driver checks every page above it was touched). -/
def recordLow (lbl : String) (below : Nat) : _root_.Program := ⸨prog|
  leaq ❰imm (-(below : Int))❱(%rsp), %rax
  cmpq frames_low(%rip), %rax
  jae ❰lbl❱
  movq %rax, frames_low(%rip)
❰lbl❱:
⸩

/-- A dynamic allocation of the cycle's size, as a constant or in `%r10`; the block's address in
`%r11`. -/
def allocOf (c : Case) (cy : Cycle) (lbl : String) : Fragment :=
  if cy.imm then orFail (dynAlloc (checked c.cfg) (.imm cy.size) .r11 lbl cy.log2Align)
  else { prog := ⸨prog| movq $❰imm cy.size❱, %r10 ⸩ } ++
    orFail (dynAlloc (checked c.cfg) (.reg .r10) .r11 lbl cy.log2Align)

/-- The pattern for a block's last byte (the first is 90). -/
def lastByte (cy : Cycle) : Nat := if cy.size = 1 then 90 else 91

/-- Two live blocks: allocate two (the first two cycles' sizes and alignments), write both
blocks' ends and check the second lies wholly below the first, make the call (or trap), check
both blocks again, and leave them allocated: the epilogue must free them. -/
def livePart (c : Case) (id : Nat) : Fragment :=
  match c.cycles with
  | cy1 :: cy2 :: _ =>
    let alloc (cy : Cycle) (k : Nat) (glob : String) : Fragment :=
      let a := 2 ^ (max 4 cy.log2Align)
      allocOf c cy s!".Ldyn{id}_{k}" ++
        { prog := recordLow s!".Llow{id}_{k}" 0 ++ ⸨prog|
            testq $❰imm (a - 1)❱, %r11
          ⸩ ++ recordNe ++ ⸨prog|
            movb $90, (%r11)
            movb $❰imm (lastByte cy)❱, ❰imm (cy.size - 1)❱(%r11)
            movq %r11, ❰glob❱(%rip)
          ⸩ }
    let check (cy : Cycle) (glob : String) : _root_.Program := ⸨prog|
        movq ❰glob❱(%rip), %r11
        cmpb $90, (%r11)
      ⸩ ++ recordNe ++ ⸨prog|
        cmpb $❰imm (lastByte cy)❱, ❰imm (cy.size - 1)❱(%r11)
      ⸩ ++ recordNe
    alloc cy1 0 "frames_blk" ++ alloc cy2 1 "frames_blk2" ++
      { prog := ⸨prog|
          movq frames_blk2(%rip), %r11
          addq $❰imm cy2.size❱, %r11
          cmpq frames_blk(%rip), %r11
          seta %al
          orb %al, frames_bad(%rip)
        ⸩ ++ check cy1 "frames_blk" ++ check cy2 "frames_blk2" ++
        (if c.cfg.leaf then trap else callHelper c id) ++
        check cy1 "frames_blk" ++ check cy2 "frames_blk2" }
  | _ => {prog := []}

/-- Mark/allocate/release cycles. Before the first, `%rsp` is saved in `frames_sp`; after each
release `%rsp` must equal it again (so a wrong mark, or a leak per cycle, is caught). Each
block's ends are written, and checked again after the helper call (whose stack arguments sit
just below the block) or the trap. A `live` case runs `livePart` instead. -/
def dynPart (c : Case) (id : Nat) : Fragment :=
  if c.live then livePart c id else
  match c.markSlot with
  | none => {prog := []}
  | some m =>
    let save : Fragment := { prog := ⸨prog| movq %rsp, frames_sp(%rip) ⸩ }
    (c.cycles.zipIdx).foldl (init := save) fun acc (cy, k) =>
      let lbl := s!".Ldyn{id}_{k}"
      let a := 2 ^ (max 4 cy.log2Align)
      acc ++ orFail (mark (checked c.cfg) m) ++ allocOf c cy lbl ++
        { prog := recordLow s!".Llow{id}_{k}" 0 ++ ⸨prog|
            testq $❰imm (a - 1)❱, %r11
          ⸩ ++ recordNe ++ ⸨prog|
            movb $90, (%r11)
            movb $❰imm (lastByte cy)❱, ❰imm (cy.size - 1)❱(%r11)
            movq %r11, frames_blk(%rip)
          ⸩ ++ (if c.cfg.leaf then trap else callHelper c id) ++ ⸨prog|
            movq frames_blk(%rip), %r11
            cmpb $90, (%r11)
          ⸩ ++ recordNe ++ ⸨prog|
            cmpb $❰imm (lastByte cy)❱, ❰imm (cy.size - 1)❱(%r11)
          ⸩ ++ recordNe } ++
        orFail (release (checked c.cfg) m) ++ { prog := ⸨prog|
          cmpq frames_sp(%rip), %rsp
        ⸩ ++ recordNe }

def earlyPart (c : Case) (id : Nat) : Fragment :=
  if c.early then
    let cont := s!".Lcont{id}"
    { prog := ⸨prog|
        cmpb $0, frames_zero(%rip)
        je ❰cont❱
      ⸩ } ++ (if c.cfg.stackProtector then
        protectedEpilogue (checked c.cfg) (FnOptions.fail {} s!"gen_f{id}") (last := false)
      else epilogue (checked c.cfg) (last := false)) ++ { prog := [.label cont] }
  else {prog := []}

/-- The helper calls and traps a case makes. -/
def dynEvents (c : Case) : Nat :=
  if !c.cfg.dynamic then 0 else if c.live then 1 else c.cycles.length
def calls (c : Case) : Nat :=
  if c.cfg.leaf then 0 else 1 + dynEvents c
def traps (c : Case) : Nat :=
  1 + (if c.cfg.leaf then dynEvents c else 0)

def body (c : Case) (id : Nat) : Fragment :=
  -- The first trap and call come after the dynamic cycles, so nothing below `%rsp` is touched
  -- before the first `dynAlloc` (whose own probes the fresh-stack check then sees alone).
  { prog := recordLow s!".Llow{id}" (if c.cfg.useRedZone then c.cfg.frameSize else 0) ++
      clobber c ++ writeSlots c id } ++
    earlyPart c id ++ dynPart c id ++
    { prog := trap ++ checkSlots c id false ++
        (if c.cfg.leaf then [] else callHelper c id) ++ checkSlots c id !c.cfg.leaf }

/-! ## Printing -/

def cfiLine : CfiDirective → String
  | .startproc => ".cfi_startproc"
  | .endproc => ".cfi_endproc"
  | .defCfa r o => s!".cfi_def_cfa {r}, {o}"
  | .defCfaRegister r => s!".cfi_def_cfa_register {r}"
  | .defCfaOffset o => s!".cfi_def_cfa_offset {o}"
  | .offset r o => s!".cfi_offset {r}, {o}"
  | .restore r => s!".cfi_restore {r}"
  | .rememberState => ".cfi_remember_state"
  | .restoreState => ".cfi_restore_state"

def itemLine : Item x86_64 → String
  | .kraken d => match d with
    | .label l => s!"{l}:"
    | d => "\t" ++ Kraken.X64.toATT [d]
  | .cfi c => "\t" ++ cfiLine c
  | Item.zero n => s!"\t.zero {n}"
  | Item.align k => s!"\t.p2align {k}"
  | Item.loc f l c => s!"\t.loc {f} {l} {c}"

def describe (c : Case) : String :=
  s!"slots={repr c.cfg.slots} saved={repr c.cfg.saved} leaf={c.cfg.leaf} " ++
  s!"fp={c.cfg.framePointer} dynamic={c.cfg.dynamic} redZone={c.cfg.redZone} " ++
  s!"early={c.early} live={c.live} sp={c.cfg.stackProtector} endbr={c.endbr} " ++
  s!"cycles={repr (c.cycles.map fun cy => (cy.size, cy.log2Align, cy.imm))} -> fp={c.cfg.fp} realign={c.cfg.realign} " ++
  s!"useRedZone={c.cfg.useRedZone} pushes={repr c.cfg.pushes} frameSize={c.cfg.frameSize} " ++
  s!"offsets={repr ((List.range c.cfg.slots.length).map c.cfg.spOffset)}"

/-- The items contain a release (`movq m(%rbp), %rsp`) after a call: the shadow-stack check must
refuse them (a call forgets every mark). -/
def releaseAfterCall (items : List (Item x86_64)) : Bool :=
  let isCall : Item x86_64 → Bool
    | .kraken (.instr (.regular _ _ (.call ..) _)) => true
    | _ => false
  let isRelease : Item x86_64 → Bool
    | .kraken (.instr (.regular _ .W64 (.mov (.reg (.low .rsp _)) (.regOrMem (.mem a))) _)) =>
      a.base == some (.reg .rbp)
    | _ => false
  match items.findIdx? isCall with
  | some k => (items.drop k).any isRelease
  | none => false

/-- The hardening checks' complaints about one function's items (see the module
documentation); `sp` says whether it is protected, `shstk` whether the shadow-stack check must
accept it (otherwise it must refuse it). -/
def hardeningIssues (name : String) (items : List (Item x86_64)) (sp : Bool) (shstk : Bool := true) :
    List String :=
  let p : Program x86_64 := {
    sections := [{ name := .text, items }]
    symbols := [{ name, type := .function, definition := some (.atLabel (.bytes 0)) }] }
  let sh := (Hardening.shstkIssues p).map fun (pos, w) => s!"{name}: shstk: {repr pos}: {w}"
  let sh := if shstk then sh
    else if sh.isEmpty then [s!"{name}: the shadow-stack check accepts a release after a call"]
    else []
  let prot := Hardening.protectorIssues p
  sh ++ (if sp then prot.map fun (pos, w) => s!"{name}: protector: {repr pos}: {w}"
    else if prot.isEmpty then [s!"{name}: an unprotected function passes the protector check"]
    else [])

/-- The items of `gen_f{id}`. -/
def functionItems (c : Case) (id : Nat) : List (Item x86_64) :=
  throwE (Frame.functionWith c.cfg s!"gen_f{id}" (body c id) { endbr := c.endbr })

/-- The text of `gen_f{id}` with the given items (the function's, or the peephole pass's output
for them under `LXA_PEEPHOLE`), and the hardening checks' complaints about the function's. -/
def emitFunction (c : Case) (id : Nat) (out : List (Item x86_64) := functionItems c id) :
    String × List String :=
  let name := s!"gen_f{id}"
  let items := functionItems c id
  let lines := out.map itemLine
  (s!"# {(describe c).replace "\n" " "}\n\t.globl {name}\n\t.type {name}, @function\n\t.p2align 4\n" ++
    "\n".intercalate lines ++ s!"\n\t.size {name}, .-{name}\n",
   hardeningIssues name items c.cfg.stackProtector (shstk := !releaseAfterCall items))

/-- `gen_ovf{k}`: a dynamic frame whose allocation request is oversized, so `dynAlloc` must
trap before moving `%rsp` (the driver checks `%rsp` at the trap equals `frames_sp`).
`gen_ovf0` asks for `2^64 - 1` bytes (`%rsp - size` wraps); `gen_ovf1` for `%rsp - 8` bytes, so
subtracting the 32-byte outgoing area wraps. -/
def ovfItems (k : Nat) : List (Item x86_64) :=
  let slots : List SlotSpec := [{ size := 8 }, { size := 32, purpose := SlotPurpose.outgoingArgs }]
  let saved : List CalleeSaved := [CalleeSaved.rbx]
  let cfg : FrameConfig := { dynamic := true, saved, slots }
  let size : _root_.Program := if k = 0 then ⸨prog| movq $-1, %r10 ⸩ else ⸨prog|
      movq %rsp, %r10
      subq $8, %r10
    ⸩
  let body := { prog := ⸨prog| movq %rsp, frames_sp(%rip) ⸩ ++ size } ++
    orFail (dynAlloc (checked cfg) (.reg .r10) .r11 s!".Lovf{k}")
  throwE (Frame.function cfg s!"gen_ovf{k}" body)

/-- The text of `gen_ovf{k}` with the given items (see `emitFunction`). -/
def ovfFunction (k : Nat) (out : List (Item x86_64) := ovfItems k) : String × List String :=
  let name := s!"gen_ovf{k}"
  let items := ovfItems k
  let lines := out.map itemLine
  (s!"\t.globl {name}\n\t.type {name}, @function\n\t.p2align 4\n" ++
    "\n".intercalate lines ++ s!"\n\t.size {name}, .-{name}\n", hardeningIssues name items false)

/-- Directed cases for the probes: dynamic frames of more than a page with nothing below the
slot area base touched before the first `dynAlloc`, so only the probes (the prologue's, then
`dynAlloc`'s first one at the current `%rsp`) keep the stack pages contiguous. -/
def directedCases : List Case :=
  -- Two live blocks across a call with stack arguments, and across a trap in a leaf.
  let liveCy1 : Cycle := { size := 5000, log2Align := 6 }
  let liveCy2 : Cycle := { size := 100, log2Align := 4 }
  let liveSlots : List SlotSpec := [{ size := 8 }, { size := 16, purpose := .outgoingArgs }]
  let live1 : FrameConfig := { dynamic := true, saved := [CalleeSaved.rbx], slots := liveSlots }
  let live2 : FrameConfig := { dynamic := true, leaf := true, slots := [{ size := 8 }] }
  let lives : List Case := [
    { cfg := live1, markSlot := some 0, cycles := [liveCy1, liveCy2], early := false,
      live := true },
    { cfg := live2, markSlot := some 0, cycles := [liveCy2, liveCy1], early := false,
      live := true }]
  lives ++ (List.range 16).map fun k =>
    -- Frames just under and just over a page, the mark slot on either side of the big slot.
    let big : SlotSpec := { size := 2900 + 617 * (k / 2) }
    let mk : SlotSpec := { size := 8, purpose := .spill }
    let slots := if k % 2 = 0 then [big, mk] else [mk, big]
    let cfg : FrameConfig := { dynamic := true, leaf := true, slots }
    let cy : Cycle := { size := 1000 + 1700 * (k / 2), log2Align := 4 }
    { cfg, markSlot := some (if k % 2 = 0 then 1 else 0), cycles := [cy], early := false,
      quiet := true }

def main (args : List String) : IO UInt32 := do
  let [seedS, countS, out] := args
    | IO.eprintln "usage: frames-gen SEED COUNT OUTDIR"; return 2
  let some seed := seedS.toNat? | IO.eprintln "bad seed"; return 2
  let some count := countS.toNat? | IO.eprintln "bad count"; return 2
  let random : List Case := (List.range count).mapM (fun _ => genCase) |>.run' (UInt64.ofNat (2 * seed + 1))
  let cases := random ++ directedCases
  let mut asm := "\t.text\n"
  let mut hdr := "/* Generated by frames-gen. */\n"
  let mut issues : List String := []
  for (c, i) in cases.zipIdx do
    let (text, is) := emitFunction c i (← peepholeItems {} s!"gen_f{i}" (functionItems c i))
    asm := asm ++ text ++ "\n"
    issues := issues ++ is
    hdr := hdr ++ s!"extern void gen_f{i}(void);\n"
  for k in [0, 1] do
    let (text, is) := ovfFunction k (← peepholeItems {} s!"gen_ovf{k}" (ovfItems k))
    asm := asm ++ text ++ "\n"
    issues := issues ++ is
  hdr := hdr ++ "extern void gen_ovf0(void);\nextern void gen_ovf1(void);\n"
  asm := asm ++ "\t.section .note.GNU-stack,\"\",@progbits\n"
  hdr := hdr ++ s!"#define FRAMES_NCASES {cases.length}\n"
  hdr := hdr ++ "static const struct frames_case frames_cases[] = {\n"
  for (c, i) in cases.zipIdx do
    hdr := hdr ++ s!"  \{gen_f{i}, {calls c}, {traps c}},\n"
  hdr := hdr ++ "};\n"
  IO.FS.createDirAll out
  IO.FS.writeFile (out ++ "/frames.s") asm
  IO.FS.writeFile (out ++ "/frames_cases.h") hdr
  for i in issues do IO.eprintln s!"frames-gen: hardening check: {i}"
  return if issues.isEmpty then 0 else 1

end FramesGen

def main (args : List String) : IO UInt32 := FramesGen.main args
