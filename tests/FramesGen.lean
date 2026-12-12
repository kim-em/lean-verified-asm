/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

import LeanX86Asm.Frame.Code
import Kraken.X64.Parser

/-!
# Frames harness: generator

`frames-gen SEED COUNT OUTDIR` writes `OUTDIR/frames.s` (COUNT functions `gen_f0`, ... with
random `FrameConfig`s, built with `Frame.function`) and `OUTDIR/frames_cases.h` (the table the C
driver `tests/frames/driver.c` runs).

Each body:
* overwrites every callee-saved register the prologue saved;
* writes a distinct byte pattern to every slot (both ends of a big one), through the layout's
  offsets, and checks each slot's address is aligned;
* executes a `ud2` trap (the driver's `SIGILL` handler unwinds from it and skips it), then
  checks the slot patterns, so a signal frame over the red zone would be caught;
* in some functions, contains a never-taken early epilogue (`epilogue (last := false)`), so the
  remember/restore CFI is exercised;
* in a dynamic frame, saves `%rsp` in `frames_sp`, then runs one to three cycles: `Frame.mark`,
  `Frame.dynAlloc` (sometimes over a page, at alignments up to 4096), an alignment check, writes
  to the block's ends, a helper call (or a trap in a leaf), a check of the block's ends,
  `Frame.release`, and a check that `%rsp` equals `frames_sp` again;
* if not a leaf, calls `frames_helper(id, n, ...)` with `n` stack arguments written at `%rsp`
  (the helper checks them, the call-site alignment, and unwinds with `_Unwind_Backtrace`);
* checks the slot patterns again.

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

structure Case where
  cfg : FrameConfig
  /-- The slot used as the dynamic-area mark. -/
  markSlot : Option Nat
  /-- The mark/allocate/release cycles of a dynamic frame. -/
  cycles : List Cycle
  early : Bool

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
  if ← chance 1 10 then
    slots := slots ++ [({ size := ← pick [3000, 4090, 5000, 9000, 20000] } : SlotSpec)]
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
    redZone := ← chance 4 5 }
  let mut cycles : List Cycle := []
  if dynamic then
    for _ in [0:1 + (← below 3)] do
      let size ← if (← chance 1 3) then pick [5000, 9000, 13000] else pick [1, 8, 17, 100, 333]
      cycles := cycles ++ [{ size, log2Align := ← pick [0, 4, 5, 6, 12] }]
  return { cfg, markSlot, cycles, early := ← chance 1 4 }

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

/-- `frames_helper(id, nargs, 0, 0, 0, 0, s0, s1, s2, s3)`, with the first `nargs` stack
arguments written at `%rsp`. -/
def callHelper (c : Case) (id : Nat) : _root_.Program :=
  let n := nStackArgs c
  ((List.range n).flatMap fun i =>
    ⸨prog| movq $❰imm (argValue id i)❱, ❰imm (8 * i)❱(%rsp) ⸩) ++ ⸨prog|
    movl $❰imm id❱, %edi
    movl $❰imm n❱, %esi
    call frames_helper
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

/-- The pattern for a block's last byte (the first is 90). -/
def lastByte (cy : Cycle) : Nat := if cy.size = 1 then 90 else 91

/-- Mark/allocate/release cycles. Before the first, `%rsp` is saved in `frames_sp`; after each
release `%rsp` must equal it again (so a wrong mark, or a leak per cycle, is caught). Each
block's ends are written, and checked again after the helper call (whose stack arguments sit
just below the block) or the trap. -/
def dynPart (c : Case) (id : Nat) : Fragment :=
  match c.markSlot with
  | none => {prog := []}
  | some m =>
    let save : Fragment := { prog := ⸨prog| movq %rsp, frames_sp(%rip) ⸩ }
    (c.cycles.zipIdx).foldl (init := save) fun acc (cy, k) =>
      let lbl := s!".Ldyn{id}_{k}"
      let a := 2 ^ (max 4 cy.log2Align)
      acc ++ orFail (mark c.cfg m) ++ { prog := ⸨prog| movq $❰imm cy.size❱, %r10 ⸩ } ++
        orFail (dynAlloc c.cfg .r10 .r11 lbl cy.log2Align) ++
        { prog := ⸨prog|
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
        orFail (release c.cfg m) ++ { prog := ⸨prog|
          cmpq frames_sp(%rip), %rsp
        ⸩ ++ recordNe }

def earlyPart (c : Case) (id : Nat) : Fragment :=
  if c.early then
    let cont := s!".Lcont{id}"
    { prog := ⸨prog|
        cmpb $0, frames_zero(%rip)
        je ❰cont❱
      ⸩ } ++ epilogue c.cfg (last := false) ++ { prog := [.label cont] }
  else {prog := []}

/-- The helper calls and traps a case makes. -/
def calls (c : Case) : Nat :=
  if c.cfg.leaf then 0 else 1 + (if c.cfg.dynamic then c.cycles.length else 0)
def traps (c : Case) : Nat :=
  1 + (if c.cfg.leaf && c.cfg.dynamic then c.cycles.length else 0)

def body (c : Case) (id : Nat) : Fragment :=
  { prog := clobber c ++ writeSlots c id ++ trap ++ checkSlots c id false } ++
    earlyPart c id ++ dynPart c id ++
    { prog := (if c.cfg.leaf then [] else callHelper c id) ++ checkSlots c id !c.cfg.leaf }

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
  s!"early={c.early} cycles={repr (c.cycles.map fun cy => (cy.size, cy.log2Align))} -> fp={c.cfg.fp} realign={c.cfg.realign} " ++
  s!"useRedZone={c.cfg.useRedZone} pushes={repr c.cfg.pushes} frameSize={c.cfg.frameSize} " ++
  s!"offsets={repr ((List.range c.cfg.slots.length).map c.cfg.spOffset)}"

def emitFunction (c : Case) (id : Nat) : String :=
  let name := s!"gen_f{id}"
  let lines := (throwE (Frame.function c.cfg name (body c id))).map itemLine
  s!"# {(describe c).replace "\n" " "}\n\t.globl {name}\n\t.type {name}, @function\n\t.p2align 4\n" ++
    "\n".intercalate lines ++ s!"\n\t.size {name}, .-{name}\n"

def main (args : List String) : IO UInt32 := do
  let [seedS, countS, out] := args
    | IO.eprintln "usage: frames-gen SEED COUNT OUTDIR"; return 2
  let some seed := seedS.toNat? | IO.eprintln "bad seed"; return 2
  let some count := countS.toNat? | IO.eprintln "bad count"; return 2
  let cases := (List.range count).mapM (fun _ => genCase) |>.run' (UInt64.ofNat (2 * seed + 1))
  let mut asm := "\t.text\n"
  let mut hdr := "/* Generated by frames-gen. */\n"
  for (c, i) in cases.zipIdx do
    asm := asm ++ emitFunction c i ++ "\n"
    hdr := hdr ++ s!"extern void gen_f{i}(void);\n"
  asm := asm ++ "\t.section .note.GNU-stack,\"\",@progbits\n"
  hdr := hdr ++ s!"#define FRAMES_NCASES {count}\n"
  hdr := hdr ++ "static const struct frames_case frames_cases[] = {\n"
  for (c, i) in cases.zipIdx do
    hdr := hdr ++ s!"  \{gen_f{i}, {calls c}, {traps c}},\n"
  hdr := hdr ++ "};\n"
  IO.FS.createDirAll out
  IO.FS.writeFile (out ++ "/frames.s") asm
  IO.FS.writeFile (out ++ "/frames_cases.h") hdr
  return 0

end FramesGen

public def main (args : List String) : IO UInt32 := FramesGen.main args
