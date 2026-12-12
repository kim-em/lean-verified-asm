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
* writes a distinct byte pattern to every slot, through the layout's offsets, and checks each
  slot's address is aligned;
* in a dynamic frame, marks `%rsp`, allocates a block with `Frame.dynAlloc` (sometimes over a
  page, so the probe loop runs), checks its alignment, writes its ends, and releases the mark;
* in some functions, contains a never-taken early epilogue (`epilogue (last := false)`), so the
  remember/restore CFI is exercised;
* if not a leaf, calls `frames_helper(id)`, which checks the call-site alignment and unwinds
  with `_Unwind_Backtrace`;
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

structure Case where
  cfg : FrameConfig
  /-- The slot used as the dynamic-area mark. -/
  markSlot : Option Nat
  dynSize : Nat
  early : Bool

def genCase : Rand Case := do
  let leaf ← chance 1 3
  let dynamic ← chance 1 6
  let nslots ← below 6
  let mut slots : List SlotSpec := []
  for _ in [0:nslots] do
    let size ← pick [1, 2, 3, 4, 7, 8, 12, 16, 24, 32, 40]
    let over ← if dynamic then pure false else chance 1 12
    let log2Align ← if over then pick [5, 6] else below 5
    let purpose : SlotPurpose ← if (← chance 1 8) then pure .outgoingArgs
      else pick [SlotPurpose.local, .spill, .regSaveArea]
    slots := slots ++ [({ size, log2Align, purpose } : SlotSpec)]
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
  let dynSize ← if (← chance 1 3) then pick [5000, 9000, 13000] else pick [1, 8, 17, 100, 333]
  return { cfg, markSlot, dynSize, early := ← chance 1 4 }

/-! ## Bodies -/

def imm (n : Int) : ConstExpr := .int64 (.ofInt n)

def pattern (id i j : Nat) : Nat := (id * 7 + i * 37 + j * 11) % 251 + 1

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

def writeSlots (c : Case) (id : Nat) : _root_.Program := Id.run do
  let mut p : _root_.Program := []
  for i in [0:c.cfg.slots.length] do
    if some i == c.markSlot then continue
    let s := slotAt c.cfg.slots i
    let (b, off) := slotBase c i
    for j in [0:s.size] do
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
    for j in [0:s.size] do
      p := p ++ ⸨prog| cmpb $❰imm (pattern id i j)❱, ❰imm (off + j)❱(%❰b❱) ⸩ ++ recordNe
  return p

def clobber (c : Case) : _root_.Program :=
  (c.cfg.pushes.zipIdx).flatMap fun (r, k) =>
    ⸨prog| movq $❰imm (0x5eed0000 + k)❱, %❰r.reg❱ ⸩

def callHelper (id : Nat) : _root_.Program := ⸨prog|
  movl $❰imm id❱, %edi
  call frames_helper
⸩

def dynPart (c : Case) (id : Nat) : Fragment :=
  match c.markSlot with
  | none => {prog := []}
  | some m =>
    let lbl := s!".Ldyn{id}"
    mark c.cfg m ++ { prog := ⸨prog| movq $❰imm c.dynSize❱, %r10 ⸩ } ++
      dynAlloc c.cfg .r10 .r11 lbl ++
      { prog := ⸨prog|
          testq $15, %r11
        ⸩ ++ recordNe ++ ⸨prog|
          movb $90, (%r11)
          movb $90, ❰imm (c.dynSize - 1)❱(%r11)
        ⸩ }

def releasePart (c : Case) : Fragment :=
  match c.markSlot with
  | none => {prog := []}
  | some m => release c.cfg m ++ { prog := ⸨prog|
      cmpq ❰imm (c.cfg.rbpOffset m)❱(%rbp), %rsp
    ⸩ ++ recordNe }

def earlyPart (c : Case) (id : Nat) : Fragment :=
  if c.early then
    let cont := s!".Lcont{id}"
    { prog := ⸨prog|
        cmpb $0, frames_zero(%rip)
        je ❰cont❱
      ⸩ } ++ epilogue c.cfg (last := false) ++ { prog := [.label cont] }
  else {prog := []}

def body (c : Case) (id : Nat) : Fragment :=
  { prog := clobber c ++ writeSlots c id } ++ dynPart c id ++ earlyPart c id ++
    { prog := (if c.cfg.leaf then [] else callHelper id) ++ checkSlots c id !c.cfg.leaf } ++
    releasePart c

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
  s!"early={c.early} dynSize={c.dynSize} -> fp={c.cfg.fp} realign={c.cfg.realign} " ++
  s!"useRedZone={c.cfg.useRedZone} pushes={repr c.cfg.pushes} frameSize={c.cfg.frameSize} " ++
  s!"offsets={repr ((List.range c.cfg.slots.length).map c.cfg.spOffset)}"

def emitFunction (c : Case) (id : Nat) : String :=
  let name := s!"gen_f{id}"
  let lines := (Frame.function c.cfg name (body c id)).map itemLine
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
    hdr := hdr ++ s!"  \{gen_f{i}, {if c.cfg.leaf then 1 else 0}},\n"
  hdr := hdr ++ "};\n"
  IO.FS.createDirAll out
  IO.FS.writeFile (out ++ "/frames.s") asm
  IO.FS.writeFile (out ++ "/frames_cases.h") hdr
  return 0

end FramesGen

public def main (args : List String) : IO UInt32 := FramesGen.main args
