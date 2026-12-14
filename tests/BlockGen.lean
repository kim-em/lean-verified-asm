/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Block.Spec
import ElfOut
import VerifiedAsm.Program.Check
import VerifiedAsm.Program.Print
import X86Asm.Interface

/-!
# Blocks harness: generator

`blocks-gen MODE SEED OUTDIR` writes `OUTDIR/blocks{k}.s` (functions `blk0`, `blk1`, ... each
one `Block.copy` or `Block.set` fragment followed by `ret`) and `OUTDIR/blocks_cases.h` (the
table the C driver `tests/blocks/driver.c` runs).

`MODE` is `full` (every size 0 to 512 at every alignment 1 to 16, one copy and one set each) or
`quick` (a sample of sizes and alignments). The other parameters of each case are random (from
`SEED`): the form (the default threshold, always rep, never rep), whether misaligned accesses
are allowed, the base registers (biased towards `%rsi`, `%rdi`, `%rcx`, `%rax`, which the rep
forms use), the displacements (zero, small, large, near the ends of the 32-bit range), the
scratch register, the fill (immediate or register), and where the operands lie in the driver's
arena (apart, or adjacent in either order). Each case is built with the checked constructor; a
rejected draw is drawn again. After the generated cases come directed ones for every permitted
register aliasing (`directed`), and the sets whose fill register is the destination base
(`fillIsBase`: fill 0 or `0xff`, destination in the driver's low arena).

Every function is a `X86Asm.Program` (from `Fragment.items`), checked with `Program.check` and
printed with `Program.print`; a chunk of functions makes one file.

Registers are numbered in the driver's order: `%rax %rbx %rcx %rdx %rsi %rdi %rbp %r8`–`%r15`.
-/

open X86Asm VerifiedAsm X86Asm.Block

namespace BlockGen

/-! ## Random numbers (xorshift64) -/

abbrev Rand := StateM UInt64

def next : Rand UInt64 := do
  let mut x ← get
  x := x ^^^ (x <<< 13)
  x := x ^^^ (x >>> 7)
  x := x ^^^ (x <<< 17)
  set x
  return x

def below (n : Nat) : Rand Nat := do
  if n == 0 then return 0
  return (← next).toNat % n

def chance (num den : Nat) : Rand Bool := do return (← below den) < num

def pick {α : Type} [Inhabited α] (xs : List α) : Rand α := do
  return xs[← below xs.length]!

/-! ## Cases -/

/-- The registers the driver sets, in its order (all but `%rsp`). -/
def regs : List Reg64 :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

def regIdx (r : Reg64) : Nat := (regs.idxOf? r).getD 99

inductive Op where
  | copy (a : CopyArgs)
  | set (a : SetArgs)

instance : Inhabited Op := ⟨.set { n := 0, dst := ⟨.rdi, 0⟩, fill := .imm 0 }⟩

structure Case where
  op : Op
  /-- Offsets of the source and destination in the driver's arena (multiples of the
  alignment). -/
  srcOff : Nat
  dstOff : Nat
  fill : UInt8
  /-- The destination is in the driver's low arena at the fixed address `lowArena`, so a base
  register holding 0 can address it with a displacement (the case of a fill register that is
  also the destination base, with a zero fill). -/
  low : Bool := false
  deriving Inhabited

def Case.n : Case → Nat
  | { op := .copy a, .. } => a.n
  | { op := .set a, .. } => a.n

def Case.align : Case → Nat
  | { op := .copy a, .. } => a.align
  | { op := .set a, .. } => a.align

instance : Inhabited Reg64 := ⟨.rax⟩

def anyReg : Rand Reg64 := do
  if ← chance 1 2 then pick [.rsi, .rdi, .rcx, .rax] else pick regs

def disp (n : Nat) : Rand Int := do
  match ← below 6 with
  | 0 | 1 => return 0
  | 2 => return (← below 129 : Nat) - 64
  | 3 => return (← below (1 <<< 21) : Nat) - (1 <<< 20)
  | 4 => return -2 ^ 31 + (← below 16 : Nat)
  | _ => return 2 ^ 31 - 1 - n - (← below 16 : Nat)

def roundUp (n a : Nat) : Nat := (n + a - 1) / a * a

/-- Source and destination offsets in the arena (4096 bytes): apart (source in the first
half, destination in the second), or adjacent with the destination after or before the
source. Both are multiples of `a`, in `[64, 64 + 64 + a)` for the first one. -/
def offsets (n a : Nat) : Rand (Nat × Nat) := do
  let first := roundUp 64 a + a * (← below (64 / a + 1))
  match ← below 4 with
  | 0 => return (first, first + roundUp n a)
  | 1 => return (first + roundUp n a, first)
  | _ => return (first, roundUp 2048 a + a * (← below (64 / a + 1)))

def threshold : Rand Nat := pick [128, 128, 0, 100000]

/-- A random copy of `n` bytes at alignment `a`, redrawn until `Block.copy` accepts it. -/
def genCopy (n a : Nat) : (fuel : Nat) → Rand Case
  | 0 => panic! "blocks-gen: no accepted copy drawn"
  | fuel + 1 => do
  let sb ← anyReg
  let db ← if ← chance 1 6 then pure sb else anyReg
  let sd ← disp n
  let (srcOff, dstOff) ← offsets n a
  -- With one base register, the displacements differ by the distance between the operands.
  let dd ← if sb = db then pure (sd + dstOff - srcOff) else disp n
  let args : CopyArgs := {
    n, align := a, src := ⟨sb, sd⟩, dst := ⟨db, dd⟩, scratch := ← anyReg
    repThreshold := ← threshold, misaligned := ← chance 1 2 }
  if args.ok then return { op := .copy args, srcOff, dstOff, fill := 0 } else genCopy n a fuel

/-- A random set, redrawn until `Block.set` accepts it (and the fill register is not the base
register, whose value is the address). -/
def genSet (n a : Nat) : (fuel : Nat) → Rand Case
  | 0 => panic! "blocks-gen: no accepted set drawn"
  | fuel + 1 => do
  let db ← anyReg
  let (_, dstOff) ← offsets n a
  let fill : Fill ← if ← chance 1 2 then pure (.imm 0) else pure (.reg (← anyReg))
  let b : UInt8 := .ofNat (← below 256)
  let fill := match fill with | .imm _ => .imm b | f => f
  let args : SetArgs := {
    n, align := a, dst := ⟨db, ← disp n⟩, fill, scratch := ← anyReg
    repThreshold := ← threshold, misaligned := ← chance 1 2 }
  let fillOk := match fill with | .reg r => r != db | .imm _ => true
  if args.ok && fillOk then return { op := .set args, srcOff := 0, dstOff, fill := b }
  else genSet n a fuel

/-- The permitted register aliasing, each at a few sizes and both forms. -/
def directed : List Case := Id.run do
  let mut cs : List Case := []
  for n in [0, 1, 7, 24, 129, 300] do
    for t in [0, 100000] do
      let copies : List (Addr × Addr × Reg64) :=
        [(⟨.rsi, 0⟩, ⟨.rdi, 0⟩, .rcx),       -- rep form without leas
         (⟨.rdi, 8⟩, ⟨.rsi, 0⟩, .rsi),       -- swapped
         (⟨.rsi, 0⟩, ⟨.rsi, 2048⟩, .rdi),    -- one base register, no source lea
         (⟨.rbx, -16⟩, ⟨.rbx, 2032⟩, .rsi),  -- one base register
         (⟨.rcx, 0⟩, ⟨.rax, 0⟩, .rdi),       -- the count register as the source
         (⟨.rdi, 0⟩, ⟨.rcx, 0⟩, .r11)]
      for (src, dst, scratch) in copies do
        let a : CopyArgs := { n, src, dst, scratch, repThreshold := t }
        if a.ok then cs := cs ++ [{ op := .copy a, srcOff := 64, dstOff := 2112, fill := 0x5a }]
      let sets : List (Addr × Fill × Reg64) :=
        [(⟨.rdi, 0⟩, .reg .rsi, .rax),       -- rep form without the lea
         (⟨.rdi, 0⟩, .reg .rax, .rax),       -- the fill already in %rax
         (⟨.rdi, 0⟩, .reg .rcx, .rax),       -- the fill in the count register
         (⟨.rax, 0⟩, .reg .rsi, .rax),       -- the destination base overwritten by the fill
         (⟨.rcx, 4⟩, .reg .rdx, .rax),       -- the destination base is the count register
         (⟨.rdi, 0⟩, .imm 0xc3, .rsi),
         (⟨.rsi, 0⟩, .imm 0x00, .rcx),
         (⟨.rdx, 0⟩, .imm 0xff, .rax)]
      for (dst, fill, scratch) in sets do
        let a : SetArgs := { n, dst, fill, scratch, repThreshold := t }
        let fillOk := match fill with | .reg r => r != dst.base | .imm _ => true
        if a.ok && fillOk then
          let b : UInt8 := match fill with | .imm b => b | .reg _ => 0xa7
          cs := cs ++ [{ op := .set a, srcOff := 0, dstOff := 2112, fill := b }]
  return cs

/-- The fixed address of the driver's low arena (`LOW_ARENA` in `driver.c`). -/
def lowArena : Int := 0x10000000

/-- The fill-is-base inputs: for each size, threshold and register, the zero-fill and the
`0xff`-fill arguments, and whether the checked constructor accepts each. -/
def fillIsBaseInputs : List (SetArgs × Bool × SetArgs × Bool) := Id.run do
  let mut out := []
  for n in [0, 1, 7, 24, 129, 300] do
    for t in [0, 100000] do
      for r in [Reg64.rax, .rcx, .rsi, .rdx, .rbx, .r11, .rdi] do
        let mk (bias : Int) : SetArgs :=
          { n, dst := ⟨r, lowArena + 2112 + bias⟩, fill := .reg r, scratch := .r9
            repThreshold := t }
        out := out ++ [(mk 0, (mk 0).ok, mk 1, (mk 1).ok)]
  return out

/-- A fill register that is also the destination's base register: the register holds the
replicated fill byte and is the address base, so the destination is that value plus the
displacement, in the driver's low arena. With fill 0 the register is 0 and the displacement the
absolute address; with fill `0xff` it is all ones (`-1`) and the displacement one more, so the
destination is the same and the fill bytes are nonzero (a block that addressed correctly but
stored the wrong value would fail). Both forms, a few sizes and registers: threshold 0 is the
rep form, which the checker rejects for `%rdi` (the destination setup `lea …, %rdi` would
overwrite the fill), and threshold 100000 the unrolled form, accepted for every register. -/
def fillIsBase : List Case :=
  fillIsBaseInputs.flatMap fun (a0, ok0, a1, ok1) =>
    (if ok0 then [{ op := .set a0, srcOff := 0, dstOff := 2112, fill := 0, low := true }]
      else []) ++
    (if ok1 then [{ op := .set a1, srcOff := 0, dstOff := 2112, fill := 0xff, low := true }]
      else [])

/-- Whether a directive is a `stos` with the REP prefix (the rep set's store). -/
def isRepStos : _root_.Directive → Bool
  | .instr (.regular _ _ (.stos true) _) => true
  | _ => false

/-- Whether a directive is a `stos` without the REP prefix (never emitted). -/
def isBareStos : _root_.Directive → Bool
  | .instr (.regular _ _ (.stos false) _) => true
  | _ => false

/-- `Block.set a` gives the expected verdict `acc` (accepted or rejected) and, when it accepts,
the expected form, in the fragment it returns (the one the harness emits, `Case.fragment`): a
`rep stos` exactly when `rep` and `n > 0` (`n = 0` stores nothing), and never a bare `stos`.
The request's `useRep` is `rep` either way. -/
def setHasForm (a : SetArgs) (rep acc : Bool) : Bool :=
  a.useRep == rep &&
  match (Block.set a).map (·.toFragment) with
  | .ok f => acc && f.prog.any isRepStos == (rep && a.n > 0) && !f.prog.any isBareStos
  | .error _ => !acc

/-- Sets at the default threshold (128) on either side of it, 127 and 128 bytes, with an
immediate and a register fill: 127 bytes is unrolled, 128 the rep form. -/
def defaultThresholdSets : List SetArgs :=
  [127, 128].flatMap fun n =>
    [{ n, dst := ⟨.rdi, 0⟩, fill := .imm 0xc3, scratch := .rsi },
     { n, dst := ⟨.rdx, 16⟩, fill := .reg .rsi, scratch := .rax }]

/-- The form and verdict each directed input must have: threshold 0 is the rep form, accepted
unless the fill (and base) register is `%rdi`; threshold 100000 is the unrolled form, always
accepted. -/
def fillIsBaseExpected (a : SetArgs) : Bool × Bool :=
  if a.repThreshold == 0 then (true, a.dst.base != .rdi) else (false, true)

/-- The 12 rejected inputs, written out independently of `fillIsBaseInputs` and `SetArgs.ok`: for
each directed size, the threshold-0 (rep) request with `%rdi` as both fill and base, with fill 0
(bias 0) and fill `0xff` (bias 1). -/
def fillIsBaseRejected : List SetArgs :=
  [0, 1, 7, 24, 129, 300].flatMap fun n => [0, 1].map fun (bias : Int) =>
    { n, dst := ⟨.rdi, lowArena + 2112 + bias⟩, fill := .reg .rdi, scratch := .r9
      repThreshold := 0 }

/-- Every rejected input is among the directed inputs and `Block.set` rejects it. -/
def fillIsBaseRejections : Bool :=
  fillIsBaseRejected.length == 12 &&
  fillIsBaseRejected.all fun a =>
    fillIsBaseInputs.any (fun (a0, _, a1, _) => a0 == a || a1 == a) &&
    (Block.set a matches .error _)

/-- A register's AT&T name, for the coverage keys (written out here, independently of the
printer). -/
def regKey : Reg64 → String
  | .rax => "rax" | .rcx => "rcx" | .rdx => "rdx" | .rbx => "rbx" | .rsi => "rsi"
  | .rdi => "rdi" | .r9 => "r9" | .r11 => "r11" | _ => "other"

/-- The identity of a directed fill-is-base request: size, threshold, base, fill register,
displacement past the arena slot (the bias), scratch register. -/
def fillKey (a : SetArgs) : String :=
  let fill := match a.fill with | .reg r => regKey r | .imm b => s!"imm{b}"
  s!"{a.n}/{a.repThreshold}/{regKey a.dst.base}/{fill}/{a.dst.disp - (lowArena + 2112)}/" ++
    regKey a.scratch

def sortKeys (ks : List String) : List String := (ks.toArray.qsort (· < ·)).toList

/-- The expected keys, specified independently of `fillIsBaseInputs`: every size, both
thresholds, all seven registers as base and fill, both biases, scratch `%r9`. Accepted: all but
the threshold-0 `%rdi` ones. An accepted harness case's key also has the fill byte the driver
uses (0 for bias 0, `0xff` for bias 1), its destination offset in the arena (2112) and the arena
(the low one). -/
def fillIsBaseKeys (accepted : Bool) : List String := sortKeys <|
  [0, 1, 7, 24, 129, 300].flatMap fun n => [0, 100000].flatMap fun t =>
    ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "r11"].flatMap fun r =>
      if accepted && t == 0 && r == "rdi" then [] else
      ["0", "1"].map fun b =>
        s!"{n}/{t}/{r}/{r}/{b}/r9" ++
          (if accepted then s!"/fill {if b == "0" then 0 else 255}/dst 2112/low" else "")

/-- The generated inputs and the accepted harness cases have exactly the expected keys, each
once (a duplicate cannot stand in for a missing case), and so do the default-threshold sets. -/
def fillIsBaseIdentities : Bool :=
  sortKeys (fillIsBaseInputs.flatMap fun (a0, _, a1, _) => [fillKey a0, fillKey a1]) ==
      fillIsBaseKeys false &&
  sortKeys (fillIsBase.filterMap fun c => match c.op with
      | .set a => some (fillKey a ++ s!"/fill {c.fill}/dst {c.dstOff}/" ++
          (if c.low then "low" else "main"))
      | _ => none) == fillIsBaseKeys true &&
  sortKeys (defaultThresholdSets.map fun a =>
      let fill := match a.fill with | .reg r => regKey r | .imm b => s!"imm{b}"
      s!"{a.n}/{a.repThreshold}/{regKey a.dst.base}/{a.dst.disp}/{fill}/{regKey a.scratch}") ==
    sortKeys ["127/128/rdi/0/imm195/rsi", "127/128/rdx/16/rsi/rax",
      "128/128/rdi/0/imm195/rsi", "128/128/rdx/16/rsi/rax"]

/-- The directed coverage is asserted, not just run: for every size, threshold and register,
and both fills, `Block.set` accepts or rejects the request exactly as expected (as does
`SetArgs.ok`, which selects the harness cases), and what it accepts has the expected form
(`setHasForm`); so there are 36 rep and 42 unrolled cases of each fill. At the default
threshold, the 127-byte sets are accepted and unrolled and the 128-byte ones accepted in the rep
form. The 12 rejected inputs are present (`fillIsBaseRejections`), and the inputs, the accepted
cases and the default-threshold sets are exactly the independently specified ones
(`fillIsBaseIdentities`). `main` fails (exit 1) otherwise. -/
def fillIsBaseCoverage : Bool :=
  fillIsBaseRejections && fillIsBaseIdentities &&
  defaultThresholdSets.all (fun a => setHasForm a (a.n == 128) true) &&
  fillIsBaseInputs.all (fun (a0, ok0, a1, ok1) =>
      [(a0, ok0), (a1, ok1)].all fun (a, ok) =>
        let (rep, acc) := fillIsBaseExpected a
        ok == acc && setHasForm a rep acc)
    && [(0 : UInt8), 0xff].all fun f =>
      let cs := fillIsBase.filter (·.fill == f)
      let rep := cs.filter fun c => match c.op with | .set a => a.useRep | _ => false
      cs.length == 78 && rep.length == 36

def sizes (full : Bool) : List Nat :=
  if full then List.range 513
  else List.range 34 ++ [47, 63, 64, 65, 99, 127, 128, 129, 200, 255, 256, 257, 383, 511, 512]

def aligns (full : Bool) : List Nat :=
  if full then (List.range 16).map (· + 1) else [1, 2, 3, 4, 8, 16]

def genAll (full : Bool) : Rand (List Case) := do
  let mut cs := #[]
  for n in sizes full do
    for a in aligns full do
      cs := cs.push (← genCopy n a 1000)
      cs := cs.push (← genSet n a 1000)
  return cs.toList

/-! ## Output -/

instance : Inhabited Fragment := ⟨{ prog := [] }⟩

def Case.fragment (c : Case) : Fragment :=
  let r : Except String Fragment := match c.op with
    | .copy a => (Block.copy a).map (·.toFragment)
    | .set a => (Block.set a).map (·.toFragment)
  match r with
  | .ok f => f
  | .error e => panic! s!"blocks-gen: a block was rejected: {e}"

def fnSym (name : String) : Symbol :=
  { name, type := .function, definition := some (.atLabel (.untilLabel s!".Lend_{name}") 4) }

def ret : Item := Item.instr (A := x86_64) (.regular .W64 .W64 .ret false)

/-- The functions `blk{i}` of a chunk as one program. -/
def program (cs : List (Case × Nat)) : X86Asm.Program :=
  let body := cs.flatMap fun (c, i) =>
    [Item.align 4 .explicit, Item.label s!"blk{i}"] ++ c.fragment.items ++ [ret, Item.label s!".Lend_blk{i}"]
  { sections := [⟨.text, body⟩], symbols := cs.map fun (_, i) => fnSym s!"blk{i}" }

def mask (rs : List Reg64) : Nat := rs.foldl (fun m r => m ||| (1 <<< regIdx r)) 0

def cInt (i : Int) : String := if i < 0 then s!"({i}LL)" else s!"{i}LL"

def regName (r : Reg64) : String := (toString (repr r)).replace "Reg64." "%"

def addrText (a : Addr) : String := s!"{a.disp}({regName a.base})"

def Case.describe (c : Case) : String :=
  match c.op with
  | .copy a => s!"copy n={a.n} align={a.align} {addrText a.src} -> {addrText a.dst} " ++
      s!"scratch={regName a.scratch} rep={a.useRep} misaligned={a.misaligned}"
  | .set a =>
    let f := match a.fill with | .imm b => s!"${b.toNat}" | .reg r => regName r
    s!"set n={a.n} align={a.align} {addrText a.dst} fill={f} " ++
      s!"scratch={regName a.scratch} rep={a.useRep} misaligned={a.misaligned}"

/-- `{fn, kind, n, src reg, src disp, src offset, dst reg, dst disp, dst offset, fill reg
(-1: immediate), fill byte, clobber mask, description}`. -/
def Case.row (c : Case) (i : Nat) : String :=
  let (kind, src, dst, fillReg, cl) := match c.op with
    | .copy a => (0, a.src, a.dst, (-1 : Int), a.clobbers)
    | .set a => (1, ⟨.rax, 0⟩, a.dst,
        (match a.fill with | .reg r => (regIdx r : Int) | .imm _ => -1), a.clobbers)
  let srcReg : Int := if kind = 0 then regIdx src.base else -1
  s!"  \{blk{i}, {kind}, {c.n}, {srcReg}, {cInt src.disp}, {c.srcOff}, {regIdx dst.base}, " ++
    s!"{cInt dst.disp}, {c.dstOff}, {fillReg}, {c.fill.toNat}, {mask cl.gprs}u, " ++
    s!"{if cl.flags then 1 else 0}, {if c.low then 1 else 0}, \"{c.describe}\"},\n"

def chunk : Nat := 256

def main (args : List String) : IO UInt32 := do
  let [mode, seedS, out] := args
    | IO.eprintln "usage: blocks-gen quick|full SEED OUTDIR"; return 2
  let full ← match mode with
    | "full" => pure true
    | "quick" => pure false
    | _ => IO.eprintln "blocks-gen: MODE is quick or full"; return 2
  let some seed := seedS.toNat? | IO.eprintln "blocks-gen: bad seed"; return 2
  unless fillIsBaseCoverage do
    IO.eprintln "blocks-gen: the directed set cases do not all have the expected form and verdict"; return 1
  let cases := (Id.run ((genAll full).run' (UInt64.ofNat (2 * seed + 1)))) ++ directed ++
    fillIsBase ++ defaultThresholdSets.map fun a =>
      { op := .set a, srcOff := 0, dstOff := 2112, fill := match a.fill with
          | .imm b => b | .reg _ => 0xa7 }
  IO.FS.createDirAll out
  let indexed := cases.zipIdx
  let mut files := 0
  let mut rest := indexed
  while !rest.isEmpty do
    let p := program (rest.take chunk)
    let errs := p.check
    unless errs.isEmpty do
      IO.eprintln s!"blocks-gen: Program.check rejected chunk {files}: {repr (errs.take 3)}"
      return 1
    ElfOut.writeProgram (out ++ s!"/blocks{files}") (← peepholeChecked {} p)
    files := files + 1
    rest := rest.drop chunk
  let mut hdr := "/* Generated by blocks-gen. */\n"
  for (_, i) in indexed do
    hdr := hdr ++ s!"extern void blk{i}(void);\n"
  hdr := hdr ++ s!"#define BLOCKS_NCASES {cases.length}\n"
  hdr := hdr ++ "static const struct blocks_case blocks_cases[] = {\n"
  for (c, i) in indexed do
    hdr := hdr ++ c.row i
  hdr := hdr ++ "};\n"
  IO.FS.writeFile (out ++ "/blocks_cases.h") hdr
  IO.println s!"{files}"
  return 0

end BlockGen

def main (args : List String) : IO UInt32 := BlockGen.main args
