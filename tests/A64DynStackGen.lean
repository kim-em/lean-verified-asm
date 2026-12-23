/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Frame.Function
import AArch64Asm.Marking

/-!
# AArch64 dynamic-stack harness: generator

`a64-dynstack-gen SEED MODEL OUTDIR [SIGN]` (`MODEL` one of `nonpic`, `pie`, `pic`; `SIGN`, for
the hardening harness's signed unwinding (step 21.14), `adjacent` or `combined`: every frame signs
its return address with that authentication form, `FrameConfig.pacRet`) writes
`OUTDIR/dyn.s`, functions with dynamic frames built with `Frame.function` and the dynamic-area
parts (`FnPart.markOf`, `dynAllocOf`, `releaseOf`, `allocaOf`), checked and printed by
`AArch64Asm.emit` for `{ codeModel := MODEL }`, and `OUTDIR/dyn_cases.h`, the table of cases the C
driver `tests/aarch64/dynstack/driver.c` runs (milestone 21, step 21.13). The driver's callbacks
are called through `CodeModel.call` (the PLT where the model needs one). The AArch64 counterpart
of `tests/DynStackGen.lean`.

The functions (C prototypes in `driver.c`):

* `dyn_loop_{i}(n, size)`: a call `dyn_loop_begin()`, then `n` iterations of `Frame.mark`, a
  `dynAlloc` of `size` bytes (from a register, or the constant the case was generated with), a
  write of the iteration number's low byte to the block's first and last byte, a call
  `dyn_observe(block, size, iteration)`, and `Frame.release`; then a call `dyn_loop_end()`, whose
  `sp` (before the epilogue resets it from `x29`) must be the loop's entry `sp`, the one
  `dyn_loop_begin` saw. Alignments 16 to 4096.
* `dyn_alloca_r(k, size, out)`: `k` blocks of `size` bytes by `Frame.alloca` (never released),
  each filled with `0x11 + i` and stored in `out[i]`, with a call `dyn_scribble(i)` (which uses
  16 KiB of stack) after each; then `dyn_alloca_check(out, k, size)`, and return.
* `dyn_alloca_c(out)`: the same, unrolled, with constant sizes and alignments (`allocaMix`); after
  each `alloca` a `dynAlloc` (never released) of half the size, filled with `0xee`.
* `dyn_alloca_rel(k, size, out)`, the negative control of the `alloca` claim: as `dyn_alloca_r`,
  but each block is a `dynAlloc` between a `Frame.mark` and a `Frame.release` that comes before
  the `dyn_scribble` call, so the block is freed before the call and `dyn_alloca_check` must see
  it overwritten.
* `dyn_unwind(size)`: `Frame.mark`, a `dynAlloc` of `size` bytes (a register), one of 40000 bytes
  (a constant) and one of 24 bytes aligned to 64; the callee-saved registers it saved are
  overwritten; `dyn_unwind_probe(b1, b2, b3)` (which unwinds); `Frame.release`;
  `dyn_unwind_probe(0, 0, 0)`.
* `dyn_big_r(size)`, `dyn_big_a(size)` (aligned to 4096) and `dyn_big_i{j}()` (constant sizes,
  `bigSizes`): one `Frame.alloca`, a write of `0x5a` to the block's lowest byte and `0xa5` to its
  highest, and `dyn_big_cb(block, size)`. The driver runs them on a stack with a guard gap.

The generator also checks that `Frame.mark` and `Frame.release` are refused in an `alloca` frame.
-/

open VerifiedAsm AArch64Asm AArch64Asm.Frame VerifiedAsm.Frame Kraken.AArch64

namespace A64DynStackGen

/-! ## Random numbers (xorshift64) -/

def next (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  x ^^^ (x <<< 17)

/-- A list of `count` numbers below `n`. -/
def randoms (seed count n : Nat) : List Nat :=
  let (_, out) := (List.range count).foldl
    (init := (UInt64.ofNat (2 * seed + 1), ([] : List Nat)))
    fun (x, out) _ => let x := next x; (x, out ++ [x.toNat % n])
  out

/-! ## Instructions -/

def ins {w} (op : Operation w) : Kraken.AArch64.Directive := Emit.ins op
def xr (r : XReg) : RegOrZr .W64 := .low (.reg r) .W64
def wr (r : XReg) : RegOrZr .W32 := .low (.reg r) .W32
def xsp (r : XReg) : RegOrSp .W64 := .low (.reg r) .W64
def xzr : RegOrZr .W64 := .low .XZR .W64
def lbl (l : String) : ConstExpr := .label l
def int (n : Int) : ConstExpr := .int64 (.ofInt n)
def at0 (r : XReg) : AddrExpr := { base := xsp r, off := .imm { imm := int 0, index := none } }

/-- `movz`/`movk` putting `n` (below 2^64) into `x r`. -/
def movImm (r : XReg) (n : Nat) : Code := movInto r n

/-- `mov d, s` (`add d, s, #0`). -/
def mov (d s : XReg) : Kraken.AArch64.Directive := addImm (xsp d) (xsp s) 0

/-- `add d, s, #n` (`n < 4096`). -/
def addI (d s : XReg) (n : Nat) : Kraken.AArch64.Directive := addImm (xsp d) (xsp s) n

/-- `add d, a, b, lsl #sh`. -/
def addS (d a b : XReg) (sh : Nat := 0) : Kraken.AArch64.Directive :=
  ins (.ADD_s (xr d) (xr a) { reg := xr b, amount := .ofNat sh, shift := .LSL })

/-- `cmp a, b`. -/
def cmp (a b : XReg) : Kraken.AArch64.Directive :=
  ins (.SUBS_s xzr (xr a) { reg := xr b, amount := 0, shift := .LSL })

/-- `strb w v, [x a]`. -/
def strb (v a : XReg) : Kraken.AArch64.Directive := ins (.STRB (wr v) (at0 a))

/-- `str x v, [x a]`. -/
def str (v a : XReg) : Kraken.AArch64.Directive := ins (.STR (xr v) (at0 a))

def b (l : String) : Kraken.AArch64.Directive := ins (.B (lbl l))
def bcs (l : String) : Kraken.AArch64.Directive := ins (.B_cond .CS (lbl l))

/-- Fill `len` bytes at `base` with the low byte of `v` (through `x9`, `x10`, `x11`; `pre` is a
fresh label prefix). -/
def fill (pre : String) (base len v : XReg) : Code :=
  [mov .X10 base, mov .X11 len, ins (.CBZ (xr .X11) (lbl s!"{pre}_fd")),
   .label s!"{pre}_fl", strb v .X10, addI .X10 .X10 1,
   ins (.SUBS_e (xr .X11) (xsp .X11) (Frame.imm12 1)), ins (.B_cond .NE (lbl s!"{pre}_fl")),
   .label s!"{pre}_fd"]

/-! ## Parts -/

def code (p : Code) : FnPart := .code { prog := p }

/-- A call to the driver's callback `f` (not nullable: `skip` is unused). -/
def callC (cm : CodeModel) (f : String) : FnPart :=
  code (CodeModel.call cm false f s!".Lskip_{f}")

/-- The callbacks the generated code calls (defined in the driver). -/
def callbacks : List String :=
  ["dyn_loop_begin", "dyn_observe", "dyn_loop_end", "dyn_scribble", "dyn_alloca_check",
   "dyn_alloca_check_mix", "dyn_unwind_probe", "dyn_big_cb"]

/-! ## The functions -/

/-- A loop case: the size (`none`: from `x1`) and the alignment (log 2). -/
structure LoopCase where
  imm : Option Nat
  log2Align : Nat

/-- The frame `cfg`, signed with `sg` (the optional argument `adjacent` or `combined`, for the
hardening harness's signed unwinding, step 21.14). -/
def signed (sg : Option PacRet) (cfg : FrameConfig) : FrameConfig := { cfg with pacRet := sg }

def loopCfg : FrameConfig :=
  { dynamic := true, saved := [.x19, .x20, .x21, .x22], slots := [{ size := 8 }] }

/-- `dyn_loop_{i}(n, size)`. -/
def loopFn (sg : Option PacRet) (cm : CodeModel) (name : String) (lc : LoopCase) : Except String (List FnPart) := do
  let cfg := signed sg loopCfg
  let L := s!".L{name}"
  let size : DynSize := match lc.imm with | some n => .imm n | none => .reg .X20
  return [code ([mov .X19 .X0, mov .X20 .X1, ins (.MOVZ (xr .X21) (int 0) .LSL0)] ++
      (match lc.imm with | some n => movImm .X20 n | none => [])),
   callC cm "dyn_loop_begin",
   code [.label s!"{L}_loop", cmp .X21 .X19, bcs s!"{L}_exit"],
   ← FnPart.markOf cfg 0,
   ← FnPart.dynAllocOf cfg size .X22 s!"{L}_a" lc.log2Align,
   code [strb .X21 .X22, addS .X9 .X22 .X20, ins (.STURB (wr .X21) ⟨xsp .X9, int (-1)⟩),
     mov .X0 .X22, mov .X1 .X20, mov .X2 .X21],
   callC cm "dyn_observe",
   ← FnPart.releaseOf cfg 0 s!"{L}_r",
   code [addI .X21 .X21 1, b s!"{L}_loop", .label s!"{L}_exit"],
   callC cm "dyn_loop_end"]

def allocaCfg : FrameConfig :=
  { dynamic := true, alloca := true, saved := [.x19, .x20, .x21, .x22, .x23] }

def relCfg : FrameConfig :=
  { dynamic := true, saved := [.x19, .x20, .x21, .x22, .x23], slots := [{ size := 8 }] }

/-- `dyn_alloca_r(k, size, out)`, or with `rel` the control `dyn_alloca_rel`, whose blocks are
released before the call. -/
def allocaFn (sg : Option PacRet) (cm : CodeModel) (rel : Bool) : Except String (List FnPart) := do
  let name := if rel then "dyn_alloca_rel" else "dyn_alloca_r"
  let cfg := signed sg (if rel then relCfg else allocaCfg)
  let L := s!".L{name}"
  let alloc : List FnPart ←
    if rel then
      pure [← FnPart.markOf cfg 0, ← FnPart.dynAllocOf cfg (.reg .X20) .X23 s!"{L}_a"]
    else pure [← FnPart.allocaOf cfg (.reg .X20) .X23 s!"{L}_a"]
  let release : List FnPart ←
    if rel then pure [← FnPart.releaseOf cfg 0 s!"{L}_r"] else pure []
  return [code [mov .X19 .X0, mov .X20 .X1, mov .X21 .X2, ins (.MOVZ (xr .X22) (int 0) .LSL0),
      .label s!"{L}_loop", cmp .X22 .X19, bcs s!"{L}_exit"]] ++ alloc ++
    [code ([addS .X9 .X21 .X22 3, str .X23 .X9, addI .X12 .X22 0x11] ++
      fill s!"{L}_f" .X23 .X20 .X12)] ++ release ++
    [code [mov .X0 .X22], callC cm "dyn_scribble",
     code [addI .X22 .X22 1, b s!"{L}_loop", .label s!"{L}_exit",
       mov .X0 .X21, mov .X1 .X19, mov .X2 .X20],
     callC cm "dyn_alloca_check"]

/-- The constant blocks of `dyn_alloca_c`: size and alignment (log 2). -/
def allocaMix : List (Nat × Nat) :=
  [(24, 4), (5000, 4), (100, 6), (70000, 12), (1, 4), (4095, 5), (4097, 4), (12288, 8)]

def mixCfg : FrameConfig := { dynamic := true, alloca := true, saved := [.x19] }

def allocaMixFn (sg : Option PacRet) (cm : CodeModel) : Except String (List FnPart) := do
  let cfg := signed sg mixCfg
  let name := "dyn_alloca_c"
  let blocks ← allocaMix.zipIdx.flatMapM fun ((n, k), j) => do
    let L := s!".L{name}_{j}"
    return [← FnPart.allocaOf cfg (.imm n) .X0 s!"{L}_a" k,
     code (movImm .X9 (8 * j) ++ [addS .X9 .X19 .X9, str .X0 .X9] ++ movImm .X12 (0x60 + j) ++
       movImm .X13 n ++ fill s!"{L}_f" .X0 .X13 .X12),
     ← FnPart.dynAllocOf cfg (.imm (n / 2 + 1)) .X0 s!"{L}_v",
     code (movImm .X12 0xee ++ movImm .X13 (n / 2 + 1) ++ fill s!"{L}_g" .X0 .X13 .X12 ++
       movImm .X0 j),
     callC cm "dyn_scribble"]
  return [code [mov .X19 .X0]] ++ blocks ++ [code [mov .X0 .X19], callC cm "dyn_alloca_check_mix"]

def unwindCfg : FrameConfig :=
  { dynamic := true, saved := [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28],
    slots := [{ size := 8 }] }

def unwindFn (sg : Option PacRet) (cm : CodeModel) : Except String (List FnPart) := do
  let cfg := signed sg unwindCfg
  let name := "dyn_unwind"
  let junk (rs : List XReg) (base : Nat) : Code :=
    rs.zipIdx.flatMap fun (r, k) => movImm r (0x0bad0bad0bad0000 + base + k)
  return [← FnPart.markOf cfg 0,
   ← FnPart.dynAllocOf cfg (.reg .X0) .X19 ".Ldyn_unwind_a",
   ← FnPart.dynAllocOf cfg (.imm 40000) .X20 ".Ldyn_unwind_b",
   ← FnPart.dynAllocOf cfg (.imm 24) .X21 ".Ldyn_unwind_c" 6,
   code (junk [.X22, .X23, .X24, .X25, .X26, .X27, .X28] 0x10 ++
     [mov .X0 .X19, mov .X1 .X20, mov .X2 .X21]),
   callC cm "dyn_unwind_probe",
   ← FnPart.releaseOf cfg 0 ".Ldyn_unwind_r",
   code (junk [.X19, .X20, .X21] 0x20 ++ movImm .X0 0 ++ movImm .X1 0 ++ movImm .X2 0),
   callC cm "dyn_unwind_probe"]

def bigCfg : FrameConfig := { dynamic := true, alloca := true, saved := [.x19, .x20] }

/-- A big allocation: `size` from `x0` or a constant, alignment `2 ^ k`. -/
def bigFn (sg : Option PacRet) (cm : CodeModel) (name : String) (imm : Option Nat) (k : Nat) :
    Except String (List FnPart) := do
  let cfg := signed sg bigCfg
  let size : DynSize := match imm with | some n => .imm n | none => .reg .X19
  return [code ((match imm with | some n => movImm .X0 n | none => []) ++ [mov .X19 .X0]),
   ← FnPart.allocaOf cfg size .X20 s!".L{name}_a" k,
   code ([ins (.MOVZ (wr .X9) (int 0x5a) .LSL0), strb .X9 .X20, addS .X10 .X20 .X19,
     ins (.MOVZ (wr .X9) (int 0xa5) .LSL0), ins (.STURB (wr .X9) ⟨xsp .X10, int (-1)⟩),
     mov .X0 .X20, mov .X1 .X19]),
   callC cm "dyn_big_cb"]

/-- The constant big sizes: past the gap and the sentinel's upper half (the driver sizes the
stack so the block's lowest byte lands in the sentinel), around page multiples. -/
def bigSizes : List Nat := [98304, 98305, 102399, 102400, 131072, 135169, 1048576]

/-- The loop cases: register and constant sizes at several alignments, then random ones. -/
def loopCases (seed : Nat) : List LoopCase :=
  let fixed : List LoopCase := [⟨none, 4⟩, ⟨none, 6⟩, ⟨none, 12⟩, ⟨some 24, 4⟩, ⟨some 3000, 5⟩,
    ⟨some 4096, 4⟩, ⟨some 10000, 12⟩]
  let rs := randoms seed 4 20000
  let ks := randoms (seed + 7) 4 9
  fixed ++ (rs.zip ks).map fun (n, k) => ⟨some (n + 1), 4 + k⟩

/-! ## The program -/

def configOf (sg : Option PacRet) (n : String) : FrameConfig := signed sg <|
  if n.startsWith "dyn_loop_" then loopCfg
  else if n == "dyn_alloca_r" then allocaCfg
  else if n == "dyn_alloca_rel" then relCfg
  else if n == "dyn_alloca_c" then mixCfg
  else if n == "dyn_unwind" then unwindCfg
  else bigCfg

def fnSym (n : String) : Symbol :=
  { name := n, type := .function, definition := some (.atLabel (.untilLabel s!".Lend_{n}")) }

def modelOf : String → Option CodeModel
  | "nonpic" => some .nonPic
  | "pie" => some .pie
  | "pic" => some .pic
  | _ => none

def main (args : List String) : IO UInt32 := do
  let (seedS, model, out, sgS) ← match args with
    | [a, b, c] => pure (a, b, c, "")
    | [a, b, c, d] => pure (a, b, c, d)
    | _ =>
      IO.eprintln "usage: a64-dynstack-gen SEED nonpic|pie|pic OUTDIR [adjacent|combined]"
      return 2
  let sg : Option PacRet ← match sgS with
    | "" => pure none
    | "adjacent" => pure (some .adjacent)
    | "combined" => pure (some .combined)
    | _ => IO.eprintln "bad signing (adjacent or combined)"; return 2
  let some seed := seedS.toNat? | IO.eprintln "bad seed"; return 2
  let some cm := modelOf model | IO.eprintln "bad code model"; return 2
  -- An `alloca` frame refuses marks and releases.
  let ac : FrameConfig := { allocaCfg with slots := [{ size := 8 }] }
  for (what, r) in [("mark", (Frame.mark ac 0).isOk),
      ("release", (Frame.release ac 0 ".Lx").isOk)] do
    if r then
      IO.eprintln s!"a64-dynstack-gen: Frame.{what} accepted in an alloca frame"; return 1
  let lcs := loopCases seed
  let mut fns : List (String × Except String (List FnPart)) := []
  let mut hdr := "/* Generated by a64-dynstack-gen. */\n"
  hdr := hdr ++ s!"#define DYN_ALLOCA_MIX_N {allocaMix.length}\n"
  hdr := hdr ++ "static const struct { unsigned long size, align; } dyn_alloca_mix[] = {\n" ++
    String.join (allocaMix.map fun (n, k) => s!"  \{{n}, {2 ^ k}},\n") ++ "};\n"
  for (lc, i) in lcs.zipIdx do
    let name := s!"dyn_loop_{i}"
    fns := fns ++ [(name, loopFn sg cm name lc)]
    hdr := hdr ++ s!"extern void {name}(long, long);\n"
  hdr := hdr ++ "static const struct loop_case loop_cases[] = {\n" ++
    String.join (lcs.zipIdx.map fun (lc, i) =>
      s!"  \{dyn_loop_{i}, \"dyn_loop_{i}\", {lc.imm.getD 0}, {2 ^ (max 4 lc.log2Align)}},\n") ++
    "};\n" ++ s!"#define NLOOP {lcs.length}\n"
  fns := fns ++ [("dyn_alloca_r", allocaFn sg cm false), ("dyn_alloca_rel", allocaFn sg cm true),
    ("dyn_alloca_c", allocaMixFn sg cm), ("dyn_unwind", unwindFn sg cm),
    ("dyn_big_r", bigFn sg cm "dyn_big_r" none 4), ("dyn_big_a", bigFn sg cm "dyn_big_a" none 12)]
  for (n, i) in bigSizes.zipIdx do
    let name := s!"dyn_big_i{i}"
    fns := fns ++ [(name, bigFn sg cm name (some n) 4)]
    hdr := hdr ++ s!"extern void {name}(void);\n"
  hdr := hdr ++ "static const struct big_case big_imm_cases[] = {\n" ++
    String.join (bigSizes.zipIdx.map fun (n, i) =>
      s!"  \{(void (*)(long))dyn_big_i{i}, \"dyn_big_i{i}\", {n}},\n") ++
    "};\n" ++ s!"#define NBIGIMM {bigSizes.length}\n"
  let mut items : List Item := []
  for (n, parts) in fns do
    match parts >>= Frame.function (configOf sg n) n with
    | .ok its => items := items ++ its ++ [Item.label s!".Lend_{n}"]
    | .error e => IO.eprintln s!"a64-dynstack-gen: {n}: {e}"; return 1
  let syms : List Symbol := fns.map (fun (n, _) => fnSym n) ++
    callbacks.map fun n => ({ name := n, type := .function } : Symbol)
  let p : AArch64Asm.Program := { sections := [{ name := .text, items }], symbols := syms }
  let features : FeatureSet := if sg == some .combined then [.pauth] else []
  match AArch64Asm.emit { codeModel := cm, features } p with
  | .error es =>
    for e in es.toList.take 20 do IO.eprintln s!"a64-dynstack-gen: check: {e}"
    return 1
  | .ok src =>
    IO.FS.createDirAll out
    IO.FS.writeFile (out ++ "/dyn.s") src
    IO.FS.writeFile (out ++ "/dyn_cases.h") hdr
    return 0

end A64DynStackGen

def main (args : List String) : IO UInt32 := A64DynStackGen.main args
