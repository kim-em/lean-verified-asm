/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import LeanX86Asm.Interface
import ElfOutChecked
import Kraken.X64.Parser

/-!
# Dynamic-stack harness: generator

`dynstack-gen SEED MODEL OUTDIR` (`MODEL` one of `nonpic`, `pie`, `pic`) writes
`OUTDIR/dyn.s`, a program of functions with dynamic frames built with the frame layer
(`Frame.functionWith`, `Frame.mark`, `Frame.dynAlloc`, `Frame.release`, `Frame.alloca`) and
printed by `emit` for `{ codeModel := MODEL }` (so it passed every checker), and
`OUTDIR/dyn_cases.h`, the table of cases the C driver `tests/dynstack/driver.c` runs. Calls to
the driver's callbacks go through `CodeModel.call` (the PLT where the model needs it).

The functions (C prototypes in `driver.c`):

* `dyn_loop_r{k}(n, size)` / `dyn_loop_i{k}(n, size)`: `n` iterations of `Frame.mark`, a
  `dynAlloc` of `size` bytes (from a register; or the constant the case was generated with),
  a fill of the block with the iteration number's low byte (`rep stosb`), a call
  `dyn_observe(block, size, iteration)`, `Frame.release`. Alignments vary (16 to 4096).
* `dyn_alloca_r(k, size, out)`: `k` blocks of `size` bytes by `Frame.alloca` (never released),
  each filled with `0x11 + i`, stored in `out[i]`, with a call `dyn_scribble(i)` (which uses a
  lot of stack) after each; then `dyn_alloca_check(out, k, size)`, and return.
* `dyn_alloca_c(out)`: the same, unrolled, with constant sizes and alignments
  (`allocaMix`), then `dyn_alloca_check_mix(out)`. After each `alloca` comes a `dynAlloc`
  (never released, as `FrameConfig.alloca` requires) of half the size, filled with `0xee`: the
  mixed case, where the `alloca` blocks must survive the other allocations.
* The generator also checks that `Frame.mark` and `Frame.release` are refused in an `alloca`
  frame (`FrameConfig.alloca`).
* `dyn_unwind(size)`: `Frame.mark`, a `dynAlloc` of `size` bytes (a register), one of 40000
  bytes (a constant) and one of 24 bytes aligned to 64; the callee-saved registers it saved
  are overwritten; `dyn_unwind_probe(b1, b2, b3)` (which unwinds); `Frame.release`;
  `dyn_unwind_probe(0, 0, 0)`.
* `dyn_big_r(size)`, `dyn_big_a(size)` (block aligned to 4096), `dyn_big_s(size)` (below an
  untouched static slot of 4000 bytes) and `dyn_big_i{k}()` (constant
  sizes, `bigSizes` and random ones): one `Frame.alloca`, a write to the block's lowest and
  highest byte, `dyn_big_cb(block, size)`. The driver runs them on stacks with guard pages.
-/

open Kraken.X64.Parser
open LeanX86Asm LeanX86Asm.Frame

namespace DynStackGen

/-! ## Random numbers (xorshift64) -/

def next (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  x ^^^ (x <<< 17)

/-- A list of `count` numbers below `n`. -/
def randoms (seed count n : Nat) : List Nat :=
  let (_, out) := (List.range count).foldl (init := (UInt64.ofNat (2 * seed + 1), ([] : List Nat)))
    fun (x, out) _ => let x := next x; (x, out ++ [x.toNat % n])
  out

/-! ## Building blocks -/

def frag (p : _root_.Program) : Fragment := { prog := p }

def orFail (e : Except String Fragment) : Fragment :=
  match e with
  | .ok f => f
  | .error _ => frag ⸨prog| ud2 ⸩

def jmpL (l : Kraken.Label) : Fragment :=
  frag ⸨prog| jmp ❰RelRegOrMem.rel (.sub (.label l) .after_current_instruction)❱ ⸩

def lbl (l : Kraken.Label) : Fragment := frag [.label l]

/-- The callbacks the generated code calls (defined in the driver). -/
def callbacks : List String :=
  ["dyn_observe", "dyn_scribble", "dyn_alloca_check", "dyn_alloca_check_mix",
   "dyn_unwind_probe", "dyn_big_cb"]

def callC (cm : CodeModel) (f : String) : Fragment := frag (CodeModel.call cm true f)

def checked (cfg : FrameConfig) : CheckedFrameConfig :=
  match cfg.checked with | .ok c => c | .error _ => default

/-- A function: its items, with an end label for the symbol's size. -/
def function (t : Target) (cfg : FrameConfig) (name : String) (body : Fragment) :
    Except String (List (Item x86_64)) := do
  let items ← Frame.functionWith (t.frame cfg) name body t.fnOptions
  return [Item.align 4] ++ items ++ [Item.kraken (.label s!".Lend_{name}")]

/-- `movq $n, %r` for a constant size. -/
def movImm (r : Reg64) (n : Nat) : Fragment :=
  frag ⸨prog| movq $❰.int64 (.ofNat n)❱, %❰Reg.low r .W64❱ ⸩

/-! ## The functions -/

/-- A loop case: the size (`none`: from `%rsi`) and the alignment. -/
structure LoopCase where
  imm : Option Nat
  log2Align : Nat
  deriving Repr

def loopCfg : FrameConfig :=
  { dynamic := true, saved := [.rbx, .r12, .r13, .r14], slots := [{ size := 8 }] }

def loopFn (t : Target) (name : String) (lc : LoopCase) : Except String (List (Item x86_64)) :=
  let c := checked loopCfg
  let loop := s!".L{name}_loop"
  let exit := s!".L{name}_exit"
  let size : DynSize := match lc.imm with | some n => .imm n | none => .reg .r13
  let body :=
    frag ⸨prog|
      movq %rdi, %r12
      movq %rsi, %r13
      xorl %ebx, %ebx
    ⸩ ++ (match lc.imm with | some n => movImm .r13 n | none => frag []) ++
    lbl loop ++ frag ⸨prog|
      cmpq %r12, %rbx
      jae ❰exit❱
    ⸩ ++ orFail (mark c 0) ++
    orFail (dynAlloc c size .r14 s!".L{name}_a" lc.log2Align) ++
    frag ⸨prog|
      movq %r14, %rdi
      movq %r13, %rcx
      movl %ebx, %eax
      rep stosb
      movq %r14, %rdi
      movq %r13, %rsi
      movq %rbx, %rdx
    ⸩ ++ callC t.codeModel "dyn_observe" ++ orFail (release c 0) ++
    frag ⸨prog| addq $1, %rbx ⸩ ++ jmpL loop ++ lbl exit
  function t loopCfg name body

def allocaCfg : FrameConfig :=
  { dynamic := true, alloca := true, saved := [.rbx, .r12, .r13, .r14, .r15] }

/-- `dyn_alloca_r(k, size, out)`. -/
def allocaFn (t : Target) : Except String (List (Item x86_64)) :=
  let c := checked allocaCfg
  let name := "dyn_alloca_r"
  let body :=
    frag ⸨prog|
      movq %rdi, %r12
      movq %rsi, %r13
      movq %rdx, %r14
      xorl %ebx, %ebx
    .Ldyn_alloca_r_loop:
      cmpq %r12, %rbx
      jae .Ldyn_alloca_r_exit
    ⸩ ++ orFail (Frame.alloca c (.reg .r13) .r15 ".Ldyn_alloca_r_a") ++
    frag ⸨prog|
      movq %r15, (%r14,%rbx,8)
      movq %r15, %rdi
      movq %r13, %rcx
      leal 17(%rbx), %eax
      rep stosb
      movq %rbx, %rdi
    ⸩ ++ callC t.codeModel "dyn_scribble" ++ frag ⸨prog| addq $1, %rbx ⸩ ++
    jmpL ".Ldyn_alloca_r_loop" ++ lbl ".Ldyn_alloca_r_exit" ++
    frag ⸨prog|
      movq %r14, %rdi
      movq %r12, %rsi
      movq %r13, %rdx
    ⸩ ++ callC t.codeModel "dyn_alloca_check"
  function t allocaCfg name body

/-- The constant blocks of `dyn_alloca_c`: size and alignment (log 2). -/
def allocaMix : List (Nat × Nat) :=
  [(24, 4), (5000, 4), (100, 6), (70000, 12), (1, 4), (4095, 5), (4097, 4), (12288, 8)]

def allocaMixFn (t : Target) : Except String (List (Item x86_64)) :=
  let cfg : FrameConfig := { dynamic := true, alloca := true, saved := [.rbx] }
  let c := checked cfg
  let body := frag ⸨prog| movq %rdi, %rbx ⸩ ++ (allocaMix.zipIdx.foldl (init := frag [])
    fun acc ((n, k), j) =>
      acc ++ orFail (Frame.alloca c (.imm n) .rax s!".Ldyn_alloca_c_{j}" k) ++
      frag ⸨prog|
        movq %rax, ❰.int64 (.ofNat (8 * j))❱(%rbx)
        movq %rax, %rdi
        movq $❰.int64 (.ofNat n)❱, %rcx
        movl $❰.int64 (.ofNat (0x60 + j))❱, %eax
        rep stosb
      ⸩ ++ orFail (dynAlloc c (.imm (n / 2 + 1)) .rax s!".Ldyn_alloca_c_v{j}") ++
      frag ⸨prog|
        movq %rax, %rdi
        movq $❰.int64 (.ofNat (n / 2 + 1))❱, %rcx
        movl $0xee, %eax
        rep stosb
        movq $❰.int64 (.ofNat j)❱, %rdi
      ⸩ ++ callC t.codeModel "dyn_scribble") ++
    frag ⸨prog| movq %rbx, %rdi ⸩ ++ callC t.codeModel "dyn_alloca_check_mix"
  function t cfg "dyn_alloca_c" body

def unwindCfg : FrameConfig :=
  { dynamic := true, saved := [.rbx, .r12, .r13, .r14, .r15], slots := [{ size := 8 }] }

def unwindFn (t : Target) : Except String (List (Item x86_64)) :=
  let c := checked unwindCfg
  let body :=
    orFail (mark c 0) ++
    orFail (dynAlloc c (.reg .rdi) .r12 ".Ldyn_unwind_a") ++
    orFail (dynAlloc c (.imm 40000) .r13 ".Ldyn_unwind_b") ++
    orFail (dynAlloc c (.imm 24) .r14 ".Ldyn_unwind_c" 6) ++
    frag ⸨prog|
      movq $0x0bad0bad0bad0001, %rbx
      movq $0x0bad0bad0bad0002, %r15
      movq %r12, %rdi
      movq %r13, %rsi
      movq %r14, %rdx
    ⸩ ++ callC t.codeModel "dyn_unwind_probe" ++ orFail (release c 0) ++
    frag ⸨prog|
      xorl %edi, %edi
      xorl %esi, %esi
      xorl %edx, %edx
      movq $0x0bad0bad0bad0003, %r12
      movq $0x0bad0bad0bad0004, %r13
      movq $0x0bad0bad0bad0005, %r14
    ⸩ ++ callC t.codeModel "dyn_unwind_probe"
  function t unwindCfg "dyn_unwind" body

def bigCfg : FrameConfig := { dynamic := true, alloca := true, saved := [.rbx] }

/-- A big allocation: `size` from `%rdi` or a constant, alignment `2 ^ k`. -/
def bigFn (t : Target) (name : String) (imm : Option Nat) (k : Nat) (cfg : FrameConfig := bigCfg) :
    Except String (List (Item x86_64)) :=
  let c := checked cfg
  let size : DynSize := match imm with | some n => .imm n | none => .reg .rdi
  let body :=
    (match imm with | some n => movImm .rdi n | none => frag []) ++
    frag ⸨prog| movq %rdi, %rbx ⸩ ++ orFail (Frame.alloca c size .rax s!".L{name}_a" k) ++
    frag ⸨prog|
      movb $0x5a, (%rax)
      movb $0xa5, -1(%rax,%rbx)
      movq %rax, %rdi
      movq %rbx, %rsi
    ⸩ ++ callC t.codeModel "dyn_big_cb"
  function t cfg name body

/-- A big allocation below a static slot of 4000 bytes: the prologue moves `%rsp` almost a page
below the last word it touched, so `dynAlloc`'s first probe (of the word below `%rsp`) is what
keeps the pages contiguous. -/
def bigSlotCfg : FrameConfig :=
  { dynamic := true, alloca := true, saved := [.rbx], slots := [{ size := 4000 }] }

/-- The constant big sizes: around page multiples (just under, at, just over), 64 KiB, 1 MiB.
The distance `%rsp` moves is the size rounded up to the alignment plus `%rsp`'s offset from it
(8 in `dyn_big_r`), so sizes 8 to 16 below a multiple of 4096 leave the largest remainders
(4088). -/
def bigSizes : List Nat :=
  [1, 4080, 4088, 4095, 4096, 4097, 8176, 8191, 8193, 12280, 12287, 12289, 16383, 65536, 65537,
   1048576]

/-- The loop cases: register and constant sizes at several alignments, then random ones. -/
def loopCases (seed : Nat) : List LoopCase :=
  let fixed : List LoopCase := [⟨none, 4⟩, ⟨none, 6⟩, ⟨none, 12⟩, ⟨some 24, 4⟩, ⟨some 3000, 5⟩,
    ⟨some 4096, 4⟩, ⟨some 10000, 12⟩]
  let rs := randoms seed 6 20000
  let ks := randoms (seed + 7) 6 9
  fixed ++ (rs.zip ks).map fun (n, k) => ⟨some (n + 1), 4 + k⟩

def fnSym (n : String) : Symbol :=
  { name := n, type := .function, definition := some (.atLabel (.untilLabel s!".Lend_{n}")) }

def modelOf : String → Option CodeModel
  | "nonpic" => some .nonPic
  | "pie" => some .pie
  | "pic" => some .pic
  | _ => none

def main (args : List String) : IO UInt32 := do
  let [seedS, model, out] := args
    | IO.eprintln "usage: dynstack-gen SEED nonpic|pie|pic OUTDIR"; return 2
  let some seed := seedS.toNat? | IO.eprintln "bad seed"; return 2
  let some cm := modelOf model | IO.eprintln "bad code model"; return 2
  let t : Target := { codeModel := cm }
  let lcs := loopCases seed
  let bigImms := bigSizes ++ (randoms (seed + 3) 4 300000).map (· + 1)
  let mut fns : List (String × Except String (List (Item x86_64))) := []
  let mut hdr := "/* Generated by dynstack-gen. */\n"
  hdr := hdr ++ "#define DYN_ALLOCA_MIX_N " ++ toString allocaMix.length ++ "\n"
  hdr := hdr ++ "static const struct { unsigned long size, align; } dyn_alloca_mix[] = {\n" ++
    String.join (allocaMix.map fun (n, k) => s!"  \{{n}, {2 ^ k}},\n") ++ "};\n"
  for (lc, i) in lcs.zipIdx do
    let name := s!"dyn_loop_{i}"
    fns := fns ++ [(name, loopFn t name lc)]
    hdr := hdr ++ s!"extern void {name}(long, long);\n"
  hdr := hdr ++ "static const struct loop_case loop_cases[] = {\n" ++
    String.join (lcs.zipIdx.map fun (lc, i) =>
      s!"  \{dyn_loop_{i}, \"dyn_loop_{i}\", {lc.imm.getD 0}, {2 ^ (max 4 lc.log2Align)}},\n") ++
    "};\n" ++ s!"#define NLOOP {lcs.length}\n"
  fns := fns ++ [("dyn_alloca_r", allocaFn t), ("dyn_alloca_c", allocaMixFn t),
    ("dyn_unwind", unwindFn t), ("dyn_big_r", bigFn t "dyn_big_r" none 4),
    ("dyn_big_a", bigFn t "dyn_big_a" none 12),
    ("dyn_big_s", bigFn t "dyn_big_s" none 4 bigSlotCfg)]
  for (n, i) in bigImms.zipIdx do
    let name := s!"dyn_big_i{i}"
    fns := fns ++ [(name, bigFn t name (some n) 4)]
    hdr := hdr ++ s!"extern void {name}(void);\n"
  hdr := hdr ++ "static const struct big_case big_imm_cases[] = {\n" ++
    String.join (bigImms.zipIdx.map fun (n, i) => s!"  \{(void (*)(void))dyn_big_i{i}, \"dyn_big_i{i}\", {n}},\n") ++
    "};\n" ++ s!"#define NBIGIMM {bigImms.length}\n"
  let mut items : List (Item x86_64) := []
  let mut bad := false
  -- An `alloca` frame refuses marks and releases.
  let ac := checked { allocaCfg with slots := [{ size := 8 }] }
  for (what, r) in [("mark", mark ac 0), ("release", release ac 0)] do
    if r matches .ok _ then
      IO.eprintln s!"dynstack-gen: Frame.{what} accepted in an alloca frame"
      bad := true
  for (n, r) in fns do
    match r with
    | .ok its => items := items ++ its
    | .error e =>
      IO.eprintln s!"dynstack-gen: {n}: {e}"
      bad := true
  let syms : List Symbol :=
    fns.map (fun (n, _) => fnSym n) ++
    callbacks.map fun n => ({ name := n, type := .function } : Symbol)
  let p : Program x86_64 := { sections := [{ name := .text, items }], symbols := syms }
  -- Under `LXA_PEEPHOLE`, through the checked peephole pass, as `--peephole` does.
  let pp := (← peepholeFromEnv).isSome
  match (fun c => if pp then peephole c else c) <$> check t p with
  | .error es =>
    for e in es.toList.take 20 do IO.eprintln s!"dynstack-gen: check: {e}"
    return 1
  | .ok c =>
    IO.FS.createDirAll out
    ElfOut.writeChecked (out ++ "/dyn") c
    IO.FS.writeFile (out ++ "/dyn_cases.h") hdr
    return if bad then 1 else 0

end DynStackGen

def main (args : List String) : IO UInt32 := DynStackGen.main args
