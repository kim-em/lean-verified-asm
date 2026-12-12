/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Jump.Table
import LeanX86Asm.Const.LoadFloat
import LeanX86Asm.Program.CodeModel
import LeanX86Asm.Program.Print

/-!
# Jump-table and constant-pool sample programs

`switchProgram form cet sws` is a program of dense switches (`Jump.tableChecked`), one function
`lx_sw{k}(long x)` per switch, returning the case's value in `%rax`; `switchHarness sws` is a C
harness with the same switches written as C `switch` statements (compiled by GCC), comparing the
two on indices in and out of bounds.

`poolProgram loads` is a program of functions `lx_ld{k}(void *out, const void *in)` that load
`%xmm{r}` from `in` (`movups`), load a constant with `Const.loadFloat`, and store `%xmm{r}` to
`out`; `poolHarness loads` compares the bytes with the constants' bit patterns as C computes them
(and checks that the rest of bits 127:0 are cleared).

Used by `tests/JumpTests.lean` (printing and the checkers) and `tests/JumpHarness.lean`
(`tests/jump-harness.sh`).
-/

open LeanX86Asm LeanX86Asm.Jump LeanX86Asm.Const
open LeanX86Asm.Feasibility.ConstPool (LegacyXmm)

namespace JumpSample

def ins (op : Operation .W64) : Item x86_64 := .instr (.regular .W64 .W64 op false)
def ret : Item x86_64 := ins .ret
def endbr : Item x86_64 := ins .endbr64
def movImm (r : Reg64) (v : Int) : Item x86_64 :=
  ins (.mov (.reg (.low r .W64)) (.imm (.int64 (Int64.ofInt v))))
def movReg (dst src : Reg64) : Item x86_64 :=
  ins (.mov (.reg (.low dst .W64)) (.reg (.low src .W64)))

def fnSym (n : String) : Symbol :=
  { name := n, type := .function, definition := some (.atLabel (.untilLabel s!".Lend_{n}")) }

/-- A function `n` with body `body`; under CET its entry is `endbr64` (it may be called through
the PLT). -/
def fn (cet : Bool) (n : String) (body : List (Item x86_64)) : List (Item x86_64) :=
  [Item.align 4, Item.label n] ++ (if cet then [endbr] else []) ++ body ++
    [Item.label s!".Lend_{n}"]

/-! ## Switches -/

/-- A dense switch: the index and scratch registers, the cases (`none`: a hole, which goes to the
default) and the default's value. Values are signed 32-bit. -/
structure Switch where
  idx : Reg64
  tmp : Reg64
  cases : List (Option Int)
  dflt : Int
  deriving Repr

def caseLabel (k j : Nat) : String := s!".Lc{k}_{j}"
def dfltLabel (k : Nat) : String := s!".Ld{k}"
def tableLabel (k : Nat) : String := s!".LJT{k}"

def Switch.targets (sw : Switch) (k : Nat) : List Kraken.Label :=
  sw.cases.zipIdx.map fun (c, j) => if c.isSome then caseLabel k j else dfltLabel k

def Switch.regs (sw : Switch) : Regs :=
  (Regs.mk? sw.idx sw.tmp).getD ⟨.rax, .rcx, by decide, by decide, by decide⟩

/-- The dispatch of switch `k`. -/
def Switch.block (sw : Switch) (form : Form) (cet : Cet) (k : Nat) : Linked (Mem 64 → Prop) :=
  tableChecked form cet (tableLabel k) (dfltLabel k) (sw.targets k) sw.regs

/-- The function of switch `k`: copy the argument to the index register, dispatch, and return
the case's value. Each case label starts with `caseEntry cet` unless `pads` is false (a negative
test of the landing-pad check). -/
def Switch.text (sw : Switch) (form : Form) (cet : Cet) (k : Nat) (pads : Bool := true) :
    List (Item x86_64) :=
  let entry := if pads then caseEntry cet else []
  fn (cet != .off) s!"lx_sw{k}" <|
    [movReg sw.idx .rdi] ++ (sw.block form cet k).items ++
    (sw.cases.zipIdx.flatMap fun (c, j) => match c with
      | some v => [Item.label (caseLabel k j)] ++ entry ++ [movImm .rax v, ret]
      | none => []) ++
    [Item.label (dfltLabel k)] ++ entry ++ [movImm .rax sw.dflt, ret]

def switchProgram (form : Form) (cet : Cet) (sws : List Switch) (pads : Bool := true) :
    Program x86_64 :=
  { sections := [⟨.text, sws.zipIdx.flatMap fun (sw, k) => sw.text form cet k pads⟩] ++
      sws.zipIdx.flatMap (fun (sw, k) => (sw.block form cet k).dataSections)
    symbols := sws.zipIdx.map fun (_, k) => fnSym s!"lx_sw{k}" }

/-- The landing pads the dispatches require (`Linked.landingPads`): the case labels under
`Cet.endbr`. -/
def switchPads (form : Form) (cet : Cet) (sws : List Switch) : List Kraken.Label :=
  sws.zipIdx.flatMap fun (sw, k) => (sw.block form cet k).landingPads

/-- The C harness: the reference switches, and a comparison on indices in and out of bounds
(negative, past the end, and with high bits set). Exits 0 when all agree. -/
def switchHarness (sws : List Switch) : String :=
  let fns := String.join <| sws.zipIdx.map fun (sw, k) =>
    let cases := String.join <| sw.cases.zipIdx.filterMap fun (c, j) =>
      c.map fun v => s!"    case {j}: return {v}L;\n"
    s!"extern long lx_sw{k}(long);\n" ++
    s!"__attribute__((noinline)) long ref{k}(long x) \{\n  switch (x) \{\n{cases}" ++
    s!"    default: return {sw.dflt}L;\n  }\n}\n"
  let calls := String.join <| sws.zipIdx.map fun (sw, k) =>
    s!"  for (long i = -4; i < {sw.cases.length + 4}; i++) chk({k}, lx_sw{k}, ref{k}, i);\n" ++
    s!"  chk({k}, lx_sw{k}, ref{k}, LONG_MIN); chk({k}, lx_sw{k}, ref{k}, LONG_MAX);\n" ++
    s!"  chk({k}, lx_sw{k}, ref{k}, 1L << 32); chk({k}, lx_sw{k}, ref{k}, (1L << 32) + 1);\n"
  "#include <stdio.h>\n#include <limits.h>\n" ++ fns ++
  "static int bad = 0; static long n = 0;\n" ++
  "static void chk(int k, long (*f)(long), long (*g)(long), long x) {\n" ++
  "  long a = f(x), b = g(x); n++;\n" ++
  "  if (a != b) { printf(\"FAIL: switch %d at %ld: %ld, expected %ld\\n\", k, x, a, b); bad = 1; }\n}\n" ++
  "int main(void) {\n" ++ calls ++
  "  if (!bad) printf(\"ok %ld\\n\", n);\n  return bad;\n}\n"

/-! ## Constant loads -/

/-- The legacy vector registers. -/
def xmms : List LegacyXmm :=
  [⟨.mm0, rfl⟩, ⟨.mm1, rfl⟩, ⟨.mm2, rfl⟩, ⟨.mm3, rfl⟩, ⟨.mm4, rfl⟩, ⟨.mm5, rfl⟩, ⟨.mm6, rfl⟩,
   ⟨.mm7, rfl⟩, ⟨.mm8, rfl⟩, ⟨.mm9, rfl⟩, ⟨.mm10, rfl⟩, ⟨.mm11, rfl⟩, ⟨.mm12, rfl⟩,
   ⟨.mm13, rfl⟩, ⟨.mm14, rfl⟩, ⟨.mm15, rfl⟩]

/-- A load: the constant, how C writes it, and the register. -/
structure Load where
  c : FloatConst
  cExpr : String
  reg : Nat
  deriving Repr

def Load.xmm (ld : Load) : LegacyXmm := xmms.getD (ld.reg % 16) ⟨.mm0, rfl⟩

/-- The special values, as bit patterns and as C writes them. -/
def special : List (FloatConst × String) :=
  [(.f32 0x00000000, "0.0f"), (.f32 0x80000000, "-0.0f"), (.f32 0x3f800000, "1.0f"),
   (.f32 0xbfc00000, "-1.5f"), (.f32 0x7f800000, "__builtin_inff()"),
   (.f32 0xff800000, "-__builtin_inff()"), (.f32 0x7fc00000, "__builtin_nanf(\"\")"),
   (.f32 0x7fc00005, "__builtin_nanf(\"0x5\")"), (.f32 0xffc12345, "-__builtin_nanf(\"0x12345\")"),
   (.f32 0x7f800001, "__builtin_nansf(\"0x1\")"), (.f32 0x7fbfffff, "__builtin_nansf(\"0x3fffff\")"),
   (.f32 0x00000001, "0x1p-149f"), (.f32 0x007fffff, "0x0.fffffep-126f"),
   (.f32 0x00800000, "0x1p-126f"), (.f32 0x7f7fffff, "0x1.fffffep127f"),
   (.f64 0x0000000000000000, "0.0"), (.f64 0x8000000000000000, "-0.0"),
   (.f64 0x3ff0000000000000, "1.0"), (.f64 0xc00921fb54442d18, "-3.141592653589793"),
   (.f64 0x7ff0000000000000, "__builtin_inf()"), (.f64 0xfff0000000000000, "-__builtin_inf()"),
   (.f64 0x7ff8000000000000, "__builtin_nan(\"\")"),
   (.f64 0x7ff8000000000005, "__builtin_nan(\"0x5\")"),
   (.f64 0xfff8123456789abc, "-__builtin_nan(\"0x123456789abc\")"),
   (.f64 0x7ff0000000000001, "__builtin_nans(\"0x1\")"),
   (.f64 0x7ff7ffffffffffff, "__builtin_nans(\"0x7ffffffffffff\")"),
   (.f64 0x0000000000000001, "0x1p-1074"), (.f64 0x000fffffffffffff, "0x0.fffffffffffffp-1022"),
   (.f64 0x0010000000000000, "0x1p-1022"), (.f64 0x7fefffffffffffff, "0x1.fffffffffffffp1023"),
   -- The same bits as a `float` and a `double` are different constants.
   (.f32 0x3ff00000, "0x1.ep0f")]

def hex (n : Nat) (w : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (w - s.length) ++ s

def _root_.LeanX86Asm.Const.FloatConst.cBits : FloatConst → String
  | .f32 b => s!"0x{hex b.toNat 8}u"
  | .f64 b => s!"0x{hex b.toNat 16}ull"

def _root_.LeanX86Asm.Const.FloatConst.cType : FloatConst → String
  | .f32 _ => "float" | .f64 _ => "double"

/-- The functions, the pool after interning every constant, and the fragments. -/
def poolFns (cet : Bool) (loads : List Load) : List (Item x86_64) × Pool :=
  loads.zipIdx.foldl (init := ([], {})) fun (its, pool) (ld, k) =>
    let (frag, pool') := loadFloat pool ld.c ld.xmm
    let r := ld.xmm.1
    let mem (b : Reg64) : AddrExpr := ⟨some (.reg b), none, .int64 0, none⟩
    let movIn : Item x86_64 := .instr (.avx .W64 .W128 (.movups (.avx (.xmm r)) (.mem (mem .rsi))))
    let movOut : Item x86_64 := .instr (.avx .W64 .W128 (.movups (.mem (mem .rdi)) (.avx (.xmm r))))
    (its ++ fn cet s!"lx_ld{k}" ([movIn] ++ frag.items ++ [movOut, ret]), pool')

def poolProgram (cet : Bool) (loads : List Load) : Program x86_64 :=
  let (its, pool) := poolFns cet loads
  { sections := [⟨.text, its⟩] ++ pool.sections
    symbols := loads.zipIdx.map fun (_, k) => fnSym s!"lx_ld{k}" }

/-- The pool after interning every constant. -/
def poolOf (loads : List Load) : Pool := (poolFns false loads).2

/-- The C harness: each function's output must have the constant's bits (as C computes the
value from its literal) in the low 4 or 8 bytes, and zeros up to byte 15. Exits 0 when all
agree. -/
def poolHarness (loads : List Load) : String :=
  let decls := String.join <| loads.zipIdx.map fun (_, k) =>
    s!"extern void lx_ld{k}(void *, const void *);\n"
  let calls := String.join <| loads.zipIdx.map fun (ld, k) =>
    s!"  \{ {ld.c.cType} v = {ld.cExpr}; chk({k}, lx_ld{k}, &v, {ld.c.size}, {ld.c.cBits}); }\n"
  "#include <stdio.h>\n#include <string.h>\n#include <stdint.h>\n" ++ decls ++
  "static int bad = 0;\n" ++
  "static void chk(int k, void (*f)(void *, const void *), const void *v, int sz, uint64_t bits) {\n" ++
  "  unsigned char in[16], out[16], want[16] = {0};\n" ++
  "  memset(in, 0xa5, 16); memset(out, 0x5a, 16); memcpy(want, v, sz);\n" ++
  "  uint64_t got = 0; memcpy(&got, v, sz);\n" ++
  "  if (got != bits) { printf(\"FAIL: %d: C's value has bits %llx, expected %llx\\n\", k,\n" ++
  "    (unsigned long long)got, (unsigned long long)bits); bad = 1; }\n" ++
  "  f(out, in);\n" ++
  "  if (memcmp(out, want, 16)) { printf(\"FAIL: load %d:\", k);\n" ++
  "    for (int i = 0; i < 16; i++) printf(\" %02x\", out[i]); printf(\"\\n\"); bad = 1; }\n}\n" ++
  "int main(void) {\n" ++ calls ++
  s!"  if (!bad) printf(\"ok {loads.length}\\n\");\n  return bad;\n}\n"

end JumpSample
