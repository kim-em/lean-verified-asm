/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Atomic.Wide
import LeanX86Asm.Atomic.Lib
import LeanX86Asm.Program.Check
import LeanX86Asm.Check

/-!
# The atomics harness generator

Writes `atomics.s`: one C-callable function per atomic operation, object size and memory order,
each the `Atomic` block (`load`, `store`, `exchange`, `rmw`, `fetchOp`, `compareExchange`,
`fence`; `load16`, `store16`, `compareExchange16` at 16 bytes; `libCall` at 16 and 24 bytes)
with the object at `0(%rdi)`, wrapped in the moves the C calling convention needs. The program
is built in the program layer, checked with `Program.check`, the PIE code-model checker and the
instruction checker (with `cx16`), and printed with `Program.print`. `atomics_table.h` lists
the functions for `tests/atomics/driver.c` (see `tests/atomics/run.sh`).

Usage: `atomics-gen OUTDIR`.
-/

open LeanX86Asm Kraken.X64 LeanX86Asm.Atomic

namespace AtomicsGen

def ins (op : Operation .W64) : Item x86_64 := .instr (.regular .W64 .W64 op false)
def ret : Item x86_64 := ins .ret
def movq (dst src : Reg64) : Item x86_64 :=
  ins (.mov (.reg (.low dst .W64)) (.regOrMem (.reg (.low src .W64))))
def push (r : Reg64) : Item x86_64 := ins (.push (.reg (.low r .W64)))
def pop (r : Reg64) : Item x86_64 := ins (.pop (.reg (.low r .W64)))
/-- `movzbl %r_8, %eax`. -/
def movzbl (r : Reg64) : Item x86_64 :=
  .instr (.regular .W64 .W32 (.movzx (w' := .W8) (.reg (.low .rax .W32)) (.reg (.low r .W8))) false)
def rsp (k : Int64) (add : Bool) : Item x86_64 :=
  if add then ins (.add (.reg (.low .rsp .W64)) (.imm (.int64 k)))
  else ins (.sub (.reg (.low .rsp .W64)) (.imm (.int64 k)))

def throwE {α : Type} [Inhabited α] (what : String) (e : Except String α) : α :=
  match e with
  | .ok a => a
  | .error msg => panic! s!"{what}: {msg}"

/-- The items of a checked block (a rejected one aborts the generator). -/
def its {G : Type} (what : String) (e : Except String (Verified G)) : List (Item x86_64) :=
  throwE what (e.map (·.items))

def obj : Block.Addr := ⟨.rdi, 0⟩

/-- The operation kinds, as the driver numbers them. -/
inductive Kind where
  | load | store | xchg | rmw | fetch | cas | fence
  deriving BEq, Inhabited

def Kind.code : Kind → Nat
  | .load => 0 | .store => 1 | .xchg => 2 | .rmw => 3 | .fetch => 4 | .cas => 5 | .fence => 6

def Kind.name : Kind → String
  | .load => "load" | .store => "store" | .xchg => "xchg" | .rmw => "rmw" | .fetch => "fetch"
  | .cas => "cas" | .fence => "fence"

def RmwOp.code : RmwOp → Nat
  | .add => 0 | .sub => 1 | .and => 2 | .or => 3 | .xor => 4 | .nand => 5

/-- A generated function. -/
structure Fn where
  name : String
  kind : Kind
  size : Nat
  ord : Order
  op : RmwOp := .add
  lib : Bool := false
  body : List (Item x86_64)

def widths : List (Width × Nat) := [(.W8, 1), (.W16, 2), (.W32, 4), (.W64, 8)]

/-- The 1-8 byte functions. -/
def narrow : List Fn := Id.run do
  let mut fs : List Fn := []
  for (w, n) in widths do
    for ord in Order.all do
      let sfx := s!"{n}_{ord.name}"
      let l := s!".Lr_{n}_{ord.name}"
      fs := fs ++ [
        { name := s!"lxa_load_{sfx}", kind := .load, size := n, ord,
          body := its "load" (load w obj .rax) ++ [ret] },
        { name := s!"lxa_store_{sfx}", kind := .store, size := n, ord,
          body := its "store" (store w ord obj .rsi) ++ [ret] },
        { name := s!"lxa_xchg_{sfx}", kind := .xchg, size := n, ord,
          body := its "xchg" (exchange w obj .rsi) ++ [movq .rax .rsi, ret] },
        { name := s!"lxa_cas_{sfx}", kind := .cas, size := n, ord,
          body := its "cas" (compareExchange w obj ⟨.rsi, 0⟩ .rdx .rcx s!"{l}_cas") ++
            [movzbl .rcx, ret] }]
      for op in RmwOp.all do
        fs := fs ++ [
          { name := s!"lxa_rmw_{op.name}_{sfx}", kind := .rmw, size := n, ord, op,
            body := its "rmw" (rmw w op obj .rsi .rcx s!"{l}_rmw_{op.name}") ++ [ret] },
          { name := s!"lxa_fetch_{op.name}_{sfx}", kind := .fetch, size := n, ord, op,
            body := its "fetch" (fetchOp w op obj .rsi .rcx s!"{l}_fetch_{op.name}") ++
              (if op == .add || op == .sub then [movq .rax .rsi] else []) ++ [ret] }]
  for ord in Order.all do
    fs := fs ++ [{ name := s!"lxa_fence_{ord.name}", kind := .fence, size := 0, ord,
                   body := (fence ord).items ++ [ret] }]
  return fs

/-- The 16-byte functions (`cmpxchg16b`). `%rbx` is callee-saved. -/
def wide : List Fn := Id.run do
  let mut fs : List Fn := []
  for ord in Order.all do
    let sfx := s!"16_{ord.name}"
    let l := s!".Lw_{ord.name}"
    fs := fs ++ [
      { name := s!"lxa_load_{sfx}", kind := .load, size := 16, ord,
        body := [push .rbx] ++ its "load16" (load16 obj) ++ [pop .rbx, ret] },
      { name := s!"lxa_store_{sfx}", kind := .store, size := 16, ord,
        body := [push .rbx, movq .rbx .rsi, movq .rcx .rdx] ++
          its "store16" (store16 obj s!"{l}_st") ++ [pop .rbx, ret] },
      { name := s!"lxa_xchg_{sfx}", kind := .xchg, size := 16, ord,
        body := [push .rbx, movq .rbx .rsi, movq .rcx .rdx] ++
          its "xchg16" (store16 obj s!"{l}_x") ++ [pop .rbx, ret] },
      { name := s!"lxa_cas_{sfx}", kind := .cas, size := 16, ord,
        body := [push .rbx, movq .rbx .rdx] ++
          its "cas16" (compareExchange16 obj ⟨.rsi, 0⟩ .r8 s!"{l}_cas") ++
          [movzbl .r8, pop .rbx, ret] }]
  return fs

/-- The failure order of a compare-exchange with success order `o`. -/
def failOrder : Order → Order
  | .release => .relaxed
  | .acqRel => .acquire
  | o => o

def cm : CodeModel := .pie

def libSymbols : List Symbol :=
  [LibOp.load, .store, .exchange, .compareExchange].map fun op =>
    { name := op.symbol, binding := .global, type := .function }

/-- The libatomic functions, at 16 and 24 bytes: the operands are moved to `%r10`, `%r11` and
`%rax` (not argument registers), and `%rsp` is aligned for the call. -/
def libFns : List Fn := Id.run do
  let mut fs : List Fn := []
  for n in [16, 24] do
    for ord in Order.all do
      let sfx := s!"{n}_{ord.name}"
      let call (op : LibOp) (k : Nat) (ords : List Order) : List (Item x86_64) :=
        let addrs : List Block.Addr := [⟨.r10, 0⟩, ⟨.r11, 0⟩, ⟨.rax, 0⟩].take k
        let c := throwE "libCall"
          ((libCall cm (cm.preemptibleName libSymbols op.symbol) op n addrs ords).map (·.items))
        [rsp 8 false, movq .r10 .rdi, movq .r11 .rsi, movq .rax .rdx] ++ c ++
          [rsp 8 true, ret]
      fs := fs ++ [
        { name := s!"lxa_libload_{sfx}", kind := .load, size := n, ord, lib := true,
          body := call .load 2 [ord] },
        { name := s!"lxa_libstore_{sfx}", kind := .store, size := n, ord, lib := true,
          body := call .store 2 [ord] },
        { name := s!"lxa_libxchg_{sfx}", kind := .xchg, size := n, ord, lib := true,
          body := call .exchange 3 [ord] },
        { name := s!"lxa_libcas_{sfx}", kind := .cas, size := n, ord, lib := true,
          body := call .compareExchange 3 [ord, failOrder ord] }]
  return fs

def fnSym (n : String) : Symbol :=
  { name := n, type := .function, definition := some (.atLabel (.untilLabel s!".Lend_{n}")) }

def program (fs : List Fn) : Program x86_64 :=
  { sections := [⟨.text, fs.flatMap fun f =>
      [Item.align 4, Item.label f.name] ++ f.body ++ [Item.label s!".Lend_{f.name}"]⟩],
    symbols := fs.map (fnSym ·.name) ++ libSymbols }

def checkAll (p : Program x86_64) : List String := Id.run do
  let mut errs : List String := (p.check.map fun e => s!"{repr e}") ++
    (p.checkCodeModel cm).map fun e => s!"{repr e}"
  for s in p.sections do
    for it in s.items do
      if let .kraken (.instr i) := it then
        if let .error e := checkInstr [.cx16] i then
          errs := errs ++ [s!"{Kraken.X64.ATT.instr i}: {e}"]
  return errs

def ordCode (o : Order) : Nat := o.toNat

def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: atomics-gen OUTDIR"; return 2
  let fs := narrow ++ wide ++ libFns
  let p := program fs
  let errs := checkAll p
  unless errs.isEmpty do
    for e in errs.take 20 do IO.eprintln s!"atomics-gen: {e}"
    return 1
  let mut hdr := "/* Generated by atomics-gen. */\n"
  for f in fs do hdr := hdr ++ s!"extern void {f.name}(void);\n"
  hdr := hdr ++ s!"#define LXA_NFNS {fs.length}\n"
  hdr := hdr ++ "static const struct lxa_fn lxa_fns[] = {\n"
  for f in fs do
    hdr := hdr ++ s!"  \{\"{f.name}\", {f.kind.code}, {f.size}, {ordCode f.ord}, " ++
      s!"{RmwOp.code f.op}, {if f.lib then 1 else 0}, (void (*)(void)){f.name}},\n"
  hdr := hdr ++ "};\n"
  IO.FS.createDirAll out
  IO.FS.writeFile (out ++ "/atomics.s") p.print
  IO.FS.writeFile (out ++ "/atomics_table.h") hdr
  return 0

end AtomicsGen

def main (args : List String) : IO UInt32 := AtomicsGen.main args
