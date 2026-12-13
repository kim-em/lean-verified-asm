/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import LeanX86Asm.Atomic.Wide
import LeanX86Asm.Atomic.Lib
import LeanX86Asm.Program.Check
import LeanX86Asm.Check
import LeanX86Asm.Interface
import ElfOut

/-!
# The atomics harness generator

Writes `atomics.s`: one C-callable function per atomic operation, object size and memory order,
each the `Atomic` block (`load`, `store`, `exchange`, `rmw`, `fetchOp`, `compareExchange`,
`fence`) with the object at `0(%rdi)`, wrapped in the moves the C calling convention needs. At
16 bytes: the default, libatomic's 16-byte entry points (`libCall`, named like gcc's
functions), and the opt-in inline blocks (`load16`, `store16`, `compareExchange16`,
`fetchOp16` with `inline16 := true`, named `lxa_inl_*`); the generic entry points (`libCall`)
at 16 and 24 bytes. The program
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
  /-- 0: inline; 1: libatomic, generic entry point; 2: libatomic, 16-byte entry point. -/
  lib : Nat := 0
  body : List (Item x86_64)

def widths : List (Width × Nat) := [(.W8, 1), (.W16, 2), (.W32, 4), (.W64, 8)]

/-- The 1-8 byte functions. -/
def narrow : List Fn := Id.run do
  let mut fs : List Fn := []
  for (w, n) in widths do
    for ord in Order.all do
      let sfx := s!"{n}_{ord.name}"
      let l := s!".Lr_{n}_{ord.name}"
      if ord.loadOk then
        fs := fs ++ [{ name := s!"lxa_load_{sfx}", kind := .load, size := n, ord,
                       body := its "load" (load w obj .rax) ++ [ret] }]
      if ord.storeOk then
        fs := fs ++ [{ name := s!"lxa_store_{sfx}", kind := .store, size := n, ord,
                       body := its "store" (store w ord obj .rsi) ++ [ret] }]
      fs := fs ++ [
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

/-- The opt-in inline 16-byte functions (`cmpxchg16b`). `%rbx` is callee-saved. -/
def wide : List Fn := Id.run do
  let mut fs : List Fn := []
  for ord in Order.all do
    let sfx := s!"16_{ord.name}"
    let l := s!".Lw_{ord.name}"
    if ord.loadOk then
      fs := fs ++ [{ name := s!"lxa_inl_load_{sfx}", kind := .load, size := 16, ord,
                     body := [push .rbx] ++ its "load16" (load16 obj true) ++ [pop .rbx, ret] }]
    if ord.storeOk then
      fs := fs ++ [{ name := s!"lxa_inl_store_{sfx}", kind := .store, size := 16, ord,
                     body := [push .rbx, movq .rbx .rsi, movq .rcx .rdx] ++
                       its "store16" (store16 obj s!"{l}_st" true) ++ [pop .rbx, ret] }]
    fs := fs ++ [
      { name := s!"lxa_inl_xchg_{sfx}", kind := .xchg, size := 16, ord,
        body := [push .rbx, movq .rbx .rsi, movq .rcx .rdx] ++
          its "xchg16" (store16 obj s!"{l}_x" true) ++ [pop .rbx, ret] },
      { name := s!"lxa_inl_cas_{sfx}", kind := .cas, size := 16, ord,
        body := [push .rbx, movq .rbx .rdx] ++
          its "cas16" (compareExchange16 obj ⟨.rsi, 0⟩ .r8 s!"{l}_cas" true) ++
          [movzbl .r8, pop .rbx, ret] }]
    for op in RmwOp.all do
      fs := fs ++ [
        { name := s!"lxa_inl_fetch_{op.name}_{sfx}", kind := .fetch, size := 16, ord, op,
          body := [push .rbx, movq .r8 .rdx] ++
            its "fetch16" (fetchOp16 op obj .rsi .r8 s!"{l}_f_{op.name}" true) ++ [pop .rbx, ret] }]
  return fs

/-- The failure order of a compare-exchange with success order `o`. -/
def failOrder : Order → Order
  | .release => .relaxed
  | .acqRel => .acquire
  | o => o

def cm : CodeModel := .pie

def lib16Ops : List LibOp :=
  [.load16, .store16, .exchange16, .compareExchange16] ++ RmwOp.all.map .fetch16

def libSymbols : List Symbol :=
  ([LibOp.load, .store, .exchange, .compareExchange] ++ lib16Ops).map fun op =>
    { name := op.symbol, binding := .global, type := .function }

def libItems (e : Except String LibCall) : List (Item x86_64) :=
  throwE "libCall" (e.map (·.items))

/-- The 16-byte libatomic functions, the default at 16 bytes: the object's address goes to
`%rax`, the value to `%r10`, `%r11` (compare-exchange: the expected slot's address to `%r10`, the
desired value to `%r11`, `%rbx`), none an argument register, and `%rsp` is aligned for the
call. -/
def lib16Fns : List Fn := Id.run do
  let mut fs : List Fn := []
  let o : Block.Addr := ⟨.rax, 0⟩
  for ord in Order.all do
    let sfx := s!"16_{ord.name}"
    let v := (Reg64.r10, Reg64.r11)
    let rmw (sp : LibSpec) : List (Item x86_64) :=
      [movq .rax .rdi, movq .r10 .rsi, movq .r11 .rdx, rsp 8 false] ++
        libItems (libCall sp) ++ [rsp 8 true, ret]
    if ord.loadOk then
      fs := fs ++ [
        { name := s!"lxa_load_{sfx}", kind := .load, size := 16, ord, lib := 2,
          body := [movq .rax .rdi, rsp 8 false] ++
            libItems (libCall (.load16 o ord)) ++ [rsp 8 true, ret] }]
    if ord.storeOk then
      fs := fs ++ [
        { name := s!"lxa_store_{sfx}", kind := .store, size := 16, ord, lib := 2,
          body := rmw (.store16 o v ord) }]
    fs := fs ++ [
      { name := s!"lxa_xchg_{sfx}", kind := .xchg, size := 16, ord, lib := 2,
        body := rmw (.exchange16 o v ord) },
      { name := s!"lxa_cas_{sfx}", kind := .cas, size := 16, ord, lib := 2,
        body := [push .rbx, movq .rax .rdi, movq .r10 .rsi, movq .r11 .rdx, movq .rbx .rcx] ++
          libItems (libCall (.compareExchange16 o ⟨.r10, 0⟩ (.r11, .rbx) ord (failOrder ord))) ++
          [pop .rbx, ret] }]
    for op in RmwOp.all do
      fs := fs ++ [
        { name := s!"lxa_fetch_{op.name}_{sfx}", kind := .fetch, size := 16, ord, op, lib := 2,
          body := rmw (.fetch16 op o v ord) }]
  return fs

/-- The generic libatomic functions, at 16 and 24 bytes: the operands are moved to `%r10`,
`%r11` and `%rax` (not argument registers), and `%rsp` is aligned for the call. -/
def libFns : List Fn := Id.run do
  let mut fs : List Fn := []
  for n in [16, 24] do
    for ord in Order.all do
      let sfx := s!"{n}_{ord.name}"
      let (a, b, e) : Block.Addr × Block.Addr × Block.Addr := (⟨.r10, 0⟩, ⟨.r11, 0⟩, ⟨.rax, 0⟩)
      let call (sp : LibSpec) : List (Item x86_64) :=
        [rsp 8 false, movq .r10 .rdi, movq .r11 .rsi, movq .rax .rdx] ++
          libItems (libCall sp) ++ [rsp 8 true, ret]
      if ord.loadOk then
        fs := fs ++ [
          { name := s!"lxa_libload_{sfx}", kind := .load, size := n, ord, lib := 1,
            body := call (.load n a b ord) }]
      if ord.storeOk then
        fs := fs ++ [
          { name := s!"lxa_libstore_{sfx}", kind := .store, size := n, ord, lib := 1,
            body := call (.store n a b ord) }]
      fs := fs ++ [
        { name := s!"lxa_libxchg_{sfx}", kind := .xchg, size := n, ord, lib := 1,
          body := call (.exchange n a b e ord) },
        { name := s!"lxa_libcas_{sfx}", kind := .cas, size := n, ord, lib := 1,
          body := call (.compareExchange n a b e ord (failOrder ord)) }]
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

/-- The compare-exchange order pairs C11 allows (7.17.7.4: the failure order is not release or
acq_rel, and no stronger than the success order), written out: `(success, failure)`. -/
def validCasPairs : List (String × String) :=
  [("relaxed", "relaxed"),
   ("consume", "relaxed"), ("consume", "consume"),
   ("acquire", "relaxed"), ("acquire", "consume"), ("acquire", "acquire"),
   ("release", "relaxed"),
   ("acq_rel", "relaxed"), ("acq_rel", "consume"), ("acq_rel", "acquire"),
   ("seq_cst", "relaxed"), ("seq_cst", "consume"), ("seq_cst", "acquire"), ("seq_cst", "seq_cst")]

/-- All 36 pairs, for both compare-exchange entry points: accepted exactly when in
`validCasPairs`. -/
def casPairErrors : List String := Id.run do
  let o : Block.Addr := ⟨.rax, 0⟩
  let e : Block.Addr := ⟨.r10, 0⟩
  let mut errs := []
  for su in Order.all do
    for fa in Order.all do
      let want := validCasPairs.contains (su.name, fa.name)
      let ok16 := match libCall (.compareExchange16 o e (.r11, .rbx) su fa) with
        | .ok _ => true | .error _ => false
      let okG := match libCall (.compareExchange 24 o e ⟨.r11, 0⟩ su fa) with
        | .ok _ => true | .error _ => false
      if ok16 != want then errs := errs ++ [s!"cas16 {su.name}/{fa.name}: accepted {ok16}"]
      if okG != want then errs := errs ++ [s!"cas {su.name}/{fa.name}: accepted {okG}"]
  return errs

/-- Constructions that must be rejected: memory orders C11 does not allow (a release or acq_rel
load, a consume, acquire or acq_rel store, a compare-exchange failure order that is release,
acq_rel or stronger than the success order) and operand buffers that overlap (`LibSpec.overlap`:
the expected slot and the object, and every pair of generic buffers). -/
def mustReject : List (String × Bool) :=
  let o : Block.Addr := ⟨.rax, 0⟩
  let e : Block.Addr := ⟨.r10, 0⟩
  let d : Block.Addr := ⟨.r11, 0⟩
  let v := (Reg64.r10, Reg64.r11)
  let isErr {α : Type} : Except String α → Bool := fun x => match x with | .error _ => true | .ok _ => false
  [("load16 release", isErr (libCall (.load16 o .release))),
   ("load16 acq_rel", isErr (libCall (.load16 o .acqRel))),
   ("store16 acquire", isErr (libCall (.store16 o v .acquire))),
   ("store16 consume", isErr (libCall (.store16 o v .consume))),
   ("store16 acq_rel", isErr (libCall (.store16 o v .acqRel))),
   ("cas16 failure release", isErr (libCall (.compareExchange16 o e v .seqCst .release))),
   ("cas16 failure acq_rel", isErr (libCall (.compareExchange16 o e v .seqCst .acqRel))),
   ("cas16 failure stronger", isErr (libCall (.compareExchange16 o e v .relaxed .seqCst))),
   ("cas16 failure stronger (release/acquire)",
     isErr (libCall (.compareExchange16 o e (.r11, .rbx) .release .acquire))),
   ("cas16 slot overlaps object", isErr (libCall (.compareExchange16 o ⟨.rax, 8⟩ (.r11, .rbx) .seqCst .seqCst))),
   ("load release", isErr (libCall (.load 24 o e .release))),
   ("store acquire", isErr (libCall (.store 24 o e .acquire))),
   ("cas failure stronger", isErr (libCall (.compareExchange 24 o e d .acquire .seqCst))),
   ("cas slot overlaps object", isErr (libCall (.compareExchange 24 o ⟨.rax, 16⟩ d .seqCst .seqCst))),
   ("inline store acquire", isErr (store .W64 .acquire obj .rsi)),
   ("inline store consume", isErr (store .W64 .consume obj .rsi)),
   ("inline store acq_rel", isErr (store .W64 .acqRel obj .rsi)),
   ("generic size 2^64", isErr (libCall (.load (2 ^ 64 + 24) o e .relaxed))),
   ("generic cas size 2^64", isErr (libCall (.compareExchange (2 ^ 64) o e d .relaxed .relaxed))),
   -- the modulo cases asserted on `overlap` itself: their displacements of `2^64` would fail
   -- `shapeOk` at the displacement check alone
   ("cas16 slot at displacement 2^64 (the object's address) overlaps",
     (LibSpec.compareExchange16 o ⟨.rax, 2 ^ 64⟩ (.r11, .rbx) .seqCst .seqCst).overlap),
   ("cas16 slot 8 below the object, modulo 2^64, overlaps",
     (LibSpec.compareExchange16 ⟨.rax, 2 ^ 64⟩ ⟨.rax, -8⟩ (.r11, .rbx) .seqCst .seqCst).overlap),
   ("generic exchange result at displacement 2^64 (the object's address) overlaps",
     (LibSpec.exchange 24 o e ⟨.rax, 2 ^ 64⟩ .seqCst).overlap),
   -- aliased buffers of the generic calls (every pair that must be disjoint) and of cas16
   ("load into the object", isErr (libCall (.load 24 o o .relaxed))),
   ("load into a buffer 8 above the object", isErr (libCall (.load 24 o ⟨.rax, 8⟩ .relaxed))),
   ("store from the object", isErr (libCall (.store 24 o o .relaxed))),
   ("store from a buffer 8 below the object", isErr (libCall (.store 24 o ⟨.rax, -8⟩ .relaxed))),
   ("exchange: result is the object", isErr (libCall (.exchange 24 o e o .seqCst))),
   ("exchange: value is the object", isErr (libCall (.exchange 24 o o d .seqCst))),
   ("exchange: result is the value", isErr (libCall (.exchange 24 o e e .seqCst))),
   ("exchange: result overlaps the value", isErr (libCall (.exchange 24 o e ⟨.r10, 23⟩ .seqCst))),
   ("cas: desired is the object", isErr (libCall (.compareExchange 24 o e o .seqCst .seqCst))),
   ("cas: desired is the expected slot",
     isErr (libCall (.compareExchange 24 o e e .seqCst .seqCst))),
   ("cas: expected slot is the object", isErr (libCall (.compareExchange 24 o o d .seqCst .seqCst))),
   ("cas16: expected slot is the object",
     isErr (libCall (.compareExchange16 o o (.r11, .rbx) .seqCst .seqCst))),
   ("overlap modulo 2^64: displacements 0 and 2^64", LibSpec.visiblyOverlap o ⟨.rax, 2 ^ 64⟩ 16),
   ("overlap modulo 2^64: displacements 0 and 2^64 - 8",
     LibSpec.visiblyOverlap o ⟨.rax, 2 ^ 64 - 8⟩ 16),
   ("overlap: slot 8 below", LibSpec.visiblyOverlap o ⟨.rax, -8⟩ 16),
   ("no overlap: slot 16 above", !LibSpec.visiblyOverlap o ⟨.rax, 16⟩ 16),
   ("no overlap: slot 16 below", !LibSpec.visiblyOverlap o ⟨.rax, -16⟩ 16),
   ("shape proof: slot displacement 2^40 (out of range, not overlapping), object encodable",
     !(LibSpec.compareExchange16 o ⟨.rax, 2 ^ 40⟩ (.r11, .rbx) .seqCst .seqCst).shapeOk),
   ("  ... the same pair does not overlap", !LibSpec.visiblyOverlap o ⟨.rax, 2 ^ 40⟩ 16),
   ("shape proof: generic cas, desired value at displacement -2^31 - 1",
     !(LibSpec.compareExchange 24 o e ⟨.r11, -2 ^ 31 - 1⟩ .seqCst .seqCst).shapeOk),
   ("displacement 2^31 in the shape proof", !(LibSpec.load16 ⟨.rax, 2 ^ 31⟩ .relaxed).shapeOk)] ++
  -- and the valid ones are accepted
  [("generic size 2^64 - 1 accepted", !isErr (libCall (.load (2 ^ 64 - 1) o e .relaxed))),
   ("generic cas size 2^64 - 1 accepted",
     !isErr (libCall (.compareExchange (2 ^ 64 - 1) o e d .relaxed .relaxed))),
   ("cas16 acq_rel/acquire accepted", !isErr (libCall (.compareExchange16 o e (.r11, .rbx) .acqRel .acquire))),
   ("cas16 slot after object accepted", !isErr (libCall (.compareExchange16 o ⟨.rax, 16⟩ (.r11, .rbx) .seqCst .relaxed))),
   ("exchange: adjacent buffers on one base accepted",
     !isErr (libCall (.exchange 24 o ⟨.rax, 24⟩ ⟨.rax, -24⟩ .seqCst))),
   ("load of 0 bytes into the object accepted (nothing to overlap)",
     !isErr (libCall (.load 0 o o .relaxed))),
   ("exchange16 has one memory operand", !(LibSpec.exchange16 o v .seqCst).overlap)]

def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: atomics-gen OUTDIR"; return 2
  let fs := narrow ++ wide ++ lib16Fns ++ libFns
  let p := program fs
  let errs := checkAll p ++ (mustReject.filter (!·.2)).map (fun (n, _) => s!"not rejected: {n}") ++
    casPairErrors
  unless errs.isEmpty do
    for e in errs.take 20 do IO.eprintln s!"atomics-gen: {e}"
    return 1
  let mut hdr := "/* Generated by atomics-gen. */\n"
  for f in fs do hdr := hdr ++ s!"extern void {f.name}(void);\n"
  hdr := hdr ++ s!"#define LXA_NFNS {fs.length}\n"
  hdr := hdr ++ "static const struct lxa_fn lxa_fns[] = {\n"
  for f in fs do
    hdr := hdr ++ s!"  \{\"{f.name}\", {f.kind.code}, {f.size}, {ordCode f.ord}, " ++
      s!"{RmwOp.code f.op}, {f.lib}, (void (*)(void)){f.name}},\n"
  hdr := hdr ++ "};\n"
  IO.FS.createDirAll out
  -- Under `LXA_PEEPHOLE`, through the checked peephole pass (`check` for the same target).
  ElfOut.writeProgram (out ++ "/atomics") (← peepholeChecked { codeModel := cm, features := [.cx16] } p)
  IO.FS.writeFile (out ++ "/atomics_table.h") hdr
  return 0

end AtomicsGen

def main (args : List String) : IO UInt32 := AtomicsGen.main args
