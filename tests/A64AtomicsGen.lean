/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Atomic.Mapping
import AArch64Asm.Interface

/-!
# The AArch64 atomics gates' generator (`lake exe a64-atomics-gen OUTDIR`)

The shared generator of the narrow atomics gates (milestone 20, step 20.20a;
`docs/ASM-aarch64.md`, "The narrow atomics gate"). It writes, in `OUTDIR`:

* `atomics.s` and `atomics_table.h`, for `tests/aarch64/atomics/run.sh` and `caller.c`: one
  function `lxa_<family>_<width>` per width (1, 2, 4, 8) and lowering family (`families`, 21 a
  width), and the three fence functions. Each is the `inlineBlock` request's code and `ret`,
  checked as a program of its own (`AArch64Asm.emit`, PIE) with exactly its path's features.
  Its registers are AAPCS64 argument and scratch registers (`callRegs`), so `caller.c` calls it
  through the family's C prototype: `atomics_table.h` declares it and stores it in a pointer
  of exactly that type. The table also gives each function's kind, operation, width, the
  features its code needs (`Mapping.Shape.features`) and the byte offset of its first
  instruction that needs one (`Mapping.Shape.firstFeatureByte`, or -1). Both come from the shape table, which `checks_iff` and `firstFeatureByte_eq` prove are the
  checker's requirement and the code's offset; nothing here recomputes them from the text.
* `litmus.s` and `litmus.txt`, for the ordering gate (`tests/aarch64/atomics/litmus.sh` and
  `litmus.c`): the kernels of its 8-byte roster and of its two relaxed controls (`ltests`), each
  test's blocks `inlineBlock` requests checked the same way.

Each family's key is in the roster (`families_legal`, by `decide`), and the generator requires
the request it builds to have that key (`keyOf`) and to be accepted; otherwise it fails with
exit 1. Its trusted part is what lies outside the proved blocks: the wrapper's `ret`, the
GNU-stack note, the table, the kernels' loop, and the choice of one key per family.
-/

open Kraken.AArch64 VerifiedAsm AArch64Asm AArch64Asm.Atomic

namespace A64AtomicsGen

/-! ## The families -/

/-- The lowering families at width `w`: each one's name and key. -/
def families (w : Width) : List (String × Key) :=
  let k (op : Op) (o : Order) (p : Path := {}) (f : Option Order := none) : Key :=
    { op, width := some w, order := o, failure := f, path := p }
  let lse : Path := { lse := true }
  [("ldr", k .load .relaxed), ("ldar", k .load .seqCst), ("ldapr", k .load .acquire { rcpc := true }),
   ("str", k .store .relaxed), ("stlr", k .store .seqCst),
   ("xchg_x", k .exchange .seqCst), ("swp", k .exchange .seqCst lse)] ++
  (RmwOp.all.map fun op => (s!"f{op.name}_x", k (.fetch op) .seqCst)) ++
  [("ldadd", k (.fetch .add) .seqCst lse), ("ldadd_neg", k (.fetch .sub) .seqCst lse),
   ("ldclr_mvn", k (.fetch .and) .seqCst lse), ("ldset", k (.fetch .or) .seqCst lse),
   ("ldeor", k (.fetch .xor) .seqCst lse),
   ("cas_x", k .casStrong .seqCst {} (some .seqCst)), ("casw_x", k .casWeak .seqCst {} (some .seqCst)),
   ("cas", k .casStrong .seqCst lse (some .seqCst))]

def fences : List (String × Key) :=
  [.relaxed, .acquire, .seqCst].map fun o =>
    (s!"fence_{o.name}", { op := .fence, width := none, order := o, failure := none, path := {} })

/-- Every function: the families at each width, then the fences. -/
def all : List (String × Key) :=
  (Width.all.flatMap fun w => (families w).map fun (n, k) => (s!"{n}_{w.bytes}", k)) ++ fences

theorem families_legal : ∀ f ∈ all, C11.legal f.2 = true := by decide

theorem all_length : all.length = 87 := by decide

/-! ## Requests -/

/-- The role registers of a request. -/
structure Regs where
  a : XReg
  e : XReg := .X2
  v : XReg
  r : XReg := .X0
  t : XReg := .X9
  st : XReg := .X10
  exp : XReg := .X9
  obs : XReg := .X10

/-- `caller.c`'s registers (AAPCS64): a load's object in `x1` and result in `x0`; a store's object
in `x0` and value in `x1`; an exchange's or fetch operation's object `x1`, value `x2`, result
`x0`; a compare-exchange's object `x1`, expected slot `x2`, desired `x3`, result `x0`. The scratch
registers are `x9`–`x11`. -/
def callRegs : Op → Regs
  | .load => { a := .X1, v := .X1 }
  | .store => { a := .X0, v := .X1 }
  | .casStrong | .casWeak => { a := .X1, v := .X3, st := .X11 }
  | _ => { a := .X1, v := .X2 }

/-- The request of key `k` on registers `g`, with labels `<pre>_r`, `<pre>_f` and `<pre>_d`. -/
def request (k : Key) (g : Regs) (pre : String) : InlineSpec :=
  let w := k.width.getD .b8
  let (r, f, d) := (s!"{pre}_r", s!"{pre}_f", s!"{pre}_d")
  match k.op with
  | .load => .load w k.order g.a g.r
  | .store => .store w k.order g.a g.v
  | .exchange => .exchange w k.order g.a g.v g.r g.st r
  | .fetch op => .fetchOp w op k.order g.a g.v g.r g.t g.st r
  | .casStrong | .casWeak =>
    .compareExchange w (k.op == .casWeak) k.order (k.failure.getD .relaxed) g.a g.e g.v g.exp
      g.obs g.st g.r r f d
  | .fence => .fence k.order

/-- The accepted block of key `k`, whose request has key `k`. -/
def block (k : Key) (g : Regs) (pre : String) : Except String InlineBlock := do
  let s := request k g pre
  unless keyOf k.path s == k do throw s!"{pre}: the request's key is not the family's"
  inlineBlock k.path s |>.mapError (s!"{pre}: refused: " ++ ·)

/-! ## Emission -/

def fnSym (name : String) : Symbol :=
  { name, type := .function, definition := some (.atLabel (.untilLabel s!".Lend_{name}")) }

/-- The function `name`: `code`, then `ret` unless `ret` is false, checked on path `p`. -/
def emitFn (p : Path) (code : Code) (name : String) : Except String String :=
  let body := [Item.align 2 .explicit, Item.kraken (A := aarch64) (.label name)] ++
    code.map (Item.kraken (A := aarch64)) ++
    [Item.kraken (A := aarch64) Frame.retInstr, Item.kraken (A := aarch64) (.label s!".Lend_{name}")]
  let prog : AArch64Asm.Program :=
    { sections := [{ name := .text, items := body }], symbols := [fnSym name] }
  (AArch64Asm.emit { codeModel := .pie, features := p.features } prog).mapError fun es =>
    s!"{name}: check: " ++ "; ".intercalate (es.toList.take 5 |>.map toString)

def note : String := "\t.section .note.GNU-stack,\"\",@progbits\n"

/-- The C type of a width's object. -/
def cty (k : Key) : String := s!"uint{8 * (k.width.getD .b8).bytes}_t"

/-- The kind `caller.c` reads (load 0, store 1, exchange 2, fetch 3, compare-exchange 4, fence 5),
the function's C prototype, and the member of `caller.c`'s `union call` of that exact type, which
the table initialises with the function (so a prototype of any other type does not compile). -/
def kind (k : Key) (fn : String) : Nat × String × String :=
  let n := (k.width.getD .b8).bytes
  match k.op with
  | .load => (0, s!"uint64_t {fn}(void *, const {cty k} *)", s!"ld{n}")
  | .store => (1, s!"void {fn}({cty k} *, uint64_t)", s!"st{n}")
  | .exchange => (2, s!"uint64_t {fn}(void *, {cty k} *, uint64_t)", s!"rmw{n}")
  | .fetch _ => (3, s!"uint64_t {fn}(void *, {cty k} *, uint64_t)", s!"rmw{n}")
  | .casStrong | .casWeak => (4, s!"uint64_t {fn}(void *, {cty k} *, {cty k} *, uint64_t)", s!"cas{n}")
  | .fence => (5, s!"void {fn}(void)", "fence")

def rmwCode : RmwOp → Nat
  | .add => 0 | .sub => 1 | .and => 2 | .or => 3 | .xor => 4 | .nand => 5

/-- One function's assembly and its table line. -/
def function (name : String) (k : Key) : Except String (String × String × String) := do
  let fn := s!"lxa_{name}"
  let b ← block k (callRegs k.op) s!".L{name}"
  let src ← emitFn b.path b.prog fn
  let sh := Mapping.shapeOf b.path b.spec
  let feats := (if sh.features.contains .lse then 1 else 0) + (if sh.features.contains .rcpc then 2 else 0)
  let ffb : Int := match sh.firstFeatureByte with | some n => n | none => -1
  let (kd, proto, mem) := kind k fn
  let op := match k.op with | .fetch op => rmwCode op | _ => 0
  let weak := if k.op == .casWeak then 1 else 0
  let line := s!"  \{\"{name}\", \{.{mem} = {fn}}, (const void *)(uintptr_t){fn}, {kd}, {op}, {weak}, " ++
    s!"{(k.width.map Width.bytes).getD 0}, {feats}, {ffb}},\n"
  return (src, s!"{proto};\n", line)

/-! ## The litmus kernels

Each test is a pair of kernels `void k(const struct kargs *)` (one for a store-buffering test,
whose threads are symmetric): one loop over the round's K instances in the visiting order,
recording `K - j` at step j in the instance's slot of the thread's order record, pacing, and
then the instance's accesses, the blocks of the test's requests between plain 8-byte data
accesses. `struct kargs` is eight 8-byte words: `mine`, `other`, the visiting order, K,
the two result arrays, the order record, then the delay at 48 and `vals` at 64 (#172's
layout). -/

/-- One ordered access of a kernel. -/
structure LOp where
  op : Op
  ord : Order

structure LTest where
  name : String
  mp : Bool
  paths : List Path
  /-- The MP writer's accesses (after the data store), or each SB thread's. -/
  w : List LOp
  /-- The MP reader's accesses (before the data load). -/
  r : List LOp := []

/-- The ordering roster at 8 bytes: five message-passing and four store-buffering cases, then the
two relaxed controls. -/
def ltests : List LTest := [
  { name := "mp.sl", mp := true, paths := [{}, { rcpc := true }],
    w := [⟨.store, .release⟩], r := [⟨.load, .acquire⟩] },
  { name := "mp.xf", mp := true, paths := [{}, { lse := true }],
    w := [⟨.exchange, .release⟩], r := [⟨.fetch .add, .acquire⟩] },
  { name := "mp.f", mp := true, paths := [{}],
    w := [⟨.fence, .release⟩, ⟨.store, .relaxed⟩], r := [⟨.load, .relaxed⟩, ⟨.fence, .acquire⟩] },
  { name := "sb.sc", mp := false, paths := [{}], w := [⟨.store, .seqCst⟩, ⟨.load, .seqCst⟩] },
  { name := "sb.x", mp := false, paths := [{}, { lse := true }],
    w := [⟨.exchange, .seqCst⟩, ⟨.load, .seqCst⟩] },
  { name := "sb.f", mp := false, paths := [{}],
    w := [⟨.store, .relaxed⟩, ⟨.fence, .seqCst⟩, ⟨.load, .relaxed⟩] },
  -- The matched relaxed controls, whose relaxed outcome is allowed: `str; str` / `ldr; ldr` and
  -- `str; ldr`.
  { name := "mp.plain", mp := true, paths := [{}], w := [⟨.store, .relaxed⟩], r := [⟨.load, .relaxed⟩] },
  { name := "sb.plain", mp := false, paths := [{}], w := [⟨.store, .relaxed⟩, ⟨.load, .relaxed⟩] }
]

/-- The kernels' role registers: on the location the thread stores (and the MP flag), and, for an
SB thread's load, on the other location. The loop keeps to `x0`, `x9`–`x11` and `x19`–`x28`. -/
def writeRegs : Regs :=
  { a := .X1, e := .X2, v := .X3, r := .X4, t := .X5, st := .X6, exp := .X7, obs := .X8 }
def readRegs : Regs :=
  { a := .X10, e := .X2, v := .X13, r := .X12, t := .X14, st := .X15, exp := .X7, obs := .X8 }

/-- The text of one side's blocks, each checked as a function of its own on the path. -/
def sideText (p : Path) (sb : Bool) (ops : List LOp) (n : Nat) : Except String (List String) := do
  let mut out := []
  for (o, j) in ops.zipIdx do
    let k : Key := { op := o.op, width := if o.op == .fence then none else some .b8,
                     order := o.ord, failure := none, path := p }
    let b ← block k (if sb && o.op == .load then readRegs else writeRegs) s!".Lk{n + j}"
    discard <| emitFn p b.prog s!"lxa_lcheck_{n + j}"
    out := out ++ (b.prog.map Print.directive).map fun l =>
      if l.startsWith "\t" || l.endsWith ":" then l else "\t" ++ l
  return out

/-- A kernel: the loop around one instance's accesses (`body`). Per instance, `x1` is `mine[i]`,
`x10` is `other[i]`; `x11` starts at `vals`. -/
def kernel (name : String) (body : List String) : String :=
  let l := s!".Lk_{name}"
  "\n".intercalate ([
    s!"\t.globl {name}", s!"\t.type {name}, @function", "\t.p2align 2", s!"{name}:",
    "\tstp x29, x30, [sp, #-96]!", "\tmov x29, sp",
    "\tstp x19, x20, [sp, #16]", "\tstp x21, x22, [sp, #32]", "\tstp x23, x24, [sp, #48]",
    "\tstp x25, x26, [sp, #64]", "\tstp x27, x28, [sp, #80]",
    "\tldp x19, x20, [x0]", "\tldp x21, x22, [x0, #16]", "\tldp x23, x24, [x0, #32]",
    "\tldr x25, [x0, #48]", "\tldr x11, [x0, #64]", "\tldr x0, [x0, #56]", s!"\tcbz x22, {l}_end",
    s!"{l}_loop:", "\tldr x26, [x21], #8", "\tstr x22, [x0, x26, lsl #3]", "\tmov x28, x25",
    s!"{l}_pace:", s!"\tcbz x28, {l}_go", "\tnop", "\tsub x28, x28, #1", s!"\tb {l}_pace",
    s!"{l}_go:"] ++ body ++ [
    "\tsubs x22, x22, #1", s!"\tb.ne {l}_loop", s!"{l}_end:",
    "\tldp x19, x20, [sp, #16]", "\tldp x21, x22, [sp, #32]", "\tldp x23, x24, [sp, #48]",
    "\tldp x25, x26, [sp, #64]", "\tldp x27, x28, [sp, #80]", "\tldp x29, x30, [sp], #96",
    "\tret", s!"\t.size {name}, .-{name}"]) ++ "\n"

/-- The MP writer: the data store of the step's value (`x11` walks `vals`), then the blocks. -/
def mpWriter (blocks : List String) : List String :=
  ["\tldr x9, [x19, x26, lsl #3]", "\tldr x1, [x20, x26, lsl #3]", "\tldr x3, [x11], #8",
   "\tstr x3, [x9]"] ++ blocks

/-- The MP reader: the blocks, then the data load; both results stored whole (8 bytes). -/
def mpReader (blocks : List String) : List String :=
  ["\tldr x1, [x19, x26, lsl #3]", "\tldr x9, [x20, x26, lsl #3]", "\tmovz x3, #0"] ++ blocks ++
  ["\tldr x11, [x9]", "\tstr x4, [x23, x26, lsl #3]", "\tstr x11, [x24, x26, lsl #3]"]

def sbThread (blocks : List String) : List String :=
  ["\tldr x1, [x19, x26, lsl #3]", "\tldr x10, [x20, x26, lsl #3]", "\tldr x3, [x11], #8"] ++
  blocks ++ ["\tstr x12, [x23, x26, lsl #3]"]

/-- `litmus.s` and `litmus.txt` (per test: its name, `mp` or `sb`, and its two kernels). -/
def litmus : Except String (String × String) := do
  let mut asm := ""
  let mut list := ""
  let mut n := 0
  for t in ltests do
    for p in t.paths do
      let ws ← sideText p (!t.mp) t.w (100 * n)
      let rs ← if t.mp then sideText p false t.r (100 * n + 50) else pure []
      let k0 := s!"lxa_l{n}_0"
      let k1 := if t.mp then s!"lxa_l{n}_1" else k0
      asm := asm ++ kernel k0 (if t.mp then mpWriter ws else sbThread ws) ++
        (if t.mp then kernel k1 (mpReader rs) else "")
      list := list ++ s!"{t.name}@{p.name} {if t.mp then "mp" else "sb"} {k0} {k1}\n"
      n := n + 1
  return ("\t.arch_extension lse\n\t.arch_extension rcpc\n\t.text\n" ++ asm ++ note, list)

def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: a64-atomics-gen OUTDIR"; return 2
  let mut asm := ""
  let mut protos := ""
  let mut lines := ""
  for (name, k) in all do
    match function name k with
    | .ok (s, p, l) => asm := asm ++ s; protos := protos ++ p; lines := lines ++ l
    | .error e => IO.eprintln s!"a64-atomics-gen: {e}"; return 1
  let (lasm, llist) ← match litmus with
    | .ok r => pure r
    | .error e => IO.eprintln s!"a64-atomics-gen: litmus: {e}"; return 1
  IO.FS.createDirAll out
  IO.FS.writeFile (out ++ "/atomics.s") asm
  IO.FS.writeFile (out ++ "/atomics_table.h")
    ("/* Generated by a64-atomics-gen. */\n" ++ protos ++
     "static const struct fn FNS[] = {\n" ++ lines ++ "};\n")
  IO.FS.writeFile (out ++ "/litmus.s") lasm
  IO.FS.writeFile (out ++ "/litmus.txt") llist
  return 0

end A64AtomicsGen

def main (args : List String) : IO UInt32 := A64AtomicsGen.main args
