/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Atomic.Code
import AArch64Asm.Interface

/-!
# AArch64 atomics harness: generator

`a64-atomics-gen SEED OUTDIR` (milestone 20, step 20.20a; `tests/aarch64/atomics/run.sh`,
`compare.sh` and `litmus.sh`) writes, in `OUTDIR`:

* `matrix.txt`: the coverage matrix, one row per request the checked constructor `inlineBlock`
  accepts, over the whole cross product of operations, sizes 1, 2, 4 and 8, success orders,
  failure orders (compare-exchange only) and the paths `baseline`, `rcpc` and `lse`. Every
  refusal must be an order refusal (`InlineSpec.ordersOk`), or the generator fails. `run.sh`
  compares the file with the checked-in `tests/aarch64/atomics/matrix.txt` and with
  `matrix.py rows`, the independent C11 enumeration.
* `atomics.s`: per row, the function `lxa_a_<id>`: the block's code and `ret`, checked as a program
  of its own (`AArch64Asm.emit`, PIE) with exactly the row path's features. Its registers are
  drawn from `SEED`, distinct, from `x0`–`x29`; the driver sets them through
  `tests/aarch64/atomics/call.S`.
* `atomics_forced.s`: per weak compare-exchange row on an exclusive path, `lxa_f_<id>`: the block
  with a `clrex` just before its one store-exclusive (which then always fails) and, at the fail
  label, a store of the poison register `xP` to the expected slot before the writeback. The
  slot holds the observation afterwards only if the writeback ran.
* `atomics_retry.s`: per row whose block is an exclusive retry loop (every exclusive block but the
  weak compare-exchange, whose failed store exits), `lxa_r_<id>`: the block with
  `cbz xK, inj; mov wK, #0; str{b,h} xI, [a]; clrex; inj:` just before its one store-exclusive,
  so that with `xK` nonzero the first attempt writes the interference value `xI` to the object
  and fails, and the retry sees it.
* `atomics_table.h`: the driver's table (`struct arow`, defined in `driver.c`): per row its id,
  the three functions, the operation, size, orders, path, the role registers (address, expected
  slot, value, result; -1 where absent), the poison, counter and interference registers, the
  declared clobber mask, whether the flags are clobbered, and the byte offset in `lxa_a_<id>` of
  the first LSE or `ldapr` instruction (-1 if none).

The test-only copies are printed and checked like the blocks (the instruction checker, the
path's features), but they are not `InlineBlock`s: the conformance rule, which they break on
purpose, is not theirs. Each insertion point must occur exactly once in the block, or the
generator fails.

The generator also checks, for every row, that the block requested on `lse+rcpc` with the same
registers has the same code, clobbers and role registers as on the one path whose feature the
operation reads (`rcpc` for loads, `lse` for exchange, `fetch_op` and compare-exchange, and the
baseline for stores and fences), and that the row's own path gives that code too when it is not
the path read: each operation reads one feature only (D1 of `m2020a-design.md`).
-/

open Kraken.AArch64 VerifiedAsm AArch64Asm AArch64Asm.Atomic
open Emit (ins)

namespace A64AtomicsGen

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

/-! ## Registers -/

instance : Inhabited XReg := ⟨.X0⟩

/-- The registers the driver sets: `x0`–`x29`. -/
def regs : List XReg :=
  [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15, .X16,
   .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29]

def regIdx (r : XReg) : Nat := (regs.idxOf? r).getD 99

/-- `n` distinct registers, in random order (a partial Fisher–Yates shuffle). -/
def drawRegs (n : Nat) : Rand (List XReg) := do
  let mut pool := regs.toArray
  let mut out := #[]
  for _ in [0:n] do
    let i ← below pool.size
    out := out.push pool[i]!
    pool := pool.eraseIdxIfInBounds i
  return out.toList

def mask (rs : List XReg) : Nat := rs.foldl (fun m r => m ||| (1 <<< regIdx r)) 0

/-! ## Rows -/

inductive Op where
  | load | store | exchange | fetch (op : RmwOp) | cas (weak : Bool) | fence
  deriving DecidableEq, Inhabited

def Op.all : List Op :=
  [.load, .store, .exchange] ++ RmwOp.all.map .fetch ++ [.cas false, .cas true, .fence]

def Op.name : Op → String
  | .load => "load" | .store => "store" | .exchange => "exchange"
  | .fetch op => s!"fetch_{op.name}"
  | .cas weak => if weak then "cas_weak" else "cas_strong"
  | .fence => "fence"

/-- The driver's operation code: load 0, store 1, exchange 2, fetch_op 3, compare-exchange 4,
fence 5. -/
def Op.code : Op → Nat
  | .load => 0 | .store => 1 | .exchange => 2 | .fetch _ => 3 | .cas _ => 4 | .fence => 5

def RmwOp.code : RmwOp → Nat
  | .add => 0 | .sub => 1 | .and => 2 | .or => 3 | .xor => 4 | .nand => 5

def ordCode (o : Order) : Nat := (Order.all.idxOf? o).getD 99

/-- The matrix's paths, in its order. -/
def paths : List Path := [{}, { rcpc := true }, { lse := true }]

def pathCode (p : Path) : Nat := (paths.idxOf? p).getD 99

/-- The path whose feature the operation reads. -/
def readPath : Op → Path
  | .load => { rcpc := true }
  | .store | .fence => {}
  | _ => { lse := true }

structure Row where
  path : Path
  op : Op
  width : Option Width
  success : Order
  failure : Option Order
  deriving Inhabited

def optName {α : Type} (f : α → String) : Option α → String
  | some a => f a
  | none => "-"

def Row.sizeName (r : Row) : String := optName (fun w => toString w.bytes) r.width

/-- The row's line in `matrix.txt`. -/
def Row.line (r : Row) : String :=
  s!"{r.op.name} {r.sizeName} {r.success.name} {optName Order.name r.failure} {r.path.name}"

def Row.id (r : Row) : String :=
  s!"{r.op.name}.{r.sizeName}.{r.success.name}.{optName Order.name r.failure}.{r.path.name}"

/-- The symbol suffix: the id's fields, `-` omitted, joined by `_`. -/
def Row.sym (r : Row) : String :=
  "_".intercalate ([r.op.name, r.sizeName, r.success.name, optName Order.name r.failure,
    r.path.name].filter (· != "-"))

/-- The role registers of a request: address, expected slot, value, result, and the other
scratch registers, in the request's order. -/
structure Regs where
  a : XReg := .X0
  e : XReg := .X1
  v : XReg := .X2
  r : XReg := .X3
  t : XReg := .X4
  st : XReg := .X5
  exp : XReg := .X6
  obs : XReg := .X7
  /-- The test-only registers: poison, counter, interference. -/
  p : XReg := .X8
  k : XReg := .X9
  i : XReg := .X10

def Regs.ofList : List XReg → Regs
  | [a, e, v, r, t, st, exp, obs, p, k, i] => { a, e, v, r, t, st, exp, obs, p, k, i }
  | _ => {}

structure Labels where
  retry : Kraken.Label
  fail : Kraken.Label
  done : Kraken.Label
  inj : Kraken.Label

def labelsFor (n : Nat) : Labels :=
  { retry := s!".La{n}_retry", fail := s!".La{n}_fail", done := s!".La{n}_done",
    inj := s!".La{n}_inj" }

/-- The row's request on path-independent registers and labels. -/
def Row.spec (row : Row) (g : Regs) (l : Labels) : InlineSpec :=
  let w := row.width.getD .b8
  match row.op with
  | .load => .load w row.success g.a g.r
  | .store => .store w row.success g.a g.v
  | .exchange => .exchange w row.success g.a g.v g.r g.st l.retry
  | .fetch op => .fetchOp w op row.success g.a g.v g.r g.t g.st l.retry
  | .cas weak => .compareExchange w weak row.success (row.failure.getD .relaxed) g.a g.e g.v
      g.exp g.obs g.st g.r l.retry l.fail l.done
  | .fence => .fence row.success

/-- The whole cross product the generator tries, in the matrix's order: path, operation, size,
success order, failure order. -/
def candidates : List Row :=
  paths.flatMap fun p => Op.all.flatMap fun op =>
    let widths : List (Option Width) := if op == .fence then [none] else Width.all.map some
    widths.flatMap fun w => Order.all.flatMap fun s =>
      let fs : List (Option Order) := match op with
        | .cas _ => Order.all.map some
        | _ => [none]
      fs.map fun f => { path := p, op, width := w, success := s, failure := f }

/-! ## The program text -/

def text (c : Code) : List String := c.map Print.directive

/-- The first word of a directive's text (the mnemonic). -/
def mnemonic (d : Directive) : String :=
  ((String.ofList ((Print.directive d).toList.dropWhile Char.isWhitespace)).splitOn " ").headD ""

def isStoreExcl (d : Directive) : Bool :=
  ["stxr", "stxrb", "stxrh", "stlxr", "stlxrb", "stlxrh"].contains (mnemonic d)

/-- The instruction classes the SIGILL check looks for: LSE (FEAT_LSE) and `ldapr` (FEAT_LRCPC). -/
def faultClass (d : Directive) : Bool :=
  let m := mnemonic d
  m.startsWith "ldapr" || m.startsWith "swp" || m.startsWith "cas" ||
    ["ldadd", "ldclr", "ldeor", "ldset"].any fun p => m.startsWith p

def isInstr : Directive → Bool
  | .instr _ => true
  | _ => false

/-- The byte offset of the first faulting-class instruction after the function's label, or -1. -/
def faultOffset (c : Code) : Int :=
  match c.findIdx? faultClass with
  | some i => 4 * (((c.take i).filter isInstr).length : Int)
  | none => -1

def fnSym (name : String) : Symbol :=
  { name, type := .function, definition := some (.atLabel (.untilLabel s!".Lend_{name}")) }

/-- The function `name`: `code` and `ret`, as a program of its own. -/
def program (code : Code) (name : String) : AArch64Asm.Program :=
  let body := [Item.align 2 .explicit, Item.kraken (A := aarch64) (.label name)] ++
    code.map (Item.kraken (A := aarch64)) ++
    [Item.kraken (A := aarch64) Frame.retInstr,
     Item.kraken (A := aarch64) (.label s!".Lend_{name}")]
  { sections := [{ name := .text, items := body }], symbols := [fnSym name] }

def emitFn (p : Path) (code : Code) (name : String) : Except String String :=
  match AArch64Asm.emit { codeModel := .pie, features := p.features } (program code name) with
  | .ok s => .ok s
  | .error es => .error (s!"{name}: check: " ++ "; ".intercalate (es.toList.take 5 |>.map toString))

/-- Insert `ins` before the one directive satisfying `at`; an error unless there is exactly one. -/
def insertBefore (what : String) (at? : Directive → Bool) (new : Code) (c : Code) :
    Except String Code :=
  match (c.zipIdx.filter fun (d, _) => at? d) with
  | [(_, i)] => .ok (c.take i ++ new ++ c.drop i)
  | xs => .error s!"{what}: {xs.length} insertion points, not 1"

/-- The forced weak failure's copy (see the module documentation). -/
def forcedCopy (w : Width) (g : Regs) (l : Labels) (c : Code) : Except String Code := do
  let c ← insertBefore "forced: the store-exclusive" isStoreExcl [ins .CLREX] c
  -- The poison store goes just after the fail label, before the writeback: inserted before the
  -- directive that follows the label.
  let isFail (d : Directive) : Bool := match d with | .label x => x == l.fail | _ => false
  match c.zipIdx.filter (fun (d, _) => isFail d) with
  | [(_, i)] => .ok (c.take (i + 1) ++ [strW w g.p g.e] ++ c.drop (i + 1))
  | xs => .error s!"forced: the fail label: {xs.length} insertion points, not 1"

/-- The injected retry's copy (see the module documentation). -/
def retryCopy (w : Width) (g : Regs) (l : Labels) (c : Code) : Except String Code :=
  insertBefore "retry: the store-exclusive" isStoreExcl
    [ins (.CBZ (Atomic.reg .W64 g.k) (.label l.inj)), movImm g.k 0, strW w g.i g.a, ins .CLREX,
     .label l.inj] c

/-! ## The generator -/

structure Out where
  rows : Array Row := #[]
  matrix : String := ""
  atomics : String := ""
  forced : String := ""
  retry : String := ""
  decls : String := ""
  entries : String := ""

def regC (r : Option XReg) : String := match r with
  | some r => toString (regIdx r)
  | none => "-1"

def bit (b : Bool) : Nat := if b then 1 else 0

/-- The checks and outputs of one accepted row. -/
def doRow (o : Out) (n : Nat) (row : Row) (g : Regs) : Except String Out := do
  let l := labelsFor n
  let s := row.spec g l
  let b ← (inlineBlock row.path s).mapError (s!"{row.id}: refused: " ++ ·)
  -- D1: lse+rcpc and the path read give the row's code, clobbers and roles.
  let both ← (inlineBlock { lse := true, rcpc := true } s).mapError (s!"{row.id}: lse+rcpc: " ++ ·)
  let rd ← (inlineBlock (readPath row.op) s).mapError (s!"{row.id}: read path: " ++ ·)
  let same (x y : InlineBlock) : Bool :=
    text x.prog == text y.prog && x.clobbers.xregs == y.clobbers.xregs &&
      x.clobbers.nzcv == y.clobbers.nzcv && x.clobbers.excl == y.clobbers.excl &&
      x.spec.roles x.path == y.spec.roles y.path
  unless same both rd do throw s!"{row.id}: lse+rcpc differs from {(readPath row.op).name}"
  let ownRead : Path := { lse := row.path.lse && (readPath row.op).lse,
                          rcpc := row.path.rcpc && (readPath row.op).rcpc }
  let own ← (inlineBlock ownRead s).mapError (s!"{row.id}: own read path: " ++ ·)
  unless same b own do throw s!"{row.id}: {row.path.name} differs from {ownRead.name}"
  -- The function and the test-only copies.
  let w := row.width.getD .b8
  let fn := s!"lxa_a_{row.sym}"
  let src ← emitFn row.path b.prog fn
  let forcedRow := (match row.op with | .cas true => true | _ => false) && !row.path.lse
  let excl := b.clobbers.excl && (match row.op with | .cas true => false | _ => true)
  let mut o := { o with rows := o.rows.push row, matrix := o.matrix ++ row.line ++ "\n",
                         atomics := o.atomics ++ src }
  let mut ff := "0"
  if forcedRow then
    let c ← forcedCopy w g l b.prog
    o := { o with forced := o.forced ++ (← emitFn row.path c s!"lxa_f_{row.sym}") }
    ff := s!"lxa_f_{row.sym}"
  let mut rf := "0"
  if excl then
    let c ← retryCopy w g l b.prog
    o := { o with retry := o.retry ++ (← emitFn row.path c s!"lxa_r_{row.sym}") }
    rf := s!"lxa_r_{row.sym}"
  let ra : Option XReg := if row.op == .fence then none else some g.a
  let re : Option XReg := match row.op with | .cas _ => some g.e | _ => none
  let rv : Option XReg := match row.op with
    | .load | .fence => none
    | _ => some g.v
  let rr : Option XReg := match row.op with
    | .store | .fence => none
    | _ => some g.r
  let rmw := match row.op with | .fetch op => RmwOp.code op | _ => 0
  let weak := match row.op with | .cas weak => bit weak | _ => 0
  let decl := s!"extern void {fn}(void);\n" ++
    (if ff != "0" then s!"extern void {ff}(void);\n" else "") ++
    (if rf != "0" then s!"extern void {rf}(void);\n" else "")
  let entry := s!"  \{\"{row.id}\", {fn}, {ff}, {rf}, {row.op.code}, {rmw}, " ++
    s!"{(row.width.map Width.bytes).getD 0}, {ordCode row.success}, " ++
    s!"{(row.failure.map ordCode).getD 0}, {pathCode row.path}, {weak}, " ++
    s!"{regC ra}, {regC re}, {regC rv}, {regC rr}, {regIdx g.p}, {regIdx g.k}, {regIdx g.i}, " ++
    s!"{mask b.clobbers.xregs}u, {bit b.clobbers.nzcv}, {faultOffset b.prog}},\n"
  return { o with decls := o.decls ++ decl, entries := o.entries ++ entry }

def note : String := "\t.section .note.GNU-stack,\"\",@progbits\n"

def main (args : List String) : IO UInt32 := do
  let [seedS, out] := args
    | IO.eprintln "usage: a64-atomics-gen SEED OUTDIR"; return 2
  let some seed := seedS.toNat? | IO.eprintln "a64-atomics-gen: bad seed"; return 2
  -- Legality: the accepted candidates, on fixed distinct registers; only order refusals.
  let legal ← candidates.filterM fun row => do
    let s := row.spec {} (labelsFor 0)
    match inlineBlock row.path s with
    | .ok _ => return true
    | .error e =>
      if s.ordersOk then
        IO.eprintln s!"a64-atomics-gen: {row.id}: refused for another reason than orders: {e}"
        IO.Process.exit 1
      return false
  -- Registers: 11 distinct registers per row (roles first, then poison, counter, interference).
  let draws := Id.run ((legal.mapM fun _ => drawRegs 11).run' (UInt64.ofNat (2 * seed + 1)))
  let mut o : Out := {}
  for ((row, g), n) in (legal.zip draws).zipIdx do
    match doRow o n row (Regs.ofList g) with
    | .ok o' => o := o'
    | .error e => IO.eprintln s!"a64-atomics-gen: {e}"; return 1
  IO.FS.createDirAll out
  IO.FS.writeFile (out ++ "/matrix.txt") o.matrix
  IO.FS.writeFile (out ++ "/atomics.s") (o.atomics ++ note)
  IO.FS.writeFile (out ++ "/atomics_forced.s") (o.forced ++ note)
  IO.FS.writeFile (out ++ "/atomics_retry.s") (o.retry ++ note)
  IO.FS.writeFile (out ++ "/atomics_table.h")
    ("/* Generated by a64-atomics-gen. */\n" ++ o.decls ++
     s!"#define ATOMICS_NROWS {o.rows.size}\n" ++
     "static const struct arow atomics_rows[] = {\n" ++ o.entries ++ "};\n")
  return 0

end A64AtomicsGen

def main (args : List String) : IO UInt32 := A64AtomicsGen.main args
