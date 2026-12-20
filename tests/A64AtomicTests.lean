/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Atomic.Code
import AArch64Asm.Linked
import A64LinkTests

/-!
# Unit tests of the AArch64 inline atomic blocks

`#guard`s, run at build time (`lake build A64AtomicTests`), on `AArch64Asm.Atomic.Code`
(milestone 20, step 20.15), through the checked constructor `inlineBlock`:

* **the emitted text** of every program shape, pinned in full;
* **the order and path selection**, over every width, order (pair) and path, against a table
  written out from the plan's narrow mapping and atomicsabi64's 128-bit table (`suffixes`);
* **the matrix** (`matrix`: every operation, width, order or legal order pair and path, the
  16-byte rows included): every block passes the program checker with exactly its path's
  features, and one that uses `lse` or `rcpc` is refused without it; it is resolver-free and
  label-closed; the registers it names are exactly its role registers, the registers it writes
  exactly its clobbers' (`Frame.Writes`), and its clobbers' flags and monitor exactly what its
  instructions touch;
* **every refusal**: every pair of role registers made equal (`atomicRegs`), with the
  registers a path does not use free to alias; every order C11 does not allow; duplicate and
  non-`.L` labels; odd and non-consecutive `casp` pairs on the `lse` path (and the same pairs
  accepted on the baseline);
* **the conformance of every exclusive loop** (`conformance`), on every path, the 16-byte rows
  included, by the stricter implementation rule of `docs/ASM-aarch64.md` ("Conformance"), and a mutation
  self-test showing that the check refuses each kind of violation.
-/

open VerifiedAsm AArch64Asm AArch64Asm.Atomic Kraken.AArch64 A64LinkTests
open VerifiedAsm.Atomic.Order

namespace A64AtomicTests

/-! ## Helpers -/

/-- The block's printed code, or the refusal. -/
def blk (p : Path) (s : InlineSpec) : List String :=
  match inlineBlock p s with
  | .ok b => text b.prog
  | .error e => ["error: " ++ e]

/-- The refusal's message, or `"ok"`. -/
def msg (p : Path) (s : InlineSpec) : String :=
  match inlineBlock p s with
  | .ok _ => "ok"
  | .error e => e

def accepted (p : Path) (s : InlineSpec) : Bool := msg p s == "ok"

def base : Path := {}
def lse : Path := { lse := true }
def rcpc : Path := { rcpc := true }
def both : Path := { lse := true, rcpc := true }

/-- The register pairs of the tests (even, as `casp` needs). -/
def p0 : Pair := ⟨.X0, .X1⟩
def p2 : Pair := ⟨.X2, .X3⟩
def p6 : Pair := ⟨.X6, .X7⟩
def p8 : Pair := ⟨.X8, .X9⟩
def p10 : Pair := ⟨.X10, .X11⟩
def p14 : Pair := ⟨.X14, .X15⟩

/-- The labels. -/
def lr : Kraken.Label := ".La_retry"
def lf : Kraken.Label := ".La_fail"
def ld : Kraken.Label := ".La_done"

/-! ## The requests of the tests

Each request names a distinct register in every field, so that renaming one register
(`rename`) makes exactly one pair of fields share a register. -/

def load (w : Width) (o : Order) : InlineSpec := .load w o .X20 .X0
def store (w : Width) (o : Order) : InlineSpec := .store w o .X20 .X2
def exchange (w : Width) (o : Order) : InlineSpec := .exchange w o .X20 .X2 .X0 .X5 lr
def fetchOp (w : Width) (op : RmwOp) (o : Order) : InlineSpec :=
  .fetchOp w op o .X20 .X2 .X0 .X8 .X5 lr
def cas (w : Width) (weak : Bool) (s f : Order) : InlineSpec :=
  .compareExchange w weak s f .X20 .X21 .X2 .X12 .X10 .X5 .X0 lr lf ld
def load16 (o : Order) : InlineSpec := .load16 o .X20 p0 .X5 lr
def store16 (o : Order) : InlineSpec := .store16 o .X20 p2 p0 p6 .X5 lr
def exchange16 (o : Order) : InlineSpec := .exchange16 o .X20 p2 p0 p6 .X5 lr
def fetchOp16 (op : RmwOp) (o : Order) : InlineSpec := .fetchOp16 op o .X20 p2 p0 p8 p6 .X5 lr
def cas16 (weak : Bool) (s f : Order) : InlineSpec :=
  .compareExchange16 weak s f .X20 .X21 p2 p14 p0 p8 .X5 .X12 lr ld

/-- Every legal order pair of a compare-exchange. -/
def casPairs : List (Order × Order) :=
  (Order.all.flatMap fun s => Order.all.map fun f => (s, f)).filter fun (s, f) => Order.casOk s f

#guard casPairs.length == 14

/-- **The matrix**: every operation at every width and allowed order (pair), the 16-byte rows
included. -/
def matrix : List InlineSpec :=
  (Width.all.flatMap fun w =>
    (Order.all.filter Order.loadOk).map (load w) ++
    (Order.all.filter Order.storeOk).map (store w) ++
    Order.all.map (exchange w) ++
    (RmwOp.all.flatMap fun op => Order.all.map (fetchOp w op)) ++
    ([false, true].flatMap fun weak => casPairs.map fun (s, f) => cas w weak s f)) ++
  Order.all.map .fence ++
  (Order.all.filter Order.loadOk).map load16 ++
  (Order.all.filter Order.storeOk).map store16 ++
  Order.all.map exchange16 ++
  (RmwOp.all.flatMap fun op => Order.all.map (fetchOp16 op)) ++
  ([false, true].flatMap fun weak => casPairs.map fun (s, f) => cas16 weak s f)

#guard matrix.length == 4 * (4 + 3 + 6 + 36 + 28) + 6 + 4 + 3 + 6 + 36 + 28

-- Every request of the matrix is accepted on every path.
#guard Path.all.all fun p => matrix.all (accepted p)

/-- The blocks of the matrix, on every path. -/
def blocks : List InlineBlock :=
  Path.all.flatMap fun p => matrix.filterMap fun s =>
    match inlineBlock p s with
    | .ok b => some b
    | .error _ => none

#guard blocks.length == 4 * matrix.length

/-! ## The emitted code -/

-- Loads: relaxed `ldr`, acquire `ldar` (`ldapr` with `rcpc`), seq_cst `ldar` everywhere.
#guard blk both (load .b1 .relaxed) == ["ldrb w0, [x20]"]
#guard blk both (load .b8 .relaxed) == ["ldr x0, [x20]"]
#guard blk base (load .b2 .acquire) == ["ldarh w0, [x20]"]
#guard blk lse (load .b2 .consume) == ["ldarh w0, [x20]"]
#guard blk rcpc (load .b4 .consume) == ["ldapr w0, [x20]"]
#guard blk both (load .b1 .acquire) == ["ldaprb w0, [x20]"]
#guard blk both (load .b8 .seqCst) == ["ldar x0, [x20]"]
-- Stores.
#guard blk both (store .b2 .relaxed) == ["strh w2, [x20]"]
#guard blk both (store .b4 .release) == ["stlr w2, [x20]"]
#guard blk both (store .b8 .seqCst) == ["stlr x2, [x20]"]
-- Exchange: the exclusive loop, and `swp`.
#guard blk base (exchange .b4 .acquire) ==
  [".La_retry:", "ldaxr w0, [x20]", "stxr w5, w2, [x20]", "cbnz w5, .La_retry"]
#guard blk rcpc (exchange .b8 .seqCst) ==
  [".La_retry:", "ldaxr x0, [x20]", "stlxr w5, x2, [x20]", "cbnz w5, .La_retry"]
#guard blk lse (exchange .b1 .release) == ["swplb w2, w0, [x20]"]
#guard blk lse (exchange .b8 .relaxed) == ["swp x2, x0, [x20]"]
-- fetch_op: the exclusive loop (nand on every path), and the LSE forms.
#guard blk base (fetchOp .b2 .add .relaxed) ==
  [".La_retry:", "ldxrh w0, [x20]", "add w8, w0, w2", "stxrh w5, w8, [x20]", "cbnz w5, .La_retry"]
#guard blk base (fetchOp .b8 .sub .acqRel) ==
  [".La_retry:", "ldaxr x0, [x20]", "sub x8, x0, x2", "stlxr w5, x8, [x20]", "cbnz w5, .La_retry"]
#guard blk both (fetchOp .b8 .nand .seqCst) ==
  [".La_retry:", "ldaxr x0, [x20]", "and x8, x0, x2", "orn x8, xzr, x8", "stlxr w5, x8, [x20]",
   "cbnz w5, .La_retry"]
#guard blk lse (fetchOp .b4 .add .acquire) == ["ldadda w2, w0, [x20]"]
#guard blk lse (fetchOp .b1 .sub .seqCst) == ["sub w8, wzr, w2", "ldaddalb w8, w0, [x20]"]
#guard blk lse (fetchOp .b4 .and .release) == ["orn w8, wzr, w2", "ldclrl w8, w0, [x20]"]
#guard blk lse (fetchOp .b2 .or .consume) == ["ldsetah w2, w0, [x20]"]
#guard blk lse (fetchOp .b8 .xor .relaxed) == ["ldeor x2, x0, [x20]"]
-- Compare-exchange: the exclusive sequence (strong retries, weak exits), and the LSE one.
#guard blk base (cas .b1 false .relaxed .relaxed) ==
  ["ldrb w12, [x21]", ".La_retry:", "ldxrb w10, [x20]", "subs wzr, w10, w12, uxtb #0",
   "b.ne .La_fail", "stxrb w5, w2, [x20]", "cbnz w5, .La_retry", "movz w0, #1, lsl #0",
   "b .La_done", ".La_fail:", "strb w10, [x21]", "movz w0, #0, lsl #0", ".La_done:"]
#guard blk rcpc (cas .b4 true .acqRel .acquire) ==
  ["ldr w12, [x21]", ".La_retry:", "ldaxr w10, [x20]", "subs wzr, w10, w12", "b.ne .La_fail",
   "stlxr w5, w2, [x20]", "cbnz w5, .La_fail", "movz w0, #1, lsl #0", "b .La_done",
   ".La_fail:", "str w10, [x21]", "movz w0, #0, lsl #0", ".La_done:"]
#guard blk lse (cas .b2 false .acqRel .relaxed) ==
  ["ldrh w12, [x21]", "orr w10, wzr, w12", "casalh w10, w2, [x20]", "subs wzr, w10, w12, uxth #0",
   "csinc w0, wzr, wzr, ne", "b.eq .La_done", "strh w10, [x21]", ".La_done:"]
#guard blk both (cas .b8 true .release .relaxed) ==
  ["ldr x12, [x21]", "orr x10, xzr, x12", "casl x10, x2, [x20]", "subs xzr, x10, x12",
   "csinc w0, wzr, wzr, ne", "b.eq .La_done", "str x10, [x21]", ".La_done:"]
-- Fences.
#guard Path.all.all fun p =>
  blk p (.fence .relaxed) == [] && blk p (.fence .consume) == ["dmb ishld"] &&
  blk p (.fence .acquire) == ["dmb ishld"] && blk p (.fence .release) == ["dmb ish"] &&
  blk p (.fence .acqRel) == ["dmb ish"] && blk p (.fence .seqCst) == ["dmb ish"]
-- 16 bytes: load.
#guard blk base (load16 .relaxed) ==
  [".La_retry:", "ldxp x0, x1, [x20]", "stxp w5, x0, x1, [x20]", "cbnz w5, .La_retry"]
#guard blk base (load16 .seqCst) ==
  [".La_retry:", "ldaxp x0, x1, [x20]", "stxp w5, x0, x1, [x20]", "cbnz w5, .La_retry"]
#guard blk lse (load16 .relaxed) == ["casp x0, x1, x0, x1, [x20]"]
#guard blk lse (load16 .seqCst) == ["caspa x0, x1, x0, x1, [x20]"]
-- 16 bytes: store (the baseline discards the low half into `xzr`; `obs.hi` is the scratch).
#guard blk base (store16 .relaxed) ==
  [".La_retry:", "ldxp xzr, x1, [x20]", "stxp w5, x2, x3, [x20]", "cbnz w5, .La_retry"]
#guard blk base (store16 .seqCst) ==
  [".La_retry:", "ldaxp xzr, x1, [x20]", "stlxp w5, x2, x3, [x20]", "cbnz w5, .La_retry"]
#guard blk lse (store16 .release) ==
  ["ldp x0, x1, [x20]", ".La_retry:", "orr x6, xzr, x0", "orr x7, xzr, x1",
   "caspl x0, x1, x2, x3, [x20]", "subs xzr, x0, x6", "ccmp x1, x7, #0, eq", "b.ne .La_retry"]
-- 16 bytes: exchange.
#guard blk base (exchange16 .acquire) ==
  [".La_retry:", "ldaxp x0, x1, [x20]", "stxp w5, x2, x3, [x20]", "cbnz w5, .La_retry"]
#guard blk lse (exchange16 .acqRel) ==
  ["ldp x0, x1, [x20]", ".La_retry:", "orr x6, xzr, x0", "orr x7, xzr, x1",
   "caspal x0, x1, x2, x3, [x20]", "subs xzr, x0, x6", "ccmp x1, x7, #0, eq", "b.ne .La_retry"]
-- 16 bytes: fetch_op (the old value stays in `res`; the new one is `tmp`).
#guard blk base (fetchOp16 .add .release) ==
  [".La_retry:", "ldxp x0, x1, [x20]", "adds x8, x0, x2", "adc x9, x1, x3",
   "stlxp w5, x8, x9, [x20]", "cbnz w5, .La_retry"]
#guard blk base (fetchOp16 .nand .relaxed) ==
  [".La_retry:", "ldxp x0, x1, [x20]", "and x8, x0, x2", "and x9, x1, x3", "orn x8, xzr, x8",
   "orn x9, xzr, x9", "stxp w5, x8, x9, [x20]", "cbnz w5, .La_retry"]
#guard blk lse (fetchOp16 .sub .acquire) ==
  ["ldp x0, x1, [x20]", ".La_retry:", "orr x6, xzr, x0", "orr x7, xzr, x1", "subs x8, x0, x2",
   "sbc x9, x1, x3", "caspa x0, x1, x8, x9, [x20]", "subs xzr, x0, x6", "ccmp x1, x7, #0, eq",
   "b.ne .La_retry"]
#guard blk lse (fetchOp16 .xor .seqCst) ==
  ["ldp x0, x1, [x20]", ".La_retry:", "orr x6, xzr, x0", "orr x7, xzr, x1", "eor x8, x0, x2",
   "eor x9, x1, x3", "caspal x0, x1, x8, x9, [x20]", "subs xzr, x0, x6", "ccmp x1, x7, #0, eq",
   "b.ne .La_retry"]
-- 16 bytes: compare-exchange (weak as strong).
#guard blk base (cas16 false .seqCst .acquire) ==
  ["ldp x14, x15, [x21]", ".La_retry:", "ldaxp x0, x1, [x20]", "subs xzr, x0, x14",
   "ccmp x1, x15, #0, eq", "csel x8, x2, x0, eq", "csel x9, x3, x1, eq", "stlxp w5, x8, x9, [x20]",
   "cbnz w5, .La_retry", "csinc w12, wzr, wzr, ne", "b.eq .La_done", "stp x0, x1, [x21]",
   ".La_done:"]
#guard blk base (cas16 true .seqCst .acquire) == blk base (cas16 false .seqCst .acquire)
#guard blk lse (cas16 false .release .relaxed) ==
  ["ldp x14, x15, [x21]", "orr x0, xzr, x14", "orr x1, xzr, x15", "caspl x0, x1, x2, x3, [x20]",
   "subs xzr, x0, x14", "ccmp x1, x15, #0, eq", "csinc w12, wzr, wzr, ne", "b.eq .La_done",
   "stp x0, x1, [x21]", ".La_done:"]
#guard blk lse (cas16 true .release .relaxed) == blk lse (cas16 false .release .relaxed)

/-! ## The order and path selection

The mnemonics of the ordered, exclusive and atomic instructions of each block (`ordered`),
against a table written out from the plan's narrow mapping and atomicsabi64's 128-bit table:
for each order, the load-exclusive, the store-exclusive and the LSE suffix. -/

/-- The block's first word of each line that is an ordered, exclusive or atomic access. -/
def ordered (b : InlineBlock) : List String :=
  (text b.prog).filterMap fun l =>
    let m := (l.splitOn " ").headD ""
    let atomicLike := ["ldar", "ldapr", "stlr", "ldx", "lda", "stx", "stl", "swp", "ldadd",
      "ldclr", "ldset", "ldeor", "cas"]
    if atomicLike.any (m.startsWith ·) then some m else none

/-- The width's suffix. -/
def sfxW : Width → String
  | .b1 => "b" | .b2 => "h" | _ => ""

/-- The acquire and release suffixes of each order, written out from the plan's
"Order selection": `a` for consume, acquire, acq_rel and seq_cst; `l` for release, acq_rel and
seq_cst. -/
def suffixes : Order → String × String
  | .relaxed => ("", "") | .consume => ("a", "") | .acquire => ("a", "")
  | .release => ("", "l") | .acqRel => ("a", "l") | .seqCst => ("a", "l")

def ordOf (p : Path) (s : InlineSpec) : List String :=
  match inlineBlock p s with
  | .ok b => ordered b
  | .error _ => ["refused"]

-- Narrow loads: relaxed `ldr` (none here), consume/acquire `ldapr` with `rcpc`, else `ldar`.
#guard Path.all.all fun p => Width.all.all fun w =>
  ordOf p (load w .relaxed) == [] &&
  [Order.consume, .acquire].all (fun o =>
    ordOf p (load w o) == [(if p.rcpc then "ldapr" else "ldar") ++ sfxW w]) &&
  ordOf p (load w .seqCst) == ["ldar" ++ sfxW w]
-- Narrow stores.
#guard Path.all.all fun p => Width.all.all fun w =>
  ordOf p (store w .relaxed) == [] && ordOf p (store w .release) == ["stlr" ++ sfxW w] &&
  ordOf p (store w .seqCst) == ["stlr" ++ sfxW w]
-- Exchange and fetch_op: `ld{a}xr`/`st{l}xr`, or the LSE instruction with `a`, `l`, `al`.
#guard Path.all.all fun p => Width.all.all fun w => Order.all.all fun o =>
  let (a, l) := suffixes o
  let loop := ["ld" ++ a ++ "xr" ++ sfxW w, "st" ++ l ++ "xr" ++ sfxW w]
  ordOf p (exchange w o) == (if p.lse then ["swp" ++ a ++ l ++ sfxW w] else loop) &&
  RmwOp.all.all fun op =>
    let lseName := match op with
      | .add | .sub => "ldadd" | .and => "ldclr" | .or => "ldset" | .xor => "ldeor" | .nand => ""
    ordOf p (fetchOp w op o) ==
      (if p.lse && op != .nand then [lseName ++ a ++ l ++ sfxW w] else loop)
-- Compare-exchange: both halves from the success order, whatever the failure order.
#guard Path.all.all fun p => Width.all.all fun w => casPairs.all fun (s, f) =>
  let (a, l) := suffixes s
  [false, true].all fun weak =>
    ordOf p (cas w weak s f) ==
      (if p.lse then ["cas" ++ a ++ l ++ sfxW w]
       else ["ld" ++ a ++ "xr" ++ sfxW w, "st" ++ l ++ "xr" ++ sfxW w])
-- 16 bytes, atomicsabi64's table: a load's store-exclusive is `stxp` and its `casp` at most
-- `caspa`; seq_cst stores are `ldaxp`/`stlxp` and `caspal`; the other rows by their order.
#guard Path.all.all fun p => (Order.all.filter Order.loadOk).all fun o =>
  let (a, _) := suffixes o
  ordOf p (load16 o) == (if p.lse then ["casp" ++ a] else ["ld" ++ a ++ "xp", "stxp"])
#guard ordOf base (store16 .relaxed) == ["ldxp", "stxp"] &&
  ordOf base (store16 .release) == ["ldxp", "stlxp"] &&
  ordOf base (store16 .seqCst) == ["ldaxp", "stlxp"] &&
  ordOf lse (store16 .relaxed) == ["casp"] && ordOf lse (store16 .release) == ["caspl"] &&
  ordOf lse (store16 .seqCst) == ["caspal"]
#guard Path.all.all fun p => Order.all.all fun o =>
  let (a, l) := suffixes o
  let want := if p.lse then ["casp" ++ a ++ l] else ["ld" ++ a ++ "xp", "st" ++ l ++ "xp"]
  ordOf p (exchange16 o) == want && RmwOp.all.all fun op => ordOf p (fetchOp16 op o) == want
#guard Path.all.all fun p => casPairs.all fun (s, f) =>
  let (a, l) := suffixes s
  [false, true].all fun weak =>
    ordOf p (cas16 weak s f) ==
      (if p.lse then ["casp" ++ a ++ l] else ["ld" ++ a ++ "xp", "st" ++ l ++ "xp"])
-- atomicsabi64's listed 128-bit rows, by name (`gcc/abi128.tsv` of step 20.0).
#guard ordOf base (load16 .acquire) == ["ldaxp", "stxp"] && ordOf lse (load16 .acquire) == ["caspa"]
#guard ordOf base (exchange16 .release) == ["ldxp", "stlxp"] &&
  ordOf lse (exchange16 .release) == ["caspl"]
#guard ordOf base (fetchOp16 .add .acquire) == ["ldaxp", "stxp"] &&
  ordOf lse (fetchOp16 .add .acquire) == ["caspa"]
#guard ordOf base (cas16 false .release .relaxed) == ["ldxp", "stlxp"] &&
  ordOf lse (cas16 false .acqRel .acquire) == ["caspal"]

/-! ## The program checker, resolver freedom and label closure -/

/-- The block passes `check` with the features `fs`. -/
def checks (fs : List Feature) (b : InlineBlock) : Bool :=
  ok { features := fs } (prog b.items)

/-- The block uses an instruction gated by `f`. -/
def uses (f : Feature) (b : InlineBlock) : Bool :=
  (ordered b).any fun m =>
    match f with
    | .lse => ["swp", "ldadd", "ldclr", "ldset", "ldeor", "cas"].any (m.startsWith ·)
    | .rcpc => m.startsWith "ldapr"
    | .pauth => false

-- Every block passes the checker with exactly its path's features.
#guard blocks.all fun b => checks b.path.features b
-- One that uses LSE or RCPC is refused without the feature; and the path decides which.
#guard blocks.all fun b =>
  [Feature.lse, .rcpc].all fun f =>
    !uses f b || (!checks (b.path.features.filter (· != f)) b && b.path.features.contains f)
-- The LSE path uses LSE for every operation but loads, stores, fences and narrow nand.
#guard blocks.all fun b =>
  uses .lse b == (b.path.lse && match b.spec with
    | .load .. | .store .. | .fence _ => false
    | .fetchOp _ op .. => op != .nand
    | _ => true)
-- Every block is resolver-free and label-closed.
#guard blocks.all fun b => resolverFreeB b.prog
#guard blocks.all fun b =>
  let defined := b.prog.filterMap fun | .label l => some l | _ => none
  (b.prog.flatMap Directive.usedLabels).all (defined.contains ·) &&
    defined == b.spec.labels b.path

/-! ## Registers, flags and the monitor -/

/-- The register numbers a printed line names (`wN`, `xN`; not `wzr`, `xzr` or `sp`). -/
def namedRegs (l : String) : List Nat :=
  let toks := (l.replace "," " ").replace "[" " " |>.replace "]" " " |>.splitOn " "
  toks.filterMap fun t =>
    if t.startsWith "w" || t.startsWith "x" then (t.drop 1).toString.toNat? else none

def numsOf (rs : List XReg) : List Nat := rs.map Encode.xregNum

/-- `a` and `b` have the same elements. -/
def sameSet (a b : List Nat) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

-- The registers the code names are exactly its role registers.
#guard blocks.all fun b => sameSet ((text b.prog).flatMap namedRegs) (numsOf b.roles)
-- The registers it writes (`Frame.Writes`) are exactly the clobbers', and none is `sp`.
#guard blocks.all fun b =>
  let ws := b.prog.flatMap fun | .instr i => [Frame.Writes.ofInstr i] | _ => []
  sameSet (numsOf (ws.flatMap (·.xregs))) (numsOf b.clobbers.xregs) && ws.all (!·.sp) &&
    !b.clobbers.sp && !b.clobbers.unknown
-- The inputs are never written.
#guard blocks.all fun b => b.spec.inputs.all fun r => !b.clobbers.xregs.contains r

/-- The instruction sets NZCV. -/
def setsNzcv {w : RegWidth} : Operation w → Bool
  | .SUBS_s .. | .SUBS_e .. | .ADDS_s .. | .ADDS_e .. | .CCMP_reg .. | .CCMP_imm .. => true
  | .ANDS_s .. | .ANDS_i .. | .ADCS .. | .SBCS .. | .BICS_s .. => true
  | _ => false

/-- The instruction is a load- or store-exclusive. -/
def isExcl {w : RegWidth} : Operation w → Bool
  | .LDXR .. | .LDXRB .. | .LDXRH .. | .LDAXR .. | .LDAXRB .. | .LDAXRH .. | .LDXP .. | .LDAXP ..
  | .STXR .. | .STXRB .. | .STXRH .. | .STLXR .. | .STLXRB .. | .STLXRH .. | .STXP .. | .STLXP ..
  | .CLREX => true
  | _ => false

def anyOp (c : Code) (f : ∀ {w : RegWidth}, Operation w → Bool) : Bool :=
  c.any fun | .instr ⟨_, op⟩ => f op | _ => false

-- The clobbers' flags and monitor are exactly what the code touches.
#guard blocks.all fun b =>
  b.clobbers.nzcv == anyOp b.prog setsNzcv && b.clobbers.excl == anyOp b.prog isExcl

/-! ## `atomicRegs`: every pair of role registers made equal is refused -/

def rn (f : XReg → XReg) (q : Pair) : Pair := ⟨f q.lo, f q.hi⟩

/-- `s` with every register renamed by `f`. -/
def rename (f : XReg → XReg) : InlineSpec → InlineSpec
  | .load w o a d => .load w o (f a) (f d)
  | .store w o a s => .store w o (f a) (f s)
  | .exchange w o a s r st l => .exchange w o (f a) (f s) (f r) (f st) l
  | .fetchOp w op o a s r t st l => .fetchOp w op o (f a) (f s) (f r) (f t) (f st) l
  | .compareExchange w k s fo a e d x ob st r l1 l2 l3 =>
    .compareExchange w k s fo (f a) (f e) (f d) (f x) (f ob) (f st) (f r) l1 l2 l3
  | .fence o => .fence o
  | .load16 o a d st l => .load16 o (f a) (rn f d) (f st) l
  | .store16 o a s ob c st l => .store16 o (f a) (rn f s) (rn f ob) (rn f c) (f st) l
  | .exchange16 o a s r c st l => .exchange16 o (f a) (rn f s) (rn f r) (rn f c) (f st) l
  | .fetchOp16 op o a s r t c st l =>
    .fetchOp16 op o (f a) (rn f s) (rn f r) (rn f t) (rn f c) (f st) l
  | .compareExchange16 k s fo a e d x ob n st r l1 l2 =>
    .compareExchange16 k s fo (f a) (f e) (rn f d) (rn f x) (rn f ob) (rn f n) (f st) (f r) l1 l2

/-- Rename `x` to `y`. -/
def ren (x y : XReg) (r : XReg) : XReg := if r = x then y else r

/-- Every register of the tests' requests (each request names them at most once). -/
def allRegs : List XReg :=
  [.X0, .X1, .X2, .X3, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12, .X14, .X15, .X20, .X21]

/-- One request of each shape (the orders do not change the roles). -/
def shapes : List InlineSpec :=
  Width.all.flatMap (fun w =>
    [load w .acquire, store w .release, exchange w .acqRel, cas w false .seqCst .acquire,
      cas w true .relaxed .relaxed] ++ RmwOp.all.map (fetchOp w · .seqCst)) ++
  [load16 .acquire, store16 .seqCst, exchange16 .relaxed, cas16 false .acqRel .acquire] ++
  RmwOp.all.map (fetchOp16 · .release)

-- Each shape's role registers are distinct to begin with.
#guard Path.all.all fun p => shapes.all fun s => (s.roles p).Nodup && accepted p s
-- Renaming one role register to another is refused with the `atomicRegs` message; renaming a
-- register the path does not use onto a role register is accepted.
#guard Path.all.all fun p => shapes.all fun s =>
  allRegs.all fun x => allRegs.all fun y =>
    x == y || !(s.roles p).contains y ||
      (let s' := rename (ren x y) s
       if (s.roles p).contains x then
         (msg p s').startsWith s!"{s.name} ({p.name}): the role registers"
       else accepted p s')
-- For example: a status register on the LSE path, and the base of a load as its destination.
#guard accepted lse (.exchange .b4 .relaxed .X20 .X2 .X0 .X2 lr)
#guard msg base (.exchange .b4 .relaxed .X20 .X2 .X0 .X2 lr) ==
  "atomic_exchange (baseline): the role registers x20, x2, x0, x2 are not pairwise distinct"
#guard !accepted both (.load .b8 .relaxed .X0 .X0)
-- `fetch_add` on LSE has no `tmp`; `fetch_sub` does.
#guard accepted lse (.fetchOp .b4 .add .relaxed .X20 .X2 .X0 .X2 .X2 lr)
#guard !accepted lse (.fetchOp .b4 .sub .relaxed .X20 .X2 .X0 .X2 .X5 lr)
-- The `casp` load is the one alias: its compare and replacement pairs are `dst`, listed once.
#guard (load16 .relaxed).roles lse == [.X20, .X0, .X1]

/-! ## The other refusals -/

-- Every order C11 does not allow, and only those, is refused, before the registers.
#guard Path.all.all fun p => Width.all.all fun w => Order.all.all fun o =>
  let bad := s!"memory orders C11 does not allow for this operation"
  (accepted p (load w o) == o.loadOk) && (accepted p (store w o) == o.storeOk) &&
  (o.loadOk || msg p (load w o) == "atomic_load: " ++ bad) &&
  (accepted p (load16 o) == o.loadOk) && (accepted p (store16 o) == o.storeOk) &&
  Order.all.all fun f =>
    accepted p (cas w false o f) == Order.casOk o f &&
    accepted p (cas16 true o f) == Order.casOk o f &&
    (Order.casOk o f || msg p (cas w true o f) == "atomic_compare_exchange_weak: " ++ bad)
#guard msg base (.load .b4 .release .X0 .X0) ==
  "atomic_load: memory orders C11 does not allow for this operation"
-- Labels: duplicates and non-`.L` labels are refused; labels a path does not define are free.
#guard msg base
    (.compareExchange .b4 false .seqCst .seqCst .X20 .X21 .X2 .X12 .X10 .X5 .X0 lr lf lr) ==
  "atomic_compare_exchange_strong (baseline): the labels .La_retry, .La_fail, .La_retry " ++
    "are not distinct plain .L local labels"
#guard accepted lse
  (.compareExchange .b4 false .seqCst .seqCst .X20 .X21 .X2 .X12 .X10 .X5 .X0 lr lr ld)
#guard !accepted base (.exchange .b4 .relaxed .X20 .X2 .X0 .X5 "retry")
#guard !accepted base (.exchange .b4 .relaxed .X20 .X2 .X0 .X5 "")
#guard !accepted base (.exchange .b4 .relaxed .X20 .X2 .X0 .X5 ".L a")
#guard accepted lse (.exchange .b4 .relaxed .X20 .X2 .X0 .X5 "")
#guard Path.all.all fun p => !accepted p (.exchange16 .relaxed .X20 p2 p0 p6 .X5 "x")
-- `casp` pairs: odd or non-consecutive pairs are refused on `lse`, accepted on the baseline.
#guard [(⟨.X1, .X2⟩ : Pair), ⟨.X2, .X4⟩, ⟨.X3, .X2⟩, ⟨.X29, .X30⟩].all fun q =>
  let ss := [.load16 .acquire .X20 q .X5 lr, .store16 .relaxed .X20 q p8 p6 .X5 lr,
    .store16 .relaxed .X20 p8 q p6 .X5 lr, .exchange16 .relaxed .X20 q p8 p6 .X5 lr,
    .exchange16 .relaxed .X20 p8 q p6 .X5 lr, .fetchOp16 .or .relaxed .X20 p10 q p8 p6 .X5 lr,
    .fetchOp16 .or .relaxed .X20 p10 p8 q p6 .X5 lr,
    .compareExchange16 false .relaxed .relaxed .X20 .X21 q p14 p8 p6 .X5 .X12 lr ld,
    .compareExchange16 false .relaxed .relaxed .X20 .X21 p8 p14 q p6 .X5 .X12 lr ld]
  ss.all fun s => accepted base s &&
    msg lse s == s!"{s.name} (lse): a casp pair is not an even-numbered register and the next one"
-- The pairs `casp` does not take may be any distinct registers on `lse` too.
#guard accepted lse (.exchange16 .relaxed .X20 p2 p0 ⟨.X7, .X6⟩ .X5 lr)
#guard accepted lse
  (.compareExchange16 false .relaxed .relaxed .X20 .X21 p2 ⟨.X15, .X13⟩ p0 p6 .X5 .X12 lr ld)
-- `x28, x29` is an even pair.
#guard accepted lse (.load16 .relaxed .X20 ⟨.X28, .X29⟩ .X5 lr)

/-! ## The conformance of the exclusive loops

The stricter implementation rule (`docs/ASM-aarch64.md`, "Conformance"), checked on the emitted code as
a control-flow graph over its labels. For each load-exclusive `L`, the region is every
instruction reachable from it without passing a store-exclusive. Then:

* `L` does not write its own base, and every instruction reachable from `L` transfers control
  only within the block or to its end: no register branch, return, call or branch to a label
  the block does not define, on any path (the window, the mismatch path, the exits);
* `L` is not in its own region (no path re-executes it before a store-exclusive), and the region
  holds no other load-exclusive and no `clrex`;
* it reaches exactly one store-exclusive `S`, of the same base register number, size and
  register count;
* **the window**, the region's instructions on a path from `L` to `S`, holds only allowlisted
  register instructions (arithmetic, logic, compares, `csel`/`csinc`, `movz`) and direct
  branches, none of which writes the base: so no memory access, prefetch, barrier, `clrex`,
  system instruction, indirect branch or branch with link, and the base keeps its value; and it
  has no cycle;
* the rest of the region (the narrow compare-mismatch path) never reaches `L` again: it
  abandons the attempt;
* **the failure-to-retry path**: the instruction after `S` is `cbnz` of `S`'s status register,
  and only its nonzero edge may reach `L`, as a direct branch to `L` itself (strong), or else
  never (weak); the zero edge never reaches `L` or any exclusive;
* every store-exclusive is some load-exclusive's `S`.

A conforming block has at least one load-exclusive exactly when it uses the monitor. -/

/-- An exclusive access: load (`true`) or store, its base register, size in bytes, register
count, and a store's status register. -/
structure Excl where
  load : Bool
  base : XRegOrSp
  size : Nat
  count : Nat
  status : Option XRegOrXzr := none

def bs (a : BaseAddrExpr) : XRegOrSp := match a.base with | .low r _ => r
def zrOf {w} : RegOrZr w → XRegOrXzr | .low r _ => r
def bytesOf : RegWidth → Nat | .W32 => 4 | .W64 => 8

def excl? : Instr → Option Excl
  | ⟨_, .LDXRB _ a⟩ | ⟨_, .LDAXRB _ a⟩ => some ⟨true, bs a, 1, 1, none⟩
  | ⟨_, .LDXRH _ a⟩ | ⟨_, .LDAXRH _ a⟩ => some ⟨true, bs a, 2, 1, none⟩
  | ⟨w, .LDXR _ a⟩ | ⟨w, .LDAXR _ a⟩ => some ⟨true, bs a, bytesOf w, 1, none⟩
  | ⟨w, .LDXP _ _ a⟩ | ⟨w, .LDAXP _ _ a⟩ => some ⟨true, bs a, 2 * bytesOf w, 2, none⟩
  | ⟨_, .STXRB st _ a⟩ | ⟨_, .STLXRB st _ a⟩ => some ⟨false, bs a, 1, 1, some (zrOf st)⟩
  | ⟨_, .STXRH st _ a⟩ | ⟨_, .STLXRH st _ a⟩ => some ⟨false, bs a, 2, 1, some (zrOf st)⟩
  | ⟨w, .STXR st _ a⟩ | ⟨w, .STLXR st _ a⟩ => some ⟨false, bs a, bytesOf w, 1, some (zrOf st)⟩
  | ⟨w, .STXP st _ _ a⟩ | ⟨w, .STLXP st _ _ a⟩ =>
    some ⟨false, bs a, 2 * bytesOf w, 2, some (zrOf st)⟩
  | _ => none

/-- The register-only allowlist of the window. -/
def allowed : Instr → Bool
  | ⟨_, .ADD_s ..⟩ | ⟨_, .SUB_s ..⟩ | ⟨_, .ADDS_s ..⟩ | ⟨_, .SUBS_s ..⟩ | ⟨_, .SUBS_e ..⟩
  | ⟨_, .ADC ..⟩ | ⟨_, .SBC ..⟩ | ⟨_, .AND_s ..⟩ | ⟨_, .ORR_s ..⟩ | ⟨_, .EOR_s ..⟩
  | ⟨_, .ORN_s ..⟩ | ⟨_, .CCMP_reg ..⟩ | ⟨_, .CSEL ..⟩ | ⟨_, .CSINC ..⟩ | ⟨_, .MOVZ ..⟩
  | ⟨_, .B_cond ..⟩ | ⟨_, .CBZ ..⟩ | ⟨_, .CBNZ ..⟩ | ⟨_, .B ..⟩ => true
  | _ => false

/-- The instructions of `c`, and the index of the instruction each label names. -/
def instrs (c : Code) : Array Instr := (c.filterMap fun | .instr i => some i | _ => none).toArray

def labelIdx (c : Code) (l : Kraken.Label) : Option Nat :=
  let rec go : Code → Nat → Option Nat
    | [], _ => none
    | .label l' :: rest, k => if l' == l then some k else go rest k
    | .instr _ :: rest, k => go rest (k + 1)
    | _ :: rest, k => go rest k
  go c 0

def target? : Instr → Option ConstExpr
  | ⟨_, .B t⟩ | ⟨_, .B_cond _ t⟩ | ⟨_, .CBZ _ t⟩ | ⟨_, .CBNZ _ t⟩ | ⟨_, .TBZ _ _ t⟩
  | ⟨_, .TBNZ _ _ t⟩ => some t
  | _ => none

/-- The successors of instruction `i` (index `n` is the end of the block). An unresolvable
target is a successor outside the block (`n + 1`). Register branches and returns have none. -/
def succs (c : Code) (is : Array Instr) (i : Nat) : List Nat :=
  let n := is.size
  let tgt (t : ConstExpr) : Nat :=
    match t with
    | .label l => (labelIdx c l).getD (n + 1)
    | _ => n + 1
  match is[i]? with
  | some ⟨_, .B t⟩ => [tgt t]
  | some ⟨_, .BR _⟩ | some ⟨_, .RET _⟩ | some ⟨_, .RETA _⟩ => []
  | some ins => match target? ins with
    | some t => [i + 1, tgt t]
    | none => [i + 1]
  | none => []

/-- Instruction `k` transfers control somewhere the graph cannot follow: a register branch
(`br`, `blr`), a return, a call (`bl`), or a direct branch to a label the block does not define
(or to a non-label target). -/
def unresolved (c : Code) (is : Array Instr) (k : Nat) : Bool :=
  match is[k]? with
  | some ⟨_, .BR _⟩ | some ⟨_, .RET _⟩ | some ⟨_, .RETA _⟩ | some ⟨_, .BLR _⟩
  | some ⟨_, .BLR_tlsdesc _ _⟩ | some ⟨_, .BL _⟩ => true
  | some ins => match target? ins with
    | some (.label l) => (labelIdx c l).isNone
    | some _ => true
    | none => false
  | none => false

/-- The nodes reachable from `start` (included), not expanding through `stop`. -/
def reach (c : Code) (is : Array Instr) (start : List Nat) (stop : Nat → Bool) : List Nat :=
  let rec go : Nat → List Nat → List Nat → List Nat
    | 0, _, seen => seen
    | _ + 1, [], seen => seen
    | fuel + 1, x :: todo, seen =>
      if seen.contains x then go fuel todo seen
      else if stop x || x ≥ is.size then go fuel todo (x :: seen)
      else go fuel (succs c is x ++ todo) (x :: seen)
  go (4 * (is.size + 2) * (is.size + 2)) start []

/-- The violations of the conformance rule in `c` (empty: conforming), and the number of
load-exclusives. -/
def conformance (c : Code) : List String × Nat := Id.run do
  let is := instrs c
  let n := is.size
  let ex (i : Nat) := is[i]?.bind excl?
  let isLoadX (i : Nat) := (ex i).any (·.load)
  let isStoreX (i : Nat) := (ex i).any (!·.load)
  let isClrex (i : Nat) := match is[i]? with | some ⟨_, .CLREX⟩ => true | _ => false
  let mut errs : List String := []
  let mut paired : List Nat := []
  let mut loads := 0
  for i in List.range n do
    let some e := ex i | continue
    if !e.load then continue
    loads := loads + 1
    -- The load-exclusive's own destination counts against the base, as the window's do.
    if let some ins := is[i]? then
      let wr := Frame.Writes.ofInstr ins
      if wr.sp || wr.xregs.any (fun r => XRegOrSp.reg r == e.base) then
        errs := s!"{i}: the load-exclusive writes its base" :: errs
    -- Every instruction reachable from it transfers control only to the block's own
    -- instructions or its end: a register branch, a return, a call or a branch to a label
    -- outside the block could re-enter the load-exclusive unseen.
    for k in reach c is [i] fun _ => false do
      if unresolved c is k then errs := s!"{k}: an unresolved control transfer" :: errs
    let region := reach c is (succs c is i) isStoreX
    if region.contains i then errs := s!"{i}: the load-exclusive repeats before a store" :: errs
    let stores := region.filter isStoreX
    match stores with
    | [j] =>
      paired := j :: paired
      let some f := ex j | continue
      if f.base != e.base then errs := s!"{i}: the store-exclusive's base differs" :: errs
      if f.size != e.size then errs := s!"{i}: the store-exclusive's size differs" :: errs
      if f.count != e.count then errs := s!"{i}: the register count differs" :: errs
      -- The window: region nodes from which `j` is reachable within the region.
      let window := region.filter fun k =>
        k != j && k < n && (reach c is [k] isStoreX).contains j
      for k in window do
        let some ins := is[k]? | continue
        if !allowed ins then errs := s!"{k}: not allowed in the window" :: errs
        let wr := Frame.Writes.ofInstr ins
        if wr.sp || wr.xregs.any (fun r => XRegOrSp.reg r == e.base) then
          errs := s!"{k}: writes the base in the window" :: errs
        if (reach c is (succs c is k) fun x => isStoreX x || !window.contains x).contains k then
          errs := s!"{k}: a cycle in the window" :: errs
      -- The rest of the region abandons the attempt.
      for k in region do
        if k != j && !window.contains k && (reach c is [k] isStoreX).contains i then
          errs := s!"{k}: the abandoned path reaches the load-exclusive again" :: errs
      for k in region do
        if k != j && (isLoadX k || isClrex k) then
          errs := s!"{k}: another exclusive or clrex before the store" :: errs
      -- The failure-to-retry path.
      match is[j + 1]?, f.status with
      | some ⟨_, .CBNZ r (.label l)⟩, some st =>
        if zrOf r != st then errs := s!"{j + 1}: the cbnz is not of the status" :: errs
        let t := (labelIdx c l).getD (n + 1)
        if t != i && (reach c is [t] fun _ => false).contains i then
          errs := s!"{j + 1}: the retry is not a direct branch to the load-exclusive" :: errs
        let zero := reach c is [j + 2] fun _ => false
        if zero.any fun k => isLoadX k || isStoreX k || isClrex k then
          errs := s!"{j + 1}: the success path reaches an exclusive" :: errs
        if t != i && (reach c is [t] fun _ => false).any fun k => isLoadX k || isStoreX k then
          errs := s!"{j + 1}: the failure exit reaches an exclusive" :: errs
      | _, _ => errs := s!"{j}: the store-exclusive is not followed by cbnz of its status" :: errs
    | [] => errs := s!"{i}: no store-exclusive follows" :: errs
    | _ => errs := s!"{i}: more than one store-exclusive follows" :: errs
  for j in List.range n do
    if isStoreX j && !paired.contains j then errs := s!"{j}: an unpaired store-exclusive" :: errs
    if isClrex j then errs := s!"{j}: clrex" :: errs
  return (errs.reverse, loads)

-- Every block conforms, on every path, the 16-byte rows included; it has exactly one
-- load-exclusive when it uses the monitor, and none otherwise.
#guard blocks.all fun b =>
  let (errs, loads) := conformance b.prog
  errs.isEmpty && loads == (if b.clobbers.excl then 1 else 0)
-- The exclusive blocks: on the baseline, every operation but loads, stores and fences; on
-- `lse`, narrow `fetch_nand` alone.
#guard (blocks.filter (·.clobbers.excl)).length ==
  2 * (4 * (6 + 36 + 28) + (4 + 3 + 6 + 36 + 28)) + 2 * 4 * 6

/-! ### The conformance check's self-test

Each mutant of a conforming loop breaks one condition, and the check refuses it. -/

def ok' (c : Code) : Bool := (conformance c).1.isEmpty

/-- Instructions for the mutants. -/
def strX9 : Directive := Emit.ins (.STR (reg .W64 .X9) (at0 .X21))
def ldrX9 : Directive := Emit.ins (.LDR (reg .W64 .X9) (.addr (at0 .X21)))
def dmbIsh : Directive := Emit.ins (.DMB .ISH)
def clrex : Directive := Emit.ins .CLREX
def blF : Directive := Emit.ins (.BL (.label "f"))
def brX9 : Directive := Emit.ins (.BR (reg .W64 .X9))
def prfm : Directive := Emit.ins (.PRFM .pldl1keep (at0 .X21))
def baseWrite : Directive := Emit.ins (.ADD_s (reg .W64 .X20) (reg .W64 .X20) (sh .X2))
def addX9 : Directive := Emit.ins (.ADD_s (reg .W64 .X9) (reg .W64 .X9) (sh .X2))

/-- The conforming loops the mutants start from: the narrow fetch_add (`window` = its `add`),
the narrow strong compare-exchange, and the 16-byte exchange. -/
def rmw : Code := rmwLoop .b4 .add .seqCst .X20 .X2 .X0 .X8 .X5 lr
def casC : Code := casLoop .b4 false .seqCst .X20 .X21 .X2 .X12 .X10 .X5 .X0 lr lf ld
def casW : Code := casLoop .b4 true .seqCst .X20 .X21 .X2 .X12 .X10 .X5 .X0 lr lf ld
def swp16 : Code := swap16Loop .seqCst .X20 p2 p0 .X5 lr

#guard ok' rmw && ok' casC && ok' casW && ok' swp16

/-- `c` with `d` inserted before position `k`. -/
def ins' (c : Code) (k : Nat) (d : Directive) : Code := c.take k ++ [d] ++ c.drop k

-- In the window (after the load-exclusive, position 2 of `rmw`; position 3 of `casC`, after the
-- `ldxr`; in `casC`'s compare): a store, a load, a prefetch, a barrier, `clrex`, `bl`, `br`, a
-- write of the base. Each is refused; a register-only instruction is not.
#guard [strX9, ldrX9, prfm, dmbIsh, clrex, blF, brX9, baseWrite].all fun d =>
  !ok' (ins' rmw 2 d) && !ok' (ins' rmw 3 d) && !ok' (ins' casC 3 d) && !ok' (ins' casC 5 d) &&
    !ok' (ins' swp16 2 d)
#guard ok' (ins' rmw 2 addX9) && ok' (ins' casC 5 addX9)
-- The compare-mismatch path (`fail:` of `casC`, position 10) is outside the window: a store is
-- allowed there (it is the expected slot's store), a load-exclusive or a branch back is not.
#guard ok' (ins' casC 10 strX9)
#guard !ok' (ins' casC 10 (ldxW .b4 false .X9 .X20))
#guard !ok' (ins' casC 10 (bAlways lr))
-- A size, a register count or a base that differs at the store-exclusive.
#guard !ok' (rmw.set 3 (stxW .b2 true .X5 .X8 .X20))
#guard !ok' (rmw.set 3 (stxW .b8 true .X5 .X8 .X20))
#guard !ok' (rmw.set 3 (stxW .b4 true .X5 .X8 .X21))
#guard !ok' (swp16.set 2 (stxW .b8 true .X5 .X2 .X20))
#guard !ok' (swp16.set 2 (stxp true .X5 p2 .X21))
-- The failure-to-retry path: a branch through another label, the status not tested, the zero
-- edge retrying, the store-exclusive not followed by `cbnz`, and the weak exit retrying.
#guard !ok' (rmw.set 4 (cbnzW .X5 ".La_mid") ++ [.label ".La_mid", bAlways lr])
#guard !ok' (rmw.set 4 (cbnzW .X8 lr))
#guard !ok' (rmw ++ [bAlways lr])
#guard !ok' (ins' rmw 4 addX9)
#guard !ok' (casW ++ [bAlways lr])
-- A second load-exclusive, an unpaired store-exclusive, a loop without its store-exclusive.
#guard !ok' (ins' rmw 2 (ldxW .b4 false .X9 .X21))
#guard !ok' (rmw ++ [stxW .b4 false .X5 .X8 .X20])
#guard !ok' ([.label lr, ldxW .b4 false .X0 .X20, bAlways lr])
#guard !ok' (rmw.eraseIdx 3)
-- A cycle in the window.
#guard !ok' (ins' (ins' rmw 2 (.label ".La_spin")) 3 (bcond .NE ".La_spin"))
-- The load-exclusive overwriting its own base (`ldaxr w20, [x20]`), the window unchanged.
#guard !ok' (rmw.set 1 (ldxW .b4 true .X20 .X20))
#guard !ok' (casC.set 2 (ldxW .b4 true .X20 .X20))
-- An unresolved control transfer outside the window: the mismatch path, the success path or the
-- weak failure exit ending in `br`, `ret`, `bl`, or a branch to a label the block lacks.
#guard [brX9, blF, Emit.ins (.RET (reg .W64 .X30)), bAlways ".La_elsewhere"].all fun d =>
  !ok' (ins' casC 10 d) && !ok' (casC ++ [d]) && !ok' (ins' casW 10 d) && !ok' (rmw ++ [d])

end A64AtomicTests
