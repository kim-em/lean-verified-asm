/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Builtin.Spec
import AArch64Asm.Select.Spec
import AArch64Asm.Const.MovImm
import AArch64Asm.Frame.Function
import AArch64Asm.Interface

/-!
# AArch64 builtins and select harness: generator

`a64-builtins-gen SEED COUNT OUTDIR` writes the cases of the AArch64 builtins and select harness
(milestone 19, step 19.3; `tests/aarch64/builtins/run.sh`, the C driver
`tests/aarch64/builtins/driver.c` and its trampoline):

* `OUTDIR/builtins.s`: one function `bt_fN` per case (the case's `cmp`, if any, the block, then
  `ret`), each checked as a program of its own under the non-PIC, PIE and PIC code models
  (`AArch64Asm.check`, `AArch64Asm.emit`). The functions are not `Frame.function`s, whose bodies
  must keep `x19`–`x29`: the blocks' own contract lets `dst` be any register, and the driver
  checks that every other one, callee-saved or not, keeps its value;
* `OUTDIR/builtins_cases.h`: the table the driver runs;
* `OUTDIR/builtins.txt`: the inventory, one line per case in the table's order, from which
  `run.sh` computes the runs and checks the driver must report (the driver prints its table in
  the same format, `--table`, and `run.sh` compares the two);
* `OUTDIR/mut/`: the same three files for the mutants, each a block broken one way, next to its
  pristine twin (the same case, with the same inputs, which must pass), printed without checks.

The cases (the directed families first, then COUNT random ones):
* `bit`: `Builtin.bswap`, `clz` and `ctz` at 16, 32 and 64 bits, each with distinct registers
  (`x0` from `x1`), `src = dst` (`x29`) and `x18` from `x7`;
* `sel-gpr`: `Select.gpr` (`csel dst, src, dst, cc`) for every condition at both widths, with
  NZCV from the trampoline (distinct registers, and `src = dst`) or from an emitted
  `cmp ra, rb` (four registers, and `ra = dst`, `rb = src` at the other width);
* `sel-csel`: `Select.csel` (`csel dst, a, b, cc`) likewise, with distinct registers, `dst = a`
  and `dst = b` from the trampoline, and from a `cmp` with four registers and with `ra = rb = a`;
* `movimm`: `Const.movImm` on 14 64-bit and 8 32-bit constants (every one of its forms: one
  `movz`, `movn` or `orr`, and `movz`/`movn` followed by `movk`s);
* `trap`: `Builtin.trap` (`brk #0x3e8`);
* `random`: any of the above, with random registers (aliasing now and then), widths, conditions,
  flag sources and constants.
-/

open VerifiedAsm AArch64Asm Kraken.AArch64

namespace A64BuiltinsGen

-- The generator uses the fragments' code only, which does not depend on the PAC algorithm their
-- specifications are stated at: any `PACFunction` will do, Kraken's `PACFunction.unimplemented`.
attribute [local instance] PACFunction.unimplemented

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

/-- The registers a case may use: `x0`–`x29` (the trampoline loads all of them, and `x30` holds
the return address). -/
def xregs : List XReg := [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12,
  .X13, .X14, .X15, .X16, .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28,
  .X29]

def reg (i : Nat) : XReg := xregs.getD i .X0

instance : Inhabited CondCode := ⟨.EQ⟩

/-- The conditions in the order of their encoding, `Select.allCondCodes`, with their names. -/
def ccNames : List String :=
  ["eq", "ne", "cs", "cc", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le", "al", "nv"]

def ccIndex (cc : CondCode) : Nat := Select.allCondCodes.idxOf cc

inductive Kind where
  | bswap | clz | ctz | gpr | csel | movimm | trap
  deriving BEq, Inhabited

/-- The driver's number for the kind (`enum kind` in driver.c). -/
def Kind.code : Kind → Nat
  | .bswap => 0 | .clz => 1 | .ctz => 2 | .gpr => 3 | .csel => 4 | .movimm => 5 | .trap => 6

def Kind.name : Kind → String
  | .bswap => "bswap" | .clz => "clz" | .ctz => "ctz" | .gpr => "gpr" | .csel => "csel"
  | .movimm => "movimm" | .trap => "trap"

def Kind.isSelect (k : Kind) : Bool := k == .gpr || k == .csel

structure Case where
  kind : Kind
  /-- The operand width in bits: 16, 32 or 64 (16 only for the builtins). -/
  w : Nat := 64
  dst : Nat := 0
  /-- The source of a builtin and of `Select.gpr`. -/
  src : Nat := 0
  /-- `Select.csel`'s sources: `dst := cc ? a : b`. -/
  a : Nat := 0
  b : Nat := 0
  cc : CondCode := .EQ
  /-- NZCV from `cmp ra, rb` at width `cw`, emitted before the block (else from the
  trampoline). -/
  cmp : Bool := false
  ra : Nat := 0
  rb : Nat := 0
  cw : Nat := 64
  /-- `Const.movImm`'s constant (below `2 ^ w`). -/
  imm : Nat := 0
  tag : String
  /-- The driver's inputs are drawn from the seed and this key: a mutant and its twin share it. -/
  key : Nat := 0
  /-- In the mutants' program: `mutant=NAME` (a broken block) or `twin=NAME` (its pristine
  twin). -/
  role : String := ""
  deriving Inhabited

def opWidth (w : Nat) : OpWidth := if w == 16 then .w16 else if w == 32 then .w32 else .w64
def regWidth (w : Nat) : RegWidth := if w == 32 then .W32 else .W64

/-- The block of a case, as a fragment (the verified fragments of 19.2). -/
def Case.fragment (c : Case) : VerifiedAsm.Fragment aarch64 Clobbers :=
  let d := reg c.dst
  match c.kind with
  | .bswap => (Builtin.bswap (opWidth c.w) d (reg c.src)).toFragment
  | .clz => (Builtin.clz (opWidth c.w) d (reg c.src)).toFragment
  | .ctz => (Builtin.ctz (opWidth c.w) d (reg c.src)).toFragment
  | .gpr => (Select.gpr c.cc (regWidth c.w) d (reg c.src)).toFragment
  | .csel => (Select.csel c.cc (regWidth c.w) d (reg c.a) (reg c.b)).toFragment
  | .movimm =>
    if c.w == 32 then (Const.movImm .W32 d (BitVec.ofNat 32 c.imm)).toFragment
    else (Const.movImm .W64 d (BitVec.ofNat 64 c.imm)).toFragment
  | .trap => Builtin.trap

def ins {w} (op : Operation w) : Kraken.AArch64.Directive := Emit.ins op

/-- `cmp ra, rb` (`subs zr, ra, rb`) at width `cw`. -/
def cmpInstr (cw ra rb : Nat) : Kraken.AArch64.Directive :=
  if cw == 32 then
    ins (.SUBS_s (.low .XZR .W32) (rz .W32 (reg ra)) { reg := rz .W32 (reg rb), amount := 0, shift := .LSL })
  else
    ins (.SUBS_s (.low .XZR .W64) (rz .W64 (reg ra)) { reg := rz .W64 (reg rb), amount := 0, shift := .LSL })

/-- What precedes the block: the case's `cmp`, if any. -/
def Case.pre (c : Case) : Code := if c.cmp then [cmpInstr c.cw c.ra c.rb] else []

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- The inventory line of function `bt_f{i}` (driver.c's `--table` prints the same). -/
def Case.line (c : Case) (i : Nat) : String :=
  s!"bt_f{i} kind={c.kind.name} w={c.w} dst={c.dst} src={c.src} a={c.a} b={c.b} " ++
  s!"cc={ccNames[ccIndex c.cc]!} flags={if c.cmp then "cmp" else "tramp"} ra={c.ra} rb={c.rb} " ++
  s!"cw={c.cw} imm={hex c.imm} key={c.key} tag={c.tag}" ++
  (if c.role.isEmpty then "" else s!" {c.role}")

/-- The row of the driver's table. -/
def Case.row (c : Case) (i : Nat) : String :=
  s!"  \{bt_f{i}, {c.kind.code}, {c.w}, {c.dst}, {c.src}, {c.a}, {c.b}, {ccIndex c.cc}, " ++
  s!"{if c.cmp then 1 else 0}, {c.ra}, {c.rb}, {c.cw}, {hex c.imm}ULL, {c.key}u, \"{c.tag}\", " ++
  s!"\"{c.role}\"},"

/-! ## The directed cases -/

def widths : List Nat := [16, 32, 64]
def selWidths : List Nat := [32, 64]

/-- `Const.movImm`'s constants: 64-bit ones, then 32-bit ones (`run.sh` lists the same). -/
def movImms64 : List Nat :=
  [0, 1, 0xffff, 0x10000, 0x12340000, 0x1234000000000000, 0xffffffffffff1234,
    0xffffffffffffffff, 0x5555555555555555, 0xffff0000ffff1234, 0x1234000056780000,
    0x8000000000000000, 0x0123456789abcdef, 0xfedcba9876543210]
def movImms32 : List Nat :=
  [0, 1, 0xffff, 0xffff1234, 0xff00ff00, 0x12345678, 0x80000000, 0xffffffff]

def directed : List Case := Id.run do
  let mut cs : List Case := []
  for k in [Kind.bswap, .clz, .ctz] do
    for w in widths do
      cs := cs ++ [{ kind := k, w, dst := 0, src := 1, tag := "bit" },
        { kind := k, w, dst := 29, src := 29, tag := "bit" },
        { kind := k, w, dst := 18, src := 7, tag := "bit" }]
  for cc in Select.allCondCodes do
    for w in selWidths do
      let other := if w == 32 then 64 else 32
      cs := cs ++ [{ kind := .gpr, w, cc, dst := 2, src := 3, tag := "sel-gpr" },
        { kind := .gpr, w, cc, dst := 28, src := 28, tag := "sel-gpr" },
        { kind := .gpr, w, cc, dst := 5, src := 6, cmp := true, ra := 7, rb := 8, cw := w,
          tag := "sel-gpr" },
        { kind := .gpr, w, cc, dst := 9, src := 10, cmp := true, ra := 9, rb := 10, cw := other,
          tag := "sel-gpr" }]
  for cc in Select.allCondCodes do
    for w in selWidths do
      cs := cs ++ [{ kind := .csel, w, cc, dst := 11, a := 12, b := 13, tag := "sel-csel" },
        { kind := .csel, w, cc, dst := 14, a := 14, b := 15, tag := "sel-csel" },
        { kind := .csel, w, cc, dst := 16, a := 17, b := 16, tag := "sel-csel" },
        { kind := .csel, w, cc, dst := 19, a := 20, b := 21, cmp := true, ra := 22, rb := 23,
          cw := w, tag := "sel-csel" },
        { kind := .csel, w, cc, dst := 24, a := 25, b := 26, cmp := true, ra := 25, rb := 25,
          cw := w, tag := "sel-csel" }]
  for (v, j) in movImms64.zipIdx do
    cs := cs ++ [{ kind := .movimm, w := 64, dst := j % 30, imm := v, tag := "movimm" }]
  for (v, j) in movImms32.zipIdx do
    cs := cs ++ [{ kind := .movimm, w := 32, dst := 29 - j, imm := v, tag := "movimm" }]
  cs := cs ++ [{ kind := .trap, tag := "trap" }]
  return cs

/-! ## Random cases -/

def genReg : Rand Nat := below 30

/-- A register, equal to `r` one time in `n`. -/
def genRegLike (r : Nat) (n : Nat := 5) : Rand Nat := do
  if ← chance 1 n then return r else genReg

/-- A random constant of `w` bits: each halfword zero, all ones or random, or a random value. -/
def genImm (w : Nat) : Rand Nat := do
  if ← chance 1 4 then return (← next).toNat % 2 ^ w
  let mut v := 0
  for i in [0:w / 16] do
    let h ← match ← below 3 with
      | 0 => pure 0
      | 1 => pure 0xffff
      | _ => do return (← next).toNat % 0x10000
    v := v + h * 2 ^ (16 * i)
  return v

def genCase : Rand Case := do
  let k ← below 100
  if k < 36 then
    let kind ← pick [Kind.bswap, .clz, .ctz]
    let dst ← genReg
    return { kind, w := ← pick widths, dst, src := ← genRegLike dst, tag := "random" }
  if k < 84 then
    let kind := if k < 60 then Kind.gpr else .csel
    let w ← pick selWidths
    let dst ← genReg
    let cmp ← chance 1 2
    let ra ← genReg
    let rb ← genRegLike ra 8
    let cw ← if cmp then pick selWidths else pure 64
    return { kind, w, cc := ← pick Select.allCondCodes, dst, src := ← genRegLike dst,
             a := ← genRegLike dst, b := ← genRegLike dst, cmp, ra, rb,
             cw, tag := "random" }
  if k < 98 then
    let w ← pick selWidths
    return { kind := .movimm, w, dst := ← genReg, imm := ← genImm w, tag := "random" }
  return { kind := .trap, tag := "random" }

/-! ## Mutants -/

/-- The mutants: a name, the case, and its broken code (`run.sh` lists the failures each must
cause). Each case is also run pristine, as the mutant's twin. -/
def mutants : List (String × Case × Code) :=
  let d := XReg.X3; let s := XReg.X4
  let base (kind : Kind) (w : Nat) : Case := { kind, w, dst := 3, src := 4, tag := "mutant" }
  let sel (w : Nat) (cc : CondCode) : Case :=
    { kind := .gpr, w, cc, dst := 3, src := 4, tag := "mutant" }
  [ -- `rev16` without the `and`: bits 31:16 are left set.
    ("bswap16-no-and", base .bswap 16, (Builtin.bswapProg .w16 d s).take 1),
    -- The X `rev` for a 32-bit swap.
    ("bswap32-as-x", base .bswap 32, Builtin.bswapProg .w64 d s),
    -- The 16-bit `clz` without the `orr`: 32 at zero.
    ("clz16-no-orr", base .clz 16, [ins (.UBFM (rz .W32 d) (rz .W32 s) 16 15),
      ins (.CLZ (rz .W32 d) (rz .W32 d))]),
    -- The X `clz` for a 32-bit count.
    ("clz32-as-x", base .clz 32, Builtin.clzProg .w64 d s),
    -- The 16-bit `ctz` without the `orr`: a 32-bit count.
    ("ctz16-no-orr", base .ctz 16, Builtin.ctzProg .w32 d s),
    -- The W `rbit`/`clz` for a 64-bit count.
    ("ctz64-as-w32", base .ctz 64, Builtin.ctzProg .w32 d s),
    -- `csel dst, dst, src, cc`: the operands swapped.
    ("csel-swapped", sel 64 .HI, Select.cselProg .HI .W64 d d s),
    -- The inverse condition.
    ("csel-inverted", sel 64 .GE, Select.gprProg .LT .W64 d s),
    -- The X `csel` for a 32-bit select: bits 63:32 kept.
    ("csel-w32-as-x", sel 32 .NE, Select.gprProg .NE .W64 d s),
    -- A write to another register.
    ("extra-reg", base .bswap 64, Builtin.bswapProg .w64 d s ++
      [ins (.MOVZ (rz .W64 .X17) (.int64 0x1234) .LSL0)]),
    -- A write to NZCV.
    ("flags", base .clz 64, Builtin.clzProg .w64 d s ++ [cmpInstr 64 3 3]),
    -- `sp` moved by 16.
    ("sp", base .ctz 64, [ins (.SUB_e (.low .SP .W64) (.low .SP .W64) (Frame.imm12 16))] ++
      Builtin.ctzProg .w64 d s),
    -- One halfword of the constant wrong.
    ("movimm-halfword", { base .movimm 64 with imm := 0x0123456789abcdef },
      Const.movImmProg .W64 d (BitVec.ofNat 64 0x0124456789abcdef)),
    -- `trap` as a `nop`: it falls through.
    ("trap-nop", { kind := .trap, tag := "mutant" }, [ins (Operation.NOP (w := .W64))]),
    -- `trap` as `udf`: SIGILL, not SIGTRAP.
    ("trap-udf", { kind := .trap, tag := "mutant" }, [ins (.UDF 0x3e8)]) ]

/-! ## Output -/

def symOf (name : String) : Symbol :=
  { name, type := .function, definition := some (.atLabel (.untilLabel s!".Lend_{name}")) }

/-- The function `name`: the code and `ret`, ending at `.Lend_{name}`. -/
def rawItems (code : Code) (name : String) : List Item :=
  [Item.align 2 .explicit, Item.label name] ++ code.map Item.kraken ++
    [Item.kraken (A := aarch64) Frame.retInstr, Item.label s!".Lend_{name}"]

/-- A case's function: its `cmp`, if any, its block (the verified fragment's code) and `ret`. -/
def functionItems (c : Case) (name : String) : List Item :=
  rawItems (c.pre ++ c.fragment.prog) name

def header (cases : List Case) (gen : String) : String := Id.run do
  let mut hdr := s!"/* Generated by {gen}. */\n"
  for (_, i) in cases.zipIdx do
    hdr := hdr ++ s!"extern void bt_f{i}(void);\n"
  hdr := hdr ++ s!"#define BT_NCASES {cases.length}\n"
  hdr := hdr ++ "static const struct bt_case bt_cases[] = {\n"
  for (c, i) in cases.zipIdx do
    hdr := hdr ++ c.row i ++ "\n"
  return hdr ++ "};\n"

def inventory (cases : List Case) : String :=
  String.join (cases.zipIdx.map fun (c, i) => c.line i ++ "\n")

def main (args : List String) : IO UInt32 := do
  let [seedS, countS, out] := args
    | IO.eprintln "usage: a64-builtins-gen SEED COUNT OUTDIR"; return 2
  let some seed := seedS.toNat? | IO.eprintln "bad seed"; return 2
  let some count := countS.toNat? | IO.eprintln "bad count"; return 2
  let random : List Case :=
    (List.range count).mapM (fun _ => genCase) |>.run' (UInt64.ofNat (2 * seed + 1))
  let cases := (directed ++ random).zipIdx.map fun (c, i) => { c with key := i }
  -- Each function is a checked program of its own, under every code model; `builtins.s` is
  -- their PIE sources one after the other.
  let mut src := ""
  for (c, i) in cases.zipIdx do
    let name := s!"bt_f{i}"
    let prog : AArch64Asm.Program :=
      { sections := [{ name := .text, items := functionItems c name }], symbols := [symOf name] }
    for cm in [CodeModel.nonPic, .pic] do
      if let .error es := AArch64Asm.check { codeModel := cm } prog then
        for e in es.toList.take 20 do IO.eprintln s!"a64-builtins-gen: {name} ({repr cm}): {e}"
        return 1
    match AArch64Asm.emit { codeModel := .pie } prog with
    | .ok s => src := src ++ s
    | .error es =>
      for e in es.toList.take 20 do IO.eprintln s!"a64-builtins-gen: {name}: check: {e}"
      return 1
  IO.FS.createDirAll out
  IO.FS.writeFile (out ++ "/builtins.s") src
  IO.FS.writeFile (out ++ "/builtins_cases.h") (header cases "a64-builtins-gen")
  IO.FS.writeFile (out ++ "/builtins.txt") (inventory cases)
  -- The mutants, each after its pristine twin (the same case and key, the block's own code).
  let mut mcases : List Case := []
  let mut mitems : List Item := []
  let mut msyms : List Symbol := []
  for ((name, c, code), j) in mutants.zipIdx do
    let key := 100000 + j
    let ti := mcases.length
    let twin := { c with key, role := s!"twin={name}" }
    let mutant := { c with key, role := s!"mutant={name}" }
    mitems := mitems ++ functionItems twin s!"bt_f{ti}" ++
      rawItems (c.pre ++ code) s!"bt_f{ti + 1}"
    msyms := msyms ++ [symOf s!"bt_f{ti}", symOf s!"bt_f{ti + 1}"]
    mcases := mcases ++ [twin, mutant]
  let mprog : AArch64Asm.Program :=
    { sections := [{ name := .text, items := mitems }], symbols := msyms }
  IO.FS.createDirAll (out ++ "/mut")
  IO.FS.writeFile (out ++ "/mut/builtins.s") mprog.print
  IO.FS.writeFile (out ++ "/mut/builtins_cases.h") (header mcases "a64-builtins-gen (mutants)")
  IO.FS.writeFile (out ++ "/mut/builtins.txt") (inventory mcases)
  return 0

end A64BuiltinsGen

def main (args : List String) : IO UInt32 := A64BuiltinsGen.main args
