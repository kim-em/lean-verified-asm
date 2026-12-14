/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Builtin.Spec
import ElfOut
import X86Asm.Builtin.Float
import X86Asm.Builtin.Fma
import X86Asm.Builtin.Convert
import X86Asm.Const.Zero
import X86Asm.Select.Spec
import VerifiedAsm.Program.Check
import X86Asm.Program.CodeModel
import X86Asm.Check
import X86Asm.Interface

/-!
# Builtins and Select harness: generator

`builtins-gen SEED COUNT OUTDIR` writes `OUTDIR/builtins.s` (one function `bt_fN` per case,
each the fragment of a builtin or select followed by `ret`) and `OUTDIR/builtins_cases.h` (the
table `tests/builtins/driver.c` runs through the trampoline `tests/builtins/trampoline.S`).

Cases (directed ones first, then COUNT random ones):
* `bswap w r`, `clz`/`ctz` in both forms (`lzcnt`/`tzcnt` and the baseline `bsr`/`bsf` +
  `cmovz`) for every width, with random registers (other than `%rsp`), including `src = dst`
  and `src = tmp`;
* `Select.gpr` for every condition code and width, and `Select.xmm` for every condition code;
  the flags come either from the trampoline (random status flags) or from a `cmpq %rb, %ra` of
  two of the input registers emitted before the fragment (`cmp` cases);
* `fabs`/`fneg` (`Builtin.fabs`, `Builtin.fneg`) for `float` and `double`, with random
  destination, vector scratch (`≠` the destination) and general-purpose scratch registers, and
  `Const.zero` (`xorps`) for random registers;
* `fmin`/`fmax` (`Builtin.fmin`, `Builtin.fmax`) for `float` and `double`, with random distinct
  destination, source and vector scratch registers (`dst`, `src`, `tmp` are `%xmm` indices);
* the unsigned conversions `Builtin.u32ToFloat`/`u64ToFloat` (`dst` an `%xmm` index, `src`, `tmp`
  general-purpose; `tmp ≠ src` for `u64ToFloat`) and `Builtin.floatToU32`/`floatToU64` (`dst`,
  `tmp` general-purpose, `src` an `%xmm` index, the vector scratch registers in `a`, `b`);
* `fma` (`Builtin.fmaVerified`) for `float` and `double`, with random accumulator and source
  registers (aliasing now and then);
* `trap`.

The program is built in the program layer (`X86Asm.Program`), checked with `Program.check`, the
code-model checker (non-PIC, PIE and PIC) and the instruction checker with the `lzcnt`,
`bmi1` and `fma` features, and printed with `Program.print`; any error aborts the generator.
-/

open X86Asm VerifiedAsm

namespace BuiltinsGen

instance : Inhabited Reg64 := ⟨.rax⟩
instance : Inhabited RegMm := ⟨.mm0⟩
instance : Inhabited CondCode := ⟨.z⟩
instance : Inhabited Fragment := ⟨{ prog := [] }⟩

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

def pick {α : Type} [Inhabited α] (xs : List α) : Rand α := do
  return xs[← below xs.length]!

/-! ## Cases -/

/-- The general-purpose registers in Kraken's order (the driver's register array order). -/
def gprs : List Reg64 :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

def gprIndex (r : Reg64) : Nat := gprs.idxOf r

/-- The registers a case may use: all but `%rsp`. -/
def usable : List Reg64 := gprs.filter (· != .rsp)

def condIndex (cc : CondCode) : Nat := Select.allCondCodes.idxOf cc

def xmms : List RegMm :=
  [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13,
    .mm14, .mm15]

def xmmIndex (r : RegMm) : Nat := xmms.idxOf r

def legacy (r : RegMm) : Feasibility.ConstPool.LegacyXmm :=
  if h : Feasibility.ConstPool.isLegacyXmm r = true then ⟨r, h⟩ else ⟨.mm0, rfl⟩

inductive Kind where
  | bswap | clz | ctz | selGpr | selXmm | trap | fabs | fneg | zero
  | fmin | fmax | u32ToF | u64ToF | fToU32 | fToU64 | fma
  deriving Inhabited, BEq

def Kind.code : Kind → Nat
  | .bswap => 0 | .clz => 1 | .ctz => 2 | .selGpr => 3 | .selXmm => 4 | .trap => 5
  | .fabs => 6 | .fneg => 7 | .zero => 8
  | .fmin => 9 | .fmax => 10 | .u32ToF => 11 | .u64ToF => 12 | .fToU32 => 13 | .fToU64 => 14
  | .fma => 15

structure Case where
  kind : Kind
  w : OpWidth := .w64
  /-- `lzcnt`/`tzcnt` (else the baseline form). -/
  feature : Bool := false
  dst : Nat := 0
  src : Nat := 0
  tmp : Nat := 0
  cc : CondCode := .z
  /-- Set the flags with `cmpq %rb, %ra` (`a`, `b` are register indices). -/
  cmp : Bool := false
  a : Nat := 0
  b : Nat := 0
  deriving Inhabited

def throwE {α : Type} [Inhabited α] (e : Except String α) : α :=
  match e with
  | .ok a => a
  | .error msg => panic! msg

/-- The case's fragment. -/
def Case.fragment (c : Case) (i : Nat) : Fragment :=
  let r (i : Nat) := gprs[i]!
  match c.kind with
  | .bswap => (Builtin.bswap c.w (r c.dst)).toFragment
  | .clz => throwE ((Builtin.clz c.feature c.w (r c.dst) (r c.src) (r c.tmp)).map (·.toFragment))
  | .ctz => throwE ((Builtin.ctz c.feature c.w (r c.dst) (r c.src) (r c.tmp)).map (·.toFragment))
  | .selGpr => (Select.gpr c.cc c.w (r c.dst) (r c.src)).toFragment
  | .selXmm =>
    (Select.xmm c.cc (legacy xmms[c.dst]!) (legacy xmms[c.src]!) s!".Lskip{i}").toFragment
  | .trap => Builtin.trap
  | .fabs => throwE ((Builtin.fabs (fw c) (legacy xmms[c.dst]!) (r c.tmp)
      (legacy xmms[c.src]!)).map (·.toFragment))
  | .fneg => throwE ((Builtin.fneg (fw c) (legacy xmms[c.dst]!) (r c.tmp)
      (legacy xmms[c.src]!)).map (·.toFragment))
  | .zero => (Const.zero (legacy xmms[c.dst]!)).toFragment
  | .fmin => throwE ((Builtin.fmin (fw c) (legacy xmms[c.dst]!) (legacy xmms[c.src]!)
      (legacy xmms[c.tmp]!) s!".Lnan{i}" s!".Ldone{i}").map (·.toFragment))
  | .fmax => throwE ((Builtin.fmax (fw c) (legacy xmms[c.dst]!) (legacy xmms[c.src]!)
      (legacy xmms[c.tmp]!) s!".Lnan{i}" s!".Ldone{i}").map (·.toFragment))
  | .u32ToF => throwE ((Builtin.u32ToFloat (fw c) (legacy xmms[c.dst]!) (r c.src)
      (r c.tmp)).map (·.toFragment))
  | .u64ToF => throwE ((Builtin.u64ToFloat (fw c) (legacy xmms[c.dst]!) (r c.src) (r c.tmp)
      s!".Ldone{i}").map (·.toFragment))
  | .fToU32 => throwE ((Builtin.floatToU32 (fw c) (r c.dst) (legacy xmms[c.src]!)).map
      (·.toFragment))
  | .fToU64 => throwE ((Builtin.floatToU64 (fw c) (r c.dst) (r c.tmp) (legacy xmms[c.src]!)
      (legacy xmms[c.a]!) (legacy xmms[c.b]!)).map (·.toFragment))
  | .fma => (Builtin.fmaVerified (fw c) (legacy xmms[c.dst]!) (legacy xmms[c.src]!)
      (legacy xmms[c.tmp]!)).toFragment
where
  /-- The floating-point cases use `w` for the precision: `w32` is `float`, else `double`. -/
  fw (c : Case) : Builtin.FloatWidth := if c.w == .w32 then .f32 else .f64

def widths : List OpWidth := OpWidth.all

/-- A register index for `dst`/`src`/`tmp`: usually random, sometimes equal to another. -/
def genGpr : Rand Nat := do return gprIndex (← pick usable)

/-- `n` distinct `%xmm` indices. -/
def distinctXmms (n : Nat) : Rand (List Nat) := do
  let mut xs : List Nat := []
  for _ in [0:n] do
    let mut x ← below 16
    while xs.contains x do x ← below 16
    xs := xs ++ [x]
  return xs

/-- A floating-point case (`fmin`, `fmax` or a conversion). -/
def genFloatCase : Rand Case := do
  let w := if (← below 2) == 0 then OpWidth.w32 else .w64
  let k ← below 6
  match k with
  | 0 | 1 =>
    let xs ← distinctXmms 3
    return { kind := if k == 0 then .fmin else .fmax, w, dst := xs[0]!, src := xs[1]!,
             tmp := xs[2]! }
  | 2 | 3 =>
    let src ← genGpr
    let mut tmp ← genGpr
    if k == 3 then while tmp == src do tmp ← genGpr
    else if (← below 5) == 0 then tmp := src
    return { kind := if k == 2 then .u32ToF else .u64ToF, w, dst := ← below 16, src, tmp }
  | 4 => return { kind := .fToU32, w, dst := ← genGpr, src := ← below 16 }
  | _ =>
    let dst ← genGpr
    let mut tmp ← genGpr
    while tmp == dst do tmp ← genGpr
    let xs ← distinctXmms 3
    return { kind := .fToU64, w, dst, tmp, src := xs[0]!, a := xs[1]!, b := xs[2]! }

def genCase : Rand Case := do
  let k ← below 122
  if k ≥ 115 then
    -- fma: `dst` the accumulator, `src` and `tmp` the factors (xmm indices).
    let d ← below 16
    let x ← if (← below 6) == 0 then pure d else below 16
    let y ← if (← below 6) == 0 then pure x else below 16
    return { kind := .fma, w := if (← below 2) == 0 then .w32 else .w64, dst := d, src := x,
             tmp := y }
  if k ≥ 100 then return ← genFloatCase
  let w ← pick widths
  let dst ← genGpr
  -- `src` aliases `dst` or (below) `tmp` now and then.
  let src ← if (← below 5) == 0 then pure dst else genGpr
  if k < 10 then return { kind := .bswap, w, dst }
  else if k < 20 then
    let kind := if k < 15 then Kind.fabs else .fneg
    let d ← below 16
    let mut x ← below 16
    while x == d do x ← below 16
    return { kind, w := if (← below 2) == 0 then .w32 else .w64, dst := d, src := x, tmp := dst }
  else if k < 23 then return { kind := .zero, dst := ← below 16 }
  else if k < 50 then
    let kind := if k < 31 then Kind.clz else .ctz
    let feature := (← below 2) == 0
    let mut tmp ← genGpr
    while tmp == dst do tmp ← genGpr
    let src ← if (← below 5) == 0 then pure tmp else pure src
    return { kind, w, feature, dst, src, tmp }
  else if k < 85 then
    let cmp := (← below 2) == 0
    return { kind := .selGpr, w, dst, src, cc := ← pick Select.allCondCodes, cmp,
             a := ← genGpr, b := ← genGpr }
  else
    let d ← below 16
    let s ← if (← below 5) == 0 then pure d else below 16
    let cmp := (← below 2) == 0
    return { kind := .selXmm, dst := d, src := s, cc := ← pick Select.allCondCodes, cmp,
             a := ← genGpr, b := ← genGpr }

/-- Every builtin form at every width, every condition code at every width (both flag
sources), every condition code for `xmm`, and `trap`. -/
def directed : List Case := Id.run do
  let ax := gprIndex .rax; let di := gprIndex .rdi; let cx := gprIndex .rcx
  let r8 := gprIndex .r8; let r15 := gprIndex .r15
  let mut cs : List Case := []
  for w in widths do
    cs := cs ++ [{ kind := .bswap, w, dst := r15 }, { kind := .bswap, w, dst := ax }]
    for kind in [Kind.clz, .ctz] do
      for feature in [false, true] do
        cs := cs ++ [{ kind, w, feature, dst := ax, src := di, tmp := cx },
          { kind, w, feature, dst := r8, src := r8, tmp := r15 },
          { kind, w, feature, dst := r15, src := cx, tmp := cx }]
    for cc in Select.allCondCodes do
      cs := cs ++ [{ kind := .selGpr, w, cc, dst := ax, src := di },
        { kind := .selGpr, w, cc, dst := r8, src := r15, cmp := true, a := di, b := cx }]
  for cc in Select.allCondCodes do
    cs := cs ++ [{ kind := .selXmm, cc, dst := 1, src := 15 },
      { kind := .selXmm, cc, dst := 15, src := 0, cmp := true, a := ax, b := di },
      { kind := .selXmm, cc, dst := 3, src := 3 }]
  for kind in [Kind.fabs, .fneg] do
    for w in [OpWidth.w32, .w64] do
      cs := cs ++ [{ kind, w, dst := 0, src := 1, tmp := ax },
        { kind, w, dst := 15, src := 8, tmp := r15 }, { kind, w, dst := 7, src := 15, tmp := di }]
  cs := cs ++ [{ kind := .zero, dst := 0 }, { kind := .zero, dst := 9 },
    { kind := .zero, dst := 15 }]
  for w in [OpWidth.w32, .w64] do
    for kind in [Kind.fmin, .fmax] do
      cs := cs ++ [{ kind, w, dst := 0, src := 1, tmp := 2 },
        { kind, w, dst := 15, src := 8, tmp := 7 }, { kind, w, dst := 9, src := 15, tmp := 0 }]
    for kind in [Kind.u32ToF, .u64ToF] do
      cs := cs ++ [{ kind, w, dst := 0, src := di, tmp := ax },
        { kind, w, dst := 15, src := r15, tmp := r8 }]
    cs := cs ++ [{ kind := .u32ToF, w, dst := 3, src := cx, tmp := cx },
      { kind := .fToU32, w, dst := ax, src := 0 }, { kind := .fToU32, w, dst := r15, src := 15 },
      { kind := .fToU64, w, dst := ax, tmp := cx, src := 0, a := 1, b := 2 },
      { kind := .fToU64, w, dst := r15, tmp := r8, src := 15, a := 8, b := 0 }]
    cs := cs ++ [{ kind := .fma, w, dst := 0, src := 1, tmp := 2 },
      { kind := .fma, w, dst := 15, src := 8, tmp := 9 },
      { kind := .fma, w, dst := 3, src := 3, tmp := 12 },
      { kind := .fma, w, dst := 7, src := 14, tmp := 14 }]
  cs := cs ++ [{ kind := .trap }]
  return cs

/-! ## Program -/

def ins (op : Operation .W64) : Item := .instr (.regular .W64 .W64 op false)

def Case.items (c : Case) (i : Nat) : List Item :=
  let name := s!"bt_f{i}"
  let pre : List Item :=
    if c.cmp then [ins (.cmp (.reg (.low gprs[c.a]! .W64)) (.reg (.low gprs[c.b]! .W64)))]
    else []
  let frag := c.fragment i
  [Item.align 4 .explicit, Item.label name] ++ pre ++ frag.items ++ [ins .ret, Item.label s!".Lend_{i}"]

def Case.symbol (_ : Case) (i : Nat) : Symbol :=
  { name := s!"bt_f{i}", type := .function,
    definition := some (.atLabel (.untilLabel s!".Lend_{i}")) }

def program (cases : List Case) : X86Asm.Program :=
  { sections := [⟨.text, (cases.zipIdx.map fun (c, i) => c.items i).flatten⟩],
    symbols := cases.zipIdx.map fun (c, i) => c.symbol i }

/-- Errors from the program checker, the code-model checker and the instruction checker. -/
def checkAll (p : X86Asm.Program) : List String := Id.run do
  let mut errs : List String := (p.check.map fun e => s!"{repr e}")
  for cm in [CodeModel.nonPic, .pie, .pic] do
    errs := errs ++ (p.checkCodeModel cm).map fun e => s!"{repr e}"
  for s in p.sections do
    for it in s.items do
      if let .kraken (.instr i) := it then
        if let .error e := checkInstr [.lzcnt, .bmi1, .fma] i then
          errs := errs ++ [s!"{Kraken.X64.ATT.instr i}: {e}"]
  return errs

def Case.row (c : Case) (i : Nat) : String :=
  s!"  \{bt_f{i}, {c.kind.code}, {c.w.bits}, {if c.feature then 1 else 0}, {c.dst}, {c.src}, " ++
  s!"{c.tmp}, {condIndex c.cc}, {if c.cmp then 1 else 0}, {c.a}, {c.b}},"

def main (args : List String) : IO UInt32 := do
  let [seedS, countS, out] := args
    | IO.eprintln "usage: builtins-gen SEED COUNT OUTDIR"; return 2
  let some seed := seedS.toNat? | IO.eprintln "bad seed"; return 2
  let some count := countS.toNat? | IO.eprintln "bad count"; return 2
  let random : List Case :=
    (List.range count).mapM (fun _ => genCase) |>.run' (UInt64.ofNat (2 * seed + 1))
  let cases := directed ++ random
  let p := program cases
  let errs := checkAll p
  unless errs.isEmpty do
    for e in errs.take 20 do IO.eprintln s!"builtins-gen: {e}"
    return 1
  let mut hdr := "/* Generated by builtins-gen. */\n"
  for (_, i) in cases.zipIdx do
    hdr := hdr ++ s!"extern void bt_f{i}(void);\n"
  hdr := hdr ++ s!"#define BT_NCASES {cases.length}\n#define BT_SEED {seed}ULL\n"
  hdr := hdr ++ "static const struct bt_case bt_cases[] = {\n"
  for (c, i) in cases.zipIdx do
    hdr := hdr ++ c.row i ++ "\n"
  hdr := hdr ++ "};\n"
  IO.FS.createDirAll out
  ElfOut.writeProgram (out ++ "/builtins") (← peepholeChecked { features := [.lzcnt, .bmi1, .fma] } p)
  IO.FS.writeFile (out ++ "/builtins_cases.h") hdr
  return 0

end BuiltinsGen

def main (args : List String) : IO UInt32 := BuiltinsGen.main args
