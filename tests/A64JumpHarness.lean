/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import A64JumpSample
import AArch64Asm.Interface

/-!
# The AArch64 jump-table harness: generator

`a64-jump-harness DIR SEED COUNT` writes the cases of the AArch64 jump-table harness (milestone
19, step 19.8; `tests/aarch64/jump-harness.sh`, the C driver `tests/aarch64/jump/driver.c`, its
trampoline and `tests/aarch64/jump_check.py`) into `DIR`:

* `sw-off.s` and `sw-on.s`: the directed switches and `COUNT` random ones, each a leaf function
  `lx_sw{k}(long x)` built by `Frame.function` with the dispatch as a `FnPart.dispatch` part of
  the public constructors (`Jump.tableCheckedPart` for a bounds-checked switch, `Jump.tablePart`
  for an unchecked one), under `Bti.off` and `Bti.on`. Each program is `AArch64Asm.check`ed
  under all three code models with every table declared (`Jump.checkedDecl`, `Jump.decl`), and
  under `Bti.on` `Program.checkLandingPads` must accept the dispatches' landing pads; the
  printed sources must be the same under the three models (one object serves all three links);
* `sw-nopads.s`: the `Bti.on` program without its `bti j` case entries, which
  `checkLandingPads` must refuse at every pad (a negative control for `jump_check.py`), printed
  unchecked;
* `ref.c`: every switch as a C `switch` statement (`c_sw{k}`), the reference GCC compiles;
* `cases.txt`: the case map, each switch's entries that are cases (the others are holes), from
  which `jump_check.py` names the label each linked entry must reach;
* `jump_cases.h`: the table the driver runs (kind, length, index and scratch registers);
* `sw.txt`: the inventory, one line per switch, from which the script computes the calls and
  checks the driver must report and checks the directed shapes;
* `mut/`: the same files for the mutants, each a switch broken one way after its pristine twin
  (the same switch, which must pass), printed unchecked (the twins alone pass `check`);
* `edge/`: one bounds-checked switch (`edge.s`, `ref.c`) for the static links that put its
  table's farthest entry exactly at, and 4 bytes past, each end of the signed 32-bit range.

Each table is followed by the label `.LJTE{k}` (`withEnd`), so that its length can be read from
the linked ELF. The switches' case values and defaults are 64-bit; holes go to the default label. The index and
scratch registers are drawn from `x0`–`x18`, which a leaf body may write.
-/

open Kraken.AArch64 VerifiedAsm AArch64Asm AArch64Asm.Jump A64JumpSample

namespace A64JumpHarness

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

/-- A random number below `n` (`n > 0`). -/
def below (n : Nat) : Rand Nat := do return (← next).toNat % n

/-- A random 64-bit case value, often an extreme one. -/
def randVal : Rand Nat := do
  let v := (← next).toNat
  return match ← below 8 with
    | 0 => 0 | 1 => 2 ^ 64 - 1 | 2 => 2 ^ 63 | 3 => 2 ^ 63 - 1 | 4 => v % 65536
    | _ => v

/-! ## Switches -/

/-- The registers an index or scratch register is drawn from: those a leaf body may write. -/
def regs : Array XReg :=
  #[.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15, .X16,
    .X17, .X18]

def reg (i : Nat) : XReg := regs.getD i .X0

def regNum (r : XReg) : Nat := (regs.findIdx? (· == r)).getD 99

/-- A harness switch: the sample's `Switch`, bounds-checked (`Jump.tableChecked`) or not
(`Jump.table`), and its tag (a directed shape, or `random`). -/
structure HSwitch where
  sw : Switch
  checked : Bool
  tag : String

instance : Inhabited HSwitch := ⟨⟨{ idx := .X1, tmp := .X2, cases := [], dflt := 0 }, true, ""⟩⟩

def HSwitch.regsOk (h : HSwitch) : Bool := (Regs.mk? h.sw.idx h.sw.tmp).isSome

/-- The dispatch of switch `k`, as the constructors give it. -/
def HSwitch.block (h : HSwitch) (bti : Bti) (k : Nat) : Linked (Mem 64 → Prop) :=
  if h.checked then tableChecked bti (tableLabel k) (dfltLabel k) (h.sw.targets k) h.sw.regs
  else table bti (tableLabel k) (h.sw.targets k) h.sw.regs

/-- The dispatch part, from the checked constructors. -/
def HSwitch.part (h : HSwitch) (bti : Bti) (k : Nat) : Except String Frame.FnPart :=
  if h.checked then tableCheckedPart bti (tableLabel k) (dfltLabel k) (h.sw.targets k) h.sw.regs
  else tablePart bti (tableLabel k) (h.sw.targets k) h.sw.regs

/-- The declaration for the checker. -/
def HSwitch.decl (h : HSwitch) (k : Nat) : JumpTableDecl :=
  if h.checked then checkedDecl (tableLabel k) (dfltLabel k) (h.sw.targets k) h.sw.regs
  else Jump.decl (tableLabel k) (h.sw.targets k) h.sw.regs

/-- The body of switch `k`'s function: the index into its register, the dispatch, each case
(its value into `x0`, then an early return) and the default. -/
def HSwitch.parts (h : HSwitch) (bti : Bti) (k : Nat) (pads : Bool) :
    Except String (List Frame.FnPart) := do
  let d ← h.part bti k
  return [.code { prog := movIdx h.sw.idx }, d] ++
    (h.sw.cases.zipIdx.flatMap fun (c, j) => match c with
      | some v => [caseCode (caseLabel k j) bti pads v, .earlyReturn]
      | none => []) ++
    [caseCode (dfltLabel k) bti pads h.sw.dflt]

/-- Switch `k`'s function, as items, ending at `.Lend_lx_sw{k}`. -/
def HSwitch.items (h : HSwitch) (bti : Bti) (k : Nat) (pads : Bool) :
    Except String (List Item) := do
  let items ← Frame.function { leaf := true } (fnName k) (← h.parts bti k pads)
  return items ++ [Item.label s!".Lend_{fnName k}"]

/-- The label `.LJTE{k}` after table `k`'s last entry, so that `jump_check.py` reads every table's
length from the linked ELF (its symbols `.LJT{k}` and `.LJTE{k}`). -/
def endLabel (k : Nat) : String := s!".LJTE{k}"

def withEnd (k : Nat) (secs : List Section) : List Section :=
  match secs.reverse with
  | s :: rest => (rest.reverse ++ [{ s with items := s.items ++ [Item.label (endLabel k)] }])
  | [] => []

/-- The program of the switches `hs`; `edit k items` rewrites switch `k`'s function and
`editData k secs` its table (for the mutants). -/
def program (bti : Bti) (hs : List HSwitch) (pads : Bool := true)
    (edit : Nat → List Item → List Item := fun _ is => is)
    (editData : Nat → List Section → List Section := fun _ s => s) :
    Except String AArch64Asm.Program := do
  let fns ← hs.zipIdx.mapM fun (h, k) => return edit k (← h.items bti k pads)
  return { sections := [{ name := .text, items := fns.flatten }] ++
             hs.zipIdx.flatMap (fun (h, k) => withEnd k (editData k (h.block bti k).dataSections))
           symbols := hs.zipIdx.map fun (_, k) => fnSym (fnName k) }

def decls (hs : List HSwitch) : List JumpTableDecl := hs.zipIdx.map fun (h, k) => h.decl k

def pads (bti : Bti) (hs : List HSwitch) : List Kraken.Label :=
  hs.zipIdx.flatMap fun (h, k) => (h.block bti k).landingPads

def cms : List CodeModel := [.nonPic, .pie, .pic]

def cmName : CodeModel → String
  | .nonPic => "nonpic" | .pie => "pie" | .pic => "pic"

/-! ## The directed and random switches -/

/-- A table of `n` entries with cases at 0, 1, `n / 2`, `n - 2` and `n - 1` (values `vs`) and
holes elsewhere. -/
def sparse (n : Nat) (vs : List Nat) : List (Option Nat) :=
  let at_ := [0, 1, n / 2, n - 2, n - 1]
  (List.range n).map fun i => match at_.findIdx? (· == i) with
    | some j => some (vs.getD j j)
    | none => none

def ext : List Nat := [0, 2 ^ 64 - 1, 2 ^ 63, 2 ^ 63 - 1, 1]

def sw (idx tmp : XReg) (cases : List (Option Nat)) (dflt : Nat) : Switch :=
  { idx, tmp, cases, dflt }

/-- The directed switches. The script (`coverage`) pins each by its full shape. -/
def directed : List HSwitch :=
  [⟨sw .X1 .X2 [some 7] 9, true, "len1"⟩,
   ⟨sw .X2 .X1 [none, some (2 ^ 64 - 1)] 0, true, "len2-hole0"⟩,
   ⟨sw .X3 .X4 [some 1, some 2, none] (2 ^ 63), true, "last-hole"⟩,
   ⟨sw .X0 .X9 [some 10, some 11, none, some 13, some 14] 15, true, "idx-x0"⟩,
   ⟨sw .X9 .X0 [some 20, none, some 22, some 23, some 24] 25, true, "tmp-x0"⟩,
   ⟨sw .X18 .X17 [some 30, some 31, some 32, none, some 34, some 35] 36, true, "x18-x17"⟩,
   ⟨sw .X16 .X18 [some 40, some 41, none, none, some 44, some 45] 46, true, "x16-x18"⟩,
   ⟨sw .X5 .X6 (sparse 4095 ext) 4095, true, "imm-max"⟩,
   ⟨sw .X7 .X8 (sparse 4096 ext.reverse) 4096, true, "movz-min"⟩,
   ⟨sw .X10 .X11 (sparse 65535 ext) 65535, true, "movz-max"⟩,
   ⟨sw .X12 .X13 (sparse 65536 ext.reverse) 65536, true, "movk-min"⟩,
   ⟨sw .X14 .X15 (sparse 65537 ext) (2 ^ 64 - 2), true, "movk"⟩,
   ⟨sw .X1 .X2 [some 50] 51, false, "plain-len1"⟩,
   ⟨sw .X0 .X3 [none, some 61, none, some 63, none] 64, false, "plain-holes"⟩,
   ⟨sw .X17 .X18 [some 70, some 71, some 72, some 73] 74, false, "plain-x17"⟩]

/-- Random switch `k`. Its diversity is partly fixed by `k`, so that the script's minimums
(`coverage`) hold for every seed: the index register is `x(k mod 19)` (the scratch register is
random), every fourth switch (`k % 4 = 3`) is unchecked, two of every sixteen (`k % 16` = 7,
unchecked, and 14, checked) have 41 to 600 entries (the others 1 to 40), and of every five the
first has a hole first, the second a hole last and the third no hole (the others a hole at
random a quarter of the time). -/
def randSwitch (k : Nat) : Rand HSwitch := do
  let i := k % regs.size
  let j ← below (regs.size - 1)
  let idx := reg i
  let tmp := reg ((i + 1 + j) % regs.size)
  let checked := k % 4 != 3
  let r ← below 560
  let len := if k % 16 == 7 || k % 16 == 14 then 41 + r else 1 + r % 40
  let mut cases := #[]
  for e in [0:len] do
    let h ← below 4
    let v ← randVal
    let hole := match k % 5 with
      | 0 => e == 0 || (e != len - 1 && h == 0)
      | 1 => e == len - 1 || (e != 0 && h == 0)
      | 2 => false
      | _ => h == 0
    cases := cases.push (if hole then none else some v)
  let d ← randVal
  return ⟨{ idx, tmp, cases := cases.toList, dflt := d }, checked, "random"⟩

def randSwitches (seed count : Nat) : List HSwitch :=
  ((List.range count).mapM randSwitch) |>.run' (UInt64.ofNat (2 * seed + 1))

/-! ## The C side -/

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- Switch `k` as a C `switch` statement. -/
def cSwitch (h : HSwitch) (k : Nat) : String :=
  let cs := h.sw.cases.zipIdx.filterMap fun (c, j) => c.map fun v =>
    s!"    case {j}: return (long){hex v}ul;\n"
  s!"long c_sw{k}(long x) \{\n  switch (x) \{\n{String.join cs}" ++
    s!"    default: return (long){hex h.sw.dflt}ul;\n  }\n}\n"

def refC (hs : List HSwitch) (gen : String) : String :=
  s!"/* Generated by {gen}: the switches as C switch statements. */\n" ++
    String.join (hs.zipIdx.map fun (h, k) => cSwitch h k)

def holes (h : HSwitch) : Nat := (h.sw.cases.filter (·.isNone)).length

def end_ (c : Option (Option Nat)) : String := match c with
  | some (some _) => "case" | _ => "hole"

/-- The inventory line of switch `k` (`role`: a mutant's or twin's name, or empty). -/
def line (h : HSwitch) (k : Nat) (role : String := "") : String :=
  s!"sw={k} kind={if h.checked then "checked" else "plain"} n={h.sw.cases.length} " ++
    s!"idx={regNum h.sw.idx} tmp={regNum h.sw.tmp} holes={holes h} " ++
    s!"first={end_ h.sw.cases.head?} last={end_ h.sw.cases.getLast?} tag={h.tag}" ++
    (if role.isEmpty then "" else " " ++ role)

def header (hs : List HSwitch) (gen : String) : String :=
  s!"/* Generated by {gen}. */\n#define JH_NSW {hs.length}\n" ++
    "static const struct jh_sw jh_sws[JH_NSW] = {\n" ++
    String.join (hs.zipIdx.map fun (h, k) =>
      s!"  \{{k}, {if h.checked then 1 else 0}, {h.sw.cases.length}, " ++
        s!"{regNum h.sw.idx}, {regNum h.sw.tmp}},\n") ++
    "};\n"

/-- The case map, from the switches themselves (not the generated tables): switch `k`'s entries
that are cases, so that `jump_check.py` can name the label each entry must reach (`.Lc{k}_{j}`
for a case `j`, `.Ld{k}` for a hole). -/
def caseMap (hs : List HSwitch) : String :=
  String.join (hs.zipIdx.map fun (h, k) =>
    let cs := h.sw.cases.zipIdx.filterMap fun (c, j) => c.map fun _ => toString j
    s!"sw={k} cases={",".intercalate cs}\n")

def inventory (hs : List HSwitch) (roles : Nat → String := fun _ => "") : String :=
  String.join (hs.zipIdx.map fun (h, k) => line h k (roles k) ++ "\n")

/-! ## The mutants -/

/-- Replace the first item printing as `old` by `new`. -/
def replaceDir (old : Directive) (new : List Directive) (is : List Item) : List Item :=
  let t := Print.directive old
  match is.findIdx? (fun i => match i with | .kraken d => Print.directive d == t | _ => false) with
  | some j => is.take j ++ new.map Item.kraken ++ is.drop (j + 1)
  | none => is

/-- Insert `new` before the first item printing as `at_`. -/
def insertBefore (at_ : Directive) (new : List Directive) (is : List Item) : List Item :=
  replaceDir at_ (new ++ [at_]) is

/-- The mutants: name, switch, the edit of its function and of its table. Each must fail the
driver's checks of exactly the classes `jump-harness.sh` lists for it. -/
def mutants : List (String × HSwitch × (Nat → List Item → List Item) ×
    (Nat → List Section → List Section)) :=
  let base : Switch := sw .X3 .X9 [some 100, some 101, none, some 103, some 104] 105
  let h : HSwitch := ⟨base, true, "mutant"⟩
  let hp : HSwitch := ⟨base, false, "mutant"⟩
  let r : Regs := base.regs
  let none_ := fun (_ : Nat) (s : List Section) => s
  let noneT := fun (_ : Nat) (is : List Item) => is
  [ -- Entries 0 and 1 swapped: indices 0 and 1 reach each other's case.
    ("entry-swap", h, noneT, fun k _ =>
      let t := base.targets k
      let sw01 := (t.getD 1 "") :: (t.getD 0 "") :: t.drop 2
      [⟨.rodata, (tableBlock (tableLabel k) sw01).items⟩]),
    -- The bound one short: index `n - 1` goes to the default.
    ("bound-low", h, fun _ is => replaceDir (cmpImm r.idx 5) [cmpImm r.idx 4] is, none_),
    -- `b.hs` to the first case: every index out of range reaches case 0.
    ("bhs-case0", h, fun k is => replaceDir (bhs (dfltLabel k)) [bhs (caseLabel k 0)] is, none_),
    -- A case's value one off.
    ("case-value", h, fun _ is => replaceDir (Frame.movInto .X0 103 |>.headD (brDir .X0))
      (Frame.movInto .X0 102) is, none_),
    -- A write to x5, which is not a clobber.
    ("extra-reg", h, fun _ is => insertBefore (brDir r.tmp) (Frame.movInto .X5 0x1234) is, none_),
    -- A write to NZCV in an unchecked dispatch, which must keep it.
    ("nzcv", hp, fun _ is => insertBefore (addBase r.idx r.tmp) [cmpImm r.tmp 0] is, none_),
    -- `sp` moved by 16 in a case, and not restored.
    ("sp", h, fun _ is => insertBefore (Frame.movInto .X0 101 |>.headD (brDir .X0))
      [Emit.ins (.SUB_e (.low .SP .W64) (.low .SP .W64) (Frame.imm12 16))] is, none_),
    -- `d9` zeroed in a case: `fmov d9, xzr` (0x9e6703e9; Kraken has no FP instructions), as a
    -- word.
    ("simd", h, fun _ is => insertBefore (Frame.movInto .X0 103 |>.headD (brDir .X0))
      [.byteArray ⟨#[0xe9, 0x03, 0x67, 0x9e]⟩] is, none_)]

/-! ## Output -/

def emitChecked (name : String) (bti : Bti) (hs : List HSwitch) :
    Except String (String × Nat) := do
  let p ← program bti hs
  let ps := pads bti hs
  -- The declared clobbers are what the driver lets change (with `x0`, the result): the index and
  -- scratch registers, and NZCV exactly for a bounds-checked dispatch.
  for (h, k) in hs.zipIdx do
    unless (h.block bti k).clobbers == { xregs := [h.sw.idx, h.sw.tmp], nzcv := h.checked } do
      throw s!"{name}: switch {k}: the declared clobbers are {repr (h.block bti k).clobbers}"
  let mut out : Option String := none
  for cm in cms do
    match AArch64Asm.check { codeModel := cm, jumpTables := decls hs } p with
    | .error es => throw s!"{name} ({cmName cm}): check: {(es.toList.take 5).map toString}"
    | .ok c =>
      let s := AArch64Asm.print c
      if let some o := out then
        if o != s then throw s!"{name}: the printed program differs under {cmName cm}"
      out := some s
  let lp := p.checkLandingPads ps
  unless lp.isEmpty do throw s!"{name}: checkLandingPads: {(lp.take 5).map toString}"
  return (out.getD "", ps.length)

def main (args : List String) : IO UInt32 := do
  let [dir, seedS, countS] := args
    | IO.eprintln "usage: a64-jump-harness DIR SEED COUNT"; return 2
  let some seed := seedS.toNat? | IO.eprintln "a64-jump-harness: bad seed"; return 2
  let some count := countS.toNat? | IO.eprintln "a64-jump-harness: bad count"; return 2
  let gen := "a64-jump-harness"
  let hs := directed ++ randSwitches seed count
  if let some h := hs.find? (!·.regsOk) then
    IO.eprintln s!"a64-jump-harness: {h.tag}: the index and scratch registers are equal"; return 1
  IO.FS.createDirAll dir
  for (bti, nm) in [(Bti.off, "off"), (.on, "on")] do
    match emitChecked s!"sw-{nm}" bti hs with
    | .error e => IO.eprintln s!"a64-jump-harness: FAIL {e}"; return 1
    | .ok (s, np) =>
      -- The pads: every table entry under `on`, none under `off`.
      let want := if bti == .on then (hs.map (·.sw.cases.length)).sum else 0
      unless np == want do
        IO.eprintln s!"a64-jump-harness: FAIL sw-{nm}: {np} landing pads, expected {want}"; return 1
      IO.FS.writeFile s!"{dir}/sw-{nm}.s" s
  -- Without the pads: refused at every distinct pad.
  match program .on hs (pads := false) with
  | .error e => IO.eprintln s!"a64-jump-harness: FAIL sw-nopads: {e}"; return 1
  | .ok q =>
    let ps := pads .on hs
    let errs := q.checkLandingPads ps
    let nd := ps.eraseDups.length
    unless errs.length == nd && nd > 0 do
      IO.eprintln
        s!"a64-jump-harness: FAIL sw-nopads: {errs.length} landing-pad errors, expected {nd}"
      return 1
    IO.FS.writeFile s!"{dir}/sw-nopads.s" q.print
  IO.FS.writeFile s!"{dir}/ref.c" (refC hs gen)
  IO.FS.writeFile s!"{dir}/jump_cases.h" (header hs gen)
  IO.FS.writeFile s!"{dir}/sw.txt" (inventory hs)
  IO.FS.writeFile s!"{dir}/cases.txt" (caseMap hs)
  -- The mutants, each after its twin.
  let mhs := mutants.flatMap fun (_, h, _, _) => [h, h]
  let role := fun k => match mutants[k / 2]? with
    | some (n, _, _, _) => if k % 2 == 0 then s!"twin={n}" else s!"mutant={n}"
    | none => ""
  let edit := fun k is => if k % 2 == 1 then (match mutants[k / 2]? with
    | some (_, _, e, _) => e k is | none => is) else is
  let editData := fun k s => if k % 2 == 1 then (match mutants[k / 2]? with
    | some (_, _, _, e) => e k s | none => s) else s
  -- The twins alone pass `check`, and print as they do unchecked (nothing is relaxed).
  match program .off mhs, program .off mhs (edit := edit) (editData := editData) with
  | .ok tp, .ok mp =>
    match AArch64Asm.check { jumpTables := decls mhs } tp with
    | .error es =>
      IO.eprintln s!"a64-jump-harness: FAIL mut: the twins: {(es.toList.take 5).map toString}"
      return 1
    | .ok c =>
      unless c.program.print == tp.print do
        IO.eprintln "a64-jump-harness: FAIL mut: the checked twins print differently"; return 1
    -- Each mutant's edit changed its program.
    for (k, (n, _, _, _)) in (List.range mutants.length).zip mutants do
      let j := 2 * k + 1
      match program .off mhs (edit := fun i is => if i == j then edit i is else is)
          (editData := fun i s => if i == j then editData i s else s) with
      | .ok b =>
        if b.print == tp.print then
          IO.eprintln s!"a64-jump-harness: FAIL mutant {n}: the edit changes nothing"; return 1
      | .error e => IO.eprintln s!"a64-jump-harness: FAIL mutant {n}: {e}"; return 1
    IO.FS.createDirAll s!"{dir}/mut"
    IO.FS.writeFile s!"{dir}/mut/sw.s" mp.print
    IO.FS.writeFile s!"{dir}/mut/ref.c" (refC mhs s!"{gen} (mutants)")
    IO.FS.writeFile s!"{dir}/mut/jump_cases.h" (header mhs s!"{gen} (mutants)")
    IO.FS.writeFile s!"{dir}/mut/sw.txt" (inventory mhs role)
  | .error e, _ | _, .error e => IO.eprintln s!"a64-jump-harness: FAIL mut: {e}"; return 1
  -- The edge switch: three entries, the default (the last label of `.text`) in the middle.
  let eh : HSwitch := ⟨sw .X1 .X2 [some 0x1111, none, some 0x3333] 0x2222, true, "edge"⟩
  match emitChecked "edge" .on [eh] with
  | .error e => IO.eprintln s!"a64-jump-harness: FAIL {e}"; return 1
  | .ok (s, _) =>
    IO.FS.createDirAll s!"{dir}/edge"
    IO.FS.writeFile s!"{dir}/edge/edge.s" s
    IO.FS.writeFile s!"{dir}/edge/ref.c" (refC [eh] s!"{gen} (edge)")
    IO.FS.writeFile s!"{dir}/edge/sw.txt" (inventory [eh])
    IO.FS.writeFile s!"{dir}/edge/cases.txt" (caseMap [eh])
  return 0

end A64JumpHarness

def main (args : List String) : IO UInt32 := A64JumpHarness.main args
