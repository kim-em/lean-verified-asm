/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Marking

/-!
# The BTI link oracle: generator

`a64-bti-link-gen OUTDIR` writes the programs of `tests/aarch64/bti-link.sh` (milestone 21, step
21.16), each printed by `AArch64Asm.MarkedProgram.print` after `check`, so that its property note
is the one the BTI and PAC checks justify. Every frame-generated function is built by
`Frame.functionWith` with `Target.frame` and `Target.fnOptions`, so under `--bti` it starts with
`bti c`, or with `paciasp` under `--pac-ret` too; `far.s`'s hand-built `lx_bt_far` is the
exception, padless on purpose:

* `far.s` (`nonPic`, `--bti`): `bti_main` calls `lx_bt_far` with `bl`. `lx_bt_far`, in `.lx_far`
  (which the script places at `0x20000000` and checks is beyond the linked `bl`'s reach),
  returns 42 and has **no pad**: it is a local
  label reached only by a direct call, so it does not escape (`Bti.EscRef`), and the BTI check
  passes without one. This is BT2's case: a far branch to a padless target in the same link unit,
  which `ld` must route through a `bti c` stub of its own.
* `ext.s` (`pic`, `--bti`): `ext`, a leaf returning 7, the PLT's resolved destination;
* `call-pie.s` (`pie`, `--bti`): `bti_main` calls `ext` (`bl ext`, through its PLT entry);
* `call-pic.s` (`pic`, `--bti`): `lx_bt_shl` calls `ext` the same way, for a `-shared` link;
* `canon.s` (`nonPic`, `--bti`, `assumeCanonicalPlt`): `bti_main` takes `ext`'s address
  (`adrp`/`add :lo12:`, which forces a canonical PLT entry) and calls it with `blr`;
* `bp.s` and `bp2.s` (`pic`, `--bti --pac-ret`), `b.s` (`--bti`), `p.s` (`--pac-ret`) and `u.s`
  (no option, so no note): leaves `lx_bt_bp`, `lx_bt_bp2`, `lx_bt_b`, `lx_bt_p` and `lx_bt_u`,
  for the links of the AND and of `-z force-bti`.

`masks.txt` has one line per program, `NAME MASK`, the mask `check` gave it as `readelf -n`
prints it (`BTI, PAC`, `BTI`, `PAC`, or `none`); the generator fails if a mask is not the one
stated here, printing the check's reasons. The `#guard`s below establish the same at build time, and
that `lx_bt_far` is padless.
-/

open VerifiedAsm AArch64Asm AArch64Asm.Frame Kraken.AArch64

namespace A64BtiLinkGen

-- Only the fragments' code is used, which does not depend on the PAC algorithm their
-- specifications are stated at.
attribute [local instance] PACFunction.unimplemented

def code (p : Code) : FnPart := .code { prog := p }

def fnSym (n : String) : Symbol :=
  { name := n, binding := .global, type := .function,
    definition := some (.atLabel (.untilLabel s!".Lend_{n}")) }

def extSym : Symbol := { name := "ext", type := .function }

/-- A whole function through `Frame.functionWith` with the target's frame and options. -/
def function (t : Target) (cfg : FrameConfig) (name : String) (parts : List FnPart) :
    Except String (List Item) := do
  let items ← Frame.functionWith (t.frame cfg) name parts t.fnOptions
  return items ++ [Item.label s!".Lend_{name}"]

/-- A leaf returning `k`. -/
def leaf (t : Target) (name : String) (k : Nat) : Except String (List Item) :=
  function t { leaf := true } name [code (movInto .X0 k)]

/-- The far section, which the script places at `0x20000000`
(`--section-start=.lx_far=0x20000000`) and checks is beyond the linked `bl`'s reach. -/
def farSec : SectionName := .custom ".lx_far" { exec := true }

/-- The far call's padless target: `mov x0, #42; ret`, at a label that does not escape. -/
def farTarget : List Item :=
  [Item.align 2 .explicit, Item.label "lx_bt_far"] ++ (movInto .X0 42 ++ [retInstr]).map Item.kraken ++
    [Item.label ".Lend_far"]

/-- `lx_bt_far`'s symbol: local and not a function, so it does not escape (`Bti.symEsc`). -/
def farSym : Symbol :=
  { name := "lx_bt_far", binding := .local, definition := some (.atLabel (.untilLabel ".Lend_far")) }

def farProgram (t : Target) : Except String AArch64Asm.Program := do
  let main ← function t {} "bti_main" [code (CodeModel.call .nonPic false "lx_bt_far" ".Lskip")]
  return { sections := [{ name := .text, items := main }, { name := farSec, items := farTarget }],
           symbols := [fnSym "bti_main", farSym] }

/-- One function calling `ext` directly (`bl ext`). -/
def callProgram (t : Target) (name : String) : Except String AArch64Asm.Program := do
  let f ← function t {} name [code (CodeModel.call t.codeModel false "ext" ".Lskip")]
  return { sections := [{ name := .text, items := f }], symbols := [fnSym name, extSym] }

/-- `bti_main` calls `ext` through its address, taken directly (a canonical PLT entry). -/
def canonProgram (t : Target) : Except String AArch64Asm.Program := do
  let f ← function t {} "bti_main"
    [code (CodeModel.funcAddr .nonPic false "ext" .X9 ++ [Emit.blr .X9])]
  return { sections := [{ name := .text, items := f }], symbols := [fnSym "bti_main", extSym] }

def leafProgram (t : Target) (name : String) (k : Nat) : Except String AArch64Asm.Program := do
  let f ← leaf t name k
  return { sections := [{ name := .text, items := f }], symbols := [fnSym name] }

/-! ## The programs -/

def tB (cm : CodeModel) : Target := { bti := true, codeModel := cm }
def tBP : Target := { bti := true, pacRet := some .adjacent, codeModel := .pic }
def tP : Target := { pacRet := some .adjacent, codeModel := .pic }

/-- Name, target, program, and the mask `check` must give it (as `readelf -n` prints it). -/
def programs : List (String × Target × Except String AArch64Asm.Program × String) :=
  [("far", tB .nonPic, farProgram (tB .nonPic), "BTI"),
   ("ext", tB .pic, leafProgram (tB .pic) "ext" 7, "BTI"),
   ("call-pie", tB .pie, callProgram (tB .pie) "bti_main", "BTI"),
   ("call-pic", tB .pic, callProgram (tB .pic) "lx_bt_shl", "BTI"),
   ("canon", { tB .nonPic with assumeCanonicalPlt := true },
     canonProgram { tB .nonPic with assumeCanonicalPlt := true }, "BTI"),
   ("bp", tBP, leafProgram tBP "lx_bt_bp" 1, "BTI, PAC"),
   ("bp2", tBP, leafProgram tBP "lx_bt_bp2" 2, "BTI, PAC"),
   ("b", tB .pic, leafProgram (tB .pic) "lx_bt_b" 3, "BTI"),
   ("p", tP, leafProgram tP "lx_bt_p" 5, "PAC"),
   ("u", { codeModel := .pic }, leafProgram { codeModel := .pic } "lx_bt_u" 4, "none")]

/-- The mask as `readelf -n` prints it. -/
def maskText : Option UInt32 → String
  | none => "none"
  | some m => match m &&& 1 != 0, m &&& 2 != 0 with
    | true, true => "BTI, PAC" | true, false => "BTI" | false, true => "PAC" | _, _ => "none"

/-- The marked program, or why there is none. -/
def marked (t : Target) (ep : Except String AArch64Asm.Program) : Except String MarkedProgram :=
  match ep with
  | .error e => .error e
  | .ok p => match check t p with
    | .error es => .error s!"check: {es.toList.take 3}"
    | .ok c => .ok c.marked

/-! Every program gets the mask stated for it, with no reasons. -/
#guard programs.all fun (_, t, ep, want) => match marked t ep with
  | .ok m => maskText m.featureAnd == want && m.notes.isEmpty
  | .error _ => false

/-! The far target is padless: the first instruction at `lx_bt_far` in `far`'s checked program
is neither an entry pad nor a jump pad, yet the BTI bit is set (above). That it is exactly
`mov x0, #42` is the linked-image check's (`tests/aarch64/bti-link.sh`). -/
#guard match marked (tB .nonPic) (farProgram (tB .nonPic)) with
  | .ok m => m.checked.program.sections.any fun s =>
      match Bti.landing (s.items.dropWhile (fun it => match it with | .kraken (.label l) => l != "lx_bt_far" | _ => true) |>.drop 1) with
      | some (.kraken (.instr i)) => !Bti.isEntryPad i && !Bti.isJumpPad i
      | _ => false
  | .error _ => false

def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: a64-bti-link-gen OUTDIR"; return 2
  IO.FS.createDirAll out
  let mut bad := false
  let mut masks := ""
  for (name, t, ep, want) in programs do
    match marked t ep with
    | .error e => IO.eprintln s!"a64-bti-link-gen: {name}: {e}"; bad := true
    | .ok m =>
      let got := maskText m.featureAnd
      if got != want then
        IO.eprintln s!"a64-bti-link-gen: {name}: mask {got}, expected {want}"
        for l in m.notes.take 10 do IO.eprintln s!"  {l}"
        bad := true
      masks := masks ++ s!"{name} {got}\n"
      IO.FS.writeFile s!"{out}/{name}.s" m.print
  IO.FS.writeFile s!"{out}/masks.txt" masks
  return if bad then 1 else 0

end A64BtiLinkGen

def main (args : List String) : IO UInt32 := A64BtiLinkGen.main args
