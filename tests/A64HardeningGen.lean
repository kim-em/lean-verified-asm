/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Marking
import AArch64Asm.Jump.Table

/-!
# AArch64 hardening harness: generator

`a64-hardening-gen OUTDIR` writes, for each code model `cm` (`nonpic`, `pie`, `pic`), programs
printed by `AArch64Asm.MarkedProgram.print` after `check` (so the property note is the one the
BTI and PAC checks justify), for `tests/aarch64/hardening/run.sh` (milestone 21, step 21.14):

* `bti-{cm}.s`, under `{ bti := true }` (`--bti`): the functions below with prefix `hb`, each
  built by `Frame.functionWith` with `Target.frame` and `Target.fnOptions`, so each starts with
  `bti c`, and the jump table's cases with `bti j`;
* `pac-{cm}.s`, under `{ pacRet := some .adjacent }` (`--pac-ret`), prefix `hq`;
* `bp-{cm}.s`, under `{ bti := true, pacRet := some .adjacent }`, prefix `hp`, with `hp_flip`;
* `bpc-{cm}.s`, under `{ bti := true, pacRet := some .combined, features := [.pauth] }` (`retaa`),
  prefix `hc`, with `hc_flip`;
* `prot-{cm}.s`, under `{ stackProtector := true, bti := true, pacRet := some .adjacent }`:
  `sp_copy_s(src, len)` (no frame pointer), `sp_copy_f` (a frame pointer) and `sp_copy_d` (a
  dynamic frame: a 200-byte block allocated by `Frame.dynAlloc` first, live until the return, so
  the call and the copy run with `sp` below it; the buffer and the canary addressed from `x29`,
  the canary at `x29 - 8`), which pass their 32-byte buffer slot's address, the canary slot's
  value and address, and the block's address (`sp_copy_d`; 0 otherwise) to
  `sp_observe(buf, canary, canary_addr, block)`, copy `len` bytes from `src` into the buffer,
  sampling `sp` before the copy and comparing it at each byte, pass the sample and the OR of
  every byte's difference to `sp_copied(sp_at_copy, diff)` (whose own entry `sp` the driver also
  records), and return the buffer's first 8 bytes.

The functions of a set with prefix `p`:

* `p_leaf(x) = 3x + k`, a leaf, with `k` distinct per set (`leafK`: `hb` 1, `hq` 2, `hp` 3,
  `hc` 4), so that every call shows which leaf it reached;
* `p_frame(fp, x) = fp(x) + 1`, a call through `blr x9` (BTYPE `10` at the target);
* `p_switch(i)`: a bounds-checked jump table (`Jump.tableCheckedPart`, dispatched by `br x2`,
  BTYPE `11` at the cases): case `j < 6` returns `100 + 7j`; the default, 7, is reached by the
  bounds check's `b.hs`, a direct branch, not by `br x2`;
* `p_tail(x)`, not a `Frame.function` (whose bodies hold no `br`): the entry pad (`bti c`, or under
  `pacRet` `paciasp; autiasp`, which is the pad), then `p_leaf`'s address in `x16` and `br x16`
  (BTYPE `01` at `p_leaf`), so `p_tail(x) = p_leaf(x)`;
* with a flip, `p_flip(flip)`: a frame with a frame pointer that calls `pac_flip_cb(x29, flip)`
  (the driver flips bit 54 of the saved `x30`, at `[x29, #8]`, when `flip` is nonzero) and returns
  1234.

`masks.txt` has one line per program, `NAME MASK`, the property mask `check` gave it as
`readelf -n` prints it (`BTI, PAC`, `BTI`, `PAC`, or `none`); the generator fails if a mask is not
the one its target asks for (a check refusing generated code), printing the check's reasons.
-/

open VerifiedAsm AArch64Asm AArch64Asm.Frame Kraken.AArch64

namespace A64HardeningGen

-- Only the fragments' code is used, which does not depend on the PAC algorithm their
-- specifications are stated at.
attribute [local instance] PACFunction.unimplemented

def ins {w} (op : Operation w) : Kraken.AArch64.Directive := Emit.ins op
def xr (r : XReg) : RegOrZr .W64 := .low (.reg r) .W64
def wr (r : XReg) : RegOrZr .W32 := .low (.reg r) .W32
def at0 (r : XReg) : AddrExpr := { base := xs r, off := .imm { imm := .int64 0, index := none } }
def mov (d s : XReg) : Kraken.AArch64.Directive := addImm (xs d) (xs s) 0
def code (p : Code) : FnPart := .code { prog := p }
def callC (cm : CodeModel) (f : String) : FnPart := code (CodeModel.call cm false f s!".Lskip_{f}")

def fnSym (n : String) : Symbol :=
  { name := n, type := .function, definition := some (.atLabel (.untilLabel s!".Lend_{n}")) }

/-- A whole function through `Frame.functionWith` with the target's frame and options. -/
def function (t : Target) (cfg : FrameConfig) (name : String) (parts : List FnPart) :
    Except String (List Item) := do
  let items ← Frame.functionWith (t.frame cfg) name parts t.fnOptions
  return items ++ [Item.label s!".Lend_{name}"]

/-! ## The functions -/

/-- The constant of a set's leaf, distinct per set, so that a call shows which leaf it reached. -/
def leafK : String → Nat
  | "hb" => 1 | "hq" => 2 | "hp" => 3 | "hc" => 4 | _ => 5

def leafFn (t : Target) (p : String) := function t { leaf := true } s!"{p}_leaf"
  [code [ins (.ADD_s (xr .X0) (xr .X0) { reg := xr .X0, amount := 1, shift := .LSL }),
    addImm (xs .X0) (xs .X0) (leafK p)]]

def frameFn (t : Target) (p : String) := function t { saved := [.x19] } s!"{p}_frame"
  [code [mov .X9 .X0, mov .X0 .X1, Emit.blr .X9, addImm (xs .X0) (xs .X0) 1]]

def switchCases : Nat := 6

/-- `p_switch(i)` and its table's data sections and declaration. -/
def switchFn (t : Target) (p : String) :
    Except String (List Item) × List Section × JumpTableDecl :=
  let name := s!"{p}_switch"
  let jt := s!".LJT_{name}"
  let dflt := s!".L{name}_d"
  let cases := (List.range switchCases).map fun j => s!".L{name}_c{j}"
  let r : Jump.Regs := (Jump.Regs.mk? .X1 .X2).getD ⟨.X1, .X2, by decide⟩
  let bti : Jump.Bti := if t.bti then .on else .off
  let caseCode (l : String) (v : Nat) : FnPart :=
    code (.label l :: Jump.caseEntry bti ++ movInto .X0 v)
  let parts : Except String (List FnPart) := do
    let d ← Jump.tableCheckedPart bti jt dflt cases r
    return [code [mov .X1 .X0], d] ++
      (cases.zipIdx.flatMap fun (l, j) => [caseCode l (100 + 7 * j), .earlyReturn]) ++
      [caseCode dflt 7]
  (parts >>= function t { leaf := true } name,
   (Jump.tableChecked bti jt dflt cases r).dataSections,
   Jump.checkedDecl jt dflt cases r)

/-- `p_tail(x)`: the entry pad, then a tail call `br x16` to `p_leaf`. -/
def tailFn (t : Target) (p : String) : List Item :=
  let name := s!"{p}_tail"
  let pad : Code := match t.pacRet with
    | some _ => [paciaspInstr, autiaspInstr]
    | none => if t.bti then [ins (.BTI (some .C))] else []
  [Item.label name] ++ (pad ++ CodeModel.funcAddr t.codeModel (t.codeModel == .pic)
      s!"{p}_leaf" .X16 ++ [ins (.BR (xr .X16))]).map Item.kraken ++
    [Item.label s!".Lend_{name}"]

def flipFn (t : Target) (p : String) :=
  function t { framePointer := true, saved := [.x19] } s!"{p}_flip"
    [code [mov .X1 .X0, mov .X0 .X29], callC t.codeModel "pac_flip_cb", code (movInto .X0 1234)]

/-- The program of a function set, and its jump table's declaration. -/
def setProgram (t : Target) (p : String) (flip : Bool) :
    Except String (AArch64Asm.Program × List JumpTableDecl) := do
  let (sw, swData, swDecl) := switchFn t p
  let fns : List (String × Except String (List Item)) :=
    [(s!"{p}_leaf", leafFn t p), (s!"{p}_frame", frameFn t p), (s!"{p}_switch", sw),
     (s!"{p}_tail", pure (tailFn t p))] ++ (if flip then [(s!"{p}_flip", flipFn t p)] else [])
  let mut items : List Item := []
  for (n, r) in fns do
    match r with
    | .ok its => items := items ++ [Item.align 4 .explicit] ++ its
    | .error e => throw s!"{n}: {e}"
  return ({ sections := [{ name := .text, items }] ++ swData,
            symbols := fns.map (fnSym ·.1) ++
              (if flip then [({ name := "pac_flip_cb", type := .function } : Symbol)] else []) },
          [swDecl])

/-! ## The stack-smashing program -/

/-- `x d := x29 - n`. -/
def fpMinus (d : XReg) (n : Nat) : Kraken.AArch64.Directive := subImm (xs d) (xs .X29) n

/-- `sp_copy_{k}` (see the module documentation), in the target's frame for `cfg`. A static
frame addresses its buffer and canary from `sp`; a dynamic one from `x29` (slot `i` at
`x29 - (A_b - slotOff i)`, the canary at `x29 - 8`), after allocating its block (into `x21`). -/
def copyFn (t : Target) (name : String) (cfg : FrameConfig) : Except String (List Item) := do
  let c := t.frame cfg
  let L := s!".L{name}"
  let dyn := c.dynamic
  let bufFp := c.A_b - c.slotOff 0
  -- `x d := buf` and `x1 := canary`, `x2 := &canary`.
  let bufInto (d : XReg) := if dyn then fpMinus d bufFp else addImm (xs d) spReg (c.slotOff 0)
  let canary : Code := if dyn then
      [ins (.LDUR (xr .X1) ⟨xs .X29, .int64 (.ofInt (-8))⟩), fpMinus .X2 8, mov .X3 .X21]
    else [ldrSp .X1 c.canaryOff, addImm (xs .X2) spReg c.canaryOff,
      ins (.MOVZ (xr .X3) (.int64 0) .LSL0)]
  let alloc : List FnPart ← if dyn then
      pure [← FnPart.dynAllocOf c (.imm 200) .X21 s!"{L}_a"]
    else pure []
  function t cfg name
    ([code [mov .X19 .X0, mov .X20 .X1]] ++ alloc ++
     [code ([bufInto .X0] ++ canary),
     callC t.codeModel "sp_observe",
     -- The copy, with `sp` sampled into `x13` before the loop and compared at every byte's
     -- iteration: `x14` accumulates (ORs) `sp XOR x13` of each, so it is 0 only if every byte
     -- was copied with `sp` at the first sample. `sp_copied(x13, x14)` after it.
     code [bufInto .X9, mov .X10 .X19, mov .X11 .X20, addImm (xs .X13) spReg 0,
       ins (.MOVZ (xr .X14) (.int64 0) .LSL0),
       ins (.CBZ (xr .X11) (.label s!"{L}_d")), .label s!"{L}_l",
       ins (.LDRB (wr .X12) (at0 .X10)), ins (.STRB (wr .X12) (at0 .X9)),
       addImm (xs .X15) spReg 0,
       ins (.EOR_s (xr .X15) (xr .X15) { reg := xr .X13, amount := 0, shift := .LSL }),
       ins (.ORR_s (xr .X14) (xr .X14) { reg := xr .X15, amount := 0, shift := .LSL }),
       addImm (xs .X9) (xs .X9) 1, addImm (xs .X10) (xs .X10) 1,
       ins (.SUBS_e (xr .X11) (xs .X11) (imm12 1)), ins (.B_cond .NE (.label s!"{L}_l")),
       .label s!"{L}_d", mov .X0 .X13, mov .X1 .X14],
     callC t.codeModel "sp_copied",
     code [bufInto .X9, Emit.ldr .X0 .X9 (.int64 0)]])

def copyCfgs : List (String × FrameConfig) :=
  let slots : List VerifiedAsm.Frame.SlotSpec := [{ size := 32 }]
  [("sp_copy_s", { saved := [.x19, .x20], slots }),
   ("sp_copy_f", { saved := [.x19, .x20], slots, framePointer := true }),
   ("sp_copy_d", { saved := [.x19, .x20, .x21], slots, dynamic := true })]

def protProgram (t : Target) :
    Except String (AArch64Asm.Program × List JumpTableDecl) := do
  let mut items : List Item := []
  for (n, cfg) in copyCfgs do
    match copyFn t n cfg with
    | .ok its => items := items ++ [Item.align 4 .explicit] ++ its
    | .error e => throw s!"{n}: {e}"
  return ({ sections := [{ name := .text, items }],
            symbols := copyCfgs.map (fnSym ·.1) ++
              [({ name := "sp_observe", type := .function } : Symbol),
               { name := "sp_copied", type := .function },
               { name := "__stack_chk_fail", type := .function },
               { name := "__stack_chk_guard", type := .object }] }, [])

/-! ## Output -/

def models : List (String × CodeModel) := [("nonpic", .nonPic), ("pie", .pie), ("pic", .pic)]

/-- The mask as `readelf -n` prints it. -/
def maskText : Option UInt32 → String
  | none => "none"
  | some m => match m &&& 1 != 0, m &&& 2 != 0 with
    | true, true => "BTI, PAC" | true, false => "BTI" | false, true => "PAC" | _, _ => "none"

def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: a64-hardening-gen OUTDIR"; return 2
  IO.FS.createDirAll out
  let mut bad := false
  let mut masks := ""
  for (mn, cm) in models do
    let tb : Target := { bti := true, codeModel := cm }
    let tq : Target := { pacRet := some .adjacent, codeModel := cm }
    let tp : Target := { bti := true, pacRet := some .adjacent, codeModel := cm }
    let tc : Target := { bti := true, pacRet := some .combined, features := [.pauth],
                         codeModel := cm }
    let ts : Target := { stackProtector := true, bti := true, pacRet := some .adjacent,
                         codeModel := cm }
    let progs : List (String × Target ×
        Except String (AArch64Asm.Program × List JumpTableDecl) × String) :=
      [("bti", tb, setProgram tb "hb" false, "BTI"), ("pac", tq, setProgram tq "hq" false, "PAC"),
       ("bp", tp, setProgram tp "hp" true, "BTI, PAC"),
       ("bpc", tc, setProgram tc "hc" true, "BTI, PAC"),
       ("prot", ts, protProgram ts, "BTI, PAC")]
    for (pn, t, ep, want) in progs do
      let name := s!"{pn}-{mn}"
      match ep with
      | .error e => IO.eprintln s!"a64-hardening-gen: {name}: {e}"; bad := true
      | .ok (p, decls) =>
        let t := { t with jumpTables := decls }
        match check t p with
        | .error es =>
          for e in es.toList.take 10 do IO.eprintln s!"a64-hardening-gen: {name}: check: {e}"
          bad := true
        | .ok c =>
          let m := c.marked
          let got := maskText m.featureAnd
          if got != want then
            IO.eprintln s!"a64-hardening-gen: {name}: mask {got}, expected {want}"
            for l in m.notes.take 10 do IO.eprintln s!"  {l}"
            bad := true
          masks := masks ++ s!"{name} {got}\n"
          IO.FS.writeFile s!"{out}/{name}.s" (m.print)
  IO.FS.writeFile s!"{out}/masks.txt" masks
  return if bad then 1 else 0

end A64HardeningGen

def main (args : List String) : IO UInt32 := A64HardeningGen.main args
