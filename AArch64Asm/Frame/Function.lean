/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Dynamic

/-!
# AArch64 function bodies

A function body is a list of `FnPart`s, which `Frame.function` wraps in the frame's prologue and
epilogues (`AArch64Asm.Frame.Code`), after checking them (`FnPart.ok`; the rules are in
`AArch64Asm.Frame.Code`'s module docstring):

* `code` parts, checked directive by directive (`FnPart.directiveProblem`): among other rules,
  no write to `sp`;
* `earlyReturn`s, each replaced by an epilogue (`Geometry.exitFrag`);
* `dispatch` parts, code parts whose `br`s reach their declared targets (a jump table's);
* **the dynamic-area parts** (milestone 21, step 21.5a): `dynAlloc`, `alloca`, `mark` and
  `release`, each carrying the fragment of its builder (`Frame.dynAlloc`, `Frame.alloca`,
  `Frame.mark`, `Frame.release`, in `AArch64Asm.Frame.Dynamic`) with the arguments it records.
  These are the only parts that write `sp`; `directiveProblem` is unchanged for code parts.

A dynamic-area part is checked by rebuilding its fragment (`FnPart.dynProblem`): the builder
must accept the frame and the arguments (a dynamic area, and what each builder checks), and give
the part's code and clobbers exactly, with no CFI. Its label prefix must be a `.L` local label
outside the frame code's reserved prefixes, and every label it defines must be defined once in
the body and be no branch's target: the labels the code parts may branch to (`Ctx.defs`) are the
code parts' only (`FnPart.labels`), and no code part may define a dynamic part's label. So the
body enters a dynamic part only at its start, which is where its contract
(`AArch64Asm.Frame.Proof.DynFrame`) begins. The smart constructors `FnPart.dynAllocOf`,
`allocaOf`, `markOf` and `releaseOf` build a part from its builder's fragment.
-/

@[expose] public section

open Kraken.AArch64
open VerifiedAsm

namespace AArch64Asm.Frame

/-! ## Body parts -/

/-- A part of a function body: code, or an early return (`Frame.function` puts the epilogue
there). Besides what `FnPart.ok` checks, the body must not overwrite the frame record or the
saved registers' slots (`Geometry.recordFromE`, `saveSlots`), which the row says hold the
caller's values and the epilogue reloads; and every call must enter a valid callee, at a
function's entry: for a direct `bl` to a name defined outside the function, and for every `blr`
and TLS descriptor call (`BLR_tlsdesc`), whose target is a register. These are semantic
obligations of the body, stated in milestone 17, step 17.5's contracts. (`FnPart.ok` refuses a
`bl` to a label of this function other than its entry, and one whose target is not exactly a
label.) -/
inductive FnPart where
  | code (f : Fragment)
  | earlyReturn
  /-- A code part whose register branches `br` reach the labels `targets`, each a `.L` label
  defined in the body (a jump table's dispatch, `Jump.tablePart`); its other directives are
  checked as a code part's. -/
  | dispatch (f : Fragment) (targets : List Kraken.Label)
  /-- `Frame.dynAlloc cfg size dst lbl log2Align`'s fragment `f`: allocate a block of the
  dynamic area, its address in `dst` (milestone 21, step 21.5a). -/
  | dynAlloc (size : DynSize) (dst : XReg) (lbl : String) (log2Align : Nat) (f : Fragment)
  /-- `Frame.alloca cfg size dst lbl log2Align`'s fragment `f`: a block that lives until the
  function returns. -/
  | alloca (size : DynSize) (dst : XReg) (lbl : String) (log2Align : Nat) (f : Fragment)
  /-- `Frame.mark cfg slot`'s fragment `f`: save `sp` in the mark slot `slot`. -/
  | mark (slot : Nat) (f : Fragment)
  /-- `Frame.release cfg slot lbl`'s fragment `f`: restore `sp` from the mark in `slot`. -/
  | release (slot : Nat) (lbl : String) (f : Fragment)

namespace FnPart

/-- The labels a fragment defines. -/
def fragLabels (f : Fragment) : List Kraken.Label :=
  f.prog.filterMap fun | .label l => some l | _ => none

/-- The labels a code part defines, which the body's branches may target; none for the other
parts (a dynamic-area part's labels are its own: `dynLabels`). -/
def labels : FnPart → List Kraken.Label
  | .code f | .dispatch f _ => fragLabels f
  | _ => []

/-- The labels a dynamic-area part defines, which no branch of the body may target. -/
def dynLabels : FnPart → List Kraken.Label
  | .dynAlloc _ _ _ _ f | .alloca _ _ _ _ f | .mark _ f | .release _ _ f => fragLabels f
  | _ => []

/-- The labels the body's `br`s may reach: the declared targets of its `dispatch` parts. -/
def brTargets : List FnPart → List Kraken.Label
  | [] => []
  | .dispatch _ ts :: ps => ts ++ brTargets ps
  | _ :: ps => brTargets ps

/-- Why a dynamic-area part `what` with label prefix `lbl` (`none` for a `mark`, which has no
label) and fragment `f` breaks the body's obligations, given what its builder makes of the
part's arguments for the frame (`built`): the builder refuses them, or its fragment's code or
clobbers differ from `f`'s, or `f` has CFI; the prefix is not a `.L` local label or starts with
one of the frame code's reserved prefixes; or one of `f`'s labels is the function's entry, or is
defined more than once in the body's dynamic-area parts or at all in its code parts. -/
def dynProblem (cx : Ctx) (what : String) (lbl : Option String) (built : Except String Fragment)
    (f : Fragment) : Option String :=
  match built with
  | .error e => some s!"{what}: {e}"
  | .ok f' =>
    if f'.prog ≠ f.prog then some s!"{what}: the code is not what the builder makes for the frame"
    else if f'.clobbers ≠ f.clobbers then
      some s!"{what}: the clobbers are not what the builder makes for the frame"
    else if let (_, d) :: _ := f.cfi then
      some s!"{what}: a CFI directive in a dynamic-area part: {VerifiedAsm.Print.cfi d}"
    else if let some l := lbl.filter fun l => !Names.isLocalLabel l then
      some s!"{what}: the label prefix {l} is not a .L local label"
    else if let some l := lbl.filter fun l => isProbeName l || isOkName l then
      some s!"{what}: the label prefix {l} starts with a prefix reserved for the frame code"
    else if let some l := (fragLabels f).find? (· == cx.entry) then
      some s!"{what}: its label {l} is the function's entry"
    else if let some l := (fragLabels f).find? cx.defs.contains then
      some s!"{what}: its label {l} is also defined by a code part of the body"
    else if let some l := (fragLabels f).find? fun l => cx.dynCount.getD l 0 ≠ 1 then
      some s!"{what}: its label {l} is defined more than once in the body"
    else none

/-- The first problem of a part, if any: a directive's (`directiveProblem`), or CFI. A code part
carries no CFI directive: the frame code's rows are the whole function's, so the row at every
`earlyReturn` and at the final epilogue is the body's row `Geometry` predicts, which the
generated epilogue starts from. (Body CFI that changed the row, such as
`.cfi_def_cfa_register 29` after copying `sp` to `x29` in a frame without a frame pointer, would
leave the epilogue's rules wrong: its reload of `x29` would then move the CFA.) A dynamic-area
part has the problems of `dynProblem`. -/
def problem? (cx : Ctx) : FnPart → Option String
  | .code f => match f.prog.findSome? (directiveProblem cx), f.cfi with
    | some e, _ => some e
    | none, (_, d) :: _ => some s!"a CFI directive in a code part: {VerifiedAsm.Print.cfi d}"
    | none, [] => none
  | .earlyReturn => none
  | .dispatch f ts =>
    if ts.isEmpty then some "a dispatch part with no targets"
    else match ts.findSome? (targetProblem cx "a dispatch target"),
        f.prog.findSome? (directiveProblem cx (br := true)), f.cfi with
    | some e, _, _ | none, some e, _ => some e
    | none, none, (_, d) :: _ => some s!"a CFI directive in a code part: {VerifiedAsm.Print.cfi d}"
    | none, none, [] => none
  | .dynAlloc size dst lbl la f =>
    dynProblem cx "a dynAlloc part" (some lbl) (Frame.dynAllocIn cx.dyn size dst lbl la) f
  | .alloca size dst lbl la f =>
    dynProblem cx "an alloca part" (some lbl) (Frame.allocaIn cx.dyn size dst lbl la) f
  | .mark i f => dynProblem cx "a mark part" none (Frame.markIn cx.dyn i) f
  | .release i lbl f =>
    dynProblem cx "a release part" (some lbl) (Frame.releaseIn cx.dyn i lbl) f

/-- The labels a body's code parts define: its branch targets. -/
def bodyLabels (parts : List FnPart) : Std.HashSet Kraken.Label :=
  parts.foldl (fun s p => p.labels.foldl (·.insert ·) s) {}

/-- How many times each label of a body's dynamic-area parts is defined, counted in one pass. -/
def bodyDynCount (parts : List FnPart) : Std.HashMap Kraken.Label Nat :=
  parts.foldl (fun m p => p.dynLabels.foldl (fun m l => m.insert l (m.getD l 0 + 1)) m) {}

/-- The context of a body `parts` of the function `entry` in a frame `cfg`: one geometry, the
`DynCtx`'s, for `keeps`, the dynamic-area parts and `Frame.function`'s emission. -/
def Ctx.of (cfg : FrameConfig) (entry : Kraken.Label) (parts : List FnPart) : Ctx :=
  let dyn := DynCtx.of cfg
  { leaf := cfg.leaf, keep := keeps dyn.g, entry, defs := bodyLabels parts, dyn,
    dynCount := bodyDynCount parts }

/-- **The body's syntactic obligations** (section 2 of the milestone-17 plan, and the unwind
row) of the function `entry`: no part of `parts` has a problem (`problem?`) in the context
`Ctx.of cfg entry parts` (the labels of the code parts of `parts` as the branch targets,
`keeps (geometry cfg)` as the registers to keep). -/
def ok (cfg : FrameConfig) (entry : Kraken.Label) (parts : List FnPart) : Bool :=
  let cx := Ctx.of cfg entry parts
  parts.all fun p => (p.problem? cx).isNone

/-- A `dynAlloc` part: `Frame.dynAlloc`'s fragment, with its arguments. -/
def dynAllocOf (cfg : FrameConfig) (size : DynSize) (dst : XReg) (lbl : String)
    (log2Align : Nat := 4) : Except String FnPart :=
  return .dynAlloc size dst lbl log2Align (← Frame.dynAlloc cfg size dst lbl log2Align)

/-- An `alloca` part: `Frame.alloca`'s fragment, with its arguments. -/
def allocaOf (cfg : FrameConfig) (size : DynSize) (dst : XReg) (lbl : String)
    (log2Align : Nat := 4) : Except String FnPart :=
  return .alloca size dst lbl log2Align (← Frame.alloca cfg size dst lbl log2Align)

/-- A `mark` part: `Frame.mark`'s fragment, with its slot. -/
def markOf (cfg : FrameConfig) (slot : Nat) : Except String FnPart :=
  return .mark slot (← Frame.mark cfg slot)

/-- A `release` part: `Frame.release`'s fragment, with its slot and label prefix. -/
def releaseOf (cfg : FrameConfig) (slot : Nat) (lbl : String) : Except String FnPart :=
  return .release slot lbl (← Frame.release cfg slot lbl)

end FnPart

/-! ## The whole function -/

/-- A whole function as program items: `name:`, `.cfi_startproc`, the prologue, the body (each
`earlyReturn` replaced by `epilogue c (last := false)`), the final epilogue and `ret`,
`.cfi_endproc`. With a stack protector, the prologue is followed by the canary store and each
epilogue is preceded by the canary check with its failure call (`Geometry.canaryStore`,
`Geometry.exitFrag`), the `k`-th skipping to `okLabel name k`. The configuration must pass
`FrameConfig.check`, and the body its control-flow obligations (`FnPart.ok`). -/
def function (cfg : FrameConfig) (name : String) (parts : List FnPart) :
    Except String (List Item) := do
  let _ ← cfg.checked
  -- One geometry (the body context's, which validated the parts), and one early epilogue, for
  -- the whole function; the parts are flattened into items in one pass.
  let cx := FnPart.Ctx.of cfg name parts
  let g := cx.dyn.g
  for p in parts do
    if let some e := p.problem? cx then throw s!"Frame.function {name}: {e}"
  if isProbeName name then
    throw s!"Frame.function {name}: the prefix {probePrefix} is reserved for the prologue's \
      probe loop"
  if isOkName name then
    throw s!"Frame.function {name}: the prefix {okPrefix} is reserved for the stack \
      protector's checks"
  let (body, n) := parts.foldl (init := ((#[] : Array Item), 0)) fun (acc, n) p => match p with
    | .code f | .dispatch f _ | .dynAlloc _ _ _ _ f | .alloca _ _ _ _ f | .mark _ f
    | .release _ _ f => (f.items.foldl Array.push acc, n)
    | .earlyReturn =>
      ((g.exitFrag (okLabel name n) (last := false)).items.foldl Array.push acc, n + 1)
  return [Item.kraken (A := aarch64) (.label name), .cfi .startproc] ++
    (g.enter (probeLabel name)).items ++ g.canaryStore.items ++
    body.toList ++ (g.exitFrag (okLabel name n)).items ++ [.cfi .endproc]

end AArch64Asm.Frame
