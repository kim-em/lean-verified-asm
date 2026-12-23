/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Bti
public import AArch64Asm.Frame.Dynamic
public import AArch64Asm.Frame.Ghost

/-!
# AArch64 function bodies

A function body is a list of `FnPart`s, which `Frame.function` (`Frame.functionWith` with the
default options; with `bti`, the BTI entry pad first: milestone 21, step 21.9) wraps in the
frame's prologue and epilogues (`AArch64Asm.Frame.Code`), after checking them (`FnPart.ok`; the rules are in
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

The function's code and unwind rows (`bodyProg`, `fnProg`, `fnFrag`, `fnRows`, `bodyIdx`, …),
which `AArch64Asm.Frame.Spec`'s contracts read, are defined here, with `bodyFrags_prog` and
`fnFrag_prog` (the function's fragment, whose CFI the rows are read from, has the function's
code) and `rowsScan_eq` and `rowsScan_getElem` (the one-pass rows are `rowAt`'s), so that
`Frame.function` can check a body's code against them: **the guard's code check**
(milestone 21, step 21.6, `guardCheck`), linear in the function, of the shape the caller's guard
is proved for (`AArch64Asm.Frame.Proof.GuardCode`, `function_guard`). It is not meant to refuse
a body the other checks accept, which already keep `x29` (a dynamic frame has a frame pointer)
and `sp` (only the builders' parts write it), put no call in a leaf (every frame without a
record is one), make every branch target a label of the body (a dynamic part's being no
branch's target, and defined once), and give the body no CFI; that is tested, not proved
(`tests/A64DynamicTests.lean`, `tests/A64DynRecursionTests.lean`).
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
(a TLS descriptor call's included), whose target is a register. These are semantic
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
clobbers differ from `f`'s, or `f` has CFI or a TLS-descriptor call marker; the prefix is not a
`.L` local label or starts with one of the frame code's reserved prefixes; or the code names a
label with a reserved prefix (`reservedMention`: a prefix such as `.Lssp` is not reserved, but its
`.Lssp_ok` is the stack protector's); or one of `f`'s labels is the function's entry, or is defined more than once in the body's dynamic-area parts or at all
in its code parts. -/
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
    else if let (_, s) :: _ := f.tlsdescCalls then
      some s!"{what}: a TLS-descriptor call marker of {s} in a dynamic-area part"
    else if let some l := lbl.filter fun l => !Names.isLocalLabel l then
      some s!"{what}: the label prefix {l} is not a .L local label"
    else if let some l := lbl.filter fun l => isProbeName l || isOkName l then
      some s!"{what}: the label prefix {l} starts with a prefix reserved for the frame code"
    else if let some l := f.prog.findSome? reservedMention then
      some s!"{what}: its code names {l}, whose prefix is reserved for the frame code"
    else if let some l := (fragLabels f).find? (· == cx.entry) then
      some s!"{what}: its label {l} is the function's entry"
    else if let some l := (fragLabels f).find? cx.defs.contains then
      some s!"{what}: its label {l} is also defined by a code part of the body"
    else if let some l := (fragLabels f).find? fun l => cx.dynCount.getD l 0 ≠ 1 then
      some s!"{what}: its label {l} is defined more than once in the body"
    else none

/-- The first problem of a fragment's CFI and TLS-descriptor call markers, if any. A code part
carries no CFI directive (see `problem?`). A marker's symbol must not have a reserved prefix
(`isReservedName`, as for an instruction's labels, `reservedMention`). A marker must mark the
descriptor call `blr x1`, as
`Emit.descriptorSeq` places it: `as` attaches `R_AARCH64_TLSDESC_CALL` to the instruction after
`.tlsdesccall`. It marks one of the part's own directives (`Fragment.tlsdescCalls_lt`), and `++`
keeps it on that directive (`Fragment.marks_append`). A part with markers has its directives
indexed once, so the check is linear in its size; one without is not indexed at all. -/
def markProblem (f : Fragment) : Option String :=
  if let (_, d) :: _ := f.cfi then
    some s!"a CFI directive in a code part: {VerifiedAsm.Print.cfi d}"
  else if let some (_, s) := f.tlsdescCalls.find? (isReservedName ·.2) then
    some s!"a TLS-descriptor call marker of {s}, whose prefix is reserved for the frame code (the \
      prologue's probe loop, {probePrefix}, or the stack protector's checks, {okPrefix})"
  else if f.tlsdescCalls.isEmpty then none
  else
    -- Only a marked part's directives are indexed.
    let p := f.prog.toArray
    match h : f.tlsdescCalls.find? (fun (k, _) => p[k]? != some (Emit.blr .X1)) with
    | some (k, s) =>
      have : k < p.size := by
        simpa [p] using f.tlsdescCalls_lt _ (List.mem_of_find?_eq_some h)
      some s!"a TLS-descriptor call marker of {s} at position {k}, which marks \
        {Print.directive p[k]}, not the descriptor call blr x1"
    | none => none

/-- The first problem of a part, if any: a directive's (`directiveProblem`), then CFI or a
TLS-descriptor call marker (`markProblem`). A code part carries no CFI directive: the frame
code's rows are the whole function's, so the row at every `earlyReturn` and at the final
epilogue is the body's row `Geometry` predicts, which the generated epilogue starts from. (Body
CFI that changed the row, such as `.cfi_def_cfa_register 29` after copying `sp` to `x29` in a
frame without a frame pointer, would leave the epilogue's rules wrong: its reload of `x29` would
then move the CFA.) A dynamic-area part has the problems of `dynProblem`. -/
def problem? (cx : Ctx) : FnPart → Option String
  | .code f => (f.prog.findSome? (directiveProblem cx)).or (markProblem f)
  | .earlyReturn => none
  | .dispatch f ts =>
    if ts.isEmpty then some "a dispatch part with no targets"
    else (ts.findSome? (targetProblem cx "a dispatch target")).or
      ((f.prog.findSome? (directiveProblem cx (br := true))).or (markProblem f))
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

/-! ## The function's code and unwind rows -/

/-- A function body as code: each other part's fragment's directives (`code`, `dispatch` and
the dynamic-area parts), and for each `earlyReturn` the early epilogue `Frame.function` puts
there (`epilogue c (last := false)`, with its `ret`). -/
def bodyProg (c : CheckedFrameConfig) : List FnPart → Code
  | [] => []
  | .code f :: ps | .dispatch f _ :: ps | .dynAlloc _ _ _ _ f :: ps
  | .alloca _ _ _ _ f :: ps | .mark _ f :: ps | .release _ _ f :: ps => f.prog ++ bodyProg c ps
  | .earlyReturn :: ps => (epilogue c (last := false)).prog ++ bodyProg c ps

/-- The indices in `bodyProg c parts`, from `k`, where an epilogue starts: each
`earlyReturn`'s, then the final one's, at the end. -/
def exitsFrom (c : CheckedFrameConfig) : Nat → List FnPart → List Nat
  | k, [] => [k]
  | k, .code f :: ps | k, .dispatch f _ :: ps | k, .dynAlloc _ _ _ _ f :: ps
  | k, .alloca _ _ _ _ f :: ps | k, .mark _ f :: ps | k, .release _ _ f :: ps =>
    exitsFrom c (k + f.prog.length) ps
  | k, .earlyReturn :: ps => k :: exitsFrom c (k + (epilogue c (last := false)).prog.length) ps

/-- The indices in `bodyProg c parts` where an epilogue starts. -/
def exits (c : CheckedFrameConfig) (parts : List FnPart) : List Nat := exitsFrom c 0 parts

/-- The directive is a register branch `br` (`FnPart.isBr`). -/
def isBrDir : Kraken.AArch64.Directive → Bool
  | .instr i => FnPart.isBr i
  | _ => false

/-- The `br` instructions of the `dispatch` parts of `bodyProg c parts`, from `k`: each one's
index in `bodyProg` and the targets its part declares. Only the `br`s themselves: a zero-size
label at the end of one part has the address of the next part's first instruction, so matching
any directive of a part would let an adjacent part's `br` use its targets. -/
def dispatchBrsFrom (c : CheckedFrameConfig) : Nat → List FnPart → List (Nat × List Kraken.Label)
  | _, [] => []
  | k, .code f :: ps | k, .dynAlloc _ _ _ _ f :: ps | k, .alloca _ _ _ _ f :: ps
  | k, .mark _ f :: ps | k, .release _ _ f :: ps => dispatchBrsFrom c (k + f.prog.length) ps
  | k, .dispatch f ts :: ps =>
    (f.prog.zipIdx.filterMap fun (d, j) => if isBrDir d then some (k + j, ts) else none) ++
      dispatchBrsFrom c (k + f.prog.length) ps
  | k, .earlyReturn :: ps => dispatchBrsFrom c (k + (epilogue c (last := false)).prog.length) ps

/-- The `br`s of the `dispatch` parts of `bodyProg c parts`: index and declared targets. -/
def dispatchBrs (c : CheckedFrameConfig) (parts : List FnPart) : List (Nat × List Kraken.Label) :=
  dispatchBrsFrom c 0 parts

/-- The code of the function `name`, as `Frame.function` emits it without a stack protector (its
label and CFI aside): the signing (`sign`, nothing without `pacRet`), the prologue (its probe
loop's label `probeLabel name`), the body (`bodyProg`) and the final epilogue with its return.
(With a stack protector it emits `fnProgSP`, `AArch64Asm.Frame.Proof.Protector`.) -/
def fnProg (c : CheckedFrameConfig) (name : String) (parts : List FnPart) : Code :=
  (sign c).prog ++ ((enter c (probeLabel name)).prog ++ (bodyProg c parts ++ (epilogue c).prog))

/-- A body part's fragment, with its CFI (a part `Frame.function` accepts has none), and for an
`earlyReturn` the early epilogue `early`. -/
def FnPart.frag (early : Fragment) : FnPart → Fragment
  | .code f | .dispatch f _ | .dynAlloc _ _ _ _ f | .alloca _ _ _ _ f | .mark _ f
  | .release _ _ f => f
  | .earlyReturn => early

/-- A function body's fragments, with their CFI: each part's (`FnPart.frag`), the early
epilogue built once for all the `earlyReturn`s, in one pass (`List.map`, tail-recursive). Their
code is `bodyProg c parts` (`bodyFrags_prog`). -/
def bodyFrags (c : CheckedFrameConfig) (parts : List FnPart) : List Fragment :=
  let early := epilogue c (last := false)
  parts.map (FnPart.frag early)

/-- **The function as a fragment**: the prologue, the body and the final epilogue, with the CFI
`Frame.function` emits between them (`.cfi_startproc` and `.cfi_endproc` aside), assembled in
one pass (`concat`: each fragment's CFI shifted once), with `lbl` the label of the prologue's
probe loop. Its code is `fnProg c name parts` for `lbl = probeLabel name` (`fnFrag_prog`); its
CFI and length do not depend on `lbl` (`fnFrag_cfi`, `fnFrag_length`), so the unwind rows are
read from `fnFrag c parts` at the default label. -/
def fnFrag (c : CheckedFrameConfig) (parts : List FnPart)
    (lbl : Kraken.Label := defaultProbeLabel) : Fragment :=
  concat (sign c :: enter c lbl :: (bodyFrags c parts ++ [epilogue c]))

theorem bodyFrags_prog (c : CheckedFrameConfig) :
    ∀ parts, (bodyFrags c parts).flatMap (·.prog) = bodyProg c parts
  | [] => rfl
  | .code f :: ps | .dispatch f _ :: ps | .earlyReturn :: ps | .dynAlloc _ _ _ _ f :: ps
  | .alloca _ _ _ _ f :: ps | .mark _ f :: ps | .release _ _ f :: ps => by
    have ih := bodyFrags_prog c ps
    simp only [bodyFrags, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [ih]; rfl

theorem fnFrag_prog (c : CheckedFrameConfig) (name : String) (parts : List FnPart) :
    (fnFrag c parts (probeLabel name)).prog = fnProg c name parts := by
  rw [fnFrag, concat_prog, List.flatMap_cons, List.flatMap_cons, List.flatMap_append,
    bodyFrags_prog]
  simp [fnProg]

/-! ### The unwind rows -/

/-- **An unwind row** (DWARF 5, "Call Frame Information"): the CFA rule, `cfaReg + cfaOff`
(DWARF register numbers: `dwarfSp`, `dwarfFp`), the registers saved at `CFA + off`, and whether
the return address is signed (AADWARF64's `RA_SIGN_STATE`, which `.cfi_negate_ra_state`
toggles; the checker refuses every other rule for its column, so this bit is its whole state).
A register with no entry has the same-value rule (AArch64's CIE gives every register that rule).
-/
structure UnwindRow where
  cfaReg : Nat
  cfaOff : Int
  saved : List (Nat × Int) := []
  raSigned : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- **AArch64's CIE row**: CFA = `sp + 0`, every register its own value (the return address
the live `x30`, unsigned). It is the row at a function's entry, and the row `.cfi_restore` returns a
register to. -/
def cieRow : UnwindRow := { cfaReg := dwarfSp, cfaOff := 0 }

/-- `reg` saved at `CFA + o`, or (`none`) back to the same-value rule. -/
def UnwindRow.setSaved (r : UnwindRow) (reg : Nat) (o : Option Int) : UnwindRow :=
  { r with
    saved := r.saved.filter (·.1 != reg) ++ (match o with | some o => [(reg, o)] | none => []) }

/-- The row after one CFI directive, with the `.cfi_remember_state` stack (a
`.cfi_restore_state` with nothing remembered, which the checker refuses, keeps the row). -/
def UnwindRow.step : UnwindRow × List UnwindRow → CfiDirective → UnwindRow × List UnwindRow
  | (r, stk), .defCfa reg o => ({ r with cfaReg := reg, cfaOff := o }, stk)
  | (r, stk), .defCfaRegister reg => ({ r with cfaReg := reg }, stk)
  | (r, stk), .defCfaOffset o => ({ r with cfaOff := o }, stk)
  | (r, stk), .adjustCfaOffset d => ({ r with cfaOff := r.cfaOff + d }, stk)
  | (r, stk), .offset reg o => (r.setSaved reg (some o), stk)
  | (r, stk), .relOffset reg o => (r.setSaved reg (some (o - r.cfaOff)), stk)
  | (r, stk), .restore reg => (r.setSaved reg (cieRow.saved.lookup reg), stk)
  | (r, stk), .rememberState => (r, r :: stk)
  | (_, r' :: stk), .restoreState => (r', stk)
  | (r, []), .restoreState => (r, [])
  | (r, stk), .negateRaState => ({ r with raSigned := !r.raSigned }, stk)
  | st, _ => st

/-- `.cfi_negate_ra_state` toggles the signing state and changes nothing else. -/
theorem UnwindRow.step_negate (r : UnwindRow) (stk : List UnwindRow) :
    UnwindRow.step (r, stk) .negateRaState = ({ r with raSigned := !r.raSigned }, stk) := rfl

/-- Two toggles are none. -/
theorem UnwindRow.step_negate_negate (r : UnwindRow) (stk : List UnwindRow) :
    UnwindRow.step (UnwindRow.step (r, stk) .negateRaState) .negateRaState = (r, stk) := by
  simp [UnwindRow.step]

/-- The signing state is part of the remembered row: toggle, remember, toggle, restore is
signed again (the states `true`, `true`, `false`, `true`), as AADWARF64 has
`DW_CFA_remember_state` save every register's rule, `RA_SIGN_STATE`'s included. -/
theorem UnwindRow.raSigned_remember (r : UnwindRow) (stk : List UnwindRow)
    (h : r.raSigned = false) :
    let st₁ := UnwindRow.step (r, stk) .negateRaState
    let st₂ := UnwindRow.step st₁ .rememberState
    let st₃ := UnwindRow.step st₂ .negateRaState
    let st₄ := UnwindRow.step st₃ .restoreState
    [st₁.1.raSigned, st₂.1.raSigned, st₃.1.raSigned, st₄.1.raSigned] = [true, true, false, true] ∧
      st₄.2 = stk := by
  simp [UnwindRow.step, h]

/-- The CFI directives at position `k` (emitted just before directive `k`), in list order. -/
def cfiAtPos (cfi : List (Nat × CfiDirective)) (k : Nat) : List CfiDirective :=
  (cfi.filter (·.1 == k)).map (·.2)

/-- One position's directives applied to a row and its remember stack. -/
def rowStepAt (bk : Nat → List CfiDirective) (st : UnwindRow × List UnwindRow) (k : Nat) :
    UnwindRow × List UnwindRow :=
  (bk k).foldl UnwindRow.step st

/-- **The row at directive `j`** of a fragment whose CFI is `cfi`: from the CIE row, every
directive emitted before directive `j` (those at positions `k ≤ j`, position by position, each
position's in list order, as `Fragment.items` emits them). This is the rows' definition;
`rowsScan` computes them all in one pass (`rowsScan_eq`). -/
def rowAt (cfi : List (Nat × CfiDirective)) (j : Nat) : UnwindRow :=
  ((List.range (j + 1)).foldl (rowStepAt (cfiAtPos cfi)) (cieRow, [])).1

/-- **The rows in one pass**: the states (row and remember stack) after positions `k`, …,
`k + m − 1`, from `st`, each from the one before, with the directives at each position given by
`bk` (`Fragment.cfiBuckets`, computed once, for `fnRows`). -/
def rowsScan (bk : Nat → List CfiDirective) (st : UnwindRow × List UnwindRow) (k : Nat) :
    Nat → List (UnwindRow × List UnwindRow)
  | 0 => []
  | m + 1 => let st' := rowStepAt bk st k; st' :: rowsScan bk st' (k + 1) m

/-- The one pass is the replay from the start at every position. -/
theorem rowsScan_eq (bk : Nat → List CfiDirective) :
    ∀ (m : Nat) (st : UnwindRow × List UnwindRow) (k : Nat),
      rowsScan bk st k m =
        (List.range m).map fun i => (List.range' k (i + 1)).foldl (rowStepAt bk) st
  | 0, _, _ => rfl
  | m + 1, st, k => by
    show rowStepAt bk st k :: rowsScan bk (rowStepAt bk st k) (k + 1) m = _
    rw [rowsScan_eq bk m, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1

/-- `rowsScan` with the states so far in `acc`, in a loop rather than one native stack frame
per directive. -/
def rowsScanTR (bk : Nat → List CfiDirective) (st : UnwindRow × List UnwindRow) (k m : Nat) :
    List (UnwindRow × List UnwindRow) := go st k m #[]
where
  go : UnwindRow × List UnwindRow → Nat → Nat → Array (UnwindRow × List UnwindRow) →
      List (UnwindRow × List UnwindRow)
    | _, _, 0, acc => acc.toList
    | st, k, m + 1, acc => let st' := rowStepAt bk st k; go st' (k + 1) m (acc.push st')

theorem rowsScanTR.go_eq (bk : Nat → List CfiDirective) :
    ∀ (m : Nat) (st : UnwindRow × List UnwindRow) (k : Nat) (acc : Array _),
      rowsScanTR.go bk st k m acc = acc.toList ++ rowsScan bk st k m
  | 0, _, _, _ => by simp [go, rowsScan]
  | m + 1, st, k, acc => by
    rw [go, rowsScanTR.go_eq bk m]
    simp [rowsScan]

@[csimp] theorem rowsScan_eq_rowsScanTR : @rowsScan = @rowsScanTR := by
  funext bk st k m; simp [rowsScanTR, rowsScanTR.go_eq]

/-- So the `j`-th state of the one pass from the CIE row at position 0 is `rowAt`'s, when the
buckets are the positions' directives. -/
theorem rowsScan_getElem (cfi : List (Nat × CfiDirective)) (m j : Nat) (h : j < m) :
    ((rowsScan (cfiAtPos cfi) (cieRow, []) 0 m).map (·.1))[j]? = some (rowAt cfi j) := by
  rw [rowsScan_eq, List.map_map, List.getElem?_map, List.getElem?_range h]
  simp [rowAt, List.range_eq_range']

/-- **The body's row**: the row after the signing and the prologue, the one at every
instruction of the body (the CFA `sp + N` or `x29 + fpToCfa`, the record and the saved registers
at their slots, and with `pacRet` the return address signed). `UnwindOk` is what it reads. -/
def bodyRow (c : CheckedFrameConfig) : UnwindRow :=
  rowAt (sign c ++ enter c).cfi ((sign c).prog.length + (enter c).prog.length)

/-- **A fragment's rows**, before each of its directives, from its CFI, in one pass over its CFI
buckets (`Fragment.cfiBuckets`, computed once). Entry `j` is `rowAt f.cfi j`
(`rowsScan_getElem`, with the buckets' agreement with `cfiAtPos` checked for every shape:
`tests/A64FrameTests.lean`, `rowClasses`). -/
def fragRows (f : Fragment) : Array UnwindRow :=
  let b := f.cfiBuckets
  ((rowsScan (fun k => b[k]?.getD []) (cieRow, []) 0 f.prog.length).map (·.1)).toArray

/-- **The function's rows**, from its emitted CFI (`fnFrag`). -/
def fnRows (c : CheckedFrameConfig) (parts : List FnPart) : Array UnwindRow :=
  fragRows (fnFrag c parts)

/-- The instructions of `fnProg c name parts` whose row is `ok`'s, in one pass over the assembled
function (`fnFrag`, built once: its code is `fnProg c name parts` but for the loop's label,
`fnFrag_prog`, `fnFrag_length`) and its rows. -/
def idxWhere (c : CheckedFrameConfig) (parts : List FnPart) (ok : UnwindRow → Bool) : List Nat :=
  let f := fnFrag c parts
  let p := f.prog.toArray
  let rows := fragRows f
  (List.range p.size).filter fun j =>
    (match p[j]? with | some (.instr _) => true | _ => false) && ok (rows[j]?.getD cieRow)

/-- The instructions of `fnProg c name parts` whose row is the body's (`bodyRow`): the body's, each
epilogue's first, and in a frame without a stack, all of them. -/
def bodyIdx (c : CheckedFrameConfig) (parts : List FnPart) : List Nat :=
  let br := bodyRow c
  idxWhere c parts (· == br)

/-- **A CIE row, signed or not**: the CIE's CFA rule (`sp + 0`) and saved-register rules (none),
whatever the return address's signing state (`raSigned`). -/
def UnwindRow.isCie (r : UnwindRow) : Bool := { r with raSigned := false } == cieRow

/-- The instructions of `fnProg c name parts` whose row is a CIE row (`UnwindRow.isCie`: the
CIE's CFA and saved-register rules, the return address signed or not) but not the body's: in a
frame with a record, the entry and each epilogue's return instruction, and with `pacRet` the
instruction after `paciasp` and, with `autiasp; ret`, each `autiasp`. Their signing state is
`signedIdx`'s. -/
def cieIdx (c : CheckedFrameConfig) (parts : List FnPart) : List Nat :=
  let br := bodyRow c
  idxWhere c parts fun r => r.isCie && r != br

/-- **The instructions of `fnProg c name parts` whose row has the return address signed**
(`raSigned`, AADWARF64's `RA_SIGN_STATE`): with `pacRet`, every instruction from the one after
`paciasp` up to each epilogue's `autiasp` (included) or `retaa`. Without `pacRet`, none for a
body `Frame.function` accepted (`signedIdx_nil`): the rows are read from `parts` as given, and a
fragment's `.cfi_negate_ra_state`, which `Frame.function` refuses, would sign one. -/
def signedIdx (c : CheckedFrameConfig) (parts : List FnPart) : List Nat :=
  idxWhere c parts (·.raSigned)

/-! ## The guard's code check

Milestone 21, step 21.6: the code shape the caller's guard reads its steps from
(`AArch64Asm.Frame.Proof.GuardCode`: `GuardCode`, `BodyRows`), checked when `Frame.function`
emits a function, static or dynamic (`guardCheck`), in one pass over the function with its
tables built once: the own positions, the exits and the body-row indices as bit arrays, the
labels defined at own positions and the release checks' labels as sets. A dynamic frame's body
keeps `x29` and moves `sp` only onto a probe or at a release; a static frame's body does not
move `sp`. `guardCheck_sound` (in `AArch64Asm.Frame.Proof.GuardCode`) proves that a body it
accepts has the shape. -/

/-- A part's code in `bodyProg` (an `earlyReturn`'s, the early epilogue). -/
def partCode (c : CheckedFrameConfig) (pt : FnPart) : Code := (pt.frag (epilogue c false)).prog

/-- **A part's own positions**, at offset `k`: an early return's first (its epilogue's entry),
every index of any other part. -/
def partPos (c : CheckedFrameConfig) (k : Nat) : FnPart → List Nat
  | .earlyReturn => [k]
  | pt => List.range' k (partCode c pt).length

/-- **The body's own positions** from offset `k`: each part's (`partPos`), and the body's
end. -/
def ownPosFrom (c : CheckedFrameConfig) : Nat → List FnPart → List Nat
  | k, [] => [k]
  | k, pt :: ps => partPos c k pt ++ ownPosFrom c (k + (partCode c pt).length) ps

/-- The directive at `y` is a label. -/
def isLabelAt (p : Code) (y : Nat) : Bool :=
  match p[y]? with
  | some (.label _) => true
  | _ => false

/-- `mov sp, x16`, a release's last instruction. -/
abbrev movSpX16 : Directive := addImm spReg (xs .X16) 0

/-- `cmp sp, x16`, a release's check. -/
abbrev cmpSpX16 : Directive := Emit.ins (.SUBS_e (.low .XZR .W64) spReg (extX .X16))

/-- `b.ls l`. -/
abbrev blsTo (l : Kraken.Label) : Directive := Emit.ins (.B_cond .LS (.label l))

/-- **A release's check ending at `i`** of `q`, and its label `l`: `cmp sp, x16; b.ls l; brk;
l: mov sp, x16` at `i − 4` to `i`, as `releaseProg` ends. -/
def relLabel (q : Code) (i : Nat) : Option Kraken.Label :=
  match q[i - 1]? with
  | some (.label l) =>
    if 4 ≤ i ∧ q[i]? = some movSpX16 ∧ q[i - 2]? = some trapInstr ∧
        q[i - 3]? = some (blsTo l) ∧ q[i - 4]? = some cmpSpX16 then some l else none
  | _ => none

/-- `relLabel`, read from an array (constant time per directive). -/
def relLabelA (q : Array Directive) (i : Nat) : Option Kraken.Label :=
  match q[i - 1]? with
  | some (.label l) =>
    if 4 ≤ i ∧ q[i]? = some movSpX16 ∧ q[i - 2]? = some trapInstr ∧
        q[i - 3]? = some (blsTo l) ∧ q[i - 4]? = some cmpSpX16 then some l else none
  | _ => none

theorem relLabelA_toArray (q : Code) (i : Nat) : relLabelA q.toArray i = relLabel q i := by
  simp only [relLabelA, relLabel, List.getElem?_toArray]

/-- The indices `xs` set in the bit array `a` (each in place). -/
def markAll (xs : List Nat) (a : Array Bool) : Array Bool :=
  xs.foldl (fun a x => a.setIfInBounds x true) a

/-- The bit at `j` (none past the end). -/
def isSet (a : Array Bool) (j : Nat) : Bool := a[j]?.getD false

/-- The labels of `ps` are new to `s` and pairwise distinct, in one pass. -/
def allNew : List (Kraken.Label × Nat) → Std.TreeSet Kraken.Label compare → Bool
  | [], _ => true
  | (l, _) :: ps, s => !s.contains l && allNew ps (s.insert l)

/-- The tables `guardCheck` builds once for a function: its code as an array (`code`), the
prologue's length (`n0`), the own indices (`own`, past the prologue), the exits (`exit`, body
indices), the body-row indices (`body`), the labels defined at own indices (`defs`) and the
labels of the release checks ending at own indices (`rels`), and whether the frame is
dynamic (`dyn`) and has a record (`record`, as any frame whose body calls). -/
structure GuardTabs where
  dyn : Bool
  record : Bool
  code : Array Directive
  n0 : Nat
  own : Array Bool
  exit : Array Bool
  body : Array Bool
  defs : Std.TreeSet Kraken.Label compare
  rels : Std.TreeSet Kraken.Label compare

namespace GuardTabs

variable (T : GuardTabs)

/-- A label a direct branch at `i` may target: defined at an own index, and no release check's
label but the `b.ls` at `i`'s own (`i + 3`, the release's labels being distinct). -/
def brOk (i : Nat) (l : Kraken.Label) : Bool :=
  T.defs.contains l &&
    (!T.rels.contains l || (isSet T.own (i + 3) && decide (relLabelA T.code (i + 3) = some l)))

/-- A `br`'s declared target: defined at an own index, and no release check's label. -/
def targetOk (l : Kraken.Label) : Bool := T.defs.contains l && !T.rels.contains l

/-- A direct branch target at `i` (`BrTargetOk`): none, or a label `brOk` accepts. -/
def brTargetOk (i : Nat) : Option ConstExpr → Bool
  | none => true
  | some (.label l) => T.brOk i l
  | some _ => false

/-- An instruction's shape at own index `i` (`InstrOk`). -/
def instrOk (i : Nat) (ins : Instr) : Bool :=
  (!T.dyn || decide (∀ r ∈ (Writes.ofInstr ins).xregs, r ≠ .X29)) &&
    if isCall (.instr ins) then T.record && isSet T.own (i + 1)
    else if isBrDir (.instr ins) then true
    else !FnPart.isReturn ins && isSet T.own (i + 1) &&
      T.brTargetOk i (FnPart.branchTarget? ins) &&
      (!(Writes.ofInstr ins).sp || T.dyn && (decide (T.code[i + 1]? = some probeInstr) ||
        (decide (T.n0 + 4 ≤ i) && (relLabelA T.code i).isSome)))

/-- The shape at own index `i` (`RowOk`). -/
def rowOk (i : Nat) : Bool :=
  match T.code[i]? with
  | some (.label _) => isSet T.own (i + 1)
  | some (.instr ins) => T.instrOk i ins
  | _ => false

/-- At an exit's index `j`, an instruction other than a call (the epilogue's first,
`ExitOk`). -/
def exitOk (j : Nat) : Bool :=
  match T.code[j]? with
  | some (.instr ins) => !isCall (.instr ins)
  | _ => false

/-- At own index `i`, a body-row index, or a label followed by an own index (`BodyRows`). -/
def rowsOk (i : Nat) : Bool :=
  isSet T.body i ||
    ((match T.code[i]? with | some (.label _) => true | _ => false) && isSet T.own (i + 1))

end GuardTabs

/-- The release checks ending at the own positions `own` of `q` (past `n0`): label and
index. -/
def relSites (q : Array Directive) (n0 : Nat) (own : List Nat) : List (Kraken.Label × Nat) :=
  own.filterMap fun x => (relLabelA q (n0 + x)).map fun l => (l, n0 + x)

/-- The labels defined at the own positions `own` of `q` (past `n0`). -/
def ownLabels (q : Array Directive) (n0 : Nat) (own : List Nat) : List Kraken.Label :=
  own.filterMap fun x => match q[n0 + x]? with
    | some (.label l) => some l
    | _ => none

/-- `guardCheck`'s tables for a function of the frame `c`: its code `q`, its exits `ex`, its
body-row indices `bi`, its own positions `own` and its release checks `sites`. -/
def guardTabs (c : CheckedFrameConfig) (q : Array Directive) (ex bi own : List Nat)
    (sites : List (Kraken.Label × Nat)) : GuardTabs :=
  let n0 := headLen c
  let blank := Array.replicate (q.size + 1) false
  { dyn := c.cfg.dynamic, record := c.cfg.record, code := q, n0,
    own := markAll (own.map (n0 + ·)) blank, exit := markAll ex blank, body := markAll bi blank,
    defs := .ofList (ownLabels q n0 own) compare,
    rels := .ofList (sites.map (·.1)) compare }

/-- **The guard's code check from its inputs**: the function's code `q`, its exits `ex`, its
body-row indices `bi`, its own positions `own` and its `dispatch` parts' declared targets
`tgts` (`guardCheck`). -/
def guardCheckOf (c : CheckedFrameConfig) (q : Array Directive) (ex bi own : List Nat)
    (tgts : List Kraken.Label) : Bool :=
  let n0 := headLen c
  let sites := relSites q n0 own
  let T := guardTabs c q ex bi own sites
  allNew sites {} &&
    own.all (fun x => (isSet T.exit x || T.rowOk (n0 + x)) && T.rowsOk (n0 + x)) &&
    tgts.all T.targetOk && ex.all fun x => T.exitOk (n0 + x)

/-! The function's code, own positions and exits with the early epilogue built once (each
`earlyReturn` would otherwise rebuild it from the geometry): `guardCheck`'s inputs. -/

/-- `bodyProg`, with the early epilogue's code `ep`. -/
def bodyProgW (ep : Code) : List FnPart → Code
  | [] => []
  | .earlyReturn :: ps => ep ++ bodyProgW ep ps
  | .code f :: ps | .dispatch f _ :: ps | .dynAlloc _ _ _ _ f :: ps
  | .alloca _ _ _ _ f :: ps | .mark _ f :: ps | .release _ _ f :: ps => f.prog ++ bodyProgW ep ps

/-- `exitsFrom`, with the early epilogue's length `el`. -/
def exitsW (el : Nat) : Nat → List FnPart → List Nat
  | k, [] => [k]
  | k, .earlyReturn :: ps => k :: exitsW el (k + el) ps
  | k, .code f :: ps | k, .dispatch f _ :: ps | k, .dynAlloc _ _ _ _ f :: ps
  | k, .alloca _ _ _ _ f :: ps | k, .mark _ f :: ps | k, .release _ _ f :: ps =>
    exitsW el (k + f.prog.length) ps

/-- `ownPosFrom`, with the early epilogue's length `el`. -/
def ownPosW (el : Nat) : Nat → List FnPart → List Nat
  | k, [] => [k]
  | k, .earlyReturn :: ps => k :: ownPosW el (k + el) ps
  | k, .code f :: ps | k, .dispatch f _ :: ps | k, .dynAlloc _ _ _ _ f :: ps
  | k, .alloca _ _ _ _ f :: ps | k, .mark _ f :: ps | k, .release _ _ f :: ps =>
    List.range' k f.prog.length ++ ownPosW el (k + f.prog.length) ps

theorem bodyProgW_eq (c : CheckedFrameConfig) :
    ∀ ps, bodyProgW (epilogue c false).prog ps = bodyProg c ps
  | [] => rfl
  | p :: ps => by cases p <;> simp only [bodyProgW, bodyProg, bodyProgW_eq c ps]

theorem exitsW_eq (c : CheckedFrameConfig) :
    ∀ k ps, exitsW (epilogue c false).prog.length k ps = exitsFrom c k ps
  | _, [] => rfl
  | k, p :: ps => by cases p <;> simp only [exitsW, exitsFrom, exitsW_eq c _ ps]

theorem ownPosW_eq (c : CheckedFrameConfig) :
    ∀ k ps, ownPosW (epilogue c false).prog.length k ps = ownPosFrom c k ps
  | _, [] => rfl
  | k, p :: ps => by
    cases p <;> simp only [ownPosW, ownPosFrom, partPos, partCode, FnPart.frag, ownPosW_eq c _ ps,
      List.singleton_append]

/-! The same passes in constant stack, a fold over the parts each (`@[csimp]`): a body of
hundreds of thousands of parts runs on a native thread's default stack. -/

/-- A part's code in `bodyProgW`. -/
def partW (ep : Code) : FnPart → Code
  | .earlyReturn => ep
  | .code f | .dispatch f _ | .dynAlloc _ _ _ _ f | .alloca _ _ _ _ f | .mark _ f
  | .release _ _ f => f.prog

/-- `bodyProgW`, a fold. -/
def bodyProgWTR (ep : Code) (ps : List FnPart) : Code :=
  (ps.foldl (fun (acc : Array Directive) p => acc ++ (partW ep p).toArray) #[]).toList

theorem bodyProgW_foldl (ep : Code) : ∀ (ps : List FnPart) (acc : Array Directive),
    (ps.foldl (fun (acc : Array Directive) p => acc ++ (partW ep p).toArray) acc).toList =
      acc.toList ++ bodyProgW ep ps
  | [], acc => by simp [bodyProgW]
  | p :: ps, acc => by
    rw [List.foldl_cons, bodyProgW_foldl ep ps]
    cases p <;> simp [bodyProgW, partW]

@[csimp] theorem bodyProgW_eq_TR : @bodyProgW = @bodyProgWTR := by
  funext ep ps
  simp [bodyProgWTR, bodyProgW_foldl]

/-- A part's step of `exitsW`: the offset after it, and the exits so far. -/
def exitStep (el : Nat) (s : Nat × Array Nat) : FnPart → Nat × Array Nat
  | .earlyReturn => (s.1 + el, s.2.push s.1)
  | .code f | .dispatch f _ | .dynAlloc _ _ _ _ f | .alloca _ _ _ _ f | .mark _ f
  | .release _ _ f => (s.1 + f.prog.length, s.2)

/-- `exitsW`, a fold. -/
def exitsWTR (el k : Nat) (ps : List FnPart) : List Nat :=
  let r := ps.foldl (exitStep el) (k, #[])
  (r.2.push r.1).toList

theorem exitsW_foldl (el : Nat) : ∀ (ps : List FnPart) (k : Nat) (acc : Array Nat),
    let r := ps.foldl (exitStep el) (k, acc)
    (r.2.push r.1).toList = acc.toList ++ exitsW el k ps
  | [], k, acc => by simp [exitsW]
  | p :: ps, k, acc => by
    simp only [List.foldl_cons]
    cases p <;> simp only [exitStep, exitsW] <;> rw [exitsW_foldl el ps] <;> simp

@[csimp] theorem exitsW_eq_TR : @exitsW = @exitsWTR := by
  funext el k ps
  have := exitsW_foldl el ps k #[]
  simp only [List.nil_append] at this
  exact this.symm

/-- A part's step of `ownPosW`: the offset after it, and the own positions so far. -/
def ownStep (el : Nat) (s : Nat × Array Nat) : FnPart → Nat × Array Nat
  | .earlyReturn => (s.1 + el, s.2.push s.1)
  | .code f | .dispatch f _ | .dynAlloc _ _ _ _ f | .alloca _ _ _ _ f | .mark _ f
  | .release _ _ f => (s.1 + f.prog.length, s.2 ++ (List.range' s.1 f.prog.length).toArray)

/-- `ownPosW`, a fold. -/
def ownPosWTR (el k : Nat) (ps : List FnPart) : List Nat :=
  let r := ps.foldl (ownStep el) (k, #[])
  (r.2.push r.1).toList

theorem ownPosW_foldl (el : Nat) : ∀ (ps : List FnPart) (k : Nat) (acc : Array Nat),
    let r := ps.foldl (ownStep el) (k, acc)
    (r.2.push r.1).toList = acc.toList ++ ownPosW el k ps
  | [], k, acc => by simp [ownPosW]
  | p :: ps, k, acc => by
    simp only [List.foldl_cons]
    cases p <;> simp only [ownStep, ownPosW] <;> rw [ownPosW_foldl el ps] <;> simp

@[csimp] theorem ownPosW_eq_TR : @ownPosW = @ownPosWTR := by
  funext el k ps
  have := ownPosW_foldl el ps k #[]
  simp only [List.nil_append] at this
  exact this.symm

/-- `FnPart.brTargets`, a fold. -/
def brTargetsTR (ps : List FnPart) : List Kraken.Label :=
  (ps.foldl (fun (acc : Array Kraken.Label) p => match p with
    | .dispatch _ ts => acc ++ ts.toArray
    | _ => acc) #[]).toList

theorem brTargets_foldl : ∀ (ps : List FnPart) (acc : Array Kraken.Label),
    (ps.foldl (fun (acc : Array Kraken.Label) p => match p with
      | .dispatch _ ts => acc ++ ts.toArray
      | _ => acc) acc).toList = acc.toList ++ FnPart.brTargets ps
  | [], acc => by simp [FnPart.brTargets]
  | p :: ps, acc => by
    rw [List.foldl_cons, brTargets_foldl ps]
    cases p <;> simp [FnPart.brTargets]

@[csimp] theorem brTargets_eq_TR : @FnPart.brTargets = @brTargetsTR := by
  funext ps
  simp [brTargetsTR, brTargets_foldl]

/-- **The guard's code check** of a function `name` with body `parts` (`GuardCode` and
`BodyRows`, `guardCheck_sound`), in one pass over its code with the tables (`guardTabs`) built
once: the release checks' labels are distinct; every own position but an exit has its shape
(`GuardTabs.rowOk`) and is body-row code or a label before an own position
(`GuardTabs.rowsOk`); and every `dispatch` part's declared target is an own label, no release
check's (`GuardTabs.targetOk`), each target list read once per part (`FnPart.brTargets`), not
once per `br`; and every exit is an instruction other than a call (`GuardTabs.exitOk`). The
code, own positions and exits are built with the early epilogue built once (`bodyProgW`,
`exitsW`, `ownPosW`), and are `fnProg`'s, `exits`' and `ownPosFrom`'s (`guardCheck_eq`). -/
def guardCheck (c : CheckedFrameConfig) (name : String) (parts : List FnPart) : Bool :=
  let ep := (epilogue c false).prog
  let q := (sign c).prog ++
    ((enter c (probeLabel name)).prog ++ (bodyProgW ep parts ++ (epilogue c).prog))
  guardCheckOf c q.toArray (exitsW ep.length 0 parts) (bodyIdx c parts) (ownPosW ep.length 0 parts)
    (FnPart.brTargets parts)

/-- **The check reads the function's code, own positions and exits** (`fnProg`, `ownPosFrom`,
`exits`). -/
theorem guardCheck_eq (c : CheckedFrameConfig) (name : String) (parts : List FnPart) :
    guardCheck c name parts = guardCheckOf c (fnProg c name parts).toArray (exits c parts)
      (bodyIdx c parts) (ownPosFrom c 0 parts) (FnPart.brTargets parts) := by
  simp only [guardCheck, bodyProgW_eq, fnProg, exits]
  rw [exitsW_eq, ownPosW_eq]

/-- A checked configuration checks as itself. -/
theorem FrameConfig.checked_cfg (c : CheckedFrameConfig) : c.cfg.checked = .ok c := by
  obtain ⟨cfg, hv⟩ := c
  unfold FrameConfig.checked
  split
  · rfl
  · rename_i e h
    simp [FrameConfig.valid, h] at hv

/-! ## The activation's boundary rows

Milestone 21, step 21.8b: the rows where a recursive activation is at its caller's `sp`, which
`Frame.function` checks (`boundaryRows`), as it checks the guard's code shape (`guardCheck`). -/


/-- **Instruction `i` of `fnProg c name parts` is at a CIE row** (`cieIdx`) whose return address
is signed exactly when `b` (`signedIdx`). -/
def cieRowAt (c : CheckedFrameConfig) (parts : List FnPart) (i : Nat) (b : Bool) : Bool :=
  (cieIdx c parts).contains i && ((signedIdx c parts).contains i == b)

/-- **`sp` strictly below the entry's**, by at most `m`, or at the body's `sp`. -/
def SpAt.strictlyBelow (m : Nat) : SpAt → Bool
  | .depth d => 0 < d && d ≤ m
  | .body => true

/-- **`cieRowAt`, from the function's code `p` and rows `rows`**, each built once, and the body's
row `br`: two array lookups. With `p` and `rows` `fnFrag c parts`'s, it is `cieRowAt c parts`
(`cieRowIn_eq`). -/
def cieRowIn (p : Array Directive) (rows : Array UnwindRow) (br : UnwindRow) (i : Nat)
    (b : Bool) : Bool :=
  let r := rows[i]?.getD cieRow
  (match p[i]? with | some (.instr _) => true | _ => false) && (r.isCie && r != br) &&
    (r.raSigned == b)

/-! ### The prologue's run, its probe loop compressed

The prologue's run executes the probe loop's four instructions once per page, so its ops
(`Geometry.proOps`) and executed indices (`Geometry.proPcs`) are as long as the pages it probes,
up to `2 ^ 19` iterations for a frame near 2 GiB. `Geometry.proItems` is the same run with each
loop's iterations as one item (`ProItem.loop`): as long as the prologue's code. -/

/-- **One item of the prologue's run**: an executed instruction, its op and its index in
`enterProg`; or a probe loop's `q` iterations, from the index `base` of the instruction after its
head (`iterOps q`, at `iterPcs q` from `base`). -/
inductive ProItem where
  | one (o : ProOp) (pc : Nat)
  | loop (q base : Nat)
  deriving Repr, Inhabited

/-- An item's ops. -/
def ProItem.ops : ProItem → List ProOp
  | .one o _ => [o]
  | .loop q _ => iterOps q

/-- An item's executed indices. -/
def ProItem.pcs : ProItem → List Nat
  | .one _ pc => [pc]
  | .loop q b => (iterPcs q).map (b + ·)

/-- Straight-line ops, at consecutive indices from `off`. -/
def lineItems : Nat → List ProOp → List ProItem
  | _, [] => []
  | off, o :: ops => .one o off :: lineItems (off + 1) ops

/-- A prologue step's items, from `sp = E − d`, its code at index `off`: its ops, but for the
probe loop, its `movz`/`movk x16`s and then its iterations as one item. -/
def stepItems (d off : Nat) : Step → List ProItem
  | .probeLoop q => lineItems off ((movScratch q).map .scratch) ++
      [.loop q (off + (movInto .X16 q).length + 1)]
  | s => lineItems off (ProOp.ofStep d s)

/-- Consecutive steps' items, as `stepsOps` (each step's at the depth the steps before it
leave), their code from index `off`. -/
def stepsItems : Nat → Nat → List Step → List ProItem
  | _, _, [] => []
  | d, off, s :: rest => stepItems d off s ++
      stepsItems (d + s.amount) (off + (stepProg defaultProbeLabel s).length) rest

/-- **The prologue's run, compressed**, in `proOps`' order: its ops are `proOps` and its
executed indices `proPcs` (`proItems_ops`, `proItems_pcs`). -/
def Geometry.proItems (g : Geometry) : List ProItem :=
  let sv := g.saveProg.prog.length
  let gp := g.gpSaveProg.prog.length
  match g.prologue with
  | [] => lineItems 0 (storeOps .saves g.saveSlots) ++ lineItems sv (storeOps .gps g.gpRegs)
  | s :: rest =>
    let l := (stepProg defaultProbeLabel s).length
    stepItems g.storeDepth 0 s ++ (lineItems l (storeOps .saves g.saveSlots) ++
      (lineItems (l + sv) (storeOps .gps g.gpRegs) ++ stepsItems g.storeDepth (l + sv + gp) rest))

/-- The ghost after a probe loop's `q` iterations (`iterOps q`, `afterLoop_eq`): `sp` down `q`
pages, `x16` at `0`. -/
def ProGhost.afterLoop (q : Nat) (g : ProGhost) : ProGhost :=
  if q = 0 then g else { g with sp := g.sp.down (4096 * q), x16 := some (.const 0) }

/-- **The items' check**, from the ghost `g`: `ok` at each executed instruction, with its ghost
before it and its index; a probe loop's `q > 0` iterations have `sp` strictly below the entry's,
by at most `m`, at their first and last page, so at each (`SpAt.strictlyBelow` is an interval,
and the iterations move `sp` down a page at a time). -/
def proItemsOk (ok : ProGhost → Nat → Bool) (m : Nat) : ProGhost → List ProItem → Bool
  | _, [] => true
  | g, .one o pc :: rest => ok g pc && proItemsOk ok m (o.apply g) rest
  | g, .loop q _ :: rest =>
    (q == 0 || (g.sp.strictlyBelow m && (g.sp.down (4096 * q)).strictlyBelow m)) &&
      proItemsOk ok m (g.afterLoop q) rest

/-- **The rows where an activation is at its entry `sp`** (milestone 21, step 21.8b), checked
over the function's code and its frame code's ghosts, at the indices of `fnProg c name parts`:
the frame has a positive size; with `pacRet`, the entry, before the signing, is at an unsigned
CIE row (`cieRowAt`); every executed instruction of the prologue whose ghost has `sp` at the
entry's (`.depth 0`) has not set `x29` and is at a CIE row whose signing state is `pacRet`'s
(signed after `paciasp`), and every other one has `sp` strictly below the entry's, by at most
`N + realignMax`, or at the body's; and at every exit, every instruction of the epilogue before
its end has `sp` so below, its end (the first return instruction: `autiasp`, `retaa` or `ret`)
is at a CIE row whose signing state is `pacRet`'s, and with `autiasp; ret` the `ret` is at an
unsigned CIE row. `Frame.function` checks it for every frame with a stack (`N > 0`) and no stack
protector (a protected frame is not checked: this reads the code without the protector, not the
emitted `fnProgSP`), in one pass: the function's code and rows built once (`fnFrag`, `fragRows`) and
each row query two array lookups (`cieRowIn`, which is `cieRowAt`: `cieRowIn_eq`), the prologue's
run walked once with its probe loop's iterations as one item each (`proItems`, `proItemsOk`: the
loop's pages checked at their ends), the epilogue's ghosts read once for all the exits, and the
exits with the early epilogue built once (`exitsW`): linear in the function's code, not in the pages
its prologue probes. `boundaryRows_spec` unpacks it, and `FnStates.boundary` reads from it that
every state of the activation at the entry's `sp` is the return or a nested activation's boundary
(`NestedAt`). -/
def boundaryRows (c : CheckedFrameConfig) (parts : List FnPart) : Bool :=
  let G := geometry c.cfg
  let S := (sign c).prog.length
  let L := (leave c).prog.length
  let sg := c.cfg.pacRet.isSome
  let m := G.N + c.cfg.realignMax
  let f := fnFrag c parts
  let p := f.prog.toArray
  let rows := fragRows f
  let br := bodyRow c
  let n0 := headLen c
  0 < G.N && (S == 0 || cieRowIn p rows br 0 false) &&
    proItemsOk (fun g pc => if g.sp = .depth 0 then g.fp.isNone && cieRowIn p rows br (S + pc) sg
      else g.sp.strictlyBelow m) m {} G.proItems &&
    (List.range L).all (fun k => (G.epiGhost k).sp.strictlyBelow m) &&
    (exitsW (epilogue c false).prog.length 0 parts).all fun j =>
      cieRowIn p rows br (n0 + j + L) sg &&
        (c.cfg.pacRet != some .adjacent || cieRowIn p rows br (n0 + j + L + 1) false)

/-! ## The whole function -/

/-- How `Frame.functionWith` emits a function besides its frame (the default options are
`Frame.function`'s). -/
structure FnOptions where
  /-- Start the function with a BTI entry pad (`--bti`, milestone 21, step 21.9): `bti c`,
  unless the signing `paciasp` is already the first instruction (`pacRet`). -/
  bti : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The entry pad `Frame.functionWith` adds after `.cfi_startproc`: `bti c` with `bti` and
without `pacRet` (whose `paciasp` is a pad already, `AArch64Asm.Bti.isEntryPad_pacisp`), nothing
otherwise. -/
def entryPad (opts : FnOptions) (pacRet : Option PacRet) : List Item :=
  if opts.bti && pacRet.isNone then [.kraken (.instr Bti.btiC)] else []

@[simp] theorem entryPad_default (pacRet : Option PacRet) : entryPad {} pacRet = [] := rfl

/-- **A whole function as program items, with options**: `name:`, `.cfi_startproc`, with `bti`
(`FnOptions`) and without `pacRet` the entry pad `bti c` (`entryPad`), with `pacRet` the signing
`paciasp` and `.cfi_negate_ra_state`, the prologue, the body (each `earlyReturn` replaced by
`epilogue c (last := false)`), the final epilogue and `ret`, `.cfi_endproc`. With a stack
protector, the prologue is followed by the canary store and each epilogue is preceded by the
canary check with its failure call (`Geometry.canaryStore`, `Geometry.exitFrag`), the `k`-th
skipping to `okLabel name k`. The configuration must pass `FrameConfig.check`, and the body its
control-flow obligations (`FnPart.ok`); the body must be in the shape the caller's guard is
proved for (`guardCheck`, read back by `function_guard`), and a frame with a stack (`N > 0`) and
no stack protector must be at the unwind rows the signed entry boundary is proved for
(`boundaryRows`, read back by `function_boundaryRows`). The entry pad does not change them:
`boundaryRows` reads the indices of `fnProg`, the code after the pad (`bti c` comes only
without `pacRet`, before the prologue, at the CIE row). `boundaryRows` reads `fnFrag`, the code
without a protector; a protected function's code (`fnProgSP`, with the canary store and checks)
is not checked, as its trace-level contract is deferred. -/
def functionWith (cfg : FrameConfig) (name : String) (parts : List FnPart) (opts : FnOptions) :
    Except String (List Item) := do
  let c ← cfg.checked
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
  if !guardCheck c name parts then
    throw s!"Frame.function {name}: the body is not in the shape the caller's guard is proved \
      for (Frame.guardCheck)"
  if !((geometry c.cfg).N == 0 || c.cfg.stackProtector || boundaryRows c parts) then
    throw s!"Frame.function {name}: the frame's code is not at the unwind rows the signed entry \
      boundary is proved for (Frame.boundaryRows)"
  let (body, n) := parts.foldl (init := ((#[] : Array Item), 0)) fun (acc, n) p => match p with
    | .code f | .dispatch f _ | .dynAlloc _ _ _ _ f | .alloca _ _ _ _ f | .mark _ f
    | .release _ _ f => (f.items.foldl Array.push acc, n)
    | .earlyReturn =>
      ((g.exitFrag (okLabel name n) (last := false)).items.foldl Array.push acc, n + 1)
  return [Item.kraken (A := aarch64) (.label name), .cfi .startproc] ++
    entryPad opts cfg.pacRet ++ (signFrag cfg.pacRet).items ++ (g.enter (probeLabel name)).items ++
    g.canaryStore.items ++ body.toList ++ (g.exitFrag (okLabel name n)).items ++ [.cfi .endproc]

/-- A whole function as program items, with the default options (no entry pad): see
`functionWith`. -/
def function (cfg : FrameConfig) (name : String) (parts : List FnPart) :
    Except String (List Item) :=
  functionWith cfg name parts {}

end AArch64Asm.Frame
