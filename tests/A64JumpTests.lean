/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import A64JumpSample

/-!
# Unit tests of the AArch64 `Jump.table`

`#guard`s, run at build time (`lake build A64JumpTests`, and so by `lake test`), on
`AArch64Asm.Jump.Table` (milestone 19, step 19.7):

* the emitted text of both forms, at the bounds check's boundary (`cmp #4095`, then `movz` at
  4096, and `movz`/`movk` above `2 ^ 16`), and the table's words (`.4byte .Lcase+4k-.`) in a
  4-aligned `.rodata` block;
* refused register choices (`Regs.mk?`) and the clobbers;
* `AArch64Asm.check` (which includes `checkLink`) under every code model, with and without
  `bti j`, for programs of switches in `Frame.function` bodies (`FnPart.dispatch`), tables of 1
  and of 4096 entries included; the landing-pad check positively and negatively;
* `FnPart.ok` on `dispatch` parts: accepted with `.L` targets of the body, refused with a target
  that is not a `.L` label, one the body does not define, no targets, or a `ret`; a `br` outside
  a `dispatch` part stays refused;
* runs in Kraken's executable semantics (`Program.fakeLayout`): every index in and out of bounds,
  for tables of several sizes, both bound forms and several register pairs, reaches the indexed
  case (or the default), with memory and every register outside the clobbers (NZCV too, for the
  unchecked dispatch) unchanged. The harness against C `switch` statements is step 19.8's.
-/

open Kraken.AArch64 VerifiedAsm AArch64Asm AArch64Asm.Jump A64JumpSample

namespace A64JumpTests

def r : Regs := ⟨.X3, .X9, by decide⟩
def jt := ".LJT"
def cs := [".La", ".Lb", ".La"]

def lines (p : Code) : List String := p.map Print.directive

/-! ## Emitted text -/

#guard lines (table .off jt cs r).prog ==
  ["adrp x9, .LJT", "add x9, x9, :lo12:.LJT", "ldrsw x3, [x9, x3, lsl #2]", "add x9, x9, x3",
   "br x9"]
#guard lines (tableChecked .off jt ".Ld" cs r).prog ==
  ["subs xzr, x3, #3", "b.cs .Ld", "adrp x9, .LJT", "add x9, x9, :lo12:.LJT",
   "ldrsw x3, [x9, x3, lsl #2]", "add x9, x9, x3", "br x9"]
-- The bounds check's boundary: `cmp #4095`, then the length in the scratch register.
#guard lines (checkCode r 4095 ".Ld") == ["subs xzr, x3, #4095", "b.cs .Ld"]
#guard lines (checkCode r 4096 ".Ld") == ["movz x9, #4096, lsl #0", "subs xzr, x3, x9", "b.cs .Ld"]
#guard lines (checkCode r 70000 ".Ld") ==
  ["movz x9, #4464, lsl #0", "movk x9, #1, lsl #16", "subs xzr, x3, x9", "b.cs .Ld"]
#guard lines (caseEntry .on) == ["bti j"] && (caseEntry .off).isEmpty

-- The table: 4-byte PC-relative words (`.LJT + 4k` is the entry's own address), 4-aligned, in
-- `.rodata`.
def dataLines (a : Linked (Mem 64 → Prop)) : List String :=
  (a.dataSections.map fun s => s.items.flatMap (Print.item s.name)).flatten
#guard dataLines (table .off jt cs r) ==
  ["\t.p2align 2,0", ".LJT:", "\t.4byte .La-.", "\t.4byte .Lb+4-.", "\t.4byte .La+8-."]
#guard (table .off jt cs r).dataSections.map (·.name) == [.rodata]
#guard (table .off jt cs r).clobbers == { xregs := [.X3, .X9] } &&
  (tableChecked .off jt ".Ld" cs r).clobbers == { xregs := [.X3, .X9], nzcv := true }
#guard (table .off jt cs r).landingPads.isEmpty && (table .on jt cs r).landingPads == cs

-- The registers: the scratch register must not be the index.
#guard (Regs.mk? .X0 .X0).isNone && (Regs.mk? .X0 .X1).isSome && (Regs.mk? .X30 .X16).isSome

/-! ## The checkers -/

def sw : Switch := { idx := .X3, tmp := .X9, cases := [some 1, none, some 3, some 7], dflt := 9 }
def sws : List Switch :=
  [sw, { sw with idx := .X0, tmp := .X16 }, { sw with idx := .X17, tmp := .X0, cases := [some 5] },
   { sw with cases := (List.range 4096).map fun i => if i % 7 == 0 then none else some i }]
def cms : List CodeModel := [.nonPic, .pie, .pic]

/-- The target `check` is run with: the code model, and the dispatches' branch targets. -/
def tgt (cm : CodeModel) : AArch64Asm.Target := { codeModel := cm, branchTargets := switchTargets sws }

def checks (p : Except String AArch64Asm.Program) : Bool := match p with
  | .ok p => cms.all fun cm => ((AArch64Asm.check (tgt cm) p) matches .ok _)
  | .error _ => false

-- Accepted under every code model, with and without `bti j`, and with an unrelated branch
-- relaxed before the switches (review P2: the table entries' addends are offsets in the table,
-- which relaxation in `.text` does not move).
#guard checks (switchProgram .off sws) && checks (switchProgram .on sws)
#guard checks (switchProgram .off sws (far := true)) && checks (switchProgram .on sws (far := true))
#guard ((switchProgram .off sws (far := true)).toOption.map fun p =>
  (Layout.relaxFlags p).map (·.2) |>.contains true) == some true

/-- The checked (relaxed) program, or the empty one. -/
def checked (p : Except String AArch64Asm.Program) : AArch64Asm.Program :=
  match p.toOption.map (AArch64Asm.check (tgt .nonPic)) with
  | some (.ok c) => c.program
  | _ => { sections := [], symbols := [] }

/-- The switches' program, checked (printed by `lake exe a64-printed` as `jumps`, `jumps-bti` and
`jumps-far`, which `tests/aarch64/printed.sh` assembles with GNU `as`): the last, 4096-case
switch's late hole entries `.Ld3 + 4k - .` name an address past the end of `.text`, and with
`far` an unrelated `tbz` before the switches is relaxed. -/
def jumpsProgram (bti : Bti) (far : Bool := false) : AArch64Asm.Program :=
  checked (switchProgram bti sws (far := far))
#guard !(jumpsProgram .off).sections.isEmpty && !(jumpsProgram .on).sections.isEmpty &&
  !(jumpsProgram .off true).sections.isEmpty

/-- The `check` errors of `p` under `nonPic` with branch targets `ts`, as strings. -/
def errsWith (ts : List Kraken.Label) (p : AArch64Asm.Program) : List String :=
  match AArch64Asm.check { branchTargets := ts } p with
  | .ok _ => []
  | .error es => es.toList.map toString

-- A relaxed branch still refuses a PC-relative word whose addend is not its offset from the last
-- label before it (`.Lc+8-.` at `.LT+4`), and an absolute word with an addend.
def relaxedWord (w : Directive) : AArch64Asm.Program :=
  { sections := [{ name := .text, items := farFn ++ [Item.label ".Lc", Item.kraken (Emit.ins (w := .W64) .NOP)] },
      { name := .rodata, items := [Item.label ".LT", Item.kraken (.word 4 (pcRelWord ".Lc" 0)),
        Item.kraken w] }],
    symbols := [fnSym "lx_far"] }
#guard errsWith [] (relaxedWord (.word 4 (pcRelWord ".Lc" 4))) == []
#guard (errsWith [] (relaxedWord (.word 4 (pcRelWord ".Lc" 8)))).length == 1
#guard (errsWith [] (relaxedWord (.word 8 (.add (.label ".Lc") (.int64 4))))).length ≥ 1

-- The addend rule (review P3): a 4-byte PC-relative word to a label of a section that is not
-- mergeable is bounded by its label alone, so `.Lm + 16 - .` past the end of `.rodata` is
-- accepted; to a mergeable section, or as an 8-byte word (`PREL64`, which `ld` does not
-- range-check), `.Lm + 16` must stay in the section.
def addendProg (sec : SectionName) (n : Nat) : AArch64Asm.Program :=
  { sections := [{ name := sec, items := [Item.label ".La", .zero 8, Item.label ".Lm", .zero 8] },
      { name := .data, items := [Item.kraken (.word n (pcRelWord ".Lm" 16))] }], symbols := [] }
#guard errsWith [] (addendProg .rodata 4) == []
#guard (errsWith [] (addendProg .rodataCst8 4)).length == 1
#guard (errsWith [] (addendProg .rodata 8)).length == 1
#guard errsWith [] (addendProg .rodata 4 |> fun p =>
  { p with sections := p.sections.map fun sec =>
      if sec.name == .data then { sec with items := [Item.kraken (.word 8 (pcRelWord ".Lm" 8))] }
      else sec }) == []

-- Branch targets (review P2): each must be followed by an instruction in an allocated code
-- section, with or without BTI. A table whose case is its own label, a label before data in
-- `.text`, an undefined label: refused.
def selfTable : AArch64Asm.Program :=
  let b := table .off ".LJT" [".LJT"] r
  { sections := [{ name := .text, items := [Item.label "f"] ++ (b.prog.map .kraken) ++
      [Item.label ".Lend_f"] }] ++ b.dataSections,
    symbols := [fnSym "f"] }
/-- The branch-target errors among `es`. -/
def targetErrs (es : List String) : Nat :=
  (es.filter (fun e => decide ((e.splitOn "the branch target").length > 1))).length
#guard targetErrs (errsWith [] selfTable) == 0
#guard targetErrs (errsWith [".LJT"] selfTable) == 1
#guard targetErrs (errsWith ["f"] selfTable) == 0
#guard targetErrs (errsWith [".Lnowhere"] selfTable) == 1
def dataInText : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [Item.label "f", Item.kraken (Emit.ins (w := .W64) .NOP),
      Item.label ".Lx", Item.kraken (.word 4 (.int64 0))] }], symbols := [] }
#guard targetErrs (errsWith [".Lx", "f"] dataInText) == 1

-- BTI landing pads: under `Bti.on` every case label (and the default, a hole's target) starts with
-- `bti j`. `AArch64Asm.check` does not see it; `Program.checkLandingPads` does.
def padsOk (bti : Bti) (pads : Bool) : Option (List CheckError) :=
  (switchProgram bti sws pads).toOption.map fun p => p.checkLandingPads (switchPads bti sws)
#guard padsOk .on true == some [] && !(switchPads .on sws).isEmpty
#guard (switchPads .off sws).isEmpty
-- Without the pads: accepted by the other checkers, rejected by the landing-pad check once per
-- distinct label.
#guard checks (switchProgram .on sws (pads := false))
#guard (padsOk .on false).map (·.map (·.kind)) ==
  some ((dedupLabels (switchPads .on sws)).map .missingLandingPad)
-- `bti c` is not a landing pad for `br`; `bti jc` is.
def padProg (d : Directive) : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [Item.label ".La", Item.kraken d,
      Item.kraken (Emit.ins (.RET (.low (.reg .X30) .W64)))] }], symbols := [] }
#guard (padProg (Emit.ins (.BTI .J))).checkLandingPads [".La"] == []
#guard (padProg (Emit.ins (.BTI .JC))).checkLandingPads [".La"] == []
#guard ((padProg (Emit.ins (.BTI .C))).checkLandingPads [".La"]).length == 1
#guard ((padProg (Emit.ins (w := .W64) .NOP)).checkLandingPads [".La"]).length == 1

/-! ## `FnPart.ok` on dispatch parts -/

def lbl (l : Kraken.Label) : ConstExpr := .label l
def xr (x : XReg) : RegOrZr .W64 := .low (.reg x) .W64
def nop : Directive := Emit.ins (w := .W64) .NOP

/-- `Frame.function` refuses `parts`. -/
def refused (cfg : Frame.FrameConfig) (parts : List Frame.FnPart) : Bool :=
  match Frame.function cfg "f" parts with
  | .ok _ => false
  | .error _ => true

def brPart (ts : List Kraken.Label) : Frame.FnPart := .dispatch { prog := [Emit.ins (.BR (xr .X9))] } ts

#guard !refused {} [brPart [".La", ".Lb"], .code { prog := [.label ".La", nop, .label ".Lb", nop] }]
#guard !refused { leaf := true } [tablePart .on jt [".La"] r, .code { prog := [.label ".La", nop] }]
-- A target that is not a `.L` label, one the body does not define, no targets.
#guard refused {} [brPart ["a"], .code { prog := [.label "a", nop] }]
#guard refused {} [brPart [".Lout"], .code { prog := [.label ".La", nop] }]
#guard refused {} [brPart [], .code { prog := [.label ".La", nop] }]
-- The dispatch's other directives are checked as a code part's: no `ret`, no data, no write to
-- a register the row keeps, no direct branch out of the body.
#guard refused {} [.dispatch { prog := [Emit.ins (.RET (xr .X30))] } [".La"], .code { prog := [.label ".La"] }]
#guard refused {} [.dispatch { prog := [.word 4 (.int64 0)] } [".La"], .code { prog := [.label ".La"] }]
#guard refused {} [tablePart .off jt [".La"] ⟨.X3, .X19, by decide⟩, .code { prog := [.label ".La", nop] }]
#guard refused {} [tableCheckedPart .off jt ".Lout" [".La"] r, .code { prog := [.label ".La", nop] }]
-- A `br` in a plain code part stays refused.
#guard refused {} [.code { prog := [Emit.ins (.BR (xr .X9)), .label ".La", nop] }]
-- The declared targets.
#guard Frame.FnPart.brTargets [.code { prog := [] }, brPart [".La"], .earlyReturn, brPart [".Lb"]] ==
  [".La", ".Lb"]

/-! ## Runs in Kraken's executable semantics -/

/-- The dispatch `pre`, then a `nop` at each target label (the cases, then `dflt`), then the
table's label (its bytes are put in memory by `init`). -/
def unit (pre : Code) (cases : List Kraken.Label) (dflt : Kraken.Label) : Code :=
  pre ++ ((cases ++ [dflt]).eraseDups.flatMap fun l => [.label l, nop]) ++ [.label jt]

def xregs : List XReg := [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12,
  .X13, .X14, .X15, .X16, .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28,
  .X29, .X30]

def addrOf (e : Executable) (l : Kraken.Label) : Int64 := (e.labels.label? l).getD 0

/-- The initial state: junk in every register, `idx` holding `i`, NZCV `1010`, and the table's
image at `jt` (entry `k` the 4 bytes of `case_k - jt`). -/
def init (e : Executable) (cases : List Kraken.Label) (idx : XReg) (i : UInt64) : MachineData :=
  let regs : Reg64s := xregs.zipIdx.foldl (init := { SP := 0x7ff0 })
    fun rs (x, k) => rs.setXReg x (BitVec.ofNat 64 (0xdead0000 + k))
  let t := addrOf e jt
  let m : DataMem := cases.zipIdx.foldl (init := {}) fun m (c, k) =>
    (Int.toBytes 4 (addrOf e c - t).toInt).zipIdx.foldl (init := m) fun m (b, j) =>
      m.insert (t + Int64.ofNat (4 * k + j)).toBitVec b
  { regs := regs.setXReg idx i.toBitVec,
    status := { n := true, z := false, c := true, v := false }, dmem := m }

/-- `Effects.run`, counting the `require_write_access` effects on the way. -/
def runEffects (h : UInt64) : Effects → Except String (MachineState × Nat)
  | .require_write_access _ ok => do
    let (s, n) ← runEffects h (ok ())
    return (s, n + 1)
  | .require_read_access _ ok => runEffects h (ok ())
  | .require_exec_access _ ok => runEffects h (ok ())
  | @Kraken.Effects.undefined _ _ t cont => runEffects h (cont (t.from_hash h))
  | e => (e.run h).map (·, 0)

/-- Run from the start until `pc` is one of `stops`, with the number of stores on the way. -/
def run (e : Executable) (s : MachineData) (stops : List Int64) (fuel : Nat := 64) :
    Except String (MachineState × Nat) := do
  let mut st : MachineState := { data := s, pc := e.startAddr }
  let mut w := 0
  for _ in [0:fuel] do
    if stops.contains st.pc then return (st, w)
    let (st', n) ← runEffects (hash st.data.regs) (e.step st .done)
    st := st'
    w := w + n
  throw "out of fuel"

/-- The dispatch `pre` (of `cases`, default `dflt`, clobbers `cl`) run from index `i`: it stops
at the indexed case (or `dflt`), with memory and every register and flag outside `cl` unchanged. -/
def runOk (pre : Code) (cases : List Kraken.Label) (dflt : Kraken.Label) (idx : XReg)
    (cl : Clobbers) (i : UInt64) : Bool :=
  let p := unit pre cases dflt
  let e := Program.fakeLayout p
  let s := init e cases idx i
  let want := if i.toNat < cases.length then addrOf e (cases.getD i.toNat "") else addrOf e dflt
  match run e s ((cases ++ [dflt]).map (addrOf e)) with
  | .error _ => false
  | .ok (st, w) => st.pc == want && w == 0 &&
      xregs.all (fun x => cl.xregs.contains x || st.data.regs.getXReg x == s.regs.getXReg x) &&
      st.data.regs.SP == s.regs.SP && (cl.nzcv || st.data.status == s.status)

def caseList (n : Nat) : List Kraken.Label := (List.range n).map fun k => s!".Lk{k % 5}"

def regPairs : List Regs := [r, ⟨.X0, .X1, by decide⟩, ⟨.X16, .X17, by decide⟩, ⟨.X30, .X0, by decide⟩]

-- The unchecked dispatch, every in-bounds index.
#guard regPairs.all fun r => [1, 2, 7].all fun n =>
  (List.range n).all fun i => runOk (table .off jt (caseList n) r).prog (caseList n) ".Ld" r.idx
    (table .off jt (caseList n) r).clobbers i.toUInt64
-- The checked dispatch, in and out of bounds, high bits set; both bound forms.
#guard regPairs.all fun r => [1, 3].all fun n =>
  let a := tableChecked .off jt ".Ld" (caseList n) r
  ([0, 1, 2, 3, 4, 0xffffffff, 0x100000000, 0x8000000000000000, 0xffffffffffffffff] :
    List UInt64).all fun i => runOk a.prog (caseList n) ".Ld" r.idx a.clobbers i
#guard [4095, 4096, 4097].all fun n =>
  let a := tableChecked .off jt ".Ld" (caseList n) r
  ([0, 7, n.toUInt64 - 1, n.toUInt64, n.toUInt64 + 1, 0x10000, 0xffffffffffffffff] :
    List UInt64).all fun i => runOk a.prog (caseList n) ".Ld" r.idx a.clobbers i
-- The `movk` form of the bound (n above `2 ^ 16`), on the check alone: the carry is `n ≤ idx`.
#guard ([0, 69999, 70000, 70001, 0xffffffffffffffff] : List UInt64).all fun i =>
  let p := checkCode r 70000 ".Ld" ++ [nop, .label ".Lin", nop, .label ".Ld", nop]
  let e := Program.fakeLayout p
  let s := init e [] r.idx i
  match run e s [e.addrOf 4, addrOf e ".Ld"] with
  | .ok (st, _) => st.pc == (if i.toNat < 70000 then e.addrOf 4 else addrOf e ".Ld")
  | .error _ => false

end A64JumpTests
