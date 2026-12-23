/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import A64JumpSample
import A64AgreeParts
import AArch64Asm.Frame.Bti
import AArch64Asm.Program.Bti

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
  unchecked dispatch) unchanged. The harness against C `switch` statements is
  `tests/aarch64/jump-harness.sh`.
-/

open Kraken.AArch64 VerifiedAsm AArch64Asm AArch64Asm.Jump A64JumpSample

namespace A64JumpTests

-- The runs below never authenticate a pointer; the code's specifications are stated at a PAC
-- algorithm, here Kraken's `PACFunction.unimplemented`. The runs are unlinked: they resolve no
-- symbol (`SymbolResolver.empty`).
attribute [local instance] PACFunction.unimplemented SymbolResolver.empty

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

/-- The target `check` is run with: the code model, and the switches' tables. -/
def tgt (cm : CodeModel) : AArch64Asm.Target := { codeModel := cm, jumpTables := switchDecls sws }

def checks (p : Except String AArch64Asm.Program) : Bool := match p with
  | .ok p => cms.all fun cm => ((AArch64Asm.check (tgt cm) p) matches .ok _)
  | .error _ => false

-- Accepted under every code model, with and without `bti j`, and with an unrelated branch
-- relaxed before the switches (the declared tables' entries keep their addends, offsets in the
-- table, which relaxation in `.text` does not move).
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
`jumps-far`, which `tests/aarch64/printed.sh` assembles with GNU `as`, checking every slot's
relocation, `jumpsSlots`): the last, 4096-case switch's late hole entries `.Ld3 + 4k - .` name an
address past the end of `.text`, and with `far` an unrelated `tbz` before the switches is
relaxed. -/
def jumpsProgram (bti : Bti) (far : Bool := false) : AArch64Asm.Program :=
  checked (switchProgram bti sws (far := far))
#guard !(jumpsProgram .off).sections.isEmpty && !(jumpsProgram .on).sections.isEmpty &&
  !(jumpsProgram .off true).sections.isEmpty

/-- The `PREL32` relocation each slot of the switches' tables must have in `p`'s object (for
`printed.sh`): its offset in `.rodata` and its addend against `.text`, the case's offset there
plus `4k`, at `p`'s final layout. -/
def jumpsSlots (p : AArch64Asm.Program) : List (Nat × Nat) :=
  let L := Layout.finalLayout p
  (switchDecls sws).flatMap fun d => match L.labels[d.base]? with
    | some (_, o) => d.cases.zipIdx.filterMap fun (c, k) =>
      (L.labels[c]?).map fun (_, oc) => (o + 4 * k, oc + 4 * k)
    | none => []
-- Some late slots' addends are past the end of `.text`.
#guard let p := jumpsProgram .off
  ((jumpsSlots p).filter fun (_, a) => a > (Layout.finalLayout p).sizes.getD ".text" 0).length > 1000

/-- The `check` errors of `p` under `t`, as strings. -/
def errsT (t : AArch64Asm.Target) (p : AArch64Asm.Program) : List String :=
  match AArch64Asm.check t p with
  | .ok _ => []
  | .error es => es.toList.map toString

/-- The `check` errors of `p` under `nonPic` with branch targets `ts`. -/
def errsWith (ts : List Kraken.Label) (p : AArch64Asm.Program) : List String :=
  errsT { branchTargets := ts } p

/-- The errors among `es` that mention `what`. -/
def count (what : String) (es : List String) : Nat :=
  (es.filter (fun e => decide ((e.splitOn what).length > 1))).length

/-! ### Declared tables (review round 2) -/

def nopI : AArch64Asm.Item := Item.kraken (Emit.ins (w := .W64) .NOP)

/-- Code as items. -/
def its (c : Code) : List AArch64Asm.Item := c.map .kraken

/-- `Jump.code`'s dispatch of `.LT` with `r`, as items. -/
def ltCode : List AArch64Asm.Item := its (Jump.code ".LT" r)

/-- A table `.LT` of words `ws` in `.rodata` (`extra` items after its label first), with
`lx_far`'s relaxed branch before its dispatch and a case `.Lc` in `.text`. -/
def tableProg (extra : List AArch64Asm.Item) (ws : List ConstExpr) : AArch64Asm.Program :=
  { sections := [{ name := .text, items := farFn ++ ltCode ++
      [Item.label ".Lc", nopI, Item.label ".Lc2", nopI] },
      { name := .rodata, items := .align 2 .explicit :: Item.label ".LT" :: extra ++ ws.map fun e => Item.kraken (.word 4 e) }],
    symbols := [fnSym "lx_far"] }
def ltDecl (cs : List Kraken.Label) : AArch64Asm.Target := { jumpTables := [decl ".LT" cs r] }

-- Declared, the entries are kept across the relaxation.
#guard errsT (ltDecl [".Lc", ".Lc", ".Lc2"])
  (tableProg [] [pcRelWord ".Lc" 0, pcRelWord ".Lc" 4, pcRelWord ".Lc2" 8]) == []
-- Undeclared, a nonzero addend into the growing section is refused: no base is inferred.
#guard count "relaxation" (errsT {} (tableProg [] [pcRelWord ".Lc" 0, pcRelWord ".Lc" 4])) == 1
-- Codex's probe: an intervening label at `.LT + 4` and slot 2 written `.Lc+4-.` (linked
-- `.Lc - .LT - 4`): the slot is not entry 2 of the declared table, and its addend stays refused.
def probe : AArch64Asm.Program :=
  tableProg [] [pcRelWord ".Lc" 0, pcRelWord ".Lc" 4, pcRelWord ".Lc" 4]
def probeSec (sec : AArch64Asm.Section) : AArch64Asm.Section :=
  if sec.name == .rodata then { sec with items := sec.items.take 2 ++ [Item.label ".LT1"] ++ sec.items.drop 2 }
  else sec
def probe' : AArch64Asm.Program := { probe with sections := probe.sections.map probeSec }
#guard count "slot 2 is not" (errsT (ltDecl [".Lc", ".Lc", ".Lc"]) probe') == 1 &&
  count "relaxation" (errsT (ltDecl [".Lc", ".Lc", ".Lc"]) probe') == 1
-- Without relaxation too, a slot naming another case is refused (a swapped late slot).
def plain (ws : List ConstExpr) : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [Item.label "f"] ++ ltCode ++ [Item.label ".Lc", nopI,
      Item.label ".Lc2", nopI, Item.label ".Lend_f"] },
      { name := .rodata, items := .align 2 .explicit :: Item.label ".LT" :: ws.map fun e => Item.kraken (.word 4 e) }],
    symbols := [fnSym "f"] }
#guard errsT (ltDecl [".Lc", ".Lc2"]) (plain [pcRelWord ".Lc" 0, pcRelWord ".Lc2" 4]) == []
#guard count "slot 1 is not" (errsT (ltDecl [".Lc", ".Lc2"]) (plain [pcRelWord ".Lc" 0, pcRelWord ".Lc" 4])) == 1
#guard count "entries are declared" (errsT (ltDecl [".Lc", ".Lc2", ".Lc"]) (plain [pcRelWord ".Lc" 0, pcRelWord ".Lc2" 4])) == 1
#guard count "the base is not defined" (errsT { jumpTables := [decl ".Lnone" [".Lc"] r] } (plain [])) == 1
-- A table in `.text` is refused.
#guard count "must be in an allocated section" (errsT { jumpTables := [decl ".Lc" [".Lc2"] r] }
  (plain [])) == 1

-- A replaceable base (review P2): weak or global, refused by the checker; `Jump.table?` and the
-- frame parts refuse a base that is not a `.L` label.
/-- A defined symbol of 4 bytes at its label. -/
def defSym (n : String) (b : Binding) (v : Visibility) (t : SymType) : Symbol :=
  { name := n, binding := b, visibility := v, type := t, definition := some (.atLabel (.bytes 4)) }
def baseSec : AArch64Asm.Section :=
  { name := .rodata, items := [.align 2 .explicit, Item.label "jtw", Item.kraken (.word 4 (pcRelWord ".Lc" 0))] }
def baseProg (b : Binding) : AArch64Asm.Program :=
  { sections := (plain []).sections ++ [baseSec],
    symbols := (plain []).symbols ++ [defSym "jtw" b .default .object] }
#guard count "global or weak symbol" (errsT { jumpTables := [decl "jtw" [".Lc"] r] } (baseProg .weak)) == 1
#guard count "global or weak symbol" (errsT { jumpTables := [decl "jtw" [".Lc"] r] } (baseProg .global)) == 1
#guard count "global or weak symbol" (errsT { jumpTables := [decl "jtw" [".Lc"] r] } (baseProg .«local»)) == 0
#guard (table? .off "jtw" [".Lc"] r).toOption.isNone && (table? .off jt [".Lc"] r).toOption.isSome
#guard (tableChecked? .off "jtw" ".Ld" [".Lc"] r).toOption.isNone && (table? .off jt [] r).toOption.isNone
#guard (tablePart .off "jtw" [".Lc"] r).toOption.isNone

-- A replaceable case (review P2): a weak case, or a global of default visibility under `--pic`,
-- is refused with the advice to use a local alias.
def caseText : AArch64Asm.Section :=
  { name := .text, items := [Item.label "f", Item.label "wc", nopI, Item.label ".Lend_f"] }
def caseTable : AArch64Asm.Section :=
  { name := .rodata, items := [.align 2 .explicit, Item.label ".LT", Item.kraken (.word 4 (pcRelWord "wc" 0))] }
def caseProg (b : Binding) (v : Visibility := .default) : AArch64Asm.Program :=
  { sections := [caseText, caseTable], symbols := [fnSym "f", defSym "wc" b v .function] }
#guard count "branch to a local alias" (errsT { jumpTables := [decl ".LT" ["wc"] r] } (caseProg .weak)) == 1
#guard count "branch to a local alias" (errsT { jumpTables := [decl ".LT" ["wc"] r] } (caseProg .global)) == 0
#guard count "branch to a local alias" (errsT { codeModel := .pic, jumpTables := [decl ".LT" ["wc"] r] } (caseProg .global)) == 1
#guard count "branch to a local alias" (errsT { codeModel := .pic, jumpTables := [decl ".LT" ["wc"] r] }
  (caseProg .global .hidden)) == 0
#guard count "branch to a local alias" (errsWith ["wc"] (caseProg .weak)) == 1

-- Branch targets: each must be followed by an instruction in an allocated code section, with or
-- without BTI. A table whose case is its own label, a label before data in `.text`, an undefined
-- label: refused.
def selfTable : AArch64Asm.Program :=
  let b := table .off ".LJT" [".LJT"] r
  { sections := [{ name := .text, items := [Item.label "f"] ++ (b.prog.map .kraken) ++
      [Item.label ".Lend_f"] }] ++ b.dataSections,
    symbols := [fnSym "f"] }
def targetErrs (es : List String) : Nat := count "the branch target" es
#guard targetErrs (errsWith [] selfTable) == 0
#guard targetErrs (errsT { jumpTables := [decl ".LJT" [".LJT"] r] } selfTable) == 1
#guard targetErrs (errsWith [".LJT"] selfTable) == 1
#guard targetErrs (errsWith ["f"] selfTable) == 0
#guard targetErrs (errsWith [".Lnowhere"] selfTable) == 1
-- A branch target or declared case with a prefix the frame code reserves is refused, even when
-- it is defined (milestone 21, step 21.9: no branch of the program's own reaches the frame code).
def reservedTarget (l : Kraken.Label) : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [Item.label "f", nopI, Item.label l, nopI] }],
    symbols := [fnSym "f"] }
#guard count "reserved for the frame code" (errsWith [".Lprobe.f"] (reservedTarget ".Lprobe.f"))
  == 1
#guard count "reserved for the frame code" (errsWith [".Lssp_ok0.f"] (reservedTarget ".Lssp_ok0.f"))
  == 1
#guard count "reserved for the frame code" (errsWith [".Lx"] (reservedTarget ".Lx")) == 0
def dataInText : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [Item.label "f", Item.kraken (Emit.ins (w := .W64) .NOP),
      Item.label ".Lx", Item.kraken (.word 4 (.int64 0))] }], symbols := [] }
#guard targetErrs (errsWith [".Lx", "f"] dataInText) == 1
-- A label at the end of one `.text` entry names the first instruction of the next `.text` entry,
-- across a `.rodata` entry (review P3: `as` concatenates the entries).
def acrossEntries : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [Item.label "f", nopI, Item.label ".Lx"] },
      { name := .rodata, items := [Item.label ".Lr", .zero 4] },
      { name := .text, items := [nopI, Item.label ".Lend_f"] }], symbols := [fnSym "f"] }
#guard targetErrs (errsWith [".Lx"] acrossEntries) == 0
#guard targetErrs (errsWith [".Lend_f"] acrossEntries) == 1

-- A far default (review P3): a bounds check whose `b.hs` would be relaxed is refused for a
-- declared table (`checked_runs` covers the unrelaxed sequence).
def farDefault : AArch64Asm.Program :=
  let b := tableChecked .off ".LT" ".Ld" [".Lc"] r
  { sections := [{ name := .text, items := [Item.label "f"] ++ b.prog.map .kraken ++
      [Item.label ".Lc", nopI, .zero (2 ^ 20), Item.label ".Ld", nopI, Item.label ".Lend_f"] }] ++
      b.dataSections, symbols := [fnSym "f"] }
def farDecl : AArch64Asm.Target := { jumpTables := [checkedDecl ".LT" ".Ld" [".Lc"] r] }
#guard count "does not reach it" (errsT farDecl farDefault) == 1
-- Declared without its default, the bounds check before the dispatch is refused.
#guard count "follows a bounds check" (errsT { jumpTables := [decl ".LT" [".Lc"] r] } farDefault) == 1

/-! ### Declarations bound to their dispatches (review round 3) -/

-- `extra` between the bounds check (to `d`) and the dispatch, cases `cs` (table words for all of
-- them), then `.Lc: nop`, `gap` bytes, `.Ld: dflt`, `.Lx: .4byte 0` (data in `.text`).
def siteProg (cs : List Kraken.Label) (extra : List AArch64Asm.Item) (gap : Nat := 0)
    (dflt : List AArch64Asm.Item := [nopI]) (d : Kraken.Label := ".Ld") : AArch64Asm.Program :=
  let b := tableChecked .off ".LT" d cs r
  let gapItems : List AArch64Asm.Item := if gap = 0 then [] else [.zero gap]
  let body := [Item.label "f"] ++ its (checkCode r cs.length d) ++ extra ++ ltCode ++
    [Item.label ".Lc", nopI] ++ gapItems ++ [Item.label ".Ld"] ++ dflt ++
    [Item.label ".Lx", Item.kraken (.word 4 (ConstExpr.int64 0)), Item.label ".Lend_f"]
  { sections := [{ name := .text, items := body }] ++ b.dataSections, symbols := [fnSym "f"] }
def cdecl (cs : List Kraken.Label) (d : Kraken.Label := ".Ld") : AArch64Asm.Target :=
  { jumpTables := [checkedDecl ".LT" d cs r] }
#guard errsT (cdecl [".Lc", ".Lc"]) (siteProg [".Lc", ".Lc"] []) == []
-- Codex's probes. A two-case `tableChecked` whose second case is data: with only the first case
-- declared, the bounds check (`cmp #2`) is not the declared one (`cmp #1`) and the second slot is
-- unchecked, refused; with no declaration at all, the dispatch is refused; declared exactly, the
-- data case is refused as a branch target.
#guard count "is not Jump.checkCode" (errsT (cdecl [".Lc"]) (siteProg [".Lc", ".Lx"] [])) == 1
#guard count "has no declaration" (errsT {} (siteProg [".Lc", ".Lx"] [])) == 1
#guard targetErrs (errsT (cdecl [".Lc", ".Lx"]) (siteProg [".Lc", ".Lx"] [])) == 1
-- A declaration with no dispatch, and one with other registers.
#guard count "no dispatch" (errsT { jumpTables := [decl ".LT" [".Lc"] r, decl ".LT2" [".Lc"] r] }
  (plain [pcRelWord ".Lc" 0])) == 1
#guard count "registers are not" (errsT { jumpTables := [decl ".LT" [".Lc"] ⟨.X3, .X10, by decide⟩] }
  (plain [pcRelWord ".Lc" 0])) == 1
#guard count "more than once" (errsT { jumpTables := [decl ".LT" [".Lc"] r, decl ".LT" [".Lc"] r] }
  (plain [pcRelWord ".Lc" 0])) == 1
-- An exact declaration whose default is an aligned data word in `.text`, the `b.hs` emitted to
-- it: refused as a branch target, and for nothing else.
#guard (errsT (cdecl [".Lc"] ".Lx") (siteProg [".Lc"] [] (d := ".Lx"))).length == 1 &&
  targetErrs (errsT (cdecl [".Lc"] ".Lx") (siteProg [".Lc"] [] (d := ".Lx"))) == 1
#guard errsT (cdecl [".Lc"]) (siteProg [".Lc"] []) == []
-- A comment between the `b.hs` and the `adrp` does not break the match: accepted near, and with
-- a far default the relaxed `b.hs` is still refused. A label there (review round 4) is refused:
-- a branch to it would skip the bounds check; so is a label inside the dispatch itself.
#guard errsT (cdecl [".Lc"]) (siteProg [".Lc"] [.comment "between"]) == []
#guard count "inside the checked dispatch" (errsT (cdecl [".Lc"]) (siteProg [".Lc"] [Item.label ".Lmid"])) == 1
#guard count "inside the checked dispatch" (errsT (cdecl [".Lc"]) (siteProg [".Lc"] [.align 2 .explicit])) == 1
#guard count "does not reach it" (errsT (cdecl [".Lc"]) (siteProg [".Lc"] [.comment "x"] (2 ^ 20))) == 1
#guard count "does not reach it" (errsT (cdecl [".Lc"]) (siteProg [".Lc"] [Item.label ".Lmid"] (2 ^ 20))) == 1
-- A direct branch past a checked dispatch's first instruction (review round 5): to its `b.hs` or
-- its `adrp`, by a label plus an addend or a literal displacement, refused; to its first
-- instruction, or to the case after its `br`, accepted. `b` is at 0, `.Ls` (the `cmp`) at 4, the
-- `adrp` at 12, `.Lc` at 32.
def intoProg (t : ConstExpr) : AArch64Asm.Program :=
  let b := tableChecked .off ".LT" ".Ld" [".Lc"] r
  let body := [Item.label "f", Item.kraken (Emit.ins (.B t)), Item.label ".Ls"] ++
    its (checkCode r 1 ".Ld") ++ ltCode ++
    [Item.label ".Lc", nopI, Item.label ".Ld", nopI, Item.label ".Lend_f"]
  { sections := [{ name := .text, items := body }] ++ b.dataSections, symbols := [fnSym "f"] }
def intoErrs (t : ConstExpr) : Nat := count "goes inside a declared jump-table dispatch" (errsT (cdecl [".Lc"]) (intoProg t))
#guard intoErrs (.add (.label ".Ls") (.int64 8)) == 1 && intoErrs (.add (.label ".Ls") (.int64 4)) == 1
#guard intoErrs (.int64 12) == 1 && intoErrs (.int64 4) == 0
#guard errsT (cdecl [".Lc"]) (intoProg (.label ".Ls")) == [] &&
  errsT (cdecl [".Lc"]) (intoProg (.add (.label ".Ls") (.int64 28))) == []
-- The same branch to a weak symbol `ws` at the `cmp` (Codex's review of step 20.9): `as` keeps
-- a relocation, so another object's strong `ws` may replace it, and `ws + 8` is an offset into
-- that one, which the dispatch check cannot see. Refused for the nonzero addend itself, as a
-- weak definition; `b ws` is accepted, and a strong global `ws` keeps the dispatch check.
def renLs : AArch64Asm.Item → AArch64Asm.Item
  | .kraken (.label ".Ls") => Item.label "ws"
  | x => x
def weakInto (b : Binding) (t : ConstExpr) : AArch64Asm.Program :=
  let p := intoProg t
  let ws : Symbol :=
    { name := "ws", binding := b, type := .function, definition := some (.atLabel (.untilLabel ".Lend_f")) }
  { p with
    sections := p.sections.map (fun s => { s with items := s.items.map renLs })
    symbols := p.symbols ++ [ws] }
#guard count "a weak definition, with a nonzero addend" (errsT (cdecl [".Lc"])
    (weakInto .weak (.add (.label "ws") (.int64 8)))) == 1
#guard errsT (cdecl [".Lc"]) (weakInto .weak (.label "ws")) == []
#guard count "goes inside a declared jump-table dispatch" (errsT (cdecl [".Lc"])
    (weakInto .global (.add (.label "ws") (.int64 8)))) == 1 &&
  count "a weak definition" (errsT (cdecl [".Lc"])
    (weakInto .global (.add (.label "ws") (.int64 8)))) == 0
-- A label inside an unchecked dispatch: refused.
def midDispatch : AArch64Asm.Program :=
  let b := table .off ".LT" [".Lc"] r
  let body := [Item.label "f"] ++ ltCode.take 2 ++ [Item.label ".Lin"] ++ ltCode.drop 2 ++
    [Item.label ".Lc", nopI, Item.label ".Lend_f"]
  { sections := [{ name := .text, items := body }] ++ b.dataSections, symbols := [fnSym "f"] }
#guard count "inside the dispatch" (errsT { jumpTables := [decl ".LT" [".Lc"] r] } midDispatch) == 1
-- A table that is not word-aligned (review round 4): at an odd offset, or in a section guaranteed
-- no alignment of 4.
def oddTable (pre : List AArch64Asm.Item) : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [Item.label "f"] ++ ltCode ++
      [Item.label ".Lc", nopI, Item.label ".Lend_f"] },
      { name := .rodata, items := pre ++ [Item.label ".LT", Item.kraken (.word 4 (pcRelWord ".Lc" 0))] }],
    symbols := [fnSym "f"] }
#guard errsT { jumpTables := [decl ".LT" [".Lc"] r] } (oddTable [.align 2 .explicit]) == []
#guard count "not word-aligned" (errsT { jumpTables := [decl ".LT" [".Lc"] r] }
  (oddTable [.align 2 .explicit, .zero 1])) == 1
#guard count "not word-aligned" (errsT { jumpTables := [decl ".LT" [".Lc"] r] } (oddTable [])) == 1
-- A table in a writable section is refused (Codex, 21.9 round 2): the dispatch reads the entries
-- `check` verified, which the program could rewrite there.
def dataTable : AArch64Asm.Program :=
  { oddTable [.align 2 .explicit] with
    sections := (oddTable [.align 2 .explicit]).sections.map fun s =>
      if s.name == .rodata then { s with name := .data } else s }
#guard count "neither executable nor writable" (errsT { jumpTables := [decl ".LT" [".Lc"] r] }
  dataTable) == 1
-- Something that is not the declared bounds check before the dispatch is not taken for one: an
-- unrelated far `b.eq`, or a `b.hs` after a comparison of another register, before `Jump.code`
-- declared without a default, is accepted (and relaxed).
def unrelated (c : List Directive) : AArch64Asm.Program :=
  let b := table .off ".LT" [".Lc"] r
  { sections := [{ name := .text, items := [Item.label "f"] ++ its c ++ ltCode ++
      [Item.label ".Lc", nopI, .zero (2 ^ 20), Item.label ".Ld", nopI, Item.label ".Lend_f"] }] ++
      b.dataSections, symbols := [fnSym "f"] }
#guard errsT { jumpTables := [decl ".LT" [".Lc"] r] } (unrelated [Emit.ins (.B_cond .EQ (.label ".Ld"))]) == []
#guard errsT { jumpTables := [decl ".LT" [".Lc"] r] } (unrelated [cmpImm .X5 1, bhs ".Ld"]) == []
#guard count "follows a bounds check" (errsT { jumpTables := [decl ".LT" [".Lc"] r] }
  (unrelated [cmpImm .X3 1, bhs ".Ld"])) == 1
-- The base label ending one `.rodata` entry, its slots at the start of the next (`as`
-- concatenates them): accepted.
def splitBase : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [Item.label "f"] ++ ltCode ++
      [Item.label ".Lc", nopI, Item.label ".Lend_f"] },
      { name := .rodata, items := [.align 2 .explicit, Item.label ".LT"] },
      { name := .text, items := [nopI] },
      { name := .rodata, items := [Item.kraken (.word 4 (pcRelWord ".Lc" 0))] }],
    symbols := [fnSym "f"] }
#guard errsT { jumpTables := [decl ".LT" [".Lc"] r] } splitBase == []
-- A case at a word boundary followed by `.p2align 2`, which emits no bytes, then a `nop`:
-- accepted (the computed size, not the item, decides).
def alignedCase : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [Item.label "f"] ++ ltCode ++
      [Item.label ".Lc", .align 2 .explicit, nopI, Item.label ".Lend_f"] },
      { name := .rodata, items := [.align 2 .explicit, Item.label ".LT", Item.kraken (.word 4 (pcRelWord ".Lc" 0))] }],
    symbols := [fnSym "f"] }
#guard errsT { jumpTables := [decl ".LT" [".Lc"] r] } alignedCase == []
-- So with a `.p2align 2` that emits no bytes between the base and its first slot.
#guard errsT (ltDecl [".Lc", ".Lc2"]) (tableProg [.align 2 .explicit] [pcRelWord ".Lc" 0, pcRelWord ".Lc2" 4]) == []
-- A case at the end of one `.text` entry, `bti j` at the start of the next: the landing-pad
-- check follows the assembled section as `check` does.
def padAcross : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [Item.label "f"] ++ ltCode ++ [Item.label ".Lc"] },
      { name := .rodata, items := [.align 2 .explicit, Item.label ".LT", Item.kraken (.word 4 (pcRelWord ".Lc" 0))] },
      { name := .text,
        items := [Item.kraken (Emit.ins (.BTI (some .J))), nopI, Item.label ".Lend_f"] }],
    symbols := [fnSym "f"] }
#guard errsT { jumpTables := [decl ".LT" [".Lc"] r] } padAcross == []
#guard padAcross.checkLandingPads [".Lc"] == []
#guard (alignedCase.checkLandingPads [".Lc"]).length == 1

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
-- `bti c` and a bare `bti` are not landing pads for `br`; `bti jc` is.
def padProg (d : Directive) : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [Item.label ".La", Item.kraken d,
      Item.kraken (Emit.ins (.RET (.low (.reg .X30) .W64)))] }], symbols := [] }
#guard (padProg (Emit.ins (.BTI (some .J)))).checkLandingPads [".La"] == []
#guard (padProg (Emit.ins (.BTI (some .JC)))).checkLandingPads [".La"] == []
#guard ((padProg (Emit.ins (.BTI (some .C)))).checkLandingPads [".La"]).length == 1
#guard ((padProg (Emit.ins (.BTI none))).checkLandingPads [".La"]).length == 1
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
/-- The part, or a part `Frame.function` refuses. -/
def part! (p : Except String Frame.FnPart) : Frame.FnPart := p.toOption.getD (.dispatch { prog := [] } [])
#guard !refused { leaf := true } [part! (tablePart .on jt [".La"] r), .code { prog := [.label ".La", nop] }]
-- A target that is not a `.L` label, one the body does not define, no targets.
#guard refused {} [brPart ["a"], .code { prog := [.label "a", nop] }]
#guard refused {} [brPart [".Lout"], .code { prog := [.label ".La", nop] }]
#guard refused {} [brPart [], .code { prog := [.label ".La", nop] }]
-- The dispatch's other directives are checked as a code part's: no `ret`, no data, no write to
-- a register the row keeps, no direct branch out of the body.
#guard refused {} [.dispatch { prog := [Emit.ins (.RET (xr .X30))] } [".La"], .code { prog := [.label ".La"] }]
#guard refused {} [.dispatch { prog := [.word 4 (.int64 0)] } [".La"], .code { prog := [.label ".La"] }]
#guard refused {} [part! (tablePart .off jt [".La"] ⟨.X3, .X19, by decide⟩), .code { prog := [.label ".La", nop] }]
#guard refused {} [part! (tableCheckedPart .off jt ".Lout" [".La"] r), .code { prog := [.label ".La", nop] }]
-- A `br` in a plain code part stays refused.
#guard refused {} [.code { prog := [Emit.ins (.BR (xr .X9)), .label ".La", nop] }]
-- The declared targets.
#guard Frame.FnPart.brTargets [.code { prog := [] }, brPart [".La"], .earlyReturn, brPart [".Lb"]] ==
  [".La", ".Lb"]
-- Each `br` is matched to its own part's targets by its own index (review P2): two adjacent
-- dispatches, the first ending in a label (which has the second `br`'s address), give the first
-- `br` (index 0) `.La` and the second (index 2) `.Lb` only.
#guard Frame.dispatchBrs default
    [.dispatch { prog := [Emit.ins (.BR (xr .X9)), .label ".Lmid"] } [".La"], brPart [".Lb"]] ==
  [(0, [".La"]), (2, [".Lb"])]
#guard Frame.dispatchBrs default [.code { prog := [nop] }, brPart [".La"], .earlyReturn, brPart [".Lb"]] ==
  [(1, [".La"]), (2 + (Frame.epilogue default (last := false)).prog.length, [".Lb"])]

/-! ## Runs in Kraken's executable semantics -/

/-- The dispatch `pre`, then a `nop` at each target label (the cases, then `dflt`), then the
table's label (its bytes are put in memory by `init`). -/
def unit (pre : Code) (cases : List Kraken.Label) (dflt : Kraken.Label) : Code :=
  pre ++ ((cases ++ [dflt]).eraseDups.flatMap fun l => [.label l, nop]) ++ [.label jt]

def xregs : List XReg := [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12,
  .X13, .X14, .X15, .X16, .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28,
  .X29, .X30]

def addrOf (e : Executable) (l : Kraken.Label) : Int64 := (e.labels.label? l).getD 0

/-- A marked exclusive monitor, which a dispatch must keep (it declares no `excl`). -/
def marked : Monitor :=
  .exclusiveAccess { addr := 0x9000, bytes := 8, pair := false, tagChecked := false }

/-- The initial state: junk in every register, `idx` holding `i`, NZCV `1010`, the monitor
`marked`, and the table's image at `jt` (entry `k` the 4 bytes of `case_k - jt`). -/
def init (e : Executable) (cases : List Kraken.Label) (idx : XReg) (i : UInt64) : MachineData :=
  let regs : Reg64s := xregs.zipIdx.foldl (init := { SP := 0x7ff0 })
    fun rs (x, k) => rs.setXReg x (BitVec.ofNat 64 (0xdead0000 + k))
  let t := addrOf e jt
  let m : DataMem := cases.zipIdx.foldl (init := {}) fun m (c, k) =>
    (Int.toBytes 4 (addrOf e c - t).toInt).zipIdx.foldl (init := m) fun m (b, j) =>
      m.insert (t + Int64.ofNat (4 * k + j)).toBitVec b
  { regs := regs.setXReg idx i.toBitVec,
    status := { n := true, z := false, c := true, v := false }, excl := marked, dmem := m }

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
      !cl.sp && A64AgreeParts.agrees cl s st.data

def caseList (n : Nat) : List Kraken.Label := (List.range n).map fun k => s!".Lk{k % 5}"

def regPairs : List Regs := [r, ⟨.X0, .X1, by decide⟩, ⟨.X16, .X17, by decide⟩, ⟨.X30, .X0, by decide⟩]

-- The unchecked dispatch, every in-bounds index.
#guard regPairs.all fun r => [1, 2, 7].all fun n =>
  (List.range n).all fun i => runOk (table .off jt (caseList n) r).prog (caseList n) ".Ld" r.idx
    (table .off jt (caseList n) r).clobbers i.toUInt64
-- A dispatch that opens the monitor (a `clrex` first) without declaring `excl` is reported
-- (Codex's round 4), next to its clean twin; declaring `excl` admits it.
#guard regPairs.all fun r =>
  let a := table .off jt (caseList 3) r
  let opened := Emit.ins (w := .W64) .CLREX :: a.prog
  runOk a.prog (caseList 3) ".Ld" r.idx a.clobbers 1 &&
    !runOk opened (caseList 3) ".Ld" r.idx a.clobbers 1 &&
    runOk opened (caseList 3) ".Ld" r.idx { a.clobbers with excl := true } 1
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

/-! ### BTI (milestone 21, step 21.9)

The BTI check (`Bti.btiIssues`, which decides `Bti.BtiSpec`) on the switches' functions emitted
by `Frame.functionWith` with `bti` (`Frame.btiIssues_functionWith` proves it passes for every
such program; these guards exercise the decision procedure and its refusals). -/

/-- The small switches (the 4096-case one is checked once, at the end). -/
def bsws : List Switch := sws.take 3

/-- Their target. -/
def btgt : AArch64Asm.Target := { jumpTables := switchDecls bsws }

/-- The switches' program, each function emitted by `Frame.functionWith` with `opts`, the cases
padded (`pads`) with `bti j`, and the frame signing with `pac`. -/
def btiProgram (opts : Frame.FnOptions) (pads : Bool := true)
    (pac : Option Frame.PacRet := none) (extra : List AArch64Asm.Item := [])
    (sws : List Switch := bsws) (rodata : List AArch64Asm.Item := []) :
    Except String AArch64Asm.Program := do
  let fns ← sws.zipIdx.mapM fun (sw, k) => do
    let items ← Frame.functionWith { leaf := true, pacRet := pac } (fnName k)
      (← sw.parts .on k pads) opts
    return items ++ [Item.label s!".Lend_{fnName k}"]
  return { sections := [{ name := .text, items := fns.flatten ++ extra }] ++
             sws.zipIdx.flatMap (fun (sw, k) => (sw.block .on k).dataSections) ++
             (if rodata.isEmpty then [] else [{ name := .rodata, items := rodata }])
           symbols := sws.zipIdx.map fun (_, k) => fnSym (fnName k) }

/-- The BTI issues of `p` under `t`, or why it was not built. -/
def btiErrs (t : AArch64Asm.Target) (p : Except String AArch64Asm.Program) : List String :=
  match p with
  | .ok p => (AArch64Asm.Bti.btiIssues t p).map (·.2)
  | .error e => ["not built: " ++ e]

-- Generated programs pass: `bti c` entries, or `paciasp` with signing (either return form).
#guard btiErrs btgt (btiProgram { bti := true }) == []
#guard btiErrs btgt (btiProgram { bti := true } (pac := some .adjacent)) == []
#guard btiErrs btgt (btiProgram { bti := true } (pac := some .combined)) == []
#guard btiErrs (tgt .nonPic) (btiProgram { bti := true } (sws := sws)) == []
-- The default options add no pad: each function's entry is refused.
#guard count "escaping code label" (btiErrs btgt (btiProgram {})) == bsws.length
-- With signing the entry is `paciasp` already, so the default options pass too.
#guard btiErrs btgt (btiProgram {} (pac := some .adjacent)) == []
-- Cases without `bti j` are refused.
#guard count "does not land on bti j" (btiErrs btgt (btiProgram { bti := true }
  (pads := false))) > 0
-- The same dispatches declared unchecked (`Jump.decl`) get no exemption: every `br` is refused,
-- the `br x16` of the second switch too (Codex, round 2), as a table dispatch without its bounds
-- check.
#guard count "a br through" (btiErrs
  { jumpTables := (switchDecls bsws).map ({ · with dflt := none }) }
  (btiProgram { bti := true })) == 2
#guard count "without its bounds check" (btiErrs
  { jumpTables := (switchDecls bsws).map ({ · with dflt := none }) }
  (btiProgram { bti := true })) == 1
-- A computed `br x0` is refused, `br x16` and `br x17` are not; data in code is refused; an
-- address with a nonzero addend into code is refused.
#guard count "a br through" (btiErrs btgt (btiProgram { bti := true }
  (extra := [Item.kraken (Emit.ins (.BR (.low (.reg .X0) .W64)))]))) == 1
#guard btiErrs btgt (btiProgram { bti := true }
  (extra := [Item.kraken (Emit.ins (.BR (.low (.reg .X16) .W64))),
    Item.kraken (Emit.ins (.BR (.low (.reg .X17) .W64)))])) == []
#guard count "data in a code section" (btiErrs btgt (btiProgram { bti := true }
  (extra := [Item.kraken (.word 4 (.int64 0))]))) == 1
#guard count "nonzero addend" (btiErrs btgt (btiProgram { bti := true }
  (extra := [Item.kraken (Emit.adrp .X0 (.add (.label (fnName 0)) (.int64 4)))]))) == 1
-- The table-word exemption is positional (Codex, round 1): a copy of the first switch's slot 1,
-- the same spelling, appended unused to `.rodata` is no verified slot. Its case escapes, with a
-- nonzero addend, and lands on `bti j`, not an entry pad.
def slot1Copy : List AArch64Asm.Item :=
  (((bsws.take 1).flatMap fun sw => (sw.block .on 0).dataSections.flatMap (·.items)).filter fun
    | .kraken (.word ..) => true
    | _ => false).drop 1 |>.take 1
#guard slot1Copy.length == 1
-- An unchecked table dispatch through `br x16` is recognized as `check` recognizes it
-- (`Interface.dispatchSites`), so a comment inside it changes nothing (Codex, round 3): `check`
-- accepts both forms, and the BTI check refuses both.
def r16 : Regs := ⟨.X3, .X16, by decide⟩
def x16Prog (inside : List AArch64Asm.Item) : AArch64Asm.Program :=
  let c := its (Jump.code ".LT" r16)
  { sections := [{ name := .text, items := [Item.label "f"] ++ c.take 2 ++ inside ++ c.drop 2 ++
      [Item.label ".Lc", Item.kraken (.instr AArch64Asm.Bti.btiC), nopI, Item.label ".Lend_f"] },
      { name := .rodata, items := [.align 2 .explicit, Item.label ".LT",
        Item.kraken (.word 4 (pcRelWord ".Lc" 0))] }],
    symbols := [fnSym "f"] }
def x16Tgt : AArch64Asm.Target := { jumpTables := [decl ".LT" [".Lc"] r16] }
#guard errsT x16Tgt (x16Prog []) == [] && errsT x16Tgt (x16Prog [.comment "inside"]) == []
#guard count "without its bounds check" (btiErrs x16Tgt (.ok (x16Prog []))) == 1
#guard count "without its bounds check" (btiErrs x16Tgt (.ok (x16Prog [.comment "inside"]))) == 1
-- A declared indirect branch target escapes (Codex, round 2): it needs an entry pad.
#guard count "escaping code label" (btiErrs { btgt with branchTargets := [".Ltarget"] }
  (btiProgram { bti := true } (extra := [Item.label ".Ltarget", nopI]))) == 1
#guard btiErrs { btgt with branchTargets := [".Ltarget"] }
  (btiProgram { bti := true }
    (extra := [Item.label ".Ltarget", Item.kraken (.instr AArch64Asm.Bti.btiC)])) == []
#guard count "nonzero addend" (btiErrs btgt (btiProgram { bti := true }
  (rodata := slot1Copy))) == 1
#guard count "escaping code label" (btiErrs btgt (btiProgram { bti := true }
  (rodata := slot1Copy))) == 1

end A64JumpTests
