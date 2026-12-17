/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import JumpSample
import VerifiedAsm.Program.Check
import X86Asm.Link.Relocs
import X86Asm.Select.Spec

/-!
# Unit tests of `Jump.table` and `Const.loadFloat`

`#guard`s on the emitted text, the checkers (`Program.check`, `Program.checkCodeModel`,
`Program.checkLink`) and the constant pool's deduplication. They run at build time
(`lake build JumpTests`). The harness (`tests/jump-harness.sh`) assembles, links and runs
random programs.
-/

open X86Asm VerifiedAsm X86Asm.Jump X86Asm.Const JumpSample

namespace JumpTests

def printCode (c : List Item) : List String := c.filterMap fun
  | .instr i => some (x86_64.printInstr i)
  | _ => none

def r : Regs := ⟨.rdx, .r9, by decide, by decide, by decide⟩
def jt := ".LJT"
def cs := [".La", ".Lb", ".La"]

/-! ## Emitted text -/

#guard printCode (table .abs .off jt cs r).items == ["jmp *.LJT(,%rdx,8)"]
#guard printCode (table .abs .notrack jt cs r).items == ["notrack jmp *.LJT(,%rdx,8)"]
#guard printCode (table .rel .notrack jt cs r).items ==
  ["lea .LJT(%rip), %r9", "movslq (%r9,%rdx,4), %rdx", "lea (%r9,%rdx,1), %rdx", "notrack jmp *%rdx"]
#guard printCode (table .rel .endbr jt cs r).items ==
  ["lea .LJT(%rip), %r9", "movslq (%r9,%rdx,4), %rdx", "lea (%r9,%rdx,1), %rdx", "jmp *%rdx"]
#guard printCode (tableChecked .abs .off jt ".Ld" cs r).items ==
  ["cmpq $3, %rdx", "jae .Ld", "jmp *.LJT(,%rdx,8)"]
#guard printCode (caseEntry .endbr) == ["endbr64"] && (caseEntry .notrack).isEmpty &&
  (caseEntry .off).isEmpty
#guard (Regs.mk? .rsp .rax).isNone && (Regs.mk? .rax .rax).isNone &&
  (Regs.mk? .rax .rsp).isNone && (Regs.mk? .r11 .rax).isSome

-- The tables: 8-byte absolute words, or 4-byte words relative to the table's start (`.LJT + 4k`
-- is the entry's own address).
def dataLines (a : Linked (Mem 64 → Prop)) : List String :=
  (a.dataSections.map fun s => s.items.flatMap (Print.item s.name)).flatten
#guard dataLines (table .abs .off jt cs r) ==
  ["\t.p2align 3,0", ".LJT:", "\t.quad .La", "\t.quad .Lb", "\t.quad .La"]
#guard dataLines (table .rel .off jt cs r) ==
  ["\t.p2align 2,0", ".LJT:", "\t.long .La+0-.", "\t.long .Lb+4-.", "\t.long .La+8-."]
#guard (table .rel .off jt cs r).dataSections.map (·.name) == [.rodata]
#guard (table .abs .off jt cs r).clobbers == {} &&
  (table .rel .off jt cs r).clobbers == { gprs := [.rdx, .r9] }

def ld (c : FloatConst) (l : String) (x : Nat) : List String :=
  printCode (loadFloatAt l c (xmms.getD x ⟨.mm0, rfl⟩)).items
#guard ld (.f32 0) ".LCP0" 0 == ["movss .LCP0(%rip), %xmm0"]
#guard ld (.f64 0) ".LCP3" 15 == ["movsd .LCP3(%rip), %xmm15"]
#guard (FloatConst.f32 0x3f800000).bytes == [0, 0, 0x80, 0x3f]
#guard (FloatConst.f64 0x8000000000000000).bytes == [0, 0, 0, 0, 0, 0, 0, 0x80]

/-! ## The checkers -/

def sw : Switch := { idx := .rdx, tmp := .r9, cases := [some 1, none, some (-3), some 7], dflt := 9 }
def sws : List Switch := [sw, { sw with idx := .rax, tmp := .r11 }]
def cms : List CodeModel := [.nonPic, .pie, .pic]

-- The relative form is accepted under every code model, with every CET mode.
#guard [Cet.off, .notrack, .endbr].all fun cet => let p := switchProgram .rel cet sws
  p.check.isEmpty && cms.all fun cm => p.codeModelOk cm && p.checkLink cm == []
-- The absolute form only under `nonPic`: under `pie` and `pic` the `jmp`'s 32-bit absolute
-- displacement and the table's absolute words are rejected.
#guard let p := switchProgram .abs .notrack sws
  p.check.isEmpty && p.codeModelOk .nonPic && p.checkLink .nonPic == []
#guard [CodeModel.pie, .pic].all fun cm =>
  ((switchProgram .abs .off [sw]).checkCodeModel cm).map (·.kind) ==
    [".LJT0", ".Lc0_0", ".Ld0", ".Lc0_2", ".Lc0_3"].map .absoluteInPic
#guard Form.ofCodeModel .nonPic == .abs && Form.ofCodeModel .pie == .rel &&
  Form.ofCodeModel .pic == .rel

-- CET landing pads: under `Cet.endbr` every case label must start with `endbr64`.
-- `Program.check` and `Program.checkLink` do not see it; `Program.checkLandingPads` does.
#guard [Form.abs, .rel].all fun form =>
  (switchProgram form .endbr sws).checkLandingPads (switchPads form .endbr sws) == [] &&
    !(switchPads form .endbr sws).isEmpty
#guard (switchPads .rel .notrack sws).isEmpty && (switchPads .abs .off sws).isEmpty
-- Without the pads: accepted by the other checkers, rejected by the landing-pad check, once
-- per distinct case label.
#guard [Form.abs, .rel].all fun form =>
  let p := switchProgram form .endbr sws (pads := false)
  let pads := switchPads form .endbr sws
  p.check.isEmpty && p.checkLink .nonPic == [] &&
    (p.checkLandingPads pads).map (·.kind) == pads.eraseDups.map .missingLandingPad

def padProg (its : List Item) (sec : SectionName := .text) : X86Asm.Program :=
  { sections := [⟨sec, its⟩], symbols := [] }
-- Labels, `.loc` and `.p2align 0` may come between; other alignment, another instruction, a
-- data section or no definition may not.
-- With both `X86Asm` and `VerifiedAsm` open, `Program.checkLandingPads`, `Program.padIndex` and
-- `Program.isLandingPad` name the x86-64 functions (the core's are `…With`), and they unfold
-- over the x86-64 `Program.padIndex`.
example (p : X86Asm.Program) : p.checkLandingPads [] = [] := by simp [Program.checkLandingPads]
example (p : X86Asm.Program) : Program.padIndex p = p.padIndex := rfl
example (p : X86Asm.Program) (l : Kraken.Label) (h : p.padIndex[l]? = some (0, 0, true)) :
    p.isLandingPad l = true := by
  simp only [X86Asm.Program.isLandingPad, h]
example (p : X86Asm.Program) (l : Kraken.Label) (h : p.padIndex[l]? = some (0, 0, true)) :
    Program.isLandingPad p l = true := by
  simp only [Program.isLandingPad, h]
example (p : X86Asm.Program) (l : Kraken.Label) (h : p.padIndex[l]? = none) :
    p.checkLandingPads [l] = [⟨.section 0, .missingLandingPad l⟩] := by
  simp [Program.checkLandingPads, h, dedupLabels]

#guard (padProg [Item.label ".La", Item.label ".Lb", Item.loc 1 1 0, Item.align 0 .explicit, endbr,
  ret]).checkLandingPads [".La", ".Lb"] == []
#guard ((padProg [Item.label ".La", Item.align 4 .explicit, endbr]).checkLandingPads [".La"]).map (·.pos) ==
  [.item 0 0]
#guard ((padProg [Item.label ".La", ret, endbr]).checkLandingPads [".La"]).length == 1
#guard ((padProg [Item.label ".La", endbr] .data).checkLandingPads [".La"]).length == 1
#guard ((padProg [Item.label ".La"]).checkLandingPads [".La"]).length == 1
-- An executable section that is not allocated is (normally) in no load segment: by the
-- checker's conservative input-flag policy its labels are not landing pads, although `Program.check` and `checkLink` accept it.
#guard let p := padProg [Item.label ".La", endbr, ret] (.custom ".lxcode" { exec := true, alloc := false })
  p.check.isEmpty && p.checkLink .nonPic == [] &&
    p.checkLandingPads [".La"] == [⟨.item 0 0, .missingLandingPad ".La"⟩]
#guard (padProg [Item.label ".La", endbr, ret] (.custom ".lxcode" { exec := true })).checkLandingPads
  [".La"] == []
#guard (padProg [endbr]).checkLandingPads [".Lx"] == [⟨.section 0, .missingLandingPad ".Lx"⟩]
-- `lock endbr64` is not a landing pad (GNU `as` rejects it), even though `Program.check` and
-- `checkLink` accept it.
#guard let p := padProg [Item.label ".La", .kraken (.instr (.regular .W64 .W64 .endbr64 true)),
    ret]
  p.check.isEmpty && p.checkLink .nonPic == [] &&
    p.checkLandingPads [".La"] == [⟨.item 0 0, .missingLandingPad ".La"⟩]
-- The first definition of a label counts; repeated pads are reported once, in order.
#guard (padProg [Item.label ".La", ret, Item.label ".La", endbr]).checkLandingPads
  [".Lb", ".La", ".Lb", ".La"] ==
  [⟨.section 0, .missingLandingPad ".Lb"⟩, ⟨.item 0 0, .missingLandingPad ".La"⟩]
-- Linear: 20000 landing pads (a dense switch) are checked at elaboration time without delay.
#guard let n := 20000
  let its := (List.range n).flatMap fun k => [Item.label s!".Lc{k}", endbr, ret]
  let pads := (List.range n).map (s!".Lc{·}")
  (padProg its).checkLandingPads (pads ++ pads.reverse) == [] &&
    ((padProg its).checkLandingPads (pads.map (· ++ "x"))).length == n

def lds : List Load :=
  special.zipIdx.map (fun ((c, e), i) => ⟨c, e, i⟩) ++ [⟨.f32 0x80000000, "-0.0f", 3⟩]
-- The pool sections are mergeable, and pass every checker.
#guard let p := poolProgram false lds
  p.check.isEmpty && cms.all fun cm => p.codeModelOk cm && p.checkLink cm == []
#guard (poolOf lds).sections.map (·.name) == [FloatConst.rodataCst4, .rodataCst8]
#guard (poolOf (lds.filter (·.c.size == 8))).sections.map (·.name) == [.rodataCst8]
#guard (Pool.sections {}).isEmpty

/-! ## Deduplication -/

#guard let (l1, p) := Pool.intern {} (.f64 5)
  let (l2, p) := p.intern (.f32 5)
  let (l3, p) := p.intern (.f64 5)
  l1 == ".LCP0" && l2 == ".LCP1" && l3 == l1 && p.consts.length == 2
-- `-0.0` and `+0.0` are different constants; so are a `float` and a `double` of equal bits.
#guard (Pool.internAll {} [.f32 0, .f32 0x80000000, .f64 0, .f32 0]).1 ==
  [".LCP0", ".LCP1", ".LCP2", ".LCP0"]
-- The special values, plus `-0.0f` again: one entry each except +0.0 (`xorps`, no entry), each
-- label followed by its bytes (`Pool.labelOf?_mem_sections` proves it in general).
#guard (poolOf lds).consts.length == (special.filter (!Const.isPosZero ·.1)).length
#guard (poolOf lds).consts.all (!Const.isPosZero ·)
-- +0.0 is `xorps` and leaves the pool alone; -0.0 is a pool load.
#guard let (f, p) := loadFloat {} (.f64 0) ⟨.mm3, rfl⟩
  f.prog == zeroProg .mm3 && f.externs.isEmpty && p.consts.isEmpty
#guard let (f, p) := loadFloat {} (.f32 0x80000000) ⟨.mm3, rfl⟩
  f.externs.length == 1 && p.consts.length == 1
#guard let p := poolOf lds
  p.consts.all fun c => match p.labelOf? c with
    | some l => ((p.sectionItems c.size).zip ((p.sectionItems c.size).drop 1)).any fun (a, b) =>
      let pr := Print.item (A := x86_64) .rodata
      pr a == pr (Item.label l) && pr b == pr (Item.kraken c.dir)
    | none => false

/-! ## Composition with a closed fragment

A conditional `%xmm` move (`Select.xmm`, a closed `Verified` fragment with a local label) and
then a constant load, as one linked fragment: the select is resolver-free (`rfl` per
directive), and the whole fragment's precondition states the load's encodability, at the load's
address in the whole (directive 3), which the select's postcondition cannot give. -/

open Kraken (WellFormedLayout) in
theorem xmmProg_resolverFree (cc : CondCode) (dst src : RegMm) (skip : Kraken.Label) :
    ResolverFree machine (Select.xmmProg cc dst src skip) := by
  intro d hd L R₁ R₂
  simp only [Select.xmmProg, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> rfl

open Kraken (WellFormedLayout) in
def selectThenLoad (cc : CondCode) (dst src : Feasibility.ConstPool.LegacyXmm)
    (skip l : Kraken.Label) (c : FloatConst) (x : Feasibility.ConstPool.LegacyXmm) : Linked (Mem 64 → Prop) :=
  Verified.thenLinked ((Select.xmm cc dst src skip).comap fun _ => ())
    (xmmProg_resolverFree cc dst.1 src.1 skip) (loadFloatAt l c x)
    (fun lv A R s => RipFits (A l) (addrIn _ lv 4) ∧ s.dmem =⋆ DataImage A [c.dir] (A l) ⋆ R)
    (fun _ _ _ _ _ => trivial)
    (fun lv A R s s' ⟨hfit, hm⟩ ⟨_, hmem⟩ _ => ⟨by
      show RipFits (A l) (addrIn (loadFloatAt l c x).prog (layoutRight lv) 1)
      rw [Linked.addrIn_right _ _ lv 1 (Nat.le_refl _)]; exact hfit, by rw [hmem]; exact hm⟩)

#guard printCode (selectThenLoad .z ⟨.mm1, rfl⟩ ⟨.mm2, rfl⟩ ".Lskip" ".LCP0" (.f64 0)
    ⟨.mm3, rfl⟩).items ==
  ["jne .Lskip", "movaps %xmm2, %xmm1", "movsd .LCP0(%rip), %xmm3"]

/-! ## Encodability at the signed 32-bit limits

The fit conditions are not used by the proofs, so these pin them down on concrete layouts:
each reference is measured from the end of its instruction, and is accepted exactly up to
`2 ^ 31 - 1` bytes forward and `2 ^ 31` back. Every instruction is 7 or 8 bytes, from
`0x10000`, so a condition measured from the start of the instruction (or dropped) would
accept `end + 2 ^ 31 - 1 + 1` or reject `end + 2 ^ 31 - 1`. -/

section Fits

open Kraken (WellFormedLayout)
set_option warn.classDefReducibility false

/-- The pool load at `0x10000`, 8 bytes: it ends at `0x10008`. -/
def poolP : _root_.Program := (loadFloatAt "l" (.f64 1) ⟨.mm0, rfl⟩).prog
def poolLay : WellFormedLayout poolP where
  start := 0x10000
  instrSize _ := 8
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

def poolPre (t : Int64) (R : Mem 64 → Prop) (s : MachineData) : Prop :=
  (loadFloatAt "l" (.f64 1) ⟨.mm0, rfl⟩).pre poolLay (fun _ => t) R s

example : addrIn poolP poolLay 1 = 0x10008 := by decide
example (R s) : poolPre (0x10008 + (2 ^ 31 - 1)) R s ↔
    s.dmem =⋆ DataImage (fun _ => 0x10008 + (2 ^ 31 - 1)) [(FloatConst.f64 1).dir]
      (0x10008 + (2 ^ 31 - 1)) ⋆ R :=
  ⟨fun h => h.2, fun h => ⟨by unfold RipFits Fits32; decide, h⟩⟩
example (R s) : poolPre (0x10008 - 2 ^ 31) R s ↔
    s.dmem =⋆ DataImage (fun _ => 0x10008 - 2 ^ 31) [(FloatConst.f64 1).dir]
      (0x10008 - 2 ^ 31) ⋆ R :=
  ⟨fun h => h.2, fun h => ⟨by unfold RipFits Fits32; decide, h⟩⟩
example (R s) : ¬ poolPre (0x10008 + 2 ^ 31) R s :=
  fun h => absurd h.1 (by unfold RipFits Fits32; decide)
example (R s) : ¬ poolPre (0x10008 - 2 ^ 31 - 1) R s :=
  fun h => absurd h.1 (by unfold RipFits Fits32; decide)

/-- The dispatch registers of these tests. -/
def fitRegs : Regs := { idx := .rax, tmp := .rcx }

/-- The relative dispatch at `0x10000`, 7 bytes per instruction: the `lea` (directive 0) ends
at `0x10007`. -/
def relP : _root_.Program := (table .rel .off "jt" [".La"] fitRegs).prog
def relLay : WellFormedLayout relP where
  start := 0x10000
  instrSize _ := 7
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

def relFits (t : Int64) : Prop := CodeFits .rel "jt" (fun _ => t) (addrIn relP relLay)

example : addrIn relP relLay 1 = 0x10007 := by decide
example : relFits (0x10007 + (2 ^ 31 - 1)) := by unfold relFits CodeFits RipFits Fits32; decide
example : relFits (0x10007 - 2 ^ 31) := by unfold relFits CodeFits RipFits Fits32; decide
example : ¬ relFits (0x10007 + 2 ^ 31) := by unfold relFits CodeFits RipFits Fits32; decide
example : ¬ relFits (0x10007 - 2 ^ 31 - 1) := by unfold relFits CodeFits RipFits Fits32; decide
-- It is the table's precondition.
example (A R s) : (table .rel .off "jt" [".La"] fitRegs).pre relLay A R s ↔
    Pre .rel "jt" [".La"] fitRegs A R s ∧ CodeFits .rel "jt" A (addrIn relP relLay) := Iff.rfl
-- The absolute form's `jmp *.LJT(,%idx,8)`: the table's address itself, sign-extended, as the
-- table's precondition.
def absP : _root_.Program := (table .abs .off "jt" [".La"] fitRegs).prog
def absLay : WellFormedLayout absP where
  start := 0x10000
  instrSize _ := 7
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

def absPre (t : Int64) (R : Mem 64 → Prop) (s : MachineData) : Prop :=
  (table .abs .off "jt" [".La"] fitRegs).pre absLay (fun _ => t) R s

example (A R s) : (table .abs .off "jt" [".La"] fitRegs).pre absLay A R s ↔
    Pre .abs "jt" [".La"] fitRegs A R s ∧ AbsFits (A "jt") := Iff.rfl
example (R s) : absPre (2 ^ 31 - 1) R s ↔ Pre .abs "jt" [".La"] fitRegs (fun _ => 2 ^ 31 - 1) R s :=
  ⟨fun h => h.1, fun h => ⟨h, by unfold CodeFits AbsFits Fits32; decide⟩⟩
example (R s) : absPre (-2 ^ 31) R s ↔ Pre .abs "jt" [".La"] fitRegs (fun _ => -2 ^ 31) R s :=
  ⟨fun h => h.1, fun h => ⟨h, by unfold CodeFits AbsFits Fits32; decide⟩⟩
example (R s) : ¬ absPre (2 ^ 31) R s :=
  fun h => absurd h.2 (by unfold CodeFits AbsFits Fits32; decide)
example (R s) : ¬ absPre (-2 ^ 31 - 1) R s :=
  fun h => absurd h.2 (by unfold CodeFits AbsFits Fits32; decide)

/-- The bounds-checked relative dispatch at `0x10000`, 7 bytes per instruction: the `jae`
(directive 1) ends at `0x1000e` and the `lea` (directive 2) at `0x10015`. -/
def chkP : _root_.Program := (tableChecked .rel .off "jt" "dflt" [".La"] fitRegs).prog
def chkLay : WellFormedLayout chkP where
  start := 0x10000
  instrSize _ := 7
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

/-- The default label at `d`, the table at `0x20000`. -/
def chkA (d : Int64) : Kraken.Label → Int64 := fun l => if l = "dflt" then d else 0x20000

/-- The parts of the checked dispatch's precondition about the code's references. -/
def chkFits (d : Int64) : Prop :=
  RipFits (chkA d "dflt") (addrIn chkP chkLay 2) ∧
    CodeFits .rel "jt" (chkA d) (fun k => addrIn chkP chkLay (2 + k))

example : addrIn chkP chkLay 2 = 0x1000e ∧ addrIn chkP chkLay 3 = 0x10015 := by decide
example : chkFits (0x1000e + (2 ^ 31 - 1)) := by
  unfold chkFits chkA CodeFits RipFits Fits32; decide
example : chkFits (0x1000e - 2 ^ 31) := by unfold chkFits chkA CodeFits RipFits Fits32; decide
example : ¬ chkFits (0x1000e + 2 ^ 31) := by unfold chkFits chkA CodeFits RipFits Fits32; decide
example : ¬ chkFits (0x1000e - 2 ^ 31 - 1) := by
  unfold chkFits chkA CodeFits RipFits Fits32; decide
-- They are the precondition's.
example (A R s) : (tableChecked .rel .off "jt" "dflt" [".La"] fitRegs).pre chkLay A R s ↔
    [".La"].length < 2 ^ 31 ∧ RipFits (A "dflt") (addrIn chkP chkLay 2) ∧
      CodeFits .rel "jt" A (fun k => addrIn chkP chkLay (2 + k)) ∧
      EntriesFit .rel A "jt" [".La"] ∧
      s.dmem =⋆ DataImage A (entries .rel [".La"]) (A "jt") ⋆ R := Iff.rfl

end Fits

end JumpTests
