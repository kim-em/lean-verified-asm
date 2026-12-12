/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import JumpSample
import LeanX86Asm.Program.Check
import LeanX86Asm.Link.Relocs
import LeanX86Asm.Select.Spec

/-!
# Unit tests of `Jump.table` and `Const.loadFloat`

`#guard`s on the emitted text, the checkers (`Program.check`, `Program.checkCodeModel`,
`Program.checkLink`) and the constant pool's deduplication. They run at build time
(`lake build JumpTests`). The harness (`tests/jump-harness.sh`) assembles, links and runs
random programs.
-/

open LeanX86Asm LeanX86Asm.Jump LeanX86Asm.Const JumpSample

namespace JumpTests

def printCode (c : List (Item x86_64)) : List String := c.filterMap fun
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

def padProg (its : List (Item x86_64)) (sec : SectionName := .text) : Program x86_64 :=
  { sections := [⟨sec, its⟩], symbols := [] }
-- Labels, `.loc` and `.p2align 0` may come between; other alignment, another instruction, a
-- data section or no definition may not.
#guard (padProg [Item.label ".La", Item.label ".Lb", Item.loc 1 1 0, Item.align 0, endbr,
  ret]).checkLandingPads [".La", ".Lb"] == []
#guard ((padProg [Item.label ".La", Item.align 4, endbr]).checkLandingPads [".La"]).map (·.pos) ==
  [.item 0 0]
#guard ((padProg [Item.label ".La", ret, endbr]).checkLandingPads [".La"]).length == 1
#guard ((padProg [Item.label ".La", endbr] .data).checkLandingPads [".La"]).length == 1
#guard ((padProg [Item.label ".La"]).checkLandingPads [".La"]).length == 1
#guard (padProg [endbr]).checkLandingPads [".Lx"] == [⟨.section 0, .missingLandingPad ".Lx"⟩]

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
    ResolverFree (Select.xmmProg cc dst src skip) := by
  intro d hd L R₁ R₂
  simp only [Select.xmmProg, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> rfl

open Kraken (WellFormedLayout) in
def selectThenLoad (cc : CondCode) (dst src : Feasibility.ConstPool.LegacyXmm)
    (skip l : Kraken.Label) (c : FloatConst) (x : Feasibility.ConstPool.LegacyXmm) : Linked (Mem 64 → Prop) :=
  ((Select.xmm cc dst src skip).comap fun _ => ()).thenLinked
    (xmmProg_resolverFree cc dst.1 src.1 skip) (loadFloatAt l c x)
    (fun lv A R s => RipFits (A l) (addrIn _ lv 4) ∧ s.dmem =⋆ DataImage A [c.dir] (A l) ⋆ R)
    (fun _ _ _ _ _ => trivial)
    (fun lv A R s s' ⟨hfit, hm⟩ ⟨_, hmem⟩ _ => ⟨by
      show RipFits (A l) (addrIn (loadFloatAt l c x).prog (layoutRight lv) 1)
      rw [Linked.addrIn_right _ _ lv 1 (Nat.le_refl _)]; exact hfit, by rw [hmem]; exact hm⟩)

#guard printCode (selectThenLoad .z ⟨.mm1, rfl⟩ ⟨.mm2, rfl⟩ ".Lskip" ".LCP0" (.f64 0)
    ⟨.mm3, rfl⟩).items ==
  ["jne .Lskip", "movaps %xmm2, %xmm1", "movsd .LCP0(%rip), %xmm3"]

end JumpTests
