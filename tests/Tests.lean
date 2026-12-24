/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm
import Encoding.Unit
import CallTests
import A64AbiTsvTests
import A64CallTests
import A64VarargsTests
import BuiltinTests
import BlockTests
import HardeningTests
import BlockInvariantsTests
import A64BlockInvariantsTests
import A64StepTests
import A64CallAlignedTests
import ProgressingTests
import A64ProgressingTests
import A64FrameTraceTests
import A64FrameStateTests
import A64FunctionProgressingTests
import A64PacRecursionTests
import A64PacCheckTests
import A64AtomicStepTests
import A64Directed
import A64AtomicSpecTests
import A64AtomicBytesTests
import A64AtomicCheckedTests
import JsonTests
import A64JsonTests
import A64LinkTests
import A64TlsTests
import A64LibAtomicTests
import A64AtomicTests
import A64AtomicLoopTests
import A64AtomicRouteTests
import A64AtomicWideTests
import A64AtomicEffectsTests
import A64FrameTests
import A64DynamicTests
import A64DynRecursionTests
import A64DynPacRecursionTests
import A64ProtectorTests
import HardeningCliTests
import A64BlockTests
import A64BuiltinTests
import A64JumpTests
import PeepholeTests
import ElfTests
import InlineAsmTests
import A64ProgramTests
import A64EncodeTests
import A64DecodeTests
import ParityShape
import AtomicNames
import A64AtomicNames

/-!
# Test driver (`lake test`)

Unit tests of the pure library code. Harnesses that need external tools
(`as`, `gcc`, `objdump`) live in `tests/*.sh` and are run by CI separately.
-/

open X86Asm.Cli

structure Failure where
  name : String
  msg : String

abbrev TestM := StateT (Array Failure) IO

def check (name : String) (ok : Bool) (msg : String := "") : TestM Unit := do
  unless ok do modify (·.push { name, msg })

/-- `args` parse, after `--target=x86_64`, to options satisfying `p`. -/
def parses (args : List String) (p : Options → Bool) : Bool :=
  match parse ("--target=x86_64" :: args) with
  | .ok o => p o
  | .error _ => false

/-- `args` are refused, after `--target=x86_64`. -/
def rejects (args : List String) : Bool :=
  match parse ("--target=x86_64" :: args) with
  | .ok _ => false
  | .error _ => true

/-- The core's parser over x86-64, with `aarch64` reserved (as `lean-verified-asm` runs it). -/
def coreParse (args : List String) : Except String VerifiedAsm.Cli.Parsed :=
  VerifiedAsm.Cli.parse [targetSpec] ["aarch64"] args

def coreError (args : List String) : Option String :=
  match coreParse args with
  | .ok _ => none
  | .error e => some e

def cliTests : TestM Unit := do
  check "minimal" <| parses ["in.json", "-o", "out.s"] fun o =>
    o.input == "in.json" && o.output == "out.s" && o.codeModel == .nonPic &&
    o.emit == .asm && !o.cet && !o.stackProtector && !o.peephole && o.features.isEmpty &&
    !o.assumeCopyRelocs && !o.assumeCanonicalPlt
  check "output first" <| parses ["-o", "out.s", "in.json"] fun o => o.input == "in.json"
  check "pic" <| parses ["in.json", "-o", "o", "--pic"] (·.codeModel == .pic)
  check "pie" <| parses ["--pie", "in.json", "-o", "o"] (·.codeModel == .pie)
  check "pic and pie" <| rejects ["in.json", "-o", "o", "--pic", "--pie"]
  check "pic twice" <| parses ["in.json", "-o", "o", "--pic", "--pic"] (·.codeModel == .pic)
  check "flags" <| parses ["in.json", "-o", "o", "--cet", "--stack-protector", "--peephole"]
    fun o => o.cet && o.stackProtector && o.peephole
  check "assume copy relocs" <| parses ["in.json", "-o", "o", "--assume-copy-relocs"]
    (·.assumeCopyRelocs)
  check "assume canonical plt" <| parses ["in.json", "-o", "o", "--assume-canonical-plt"]
    fun o => o.assumeCanonicalPlt && !o.assumeCopyRelocs && o.target.assumeCanonicalPlt
  check "emit obj" <| parses ["in.json", "-o", "o", "--emit=obj"] (·.emit == .obj)
  check "emit bad" <| rejects ["in.json", "-o", "o", "--emit=elf"]
  check "inline-asm options" <| match parseInline ["--clobbers", "cc,memory", "--output", "rax",
      "--features=popcnt", "nop", "--clobbers", "rbx", "--output", "xmm1"] with
    | .ok o => o.template == "nop" && o.clobbers == ["cc", "memory", "rbx"] &&
        o.outputs == ["rax", "xmm1"] && o.features == [.popcnt] && o.check
    | .error _ => false
  check "inline-asm empty clobbers still check" <| parseInline ["--clobbers", "", "nop"] matches
    .ok { clobbers := [], check := true, .. }
  check "inline-asm no check" <| parseInline ["nop"] matches .ok { check := false, .. }
  check "inline-asm implicit cc" <| parseInline ["--implicit-cc", "nop"] matches
    .ok { implicitCc := true, check := true, .. }
  check "inline-asm strict cc" <| parseInline ["--clobbers", "cc", "nop"] matches
    .ok { implicitCc := false, .. }
  check "inline-asm empty template" <| parseInline [""] matches .ok { template := "", .. }
  check "inline-asm no template" <| parseInline ["--clobbers", "cc"] matches .error _
  check "inline-asm two templates" <| parseInline ["nop", "nop"] matches .error _
  check "inline-asm bad option" <| parseInline ["--bogus", "nop"] matches .error _
  check "decls at use" <| parses ["in.json", "-o", "o", "--decls-at-use"]
    fun o => o.declsAtUse && o.emit == .asm
  check "decls at use off" <| parses ["in.json", "-o", "o"] (!·.declsAtUse)
  check "decls at use with obj" <| rejects ["in.json", "-o", "o", "--decls-at-use", "--emit=obj"]
  check "decls at use with obj, either order" <|
    rejects ["in.json", "-o", "o", "--emit=obj", "--decls-at-use"]
  check "features" <| parses ["in.json", "-o", "o", "--features=popcnt,ABM,bmi1", "--features=cx16",
      "--features=ADX,bmi2,FMA"]
    (·.features == [.popcnt, .lzcnt, .bmi1, .cx16, .adx, .bmi2, .fma])
  check "features dedup" <| parses ["in.json", "-o", "o", "--features=lzcnt,abm"]
    (·.features == [.lzcnt])
  check "feature unknown" <| rejects ["in.json", "-o", "o", "--features=avx"]
  check "no input" <| rejects ["-o", "o"]
  check "no output" <| rejects ["in.json"]
  check "dangling -o" <| rejects ["in.json", "-o"]
  check "two inputs" <| rejects ["a.json", "b.json", "-o", "o"]
  check "two outputs" <| rejects ["a.json", "-o", "o", "-o", "p"]
  check "unknown option" <| rejects ["a.json", "-o", "o", "--fast"]
  check "-o option" <| rejects ["a.json", "-o", "--cet"]
  check "-o empty" <| rejects ["a.json", "-o", ""]
  check "-o dash file" <| parses ["a.json", "-o", "./-x.s"] (·.output == "./-x.s")
  check "empty input" <| rejects ["", "-o", "o"]
  -- The target: required, once (or repeated with the same value), as the last word or anywhere.
  check "no target" <| (parse ["in.json", "-o", "o"]) matches .error _
  check "target anywhere" <| (parse ["in.json", "--target=x86_64", "-o", "o", "--cet"]) matches
    .ok { cet := true, .. }
  check "target twice" <| parses ["in.json", "-o", "o", "--target=x86_64"] (·.input == "in.json")
  check "two targets" <| rejects ["in.json", "-o", "o", "--target=aarch64"]
  check "target without value" <| (parse ["in.json", "-o", "o", "--target"]) matches .error _
  check "no target message" <| coreError ["in.json", "-o", "o"] ==
    some "no target: give --target=TARGET (targets: x86_64; not yet supported: aarch64)"
  check "unknown target" <| coreError ["in.json", "-o", "o", "--target=x86-64"] ==
    some "unknown target 'x86-64' (targets: x86_64; not yet supported: aarch64)"
  check "empty target" <| (coreError ["in.json", "-o", "o", "--target="]).isSome
  -- `aarch64` is reserved: the parse says so (exit 2) once the rest is well formed; x86-64's
  -- `--cet` is refused with it (exit 1), and its features are not checked.
  check "reserved" <| coreParse ["in.json", "-o", "o", "--target=aarch64"] matches
    .ok (.reserved "aarch64")
  check "reserved features" <| coreParse ["in.json", "-o", "o", "--target=aarch64",
    "--features=sve"] matches .ok (.reserved "aarch64")
  check "reserved cet" <| coreError ["in.json", "-o", "o", "--target=aarch64", "--cet"] ==
    some "--cet applies only to --target=x86_64, not --target=aarch64"
  check "reserved no output" <| (coreError ["in.json", "--target=aarch64"]).isSome
  check "x86 only without reserved" <| (parse ["in.json", "-o", "o", "--target=aarch64"]) matches
    .error _
  -- Core options: the canonical feature names, the target's own options.
  check "core options" <| match coreParse ["in.json", "-o", "o", "--target=x86_64", "--cet",
      "--features=ABM,popcnt,lzcnt", "--cet", "--pie"] with
    | .ok (.run o) => o.target == "x86_64" && o.features == ["lzcnt", "popcnt"] &&
        o.targetOptions == ["--cet"] && o.codeModel == .pie
    | _ => false
  check "core feature unknown" <| coreError ["in.json", "-o", "o", "--target=x86_64",
    "--features=sve"] == some "unknown feature 'sve'"
  let ops := ["--clobbers", "--output"]
  check "take target" <| VerifiedAsm.Cli.takeTarget ops ["--clobbers", "cc", "--target=x86_64", "nop"]
    matches .ok (some "x86_64", ["--clobbers", "cc", "nop"])
  check "take target twice" <| (VerifiedAsm.Cli.takeTarget ops ["--target=x86_64", "--target=a"])
    matches .error _
  -- Only at option boundaries: an operand of `--output` or `--clobbers` is never a target.
  check "take target: --output operand" <| VerifiedAsm.Cli.takeTarget ops
    ["--output", "--target=x86_64", "rax", "nop"] matches
    .ok (none, ["--output", "--target=x86_64", "rax", "nop"])
  check "take target: --clobbers operand" <| VerifiedAsm.Cli.takeTarget ops
    ["--clobbers", "--target=x86_64", "nop"] matches
    .ok (none, ["--clobbers", "--target=x86_64", "nop"])
  check "take target: after an operand" <| VerifiedAsm.Cli.takeTarget ops
    ["--output", "rax", "--target=x86_64", "nop"] matches
    .ok (some "x86_64", ["--output", "rax", "nop"])
  check "take target: dangling option" <| VerifiedAsm.Cli.takeTarget ops
    ["--target=x86_64", "--output"] matches .ok (some "x86_64", ["--output"])

def encodingTests : TestM Unit := do
  for f in Encoding.byteFailures do check "encoding bytes" false f
  for f in Encoding.edgeFailures do check "encoding edge cases" false f
  for f in Encoding.classificationFailures .quick 1 do check "encoding classification" false f
  for f in Encoding.roundTripFailures .quick 1 do check "encoding round trip" false f

section Frames
open X86Asm VerifiedAsm X86Asm.Frame

def isOk {α : Type} : Except String α → Bool
  | .ok _ => true
  | .error _ => false

/-- Run a dynamic-area operation on a configuration, which must pass the check. -/
def withChecked {α : Type} (cfg : FrameConfig) (f : CheckedFrameConfig → Except String α) :
    Except String α :=
  cfg.checked >>= f

def hasInstr (p : _root_.Program) (pred : Instr → Bool) : Bool :=
  p.any fun | .instr i => pred i | _ => false

def frameTests : TestM Unit := do
  let dyn : FrameConfig := { dynamic := true, slots := [{ size := 8 }, { size := 4 },
    { size := 16, purpose := .outgoingArgs }] }
  check "check: static" <| isOk ({ slots := [{ size := 24 }] } : FrameConfig).check
  check "check: over-aligned 4096" <| isOk ({ slots := [{ size := 8, log2Align := 12 }] } : FrameConfig).check
  check "check: over-aligned 8192" <| !isOk ({ slots := [{ size := 8, log2Align := 13 }] } : FrameConfig).check
  check "check: dynamic and over-aligned" <|
    !isOk ({ dynamic := true, slots := [{ size := 8, log2Align := 5 }] } : FrameConfig).check
  check "check: 2 GiB slot" <| !isOk ({ slots := [{ size := 2 ^ 31 }] } : FrameConfig).check
  check "check: 1 MiB slot" <| isOk ({ slots := [{ size := 2 ^ 20 }] } : FrameConfig).check
  check "mark: valid" <| isOk (withChecked dyn (mark · 0))
  check "mark: small slot" <| !isOk (withChecked dyn (mark · 1))
  check "mark: outgoing slot" <| !isOk (withChecked dyn (mark · 2))
  check "mark: out of range" <| !isOk (withChecked dyn (mark · 3))
  check "release: out of range" <| !isOk (withChecked dyn (release · 7))
  check "mark: static frame" <| !isOk (withChecked { slots := [{ size := 8 }] } (mark · 0))
  check "dynAlloc: valid" <| isOk (withChecked dyn (dynAlloc · (.reg .r10) .r11 ".L" 5))
  check "dynAlloc: %rbp destination" <| !isOk (withChecked dyn (dynAlloc · (.reg .r10) .rbp ".L"))
  check "dynAlloc: %rsp destination" <| !isOk (withChecked dyn (dynAlloc · (.reg .r10) .rsp ".L"))
  check "dynAlloc: same registers" <| isOk (withChecked dyn (dynAlloc · (.reg .r10) .r10 ".L"))
  check "dynAlloc: scratch size" <| !isOk (withChecked dyn (dynAlloc · (.reg .r11) .rax ".L"))
  check "dynAlloc: %rsp size" <| !isOk (withChecked dyn (dynAlloc · (.reg .rsp) .rax ".L"))
  check "dynAlloc: constant" <| isOk (withChecked dyn (dynAlloc · (.imm 100000) .rax ".L"))
  check "dynAlloc: large constant" <| !isOk (withChecked dyn (dynAlloc · (.imm (2 ^ 31)) .rax ".L"))
  check "dynAlloc: alignment" <| !isOk (withChecked dyn (dynAlloc · (.reg .r10) .r11 ".L" 31))
  -- `Frame.alloca` needs `FrameConfig.alloca`, which refuses marks and releases.
  let dynA := { dyn with alloca := true }
  check "alloca: needs FrameConfig.alloca" <| !isOk (withChecked dyn (alloca · (.reg .r10) .rax ".L"))
  check "alloca: valid" <| isOk (withChecked dynA (alloca · (.reg .r10) .rax ".L"))
  check "alloca: dynAlloc mixes" <| isOk (withChecked dynA (dynAlloc · (.reg .r10) .rax ".L"))
  check "mark: alloca frame" <| !isOk (withChecked dynA (mark · 0))
  check "release: alloca frame" <| !isOk (withChecked dynA (release · 0))
  check "checked: rejects" <|
    !isOk ({ dynamic := true, slots := [{ size := 8, log2Align := 5 }] } : FrameConfig).checked
  check "checked: accepts" <| isOk dyn.checked
  -- The allocation checks for wraparound (`jb` to a `ud2`) before %rsp moves.
  check "dynAlloc: overflow trap" <| match withChecked dyn (dynAlloc · (.reg .r10) .r11 ".L") with
    | .ok f => hasInstr f.prog (· matches .regular _ _ .ud2 _) &&
        hasInstr f.prog (· matches .regular _ _ (.jcc .c _) _)
    | .error _ => false
  -- Structured bodies: calls only in call parts.
  let seg : BodyPart := .seg ⸨prog| movq %rax, %rbx ⸩
  let bad : BodyPart := .seg [.instr (.regular .W64 .W64 (.call (.reg .rax) false) false)]
  check "body: segment ok" seg.ok
  check "body: call in a segment" !bad.ok
  check "body: Frame.call" ((Frame.call (.reg .rax)).ok && (Frame.call (.reg .rax)).isCallPart &&
    noCalls machine (Frame.call (.reg .rax)).prog == false)
  check "body: bodyProg" ((bodyProg [seg, Frame.call (.reg .rax), seg]).length == 3)
  check "body: open segment" !(BodyPart.seg ⸨prog| jmp elsewhere ⸩).ok
  check "body: closed segment" (BodyPart.seg ⸨prog| back: jmp back ⸩).ok
  check "body: callLabel" ((Frame.callLabel "f").ok && (Frame.callLabel "f").isCallPart)
  -- The pre-b20d11486 spelling of a direct call is anchored, and rejected when given raw.
  check "body: Frame.call anchors .rel label" ((Frame.call (.rel (.label "f"))).prog ==
    (Frame.callLabel "f").prog && (Frame.call (.rel (.label "f"))).ok)
  check "body: raw unanchored call rejected" !(BodyPart.call (.rel (.label "f"))).ok
  check "body: integer displacement kept" ((Frame.call (.rel (.int64 0))).prog ==
    [callDir (.rel (.int64 0))])
  -- Already relative displacements are not re-anchored, and are rejected.
  let relStart : RelRegOrMem := .rel (.sub (.label "f") .before_current_instruction)
  check "body: start-relative call kept and rejected" ((Frame.call relStart).prog ==
    [callDir relStart] && !(Frame.call relStart).ok)
  -- `f+4` is anchored with its addend: the target is `(f + 4) - after`, printed `call f+4`.
  check "body: label plus offset anchored" ((Frame.call (.rel (.add (.label "f") (.int64 4)))).ok &&
    (Frame.call (.rel (.add (.label "f") (.int64 4)))).prog ==
      [callDir (.rel (.sub (.add (.label "f") (.int64 4)) .after_current_instruction))] &&
    Kraken.X64.toATT (Frame.call (.rel (.add (.label "f") (.int64 4)))).prog == "call f+4")
  check "body: compound relative rejected" !(Frame.call
    (.rel (.sub (.label "f") (.label "g")))).ok
  -- Relocation modifiers are rejected (the frame rules use the default resolver).
  check "body: call f@PLT rejected" (!(Frame.call (.rel (.sym .plt "f"))).ok &&
    !(Frame.call (.rel (.sub (.sym .plt "f") .after_current_instruction))).ok)
  check "body: call *f@GOTPCREL(%rip) rejected" !(Frame.call (.mem
    ⟨some .rip, none, .sub (.sym .got "f") .after_current_instruction, none⟩)).ok
  check "body: call *8(%rax) ok" (Frame.call (.mem ⟨some (.reg .rax), none, .int64 8, none⟩)).ok
  check "body: Frame.call prints call f" <|
    let t := Kraken.X64.toATT (Frame.call (.rel (.label "helper"))).prog
    (t.splitOn "call helper").length == 2 && (t.splitOn ".+").length == 1
  -- Linear-time items: a frame of 64 MiB (16384 probe steps) in well under a second.
  let huge : FrameConfig := { slots := [{ size := 2 ^ 26 }] }
  let t0 ← IO.monoMsNow
  let n := match function huge "f" [] with
    | .ok f => f.length
    | .error _ => 0
  let t1 ← IO.monoMsNow
  check "items: 64 MiB frame" (n > 2 * 16384 && t1 - t0 < 5000) s!"{n} items, {t1 - t0} ms"
  -- Many parts: 40000, half of them early returns, in a frame with a saved register and a
  -- slot. `FnPart.expand` adds each part once (appending the parts' fragments one at a time
  -- copies the prefix every time, about a minute here). No time bound: the count is exact.
  let nRet := 20000
  let manyCfg : FrameConfig := { saved := [.rbx], slots := [{ size := 16 }] }
  let nop : Fragment := { prog := ⸨prog| movq %rax, %rax ⸩ }
  let parts : List FnPart := (List.range nRet).flatMap fun _ => [.code nop, .earlyReturn]
  let manyOk := match manyCfg.checked, function manyCfg "f" parts with
    | .ok c, .ok f =>
      let early := (epilogue c (last := false)).items.length
      early > 0 && f.length ==
        2 + (enter c).items.length + nRet * (1 + early) + (epilogue c).items.length + 1
    | _, _ => false
  check "items: 40000 body parts" manyOk
  -- Linear-time landing-pad check: 200000 pads (each twice) and 200000 missing ones. Linear,
  -- this is well under a second; the earlier per-pad scan, or any quadratic pass such as
  -- `eraseDups` over the 400000 requested labels (about 8·10^10 comparisons), takes minutes.
  -- `np` is read at run time (from a normally unset variable) so that the compiler cannot
  -- evaluate the program, its pad index or the checks once, as closed terms, before the clock
  -- starts; the variable can only raise it, so the workload is never below 200000 pads.
  let np := max 200000 (((← IO.getEnv "LXA_TEST_PADS").bind String.toNat?).getD 0)
  let padItems := (List.range np).flatMap fun k =>
    [(Item.label s!".Lp{k}" : Item),
     .kraken (.instr (Instr.regular .W64 .W64 .endbr64 false)),
     .kraken (.instr (Instr.regular .W64 .W64 .ret false))]
  let padP : X86Asm.Program := { sections := [⟨.text, padItems⟩], symbols := [] }
  let pads := (List.range np).map (s!".Lp{·}")
  let missing := pads.map (· ++ "x")
  -- Build the inputs before timing.
  let pre := padItems.length + pads.length + missing.length
  let t0 ← IO.monoMsNow
  let e1 := (padP.checkLandingPads (pads ++ pads.reverse)).length
  let e2 := (padP.checkLandingPads missing).length
  let t1 ← IO.monoMsNow
  check "landing pads: 200000 in linear time"
    (pre == 5 * np && e1 == 0 && e2 == np && t1 - t0 < 5000) s!"{e1}, {e2}, {t1 - t0} ms"
  -- An empty request costs nothing, however large the program: 100 empty requests on the
  -- 200000-pad program, each building the pad index (about 100 ms) without the fast path. The
  -- program differs in each round (a fresh label `.Lr{k}` in front) and the request is computed
  -- from it (its first item's label, kept only if it is empty, which it never is), so neither
  -- the call nor the index build can be shared across rounds, and nothing outside the test
  -- changes the workload.
  let t0 ← IO.monoMsNow
  let mut e3 := 0
  for k in List.range 100 do
    let p : X86Asm.Program :=
      { sections := [⟨.text, (Item.label s!".Lr{k}" : Item) :: padItems⟩], symbols := [] }
    let req := match p.sections.head?.bind (·.items.head?) with
      | some (.kraken (.label l)) => if l.isEmpty then [l] else []
      | _ => []
    e3 := e3 + (p.checkLandingPads req).length
  let t1 ← IO.monoMsNow
  check "landing pads: empty request is free" (e3 == 0 && t1 - t0 < 500) s!"{e3}, {t1 - t0} ms"
  -- `Frame.function` checks the body (`FnPart.ok`, issue #115): what would leave the frame's
  -- unwind rows wrong is refused, with the reason.
  let st : FrameConfig := { slots := [{ size := 8 }] }
  let fpc : FrameConfig := { framePointer := true, saved := [.rbx], slots := [{ size := 8 }] }
  let code (p : _root_.Program) : FnPart := .code { prog := p }
  let refused (what : String) (cfg : FrameConfig) (parts : List FnPart) (needle : String) :
      TestM Unit :=
    match function cfg "f" parts with
    | .ok _ => check s!"function refuses: {what}" false "accepted"
    | .error e => check s!"function refuses: {what}" ((e.splitOn needle).length > 1) e
  let accepted (what : String) (cfg : FrameConfig) (parts : List FnPart) : TestM Unit :=
    match function cfg "f" parts with
    | .ok _ => check s!"function accepts: {what}" (FnPart.ok cfg "f" parts)
    | .error e => check s!"function accepts: {what}" false e
  -- Moving %rsp outside a dynamic frame: the CFA's base without a frame pointer, the base of
  -- the slots, the canary and the epilogue's `addq` in every static frame.
  refused "subq in an %rsp-based frame" st [code ⸨prog| subq $8, %rsp ⸩] "a write to %rsp"
  refused "addq in an %rsp-based frame" st [code ⸨prog| addq $8, %rsp ⸩] "a write to %rsp"
  refused "pushq" st [code ⸨prog| pushq %rax ⸩] "a write to %rsp"
  refused "popq" st [code ⸨prog| popq %rax ⸩] "a write to %rsp"
  refused "leaq to %rsp" st [code ⸨prog| leaq 8(%rsp), %rsp ⸩] "a write to %rsp"
  refused "movl to %esp" st [code ⸨prog| movl %eax, %esp ⸩] "a write to %rsp"
  refused "pushq with a frame pointer, no dynamic area" fpc [code ⸨prog| pushq %rax ⸩]
    "a write to %rsp"
  -- Writes to %rbp with a frame pointer (the CFA's base), and to callee-saved registers the
  -- prologue does not push (the CIE says they hold the caller's values).
  refused "movq to %rbp with a frame pointer" fpc [code ⸨prog| movq %rax, %rbp ⸩]
    "a write to %rbp"
  refused "movl to %ebp with a frame pointer" fpc [code ⸨prog| movl $0, %ebp ⸩] "a write to %rbp"
  refused "xchgq with %rbp" fpc [code ⸨prog| xchgq %rax, %rbp ⸩] "a write to %rbp"
  refused "leave" fpc [code [.instr (.regular .W64 .W64 .leave false)]] "a write to"
  refused "an unpushed %r12" fpc [code ⸨prog| movq $1, %r12 ⸩] "a write to %r12"
  refused "%bh, an unpushed %rbx" st [code ⸨prog| movb $0, %bh ⸩] "a write to %rbx"
  refused "%rbp without a frame pointer, not saved" st [code ⸨prog| movq $0, %rbp ⸩]
    "a write to %rbp"
  -- CFI in a code part.
  refused "a CFI directive" st [.code { prog := ⸨prog| nop ⸩, cfi := [(1, .defCfaOffset 16)] }]
    "a CFI directive"
  refused "a CFI directive, with a frame pointer" fpc
    [.code { prog := [], cfi := [(0, .rememberState)] }] "a CFI directive"
  -- Branches out of the body.
  refused "jmp to a label outside the body" st [code ⸨prog| jmp .Lelsewhere ⸩]
    "the body does not define"
  refused "jne to a label outside the body" st [code ⸨prog| jne .Lelsewhere ⸩]
    "the body does not define"
  refused "jmp to a symbol (a tail call)" st [code ⸨prog| jmp g ⸩] "not a .L local label"
  refused "jmp to a non-.L label of the body" st [code ⸨prog|
    g:
      jmp g
  ⸩] "not a .L local label"
  refused "jmp to a displacement" st
    [code [.instr (.regular .W64 .W64 (.jmp (.rel (.int64 0)) false) false)]]
    "not exactly a label"
  refused "jmp to the failure call's label" { st with stackProtector := true }
    [code ⸨prog| jmp .Lssp_fail.f ⸩] "the body does not define"
  -- Leaving other than by the epilogues, and calls the frame cannot take.
  refused "ret" st [code ⸨prog| ret ⸩] "a return in the body"
  refused "a call in a leaf" { st with leaf := true } [code ⸨prog| call g ⸩] "a call in a leaf"
  refused "a call into the body" st [code ⸨prog|
    .Lx:
      call .Lx
  ⸩] "a label of the function's body"
  refused "a call to a displacement" st
    [code [.instr (.regular .W64 .W64 (.call (.rel (.int64 0)) false) false)]]
    "not exactly a label"
  -- What the frame allows: `dynAlloc`, `mark`, `release` and any other move of %rsp in a dynamic
  -- frame (whose CFA is %rbp-based and whose epilogue restores %rsp from %rbp).
  let dynParts : Except String (List FnPart) := do
    let c ← dyn.checked
    let m ← mark c 0
    let a ← dynAlloc c (.reg .r10) .r11 ".Ldyn" 5
    let r ← release c 0
    return [.code (m ++ a), .code { prog := ⸨prog| pushq %rax; popq %rax ⸩ }, .earlyReturn,
      .code r]
  match dynParts with
  | .ok ps => accepted "dynAlloc, mark, release and push/pop in a dynamic frame" dyn ps
  | .error e => check "function accepts: dynAlloc" false e
  match withChecked dynA (alloca · (.imm 64) .rax ".La") with
  | .ok a => accepted "alloca" dynA [.code a]
  | .error e => check "function accepts: alloca" false e
  accepted "a pushed register" fpc [code ⸨prog| movq $1, %rbx; movb $0, %bh ⸩]
  accepted "%rbp saved without a frame pointer" { st with saved := [.rbp] }
    [code ⸨prog| movq $0, %rbp ⸩]
  accepted "a 64-bit self-move" st [code ⸨prog| movq %rbx, %rbx ⸩]
  accepted "a 16-bit self-move of %sp" st [code ⸨prog| movw %sp, %sp ⸩]
  accepted "an 8-bit self-move of %bh" st [code ⸨prog| movb %bh, %bh ⸩]
  accepted "an 8-bit self-move of %bl" st [code ⸨prog| movb %bl, %bl ⸩]
  refused "a 32-bit self-move (clears the upper half)" st [code ⸨prog| movl %ebx, %ebx ⸩]
    "a write to %rbx"
  refused "a 32-bit self-move of %esp" st [code ⸨prog| movl %esp, %esp ⸩] "a write to %rsp"
  refused "a move of %bl to %bh" st [code ⸨prog| movb %bl, %bh ⸩] "a write to %rbx"
  accepted "a 64-bit self-exchange of %rsp" st [code ⸨prog| xchgq %rsp, %rsp ⸩]
  accepted "a 16-bit self-exchange of an unsaved %bx" st [code ⸨prog| xchgw %bx, %bx ⸩]
  accepted "an 8-bit self-exchange of %bh" st [code ⸨prog| xchgb %bh, %bh ⸩]
  refused "a 32-bit self-exchange (clears the upper half)" st [code ⸨prog| xchgl %ebx, %ebx ⸩]
    "a write to %rbx"
  refused "a 32-bit self-exchange of %esp" st [code ⸨prog| xchgl %esp, %esp ⸩] "a write to %rsp"
  refused "an exchange of %rax and %rbx" st [code ⸨prog| xchgq %rax, %rbx ⸩] "a write to %rbx"
  accepted "branches to the body's labels" st [code ⸨prog|
      jne .Lb
      jmp .La
    .La:
  ⸩, .earlyReturn, code ⸨prog|
    .Lb:
      jmp .La
  ⸩]
  accepted "calls: recursion, a name, PLT, indirect" st [code ⸨prog|
      call f
      call g
      call *%rax
      call *8(%rax)
  ⸩, code [.instr (.regular .W64 .W64
      (.call (.rel (.sub (.sym .plt "g") .after_current_instruction)) false) false)]]
  -- Indirect jumps only in a dispatch part, whose declared targets are `.L` labels of the body
  -- (`Jump.tableCheckedPart`).
  refused "an indirect jump in a code part" st [code ⸨prog| jmp *%rax ⸩] "an indirect jump"
  refused "an indirect jump through memory" st [code ⸨prog| jmp *8(%rax) ⸩] "an indirect jump"
  let jr : Jump.Regs := ⟨.rdi, .rcx, by decide, by decide, by decide⟩
  let jcases := [".Lc0", ".Lc1"]
  let caseParts : List FnPart := [code [.label ".Lc0"], .earlyReturn, code [.label ".Lc1"],
    .earlyReturn, code [.label ".Ld"]]
  for form in [Jump.Form.abs, .rel] do
    accepted s!"a checked jump table {repr form}" st
      (Jump.tableCheckedPart form .off ".LT" ".Ld" jcases jr :: caseParts)
    accepted s!"a jump table {repr form}" st
      (Jump.tablePart form .notrack ".LT" jcases jr :: caseParts)
  accepted "a checked jump table with no cases" st
    [Jump.tableCheckedPart .rel .off ".LT" ".Ld" [] jr, code [.label ".Ld"]]
  refused "a dispatch target outside the body" st
    (Jump.tableCheckedPart .rel .off ".LT" ".Ld" [".Lc0", ".Lnowhere"] jr :: caseParts)
    "a dispatch target: the body does not define .Lnowhere"
  refused "a dispatch target that is not .L" st
    (.dispatch { prog := ⸨prog| jmp *%rax ⸩ } ["g"] :: [code [.label "g"]])
    "a dispatch target: g is not a .L local label"
  refused "a dispatch without targets" st [.dispatch { prog := ⸨prog| jmp *%rax ⸩ } []]
    "no targets"
  -- A frame with nothing to tear down (no frame pointer, push, allocation or canary): a jump
  -- out is a tail call.
  let bare : FrameConfig := { leaf := true }
  accepted "a direct tail jump, nothing to tear down" bare [code ⸨prog| jmp g ⸩]
  accepted "a conditional tail jump, nothing to tear down" bare [code ⸨prog| jne g ⸩]
  accepted "an indirect tail jump, nothing to tear down" bare [code ⸨prog| jmp *%rax ⸩]
  refused "a tail jump to another function's .L label" bare [code ⸨prog| jmp .Lother ⸩]
    "a .L label the body does not define"
  refused "a conditional tail jump to an outside .L label" bare [code ⸨prog| je .Lother ⸩]
    "a .L label the body does not define"
  accepted "a jump to the body's own label, nothing to tear down" bare [code ⸨prog|
    .Lb:
      jmp .Lb
  ⸩]
  refused "a tail jump with a pushed register" { bare with saved := [.rbx] }
    [code ⸨prog| jmp g ⸩] "g is not a .L local label"
  refused "a tail jump in a protected leaf" { bare with stackProtector := true }
    [code ⸨prog| jmp g ⸩] "g is not a .L local label"
  -- The stack protector's failure path is entered by a jump from a canary check: no call to it,
  -- and no definition of it, with the default label or an override.
  let prot : FrameConfig := { st with stackProtector := true }
  refused "a call to the failure label" prot [code ⸨prog| call .Lssp_fail.f ⸩]
    "the stack protector's failure path"
  refused "a definition of the failure label" prot [code [.label ".Lssp_fail.f"]]
    "the stack protector's failure label"
  let failWith (parts : List FnPart) : Except String (List Item) :=
    functionWith prot "f" parts { failLabel := some "my_fail" }
  check "functionWith refuses: a call to an overridden failure label"
    (match failWith [code ⸨prog| call my_fail ⸩] with
      | .error e => (e.splitOn "the stack protector's failure path").length > 1
      | .ok _ => false)
  -- Named calls through the GOT (`CodeModel.call`'s form) are named calls.
  let gotCall (l : Kraken.Label) : FnPart := code [.instr (.regular .W64 .W64 (.call (.mem
    ⟨some .rip, none, .sub (.sym .got l) .after_current_instruction, none⟩) false) false)]
  check "functionWith refuses: a GOT call to an overridden failure label"
    (match failWith [gotCall "my_fail"] with
      | .error e => (e.splitOn "the stack protector's failure path").length > 1
      | .ok _ => false)
  refused "a GOT call to a label of the body" st [code [.label "inner"], gotCall "inner"]
    "a label of the function's body"
  accepted "a GOT call to another function" st [gotCall "g"]
  accepted "an indirect call through a register" st [code ⸨prog| call *%rax ⸩]
  check "functionWith accepts: a call to the default label when overridden"
    (isOk (failWith [code ⸨prog| call .Lssp_fail.f ⸩]))
  accepted "a call to .Lssp_fail.f without a protector" st [code ⸨prog| call .Lssp_fail.f ⸩]
  -- Targets are classified once (`FnPart.Target`), explicit zero addends folded away: `l+0` is
  -- `l` for every rule, and any other direct expression is refused in every frame.
  check "functionWith refuses: a zero-addend GOT call to an overridden failure label"
    (match failWith [code ⸨prog| call *my_fail@GOTPCREL+0(%rip) ⸩] with
      | .error e => (e.splitOn "the stack protector's failure path").length > 1
      | .ok _ => false)
  refused "a zero-addend GOT call to a label of the body" st
    [code ⸨prog|
      inner:
        call *inner@GOTPCREL+0(%rip)
    ⸩] "a label of the function's body"
  refused "a zero-addend call to the failure label" prot [code ⸨prog| call .Lssp_fail.f+0 ⸩]
    "the stack protector's failure path"
  accepted "zero-addend branches and calls" st [code ⸨prog|
    .Lz:
      jmp .Lz+0
      call g+0
      call g@PLT+0
  ⸩]
  refused "a zero-addend tail jump to an outside .L label" bare [code ⸨prog| jmp .Lother+0 ⸩]
    "a .L label the body does not define"
  refused "a jump with a nonzero addend" st [code ⸨prog|
    .Lz:
      jmp .Lz+4
  ⸩] "a jump whose target is not exactly a label"
  refused "a tail jump with a nonzero addend" bare [code ⸨prog| jmp g+4 ⸩]
    "a jump whose target is not exactly a label"
  refused "a call with a nonzero addend" st [code ⸨prog| call g+4 ⸩]
    "a call whose target is not exactly a label"
  accepted "tail jumps by PLT and GOT, nothing to tear down" bare
    [code ⸨prog|
      jmp g@PLT
      jmp *g@GOTPCREL(%rip)
    ⸩]
  refused "a GOT jump out of a frame with teardown" st [code ⸨prog| jmp *g@GOTPCREL(%rip) ⸩]
    "g is not a .L local label"
  -- Tail recursion to a private (`.L`) entry, with nothing to tear down; not with teardown.
  check "function accepts: tail recursion to a private entry"
    (isOk (function bare ".Lpriv" [code ⸨prog| jmp .Lpriv ⸩]))
  check "function refuses: a jump to a private entry with teardown"
    (!isOk (function st ".Lpriv" [code ⸨prog| jmp .Lpriv ⸩]))
  -- A checked table's default is a named branch's target, not a declared one: with nothing to
  -- tear down it may leave the function; with teardown it must be a label of the body.
  accepted "an empty checked table with an outside default, nothing to tear down" bare
    [Jump.tableCheckedPart .rel .off ".LT" "g" [] jr]
  refused "an empty checked table with an outside default" st
    [Jump.tableCheckedPart .rel .off ".LT" "g" [] jr] "g is not a .L local label"
  -- `dynAlloc`'s internal labels are `.L` labels whatever the prefix, and distinct prefixes
  -- (`scratch`, `.Lscratch`) keep distinct labels (`localPrefix_injective`).
  match withChecked dyn (dynAlloc · (.reg .r10) .r11 "scratch"),
      withChecked dyn (dynAlloc · (.reg .r10) .r11 ".Lscratch") with
  | .ok a, .ok b =>
    match function dyn "f" [.code a, .code b] with
    | .ok items =>
      let p : X86Asm.Program := {
        sections := [{ name := .text, items }]
        symbols := [{ name := "f", type := .function, definition := some (.atLabel (.bytes 0)) }] }
      check "dynAlloc: prefixes scratch and .Lscratch compose" p.check.isEmpty
        s!"{p.check.take 3}"
    | .error e => check "dynAlloc: prefixes scratch and .Lscratch compose" false e
  | _, _ => check "dynAlloc: prefixes scratch and .Lscratch" false
  match withChecked dyn (dynAlloc · (.reg .r10) .r11 "alloc1") with
  | .ok a =>
    accepted "dynAlloc with a non-.L prefix" dyn [.code a]
    check "dynAlloc: a non-.L prefix gives .L labels" (a.prog.all fun
      | .label l => l.startsWith ".Lalloc1_" | _ => true)
    check "dynAlloc: a .L prefix is prefixed too" (match withChecked dyn
      (dynAlloc · (.reg .r10) .r11 ".La") with
      | .ok f => f.prog.all fun | .label l => l.startsWith ".L.La_" | _ => true
      | .error _ => false)
  | .error e => check "dynAlloc with a non-.L prefix" false e
  accepted "the scratch and argument registers" st [code ⸨prog|
      movq $1, %rax
      movq $1, %r11
      xorl %edi, %edi
  ⸩]
  check "function: rejects" <|
    !isOk (function { dynamic := true, slots := [{ size := 8, log2Align := 5 }] } "f" [])
  -- The exact red-zone extent: one 120-byte, 16-aligned slot fits below the entry %rsp.
  let rz : FrameConfig := { leaf := true, slots := [{ size := 120, log2Align := 4 }] }
  check "red zone: exact extent" (rz.useRedZone && rz.frameSize == 120) s!"{rz.frameSize}"
  -- Large frames probe: no single adjustment of a page or more.
  let big : FrameConfig := { slots := [{ size := 10000 }] }
  check "probes: big frame" (big.allocProg.length == 2 * (big.frameSize / 4096) + 1)
    s!"{big.allocProg.length}"
  check "probes: small frame" (({ slots := [{ size := 100 }] } : FrameConfig).allocProg.length == 1)
  -- Realignment worst case: a 4096-aligned frame saving %rbp (the frame pointer) and %rbx has an
  -- even number of saves, so %rsp is 8 mod 16 after them and can lose 4096 - 8 bytes.
  let ra : FrameConfig := { slots := [{ size := 8, log2Align := 12 }], saved := [.rbp, .rbx] }
  -- The largest gap `andq $-4096` leaves, over entry %rsp values 8 mod 16 (one full period).
  let gap (c : FrameConfig) : Nat := (List.range 512).foldl (init := 0) fun m k =>
    max m ((8 + 16 * k + 4096 - 8 * c.saves) % 4096)
  check "realign: even saves" (ra.saves == 2 && ra.realignMax == 4088 && gap ra == 4088)
    s!"saves {ra.saves}, realignMax {ra.realignMax}, gap {gap ra}"
  let rb : FrameConfig := { ra with saved := [.rbp, .rbx, .r12] }
  check "realign: odd saves" (rb.saves == 3 && rb.realignMax == 4080 && gap rb == 4080)
    s!"saves {rb.saves}, realignMax {rb.realignMax}, gap {gap rb}"

end Frames

def main : IO UInt32 := do
  let ((), failures) ← (cliTests *> encodingTests *> frameTests).run #[]
  let ((), callFailures) ← CallTests.run.run #[]
  let ((), abiFailures) ← A64AbiTsvTests.run.run #[]
  let ((), builtinFailures) ← BuiltinTests.run_.run #[]
  let ((), blockFailures) ← BlockTests.run.run #[]
  let ((), hardeningFailures) ← HardeningTests.run.run #[]
  let ((), invariantFailures) ← BlockInvariantsTests.run.run #[]
  let ((), a64InvariantFailures) ← A64BlockInvariantsTests.run.run #[]
  let ((), a64StepFailures) ← A64StepTests.run.run #[]
  let ((), peepholeFailures) ← PeepholeTests.run.run #[]
  let ((), elfFailures) ← ElfTests.run.run #[]
  let ((), inlineAsmFailures) ← InlineAsmTests.run.run #[]
  let failures := failures ++
    (callFailures ++ abiFailures ++ builtinFailures ++ blockFailures ++ hardeningFailures ++
      invariantFailures ++ a64InvariantFailures ++ a64StepFailures ++ peepholeFailures ++ elfFailures ++ inlineAsmFailures).map
      ({ name := ·, msg := "" }) ++
    (JsonTests.failures.map ({ name := "json: " ++ ·, msg := "" })).toArray ++
    ((← JsonTests.driverFailures).map ({ name := "json: " ++ ·, msg := "" })).toArray ++
    (A64EncodeTests.failures.map ({ name := "a64 encode: " ++ ·, msg := "" })).toArray ++
    (A64DecodeTests.failures.map ({ name := "a64 decode: " ++ ·, msg := "" })).toArray ++
    ((← A64JsonTests.failures).map ({ name := "json (aarch64): " ++ ·, msg := "" })).toArray ++
    ((← HardeningCliTests.failures).map ({ name := "hardening cli: " ++ ·, msg := "" })).toArray ++
    ((← A64LinkTests.wordFixupFailures).map
      ({ name := "a64 word relocations: " ++ ·, msg := "" })).toArray ++
    (A64FrameTests.deepBodyFailures.map ({ name := "a64 frame: " ++ ·, msg := "" })).toArray
  for f in failures do
    IO.eprintln s!"FAIL {f.name} {f.msg}"
  if failures.isEmpty then
    IO.println "tests: all passed"
    return 0
  else
    IO.eprintln s!"tests: {failures.size} failed"
    return 1
