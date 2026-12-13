/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import LeanX86Asm
import Encoding.Unit
import CallTests

/-!
# Test driver (`lake test`)

Unit tests of the pure library code. Harnesses that need external tools
(`as`, `gcc`, `objdump`) live in `tests/*.sh` and are run by CI separately.
-/

open LeanX86Asm.Cli

structure Failure where
  name : String
  msg : String

abbrev TestM := StateT (Array Failure) IO

def check (name : String) (ok : Bool) (msg : String := "") : TestM Unit := do
  unless ok do modify (·.push { name, msg })

def parses (args : List String) (p : Options → Bool) : Bool :=
  match parse args with
  | .ok o => p o
  | .error _ => false

def rejects (args : List String) : Bool :=
  match parse args with
  | .ok _ => false
  | .error _ => true

def cliTests : TestM Unit := do
  check "minimal" <| parses ["in.json", "-o", "out.s"] fun o =>
    o.input == "in.json" && o.output == "out.s" && o.codeModel == .nonPic &&
    o.emit == .asm && !o.cet && !o.stackProtector && !o.peephole && o.features.isEmpty
  check "output first" <| parses ["-o", "out.s", "in.json"] fun o => o.input == "in.json"
  check "pic" <| parses ["in.json", "-o", "o", "--pic"] (·.codeModel == .pic)
  check "pie" <| parses ["--pie", "in.json", "-o", "o"] (·.codeModel == .pie)
  check "pic and pie" <| rejects ["in.json", "-o", "o", "--pic", "--pie"]
  check "pic twice" <| parses ["in.json", "-o", "o", "--pic", "--pic"] (·.codeModel == .pic)
  check "flags" <| parses ["in.json", "-o", "o", "--cet", "--stack-protector", "--peephole"]
    fun o => o.cet && o.stackProtector && o.peephole
  check "emit obj" <| parses ["in.json", "-o", "o", "--emit=obj"] (·.emit == .obj)
  check "emit bad" <| rejects ["in.json", "-o", "o", "--emit=elf"]
  check "features" <| parses ["in.json", "-o", "o", "--features=popcnt,ABM,bmi1", "--features=cx16"]
    (·.features == [.popcnt, .lzcnt, .bmi1, .cx16])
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

section Frames
open LeanX86Asm LeanX86Asm.Frame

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
  check "dynAlloc: valid" <| isOk (withChecked dyn (dynAlloc · .r10 .r11 ".L" 5))
  check "dynAlloc: %rbp destination" <| !isOk (withChecked dyn (dynAlloc · .r10 .rbp ".L"))
  check "dynAlloc: %rsp destination" <| !isOk (withChecked dyn (dynAlloc · .r10 .rsp ".L"))
  check "dynAlloc: same registers" <| !isOk (withChecked dyn (dynAlloc · .r10 .r10 ".L"))
  check "dynAlloc: alignment" <| !isOk (withChecked dyn (dynAlloc · .r10 .r11 ".L" 31))
  check "checked: rejects" <|
    !isOk ({ dynamic := true, slots := [{ size := 8, log2Align := 5 }] } : FrameConfig).checked
  check "checked: accepts" <| isOk dyn.checked
  -- The allocation checks for wraparound (`jb` to a `ud2`) before %rsp moves.
  check "dynAlloc: overflow trap" <| match withChecked dyn (dynAlloc · .r10 .r11 ".L") with
    | .ok f => hasInstr f.prog (· matches .regular _ _ .ud2 _) &&
        hasInstr f.prog (· matches .regular _ _ (.jcc .c _) _)
    | .error _ => false
  -- Structured bodies: calls only in call parts.
  let seg : BodyPart := .seg ⸨prog| movq %rax, %rbx ⸩
  let bad : BodyPart := .seg [.instr (.regular .W64 .W64 (.call (.reg .rax) false) false)]
  check "body: segment ok" seg.ok
  check "body: call in a segment" !bad.ok
  check "body: Frame.call" ((Frame.call (.reg .rax)).ok && (Frame.call (.reg .rax)).isCallPart &&
    noCalls (Frame.call (.reg .rax)).prog == false)
  check "body: bodyProg" ((bodyProg [seg, Frame.call (.reg .rax), seg]).length == 3)
  check "body: open segment" !(BodyPart.seg ⸨prog| jmp elsewhere ⸩).ok
  check "body: closed segment" (BodyPart.seg ⸨prog| back: jmp back ⸩).ok
  check "body: callLabel" ((Frame.callLabel "f").ok && (Frame.callLabel "f").isCallPart)
  -- Linear-time items: a frame of 64 MiB (16384 probe steps) in well under a second.
  let huge : FrameConfig := { slots := [{ size := 2 ^ 26 }] }
  let t0 ← IO.monoMsNow
  let n := match function huge "f" { prog := [] } with
    | .ok f => f.length
    | .error _ => 0
  let t1 ← IO.monoMsNow
  check "items: 64 MiB frame" (n > 2 * 16384 && t1 - t0 < 5000) s!"{n} items, {t1 - t0} ms"
  check "function: rejects" <|
    !isOk (function { dynamic := true, slots := [{ size := 8, log2Align := 5 }] } "f" { prog := [] })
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

def encodingTests : TestM Unit := do
  for f in Encoding.byteFailures do check "encoding bytes" false f
  for f in Encoding.edgeFailures do check "encoding edge cases" false f
  for f in Encoding.classificationFailures .quick 1 do check "encoding classification" false f
  for f in Encoding.roundTripFailures .quick 1 do check "encoding round trip" false f

def main : IO UInt32 := do
  let ((), failures) ← (cliTests *> frameTests *> encodingTests).run #[]
  let ((), callFailures) ← CallTests.run.run #[]
  let failures := failures ++ callFailures.map ({ name := ·, msg := "" })
  for f in failures do
    IO.eprintln s!"FAIL {f.name} {f.msg}"
  if failures.isEmpty then
    IO.println "tests: all passed"
    return 0
  else
    IO.eprintln s!"tests: {failures.size} failed"
    return 1
