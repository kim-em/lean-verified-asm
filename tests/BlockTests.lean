/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import LeanX86Asm.Block.Spec
import LeanX86Asm.Program.Check
import Kraken.X64.PrintATT

/-!
# Unit tests of `Block.copy` and `Block.set`

The move lists for sample sizes and alignments, the generated sequences (as AT&T text), the
form chosen by size, the clobbers, and the aliasing rules: every accepted aliasing case is
accepted and every rejected one rejected. The GCC-linked harness is `tests/blocks/run.sh`.
-/

namespace BlockTests

open LeanX86Asm LeanX86Asm.Block

def check (name : String) (ok : Bool) : StateT (Array String) IO Unit :=
  unless ok do modify (·.push name)

def isOk {α : Type} : Except String α → Bool
  | .ok _ => true
  | .error _ => false

/-- `ms` is contiguous from 0 and ends at `n` (the computable form of `Tiles 0 ms n`). -/
def tilesB (ms : List (Nat × Width)) (n : Nat) : Bool :=
  let (o, ok) := ms.foldl (init := (0, true)) fun (o, ok) (p, w) => (o + w.bytes, ok && p == o)
  ok && o == n

/-- Every move is naturally aligned for `align`-aligned addresses. -/
def alignedB (ms : List (Nat × Width)) (align : Nat) : Bool :=
  ms.all fun (p, w) => align % w.bytes == 0 && p % w.bytes == 0

def text (p : _root_.Program) : String := Kraken.X64.toATT p

def copyText (a : CopyArgs) : String := match Block.copy a with
  | .ok v => text v.prog
  | .error e => s!"error: {e}"

def setText (a : SetArgs) : String := match Block.set a with
  | .ok v => text v.prog
  | .error e => s!"error: {e}"

def copyOk (a : CopyArgs) : Bool := isOk (Block.copy a)
def setOk (a : SetArgs) : Bool := isOk (Block.set a)

/-- A one-function program around a block, which `Program.check` must accept. -/
def inFunction (f : Fragment) : Program x86_64 :=
  let body : List (Item x86_64) := [Item.label "f"] ++ f.items ++
    [Item.instr (A := x86_64) (.regular .W64 .W64 .ret false), Item.label ".Lend_f"]
  let sym : Symbol :=
    { name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Lend_f")) }
  { sections := [⟨.text, body⟩], symbols := [sym] }

def run : StateT (Array String) IO Unit := do
  -- Move lists.
  check "moves 0" (moves 0 == [])
  check "moves 15" (moves 15 == [(0, .W64), (8, .W32), (12, .W16), (14, .W8)])
  check "moves 16" (moves 16 == [(0, .W64), (8, .W64)])
  check "moves 7 aligned 1" (moves 7 1 false == (List.range 7).map ((·, .W8)))
  check "moves 13 aligned 8" (moves 13 8 false == [(0, .W64), (8, .W32), (12, .W8)])
  check "moves 10 aligned 2" (moves 10 2 false == (List.range 5).map ((2 * ·, .W16)))
  check "moves 12 aligned 4" (moves 12 4 false == [(0, .W32), (4, .W32), (8, .W32)])
  check "moves 12 aligned 16" (moves 12 16 false == [(0, .W64), (8, .W32)])
  check "moves 3 misaligned" (moves 3 16 true == [(0, .W16), (2, .W8)])
  for n in List.range 600 do
    for a in List.range 17 do
      for mis in [true, false] do
        let ms := moves n a mis
        unless tilesB ms n do check s!"tiles {n} {a} {mis}" false
        if a > 0 && !mis && !alignedB ms a then check s!"aligned {n} {a}" false
  -- The unrolled form is limited to `maxUnrolled` (4096) bytes: a 150000-byte unrolled request
  -- (byte moves: threshold above n, alignment 1, no misaligned accesses) is rejected before any
  -- code is built, and 4096 bytes, one move per byte, are built and accepted.
  let bigCopy : CopyArgs :=
    { n := 150000, src := ⟨.rsi, 0⟩, dst := ⟨.rdi, 0⟩, repThreshold := 200000, misaligned := false }
  let bigSet : SetArgs :=
    { n := 150000, dst := ⟨.rdi, 0⟩, fill := .reg .rbx, repThreshold := 200000, misaligned := false }
  check "copy unrolled 150000 rejected" (!bigCopy.useRep && (Block.copy bigCopy matches .error _))
  check "set unrolled 150000 rejected" (!bigSet.useRep && (Block.set bigSet matches .error _))
  check "copy unrolled 4097 rejected" (Block.copy { bigCopy with n := 4097 } matches .error _)
  check "copy rep 150000 accepted" (Block.copy { bigCopy with repThreshold := 128 } matches .ok _)
  check "copy unrolled 4096 bytewise" <|
    (match Block.copy { bigCopy with n := 4096 } with
     | .ok v => v.prog.length == 2 * 4096
     | .error _ => false)
  check "set unrolled 4096 bytewise" <|
    (match Block.set { bigSet with n := 4096, fill := .imm 7 } with
     | .ok v => v.prog.length == 4096 + 1
     | .error _ => false)
  -- Generated sequences.
  check "copy 13 text" <| copyText { n := 13, src := ⟨.rsi, 0⟩, dst := ⟨.rdi, 16⟩ } ==
    "movq (%rsi), %rax\nmovq %rax, 16(%rdi)\nmovl 8(%rsi), %eax\nmovl %eax, 24(%rdi)\n" ++
    "movb 12(%rsi), %al\nmovb %al, 28(%rdi)"
  check "copy 0 empty" <| copyText { n := 0, src := ⟨.rsi, 0⟩, dst := ⟨.rdi, 0⟩ } == ""
  check "copy rep 0 empty" <|
    copyText { n := 0, src := ⟨.rsi, 0⟩, dst := ⟨.rdi, 0⟩, repThreshold := 0 } == ""
  check "copy 203 rep text" <| copyText { n := 203, src := ⟨.rbx, 8⟩, dst := ⟨.rsp, -16⟩ } ==
    "lea 8(%rbx), %rsi\nlea -16(%rsp), %rdi\nmovl $25, %ecx\nrep movsq\nmovl $3, %ecx\n" ++
    "rep movsb"
  check "copy 200 rep no tail" <| copyText { n := 200, src := ⟨.rsi, 0⟩, dst := ⟨.rdi, 0⟩ } ==
    "movl $25, %ecx\nrep movsq"
  check "copy 5 rep threshold 0" <|
    copyText { n := 5, src := ⟨.rsi, 0⟩, dst := ⟨.rdi, 0⟩, repThreshold := 0 } ==
    "movl $5, %ecx\nrep movsb"
  check "copy 127 unrolled" <|
    (match Block.copy { n := 127, src := ⟨.rsi, 0⟩, dst := ⟨.rdi, 0⟩ } with
     | .ok v => v.prog.length == 2 * (15 + 3) && v.clobbers == { gprs := [.rax] }
     | .error _ => false)
  check "copy 128 rep" <|
    (match Block.copy { n := 128, src := ⟨.rsi, 0⟩, dst := ⟨.rdi, 0⟩ } with
     | .ok v => v.prog.length == 2 && v.clobbers == { gprs := [.rsi, .rdi, .rcx] }
     | .error _ => false)
  check "set 11 imm text" <|
    setText { n := 11, dst := ⟨.rsp, -16⟩, fill := .imm 0xab, scratch := .r11 } ==
    "movq $-6076574518398440533, %r11\nmovq %r11, -16(%rsp)\nmovw %r11w, -8(%rsp)\n" ++
    "movb %r11b, -6(%rsp)"
  check "set 11 reg text" <| setText { n := 11, dst := ⟨.rsp, -16⟩, fill := .reg .rdx } ==
    "movq %rdx, -16(%rsp)\nmovw %dx, -8(%rsp)\nmovb %dl, -6(%rsp)"
  check "set 0 imm empty" <| setText { n := 0, dst := ⟨.rdi, 0⟩, fill := .imm 1 } == ""
  check "set 203 rep text" <| setText { n := 203, dst := ⟨.rsp, -16⟩, fill := .imm 0xab } ==
    "lea -16(%rsp), %rdi\nmovq $-6076574518398440533, %rax\nmovl $25, %ecx\nrep stosq\n" ++
    "movl $3, %ecx\nrep stosb"
  check "set 300 rep fill in rax" <|
    setText { n := 300, dst := ⟨.rdi, 0⟩, fill := .reg .rax } ==
    "movl $37, %ecx\nrep stosq\nmovl $4, %ecx\nrep stosb"
  check "set clobbers" <|
    (match Block.set { n := 11, dst := ⟨.rdi, 0⟩, fill := .reg .rdx },
        Block.set { n := 11, dst := ⟨.rdi, 0⟩, fill := .imm 3, scratch := .r9 },
        Block.set { n := 200, dst := ⟨.rdi, 0⟩, fill := .imm 3 } with
     | .ok a, .ok b, .ok c => a.clobbers == {} && b.clobbers == { gprs := [.r9] } &&
        c.clobbers == { gprs := [.rdi, .rcx, .rax] }
     | _, _, _ => false)
  check "rep8" (rep8 0xab == 0xabababababababab#64 && rep8 0 == 0#64 && rep8 1 == 0x0101010101010101#64)
  -- Aliasing: unrolled copy.
  let s : Addr := ⟨.rsi, 0⟩
  let d : Addr := ⟨.rdi, 0⟩
  check "copy: scratch = src rejected" !(copyOk { n := 8, src := s, dst := d, scratch := .rsi })
  check "copy: scratch = dst rejected" !(copyOk { n := 8, src := s, dst := d, scratch := .rdi })
  check "copy: scratch = rsp rejected" !(copyOk { n := 8, src := s, dst := d, scratch := .rsp })
  check "copy: src base = dst base accepted" <|
    copyOk { n := 8, src := ⟨.rsp, 0⟩, dst := ⟨.rsp, 16⟩, scratch := .rax }
  check "copy: scratch rcx accepted" <| copyOk { n := 8, src := s, dst := d, scratch := .rcx }
  check "copy: address rax, scratch r11 accepted" <|
    copyOk { n := 8, src := ⟨.rax, 0⟩, dst := ⟨.rdx, 0⟩, scratch := .r11 }
  -- Aliasing: rep copy (the scratch register is unused).
  let rep (src dst : Addr) : CopyArgs := { n := 300, src, dst, scratch := src.base }
  check "rep copy: src rsi, dst rdi accepted" (copyOk (rep s d))
  check "rep copy: src 0(%rsi), dst 8(%rsi) accepted" (copyOk (rep s ⟨.rsi, 8⟩))
  check "rep copy: src 8(%rsi), dst rsi rejected" !(copyOk (rep ⟨.rsi, 8⟩ ⟨.rsi, 0⟩))
  check "rep copy: src rbx, dst rsi rejected" !(copyOk (rep ⟨.rbx, 0⟩ ⟨.rsi, 0⟩))
  check "rep copy: src rdi, dst rsi rejected" !(copyOk (rep d s))
  check "rep copy: src rdi accepted" (copyOk (rep d ⟨.rbx, 0⟩))
  check "rep copy: src rcx, dst rcx accepted" (copyOk (rep ⟨.rcx, 0⟩ ⟨.rcx, 512⟩))
  check "rep copy: src rsp, dst rsp accepted" (copyOk (rep ⟨.rsp, 0⟩ ⟨.rsp, 512⟩))
  check "rep copy: dst 8(%rdi) accepted" (copyOk (rep s ⟨.rdi, 8⟩))
  -- Aliasing: set.
  check "set: imm scratch = dst rejected" <|
    !(setOk { n := 8, dst := ⟨.rdx, 0⟩, fill := .imm 1, scratch := .rdx })
  check "set: imm scratch = rsp rejected" <|
    !(setOk { n := 8, dst := ⟨.rdx, 0⟩, fill := .imm 1, scratch := .rsp })
  check "set: fill = dst register accepted" <|
    setOk { n := 8, dst := ⟨.rdx, 0⟩, fill := .reg .rdx }
  check "set: reg fill ignores scratch" <|
    setOk { n := 8, dst := ⟨.rdx, 0⟩, fill := .reg .rax, scratch := .rdx }
  let rs (dst : Addr) (fill : Fill) : SetArgs := { n := 300, dst, fill }
  check "rep set: fill rdi rejected" !(setOk (rs ⟨.rbx, 0⟩ (.reg .rdi)))
  check "rep set: fill rdi, dst 0(%rdi) accepted" (setOk (rs d (.reg .rdi)))
  check "rep set: fill rdi, dst 8(%rdi) rejected" !(setOk (rs ⟨.rdi, 8⟩ (.reg .rdi)))
  check "rep set: fill rax accepted" (setOk (rs ⟨.rbx, 0⟩ (.reg .rax)))
  check "rep set: fill rcx accepted" (setOk (rs ⟨.rbx, 0⟩ (.reg .rcx)))
  check "rep set: dst rax accepted" (setOk (rs ⟨.rax, 0⟩ (.imm 7)))
  check "rep set: dst rcx accepted" (setOk (rs ⟨.rcx, 0⟩ (.reg .rdx)))
  -- Ranges.
  check "copy: alignment 0 rejected" !(copyOk { n := 8, align := 0, src := s, dst := d })
  check "copy: 2 GiB rejected" !(copyOk { n := 2 ^ 31, src := s, dst := d })
  check "copy: displacement range" <|
    copyOk { n := 16, src := ⟨.rsi, 2 ^ 31 - 17⟩, dst := ⟨.rdi, -2 ^ 31⟩ } &&
    !(copyOk { n := 16, src := ⟨.rsi, 2 ^ 31 - 16⟩, dst := d }) &&
    !(copyOk { n := 16, src := s, dst := ⟨.rdi, -2 ^ 31 - 1⟩ })
  check "set: displacement range" !(setOk { n := 16, dst := ⟨.rdi, 2 ^ 31⟩, fill := .imm 0 })
  -- Every form passes the program checker.
  let c1 : CopyArgs := { n := 13, src := ⟨.rsi, 0⟩, dst := ⟨.rdi, 16⟩ }
  let c2 : CopyArgs :=
    { n := 203, src := ⟨.rbx, 8⟩, dst := ⟨.rsp, -16⟩, align := 8, misaligned := false }
  let s1 : SetArgs := { n := 11, dst := ⟨.rsp, -16⟩, fill := .imm 0xab, scratch := .r11 }
  let s2 : SetArgs := { n := 11, dst := ⟨.rsp, -16⟩, fill := .reg .r12 }
  let s3 : SetArgs := { n := 203, dst := ⟨.r13, 4⟩, fill := .reg .r12 }
  let forms : List Fragment :=
    [c1, c2].filterMap
      (fun a => match Block.copy a with | .ok v => some v.toFragment | .error _ => none) ++
    [s1, s2, s3].filterMap
      (fun a => match Block.set a with | .ok v => some v.toFragment | .error _ => none)
  check "forms" (forms.length == 5)
  for f in forms do
    check s!"checker: {text f.prog}" (inFunction f).check.isEmpty

end BlockTests
