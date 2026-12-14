/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm
import Kraken.X64.Parser

/-!
# Peephole pass tests (`lake test`)

* **The rules**: each rule fires on a small function, and does not when its side condition
  fails (a live flag, a label in between, an escaping code address).
* **The refusals** (`Peephole.analyse`): regions whose labels are referred to other than as
  direct branch targets, or with opaque bytes, are left unchanged; the status flags stay live
  at calls of local labels and at returns of local functions.
* **The differential test** (PLAN, Testing item 5): random functions made of the instructions
  the pass rewrites, other register instructions, forward jumps, labels, stack loads and stores
  (stops) and a final `ret`, are run under Kraken's semantics (`Executable.step`, at Kraken's
  `Program.fakeLayout`, which gives the original and the output different layouts) from random
  states, before and after `Peephole.optimise`. At every stop the two runs reach, in order, the
  stops must be the same stop site (the original's directive index, the output's mapped back
  through the plan's blocks) and the states must agree on everything the observation relation
  compares (all of it, except the status flags at `ret` under `Config.abiRet`); and
  both runs must return. The test also requires most functions to change, so that it exercises
  the rules.
-/

open X86Asm VerifiedAsm X86Asm.Peephole
open Kraken.X64.Parser

namespace PeepholeTests

abbrev T := StateT (Array String) IO

def expect (name : String) (ok : Bool) : T Unit :=
  unless ok do modify (·.push s!"peephole: {name}")

/-! ## The rules -/

def ins (i : RInstr) : Directive := .instr i.toInstr
def r64 (r : Reg64) : Reg .W64 := .low r .W64
def r32 (r : Reg64) : Reg .W32 := .low r .W32
def ret : Directive := .instr (.regular .W64 .W64 .ret false)

def kr (p : _root_.Program) : List Item := p.map (Item.kraken (A := x86_64))

def fn (p : _root_.Program) (data : List Item := []) (binding : Binding := .global)
    (ext : List String := []) : X86Asm.Program :=
  { sections := [{ name := .text, items := .kraken (.label "f") :: kr p }] ++
      (if data.isEmpty then [] else [{ name := .rodata, items := data }]),
    symbols := { name := "f", binding, type := .function, definition := some (.atLabel (.bytes 0)) } ::
      ext.map fun n => { name := n } }

/-- Two global functions `f` and `g`, `g` after `f`. -/
def fns (pf pg : List Item) (data : List Item := []) : X86Asm.Program :=
  let sym := fun n => ({ name := n, type := .function, definition := some (.atLabel (.bytes 0)) } : Symbol)
  { sections := [{ name := .text, items := .kraken (.label "f") :: pf ++ .kraken (.label "g") :: pg }] ++
      (if data.isEmpty then [] else [{ name := .rodata, items := data }]),
    symbols := [sym "f", sym "g"] }

def same (p : X86Asm.Program) (cfg : Config := {}) : Bool :=
  match check {} p with
  | .ok c => (peephole c cfg).program.print {} == p.print {}
  | .error _ => false

def has (s t : String) : Bool := (s.splitOn t).length > 1

/-- The program passes `check`, the pass refuses it, and `peephole` returns it unchanged. -/
def refused (p : X86Asm.Program) : Bool :=
  (match check {} p with | .ok _ => true | .error _ => false) && refusesAll p && same p

/-- The program passes `check`, its text contains `t`, and after `peephole` it does not: a
rewrite occurred. -/
def rewritten (p : X86Asm.Program) (t : String) (cfg : Config := {}) : Bool :=
  match check {} p with
  | .ok c => has (p.print {}) t && !has ((peephole c cfg).program.print {}) t
  | .error _ => false

/-- `rewritten` with the text first. -/
def drops (t : String) (p : X86Asm.Program) (cfg : Config := {}) : Bool := rewritten p t cfg

/-- The program passes `check`, its text does not contain `t`, and after `peephole` it does: a
rewrite occurred. -/
def yields (t : String) (p : X86Asm.Program) (cfg : Config := {}) : Bool :=
  match check {} p with
  | .ok c => !has (p.print {}) t && has ((peephole c cfg).program.print {}) t
  | .error _ => false

/-- `yields` for another target. -/
def yieldsFor (t : Target) (s : String) (p : X86Asm.Program) : Bool :=
  match check t p with
  | .ok c => !has (p.print {}) s && has ((peephole c {}).program.print {}) s
  | .error _ => false

/-- For target `t`: the output keeps `keep` (in the input too) and gains `t'` (not in the input):
a rewrite elsewhere in the function, with `keep` untouched. -/
def keepsYields (t : Target) (keep t' : String) (p : X86Asm.Program) : Bool :=
  match check t p with
  | .ok c =>
    let i := p.print {}
    let o := (peephole c {}).program.print {}
    has i keep && has o keep && !has i t' && has o t'
  | .error _ => false

/-- `same` for another target. -/
def sameFor (t : Target) (p : X86Asm.Program) : Bool :=
  match check t p with
  | .ok c => (peephole c {}).program.print {} == p.print {}
  | .error _ => false

def ruleTests : T Unit := do
  expect "mov $0 -> xor" (yields "xorl %eax, %eax" (fn ⸨prog| movl $0, %eax; ret ⸩))
  expect "movq $0 -> xorl" (yields "xorl %eax, %eax" (fn ⸨prog| movq $0, %rax; ret ⸩))
  expect "mov $0 kept: flags live" (same (fn ⸨prog|
    cmpq %rdi, %rsi; movl $0, %eax; je .L1; .L1: ret ⸩))
  expect "mov $0 kept: flags live at ret without abiFlags"
    (same (fn ⸨prog| movl $0, %eax; ret ⸩) { abiFlags := false })
  expect "cmp $0 -> test" (yields "testq %rdi, %rdi"
    (fn ⸨prog| cmpq $0, %rdi; je .L1; .L1: ret ⸩))
  expect "cmp $0 kept: AF live at a store" (same (fn ⸨prog|
    cmpq $0, %rdi; movq %rax, -8(%rsp); ret ⸩))
  expect "add $1 -> inc (size)" (yields "incq %rax"
    (fn ⸨prog| addq $1, %rax; ret ⸩) { size := true })
  expect "add $1 kept without size" (same (fn ⸨prog| addq $1, %rax; ret ⸩))
  expect "sub $1 -> dec (size)" (yields "decl %ecx"
    (fn ⸨prog| subl $1, %ecx; ret ⸩) { size := true })
  expect "add $1 kept: CF live" (same (fn ⸨prog| addq $1, %rax; jc .L1; .L1: ret ⸩)
    { size := true })
  expect "add $-1 -> dec (size)" (yields "decq %rax"
    (fn ⸨prog| addq $-1, %rax; ret ⸩) { size := true })
  expect "mov; add -> lea" (yields "lea (%rsi,%rdi,1), %rax"
    (fn ⸨prog| movq %rsi, %rax; addq %rdi, %rax; ret ⸩))
  expect "mov; add $k -> lea" (yields "lea 16(%rsi), %rax"
    (fn ⸨prog| movq %rsi, %rax; addq $16, %rax; ret ⸩))
  expect "shl; add -> lea" (yields "lea (%rdi,%rax,8), %rax"
    (fn ⸨prog| shlq $3, %rax; addq %rdi, %rax; ret ⸩))
  expect "movl; addl -> leal" (yields "(%rsi,%rdi,1), %eax"
    (fn ⸨prog| movl %esi, %eax; addl %edi, %eax; ret ⸩))
  expect "movl; addl $k -> leal" (yields "16(%rsi), %eax"
    (fn ⸨prog| movl %esi, %eax; addl $16, %eax; ret ⸩))
  expect "shll; addl -> leal" (yields "(%rdi,%rax,4), %eax"
    (fn ⸨prog| shll $2, %eax; addl %edi, %eax; ret ⸩))
  expect "movl; addl kept: flags live" (same (fn ⸨prog|
    movl %esi, %eax; addl %edi, %eax; jc .L1; .L1: ret ⸩))
  expect "mov; add kept: d = b" (same (fn ⸨prog| movq %rsi, %rax; addq %rax, %rax; ret ⸩))
  expect "mov; add kept: flags live" (same (fn ⸨prog|
    movq %rsi, %rax; addq %rdi, %rax; jz .L1; .L1: ret ⸩))
  expect "mov r, r deleted" (drops "movq %rbx" (fn ⸨prog| movq %rbx, %rbx; ret ⸩))
  expect "movl r, r after a 32-bit write deleted" (drops "movl %eax, %eax" (fn ⸨prog|
    movl %edx, %eax; movl %eax, %eax; ret ⸩))
  expect "movl r, r kept alone" (same (fn ⸨prog| movl %eax, %eax; ret ⸩))
  -- ADX and BMI2 forms are not `RInstr`s: each is a stop, with every flag live before it
  -- (`adcx`/`adox` read CF/OF), and windows on either side are still rewritten.
  let adxBmi2 : Target := { features := [.adx, .bmi2] }
  expect "mov $0 kept before adcx: CF read" (sameFor adxBmi2 (fn ⸨prog|
    movl $0, %eax; adcxq %rbx, %rcx; ret ⸩))
  expect "mov $0 kept before adox: OF read" (sameFor adxBmi2 (fn ⸨prog|
    movl $0, %eax; adoxl %ebx, %ecx; ret ⸩))
  expect "mov $0 kept before mulx (a stop)" (sameFor adxBmi2 (fn ⸨prog|
    movl $0, %eax; mulxq %rbx, %rcx, %rsi; ret ⸩))
  -- In one function: the `mov $0` before `adcx`/`adox` stays (CF/OF live), the one after is
  -- rewritten, so the pass stops at the ADX instruction rather than skipping the function.
  expect "mov $0 kept before adcx, rewritten after it" (keepsYields adxBmi2 "movl $0, %eax"
    "xorl %edx, %edx" (fn ⸨prog| movl $0, %eax; adcxq %rbx, %rcx; movl $0, %edx; ret ⸩))
  expect "mov $0 kept before adox, rewritten after it" (keepsYields adxBmi2 "movl $0, %eax"
    "xorl %edx, %edx" (fn ⸨prog| movl $0, %eax; adoxl %ebx, %ecx; movl $0, %edx; ret ⸩))
  expect "mov $0 after rorx -> xor" (yieldsFor adxBmi2 "xorl %eax, %eax" (fn ⸨prog|
    rorxq $3, %rbx, %rcx; movl $0, %eax; ret ⸩))
  expect "mov $0 after shlx -> xor" (yieldsFor adxBmi2 "xorl %eax, %eax" (fn ⸨prog|
    shlxl %ebx, %ecx, %esi; movl $0, %eax; ret ⸩))
  -- The scalar SSE forms are not `RInstr`s: each is a stop (every flag live before it), and
  -- windows on either side are still rewritten. `ucomisd` writes the flags, `cvttsd2si` a
  -- general-purpose register: no window spans them.
  expect "mov $0 kept before ucomisd (a stop)" (same (fn ⸨prog|
    movl $0, %eax; ucomisd %xmm0, %xmm1; ret ⸩))
  expect "mov $0 kept before ucomisd, rewritten after it" (keepsYields {} "movl $0, %eax"
    "xorl %edx, %edx" (fn ⸨prog| movl $0, %eax; ucomisd %xmm0, %xmm1; movl $0, %edx; ret ⸩))
  expect "mov $0 kept before ja after comiss" (same (fn ⸨prog|
    comiss %xmm0, %xmm1; movl $0, %eax; ja .L1; .L1: ret ⸩))
  expect "mov; add kept across cvttsd2si" (same (fn ⸨prog|
    movq %rsi, %rax; cvttsd2si %xmm0, %rax; addq %rdi, %rax; ret ⸩))
  expect "mov; add kept across cvtsi2sd and addsd" (same (fn ⸨prog|
    movq %rsi, %rax; cvtsi2sdq %rax, %xmm0; addsd %xmm0, %xmm0; addq %rdi, %rax; ret ⸩))
  expect "jmp to the next label deleted" (drops "jmp" (fn ⸨prog| jmp .L1; .L1: ret ⸩))
  expect "jcc over jmp inverted" (yields "jne .L2" (fn ⸨prog|
    testq %rdi, %rdi; je .L1; jmp .L2; .L1: movl $1, %eax; .L2: ret ⸩))
  expect "no window across .loc" (same
    { fn ⸨prog| ret ⸩ with
      sections := [{ name := .text, items := [.kraken (.label "f"),
        .kraken (.instr (RInstr.mov .W64 (.low .rsi .W64) (.reg (.low .rax .W64))).toInstr),
        .loc 1 2 3,
        .kraken (.instr (RInstr.alu .add .W64 (.low .rsi .W64) (.reg (.low .rdi .W64))).toInstr),
        .kraken (.instr (.regular .W64 .W64 .ret false))]}],
      files := ["a.c"] })
  -- A comment means nothing: the window goes on across it, and the comment comes before the
  -- replacement.
  let items : List Item := match kr ⸨prog| movq %rsi, %rax; addq %rdi, %rax; ret ⸩ with
    | [m, a, r] => [.kraken (.label "f"), m, .comment "between", a, .comment "after", r]
    | _ => []
  let commented : X86Asm.Program :=
    { fn ⸨prog| ret ⸩ with sections := [{ name := .text, items }] }
  expect "a window across a comment" (yields "lea (%rsi,%rdi,1), %rax" commented)
  expect "a window across a comment: the comment before the replacement" (match check {} commented with
    | .ok c => has ((peephole c).program.print {}) "\t# between\n\tlea (%rsi,%rdi,1), %rax\n\t# after\n\tret"
    | .error _ => false)
  -- A data word with the distance between two code labels: the code's numeric layout escapes.
  expect "escaping code address: no change" (same (fn ⸨prog|
    .L0: movl $0, %eax; .L9: ret ⸩
    [.kraken (.label ".Ltab"), .kraken (.word 4 (.sub (.label ".L9") (.label ".L0")))]))

/-- Entry `k` of a jump table at `.Ltab`, as `Jump.Table` emits it: `.long l + 4k - .`. -/
def entry (l : Label) (k : Nat := 0) : Item :=
  .kraken (.word 4 (.sub (.add (.label l) (.int64 (.ofNat (4 * k)))) .before_current_instruction))

def refusalTests : T Unit := do
  -- The flags at calls and returns.
  expect "local function: flags live at its ret" (same (fn ⸨prog| movl $0, %eax; ret ⸩
    (binding := .local)))
  expect "call of a local label: flags live, and the global's ret too" (same (fn ⸨prog|
    movl $0, %eax; call .Lh; movl $0, %ecx; ret; .Lh: ret ⸩))
  expect "call of an external function: flags dead" (yields "xorl %eax, %eax" (fn ⸨prog|
    movl $0, %eax; call g@PLT; ret ⸩ (ext := ["g"])))
  -- A call through a name's GOT slot (`CodeModel.call`'s form for a preemptible name) names its
  -- target: an ABI call of an external function, not an indirect call.
  expect "GOT call of an external function: flags dead" (yields "xorl %eax, %eax" (fn ⸨prog|
    movl $0, %eax; call *h@GOTPCREL(%rip); ret ⸩ (ext := ["h"])))
  expect "GOT call: not an indirect branch, flags dead at g's ret" (yields "xorl %eax, %eax"
    { fns (kr ⸨prog| call *h@GOTPCREL(%rip); ret ⸩) (kr ⸨prog| movl $0, %eax; ret ⸩) with
      symbols := (fns [] []).symbols ++ [{ name := "h" }] })
  expect "GOT jump into g from a local helper: flags live at g's ret" (same (fns
    (kr ⸨prog| cmpq %rsi, %rdx; call .Lh; setb %al; movzbl %al, %eax; ret; .Lh: jmp *g@GOTPCREL(%rip) ⸩)
    (kr ⸨prog| movl $0, %eax; ret ⸩)))
  -- Codex (PR #20): a GOT jump through an undefined name the linker may alias to `g` (`h = g`).
  expect "GOT jump through an undefined name: flags live at g's ret" (same
    { fns (kr ⸨prog| cmpq %rsi, %rdx; call .Lh; setb %al; movzbl %al, %eax; ret;
        .Lh: jmp *h@GOTPCREL(%rip) ⸩) (kr ⸨prog| movl $0, %eax; ret ⸩) with
      symbols := (fns [] []).symbols ++ [{ name := "h" }] })
  -- Codex (PR #20 round 3): a direct jump to an undefined name, which the linker may bind to `g`.
  expect "direct jump to an undefined name: flags live at g's ret" (same
    { fns (kr ⸨prog| cmpq %rsi, %rdx; call .Lh; setb %al; movzbl %al, %eax; ret;
        .Lh: jmp h@PLT ⸩) (kr ⸨prog| movl $0, %eax; ret ⸩) with
      symbols := (fns [] []).symbols ++ [{ name := "h" }] })
  -- Codex (PR #20 round 4): a jump to a name defined here that may still be replaced: weak (the
  -- linker may replace it by an alias `h = g`), or preemptible under `pic`.
  let viaH := fun (b : Binding) =>
    let p := fns (kr ⸨prog| cmpq %rsi, %rdx; call .Lh; setb %al; movzbl %al, %eax; ret;
        .Lh: jmp h@PLT ⸩) (kr ⸨prog| movl $0, %eax; ret ⸩)
    let text : Section := ⟨.text, Item.kraken (.label "h") :: kr ⸨prog| ret ⸩⟩
    let hs : Symbol := { name := "h", binding := b, type := .function, definition := some (.atLabel (.bytes 0)) }
    ({ p with sections := p.sections ++ [text], symbols := p.symbols ++ [hs] } : X86Asm.Program)
  expect "a jump to a weak definition: flags live at g's ret" (same (viaH .weak))
  expect "a jump to a preemptible definition under pic: flags live at g's ret"
    (sameFor { codeModel := .pic } (viaH .global))
  -- A region holding a plain `jmp h` to a replaceable `h` is left alone, even inside `h` itself.
  let selfJ := fun (b : Binding) =>
    let text : Section := ⟨.text, Item.kraken (.label "h") :: kr ⸨prog| movq %rbx, %rbx; jmp h ⸩⟩
    let hs : Symbol := { name := "h", binding := b, type := .function, definition := some (.atLabel (.bytes 0)) }
    ({ sections := [text], symbols := [hs] } : X86Asm.Program)
  expect "a jump to a weak h inside h: the region is kept" (same (selfJ .weak))
  expect "a jump to a global h inside h: the self-move goes" (drops "movq %rbx, %rbx" (selfJ .global))
  expect "a jump to a global definition in an executable: flags dead at g's ret"
    (yields "xorl %eax, %eax" (viaH .global))
  -- Codex (PR #20 round 5): a call of a name that does not bind locally and is not an ABI callee
  -- (a weak `.notype` `h`, which the linker may bind to `g`): its caller may read the flags
  -- after the return, so `g`'s `ret` keeps them.
  let callH := fun (t : SymType) (read : Bool) =>
    let p := fns (if read then kr ⸨prog| cmpq %rsi, %rdx; call h; setb %al; movzbl %al, %eax; ret ⸩
      else kr ⸨prog| cmpq %rsi, %rdx; call h; ret ⸩) (kr ⸨prog| movl $0, %eax; ret ⸩)
    let text : Section := ⟨.text, Item.kraken (.label "h") :: kr ⸨prog| ret ⸩⟩
    let hs : Symbol := { name := "h", binding := .weak, type := t, definition := some (.atLabel (.bytes 0)) }
    ({ p with sections := p.sections ++ [text], symbols := p.symbols ++ [hs] } : X86Asm.Program)
  expect "a call of a weak .notype h: flags live at g's ret" (same (callH .notype true))
  -- The control is ABI-conforming: nothing reads the flags after the ABI call of `h`.
  expect "a call of a weak function h: flags dead at g's ret"
    (yields "xorl %eax, %eax" (callH .function false))
  -- Codex (PR #20 round 6): flags returned by `g` forwarded through a private helper
  -- (`.Lh: call g; ret`, whose `ret` keeps the flags) to a caller that reads CF; and through a
  -- global function `g2` that only a forwarding helper calls (two rounds of the fixed point).
  expect "flags forwarded through a helper: flags live at g's ret" (same (fns
    (kr ⸨prog| cmpq %rsi, %rdx; call .Lh; setb %al; movzbl %al, %eax; ret; .Lh: call g; ret ⸩)
    (kr ⸨prog| movl $0, %eax; ret ⸩)))
  let chain :=
    let p := fns (kr ⸨prog| cmpq %rsi, %rdx; call .Lh; setb %al; movzbl %al, %eax; ret; .Lh: call g2; ret ⸩)
      (kr ⸨prog| movl $0, %eax; ret ⸩)
    let text : Section := ⟨.text, Item.kraken (.label "g2") :: kr ⸨prog| call g; ret ⸩⟩
    let s2 : Symbol := { name := "g2", type := .function, definition := some (.atLabel (.bytes 0)) }
    ({ p with sections := p.sections ++ [text], symbols := p.symbols ++ [s2] } : X86Asm.Program)
  expect "flags forwarded through g2 and a helper: flags live at g's ret" (same chain)
  -- The same through an undefined name, which the linker may bind to `g` (`h = g`).
  expect "flags of an undefined h forwarded through a helper: flags live at g's ret" (same
    { fns (kr ⸨prog| cmpq %rsi, %rdx; call .Lh; setb %al; movzbl %al, %eax; ret; .Lh: call h@PLT; ret ⸩)
        (kr ⸨prog| movl $0, %eax; ret ⸩) with
      symbols := (fns [] []).symbols ++ [{ name := "h" }] })
  -- Codex (PR #20 round 7): `call g; call h; setb` with `h` an ABI callee that forwards CF
  -- (`h: ret`, here or elsewhere): the flags live after `call h` are live before it too.
  let twoCalls := fun (read : Bool) (hHere : Bool) =>
    let p := fns (match read, hHere with
      | true, true => kr ⸨prog| cmpq %rsi, %rdx; call g; call h; setb %al; movzbl %al, %eax; ret ⸩
      | true, false => kr ⸨prog| cmpq %rsi, %rdx; call g; movl $0, %ecx; call h@PLT; setb %al; movzbl %al, %eax; ret ⸩
      | false, _ => kr ⸨prog| cmpq %rsi, %rdx; call g; call h; ret ⸩) (kr ⸨prog| movl $0, %eax; ret ⸩)
    let text : Section := ⟨.text, Item.kraken (.label "h") :: kr ⸨prog| ret ⸩⟩
    let hs : Symbol := if hHere then { name := "h", type := .function, definition := some (.atLabel (.bytes 0)) }
      else { name := "h" }
    ({ p with sections := p.sections ++ (if hHere then [text] else []), symbols := p.symbols ++ [hs] } : X86Asm.Program)
  expect "call g; call h; setb with h here: flags live at g's ret" (same (twoCalls true true))
  -- With `h` elsewhere the live `call h@PLT` clears every `abiRet` anyway; the `movl $0, %ecx`
  -- before it must stay too: the flags `setb` reads may be the ones `h` was called with.
  expect "call g; movl $0; call h; setb with h elsewhere: everything kept" (same (twoCalls true false))
  expect "call g; call h; ret: flags dead at g's ret" (yields "xorl %eax, %eax" (twoCalls false true))
  -- Codex (PR #20 round 8): a chain of 70 backward jumps to a flag read in `f`, which the
  -- planner's liveness needs more than 64 passes for; with the all-live fallback the `call g`
  -- in the same chunk would count as live and clear `g`.
  let jmpTo := fun (l : String) => Item.kraken (A := x86_64) (.instr
    (_root_.Instr.regular .W64 .W64 (.jmp (.rel (ConstExpr.sub (.label l) .after_current_instruction)) false) false))
  let chainItems := (List.range 70).flatMap fun i =>
    [Item.kraken (A := x86_64) (.label s!".Lc{i + 1}"), jmpTo s!".Lc{i}"]
  expect "70 backward jumps beside call g; ret: flags dead at g's ret" (yields "xorl %eax, %eax"
    (fns (kr ⸨prog| call g; ret; .Lc0: setb %al; ret ⸩ ++ chainItems) (kr ⸨prog| movl $0, %eax; ret ⸩)))
  expect "a call of g whose caller returns at once: flags dead at g's ret"
    (yields "xorl %eax, %eax" (fns (kr ⸨prog| cmpq %rsi, %rdx; call g; ret ⸩)
      (kr ⸨prog| movl $0, %eax; ret ⸩)))
  expect "a direct call of an undefined name: flags still dead at g's ret" (yields "xorl %eax, %eax"
    { fns (kr ⸨prog| call h@PLT; ret ⸩) (kr ⸨prog| movl $0, %eax; ret ⸩) with
      symbols := (fns [] []).symbols ++ [{ name := "h" }] })
  -- Codex (PR #20): a helper at the end of `.text` falls through into `g` in `.text.g`, where
  -- the linker may place it; with a `ret` there, `g`'s `ret` ignores the flags.
  let split := fun (tail : List Item) =>
    let p := fns [] []
    let text : Section := ⟨.text, Item.kraken (.label "f") ::
      kr ⸨prog| cmpq %rsi, %rdx; call .Lh; setb %al; movzbl %al, %eax; ret ⸩ ++
      Item.kraken (.label ".Lh") :: tail⟩
    let sec : Section := ⟨.custom ".text.g" { exec := true },
      Item.kraken (.label "g") :: kr ⸨prog| movl $0, %eax; ret ⸩⟩
    ({ p with sections := [text, sec] } : X86Asm.Program)
  expect "a section that falls through its end: flags live at the next section's ret"
    (same (split (kr ⸨prog| nop ⸩)))
  expect "sections that end in ret: flags dead at g's ret"
    (yields "xorl %eax, %eax" (split (kr ⸨prog| ret ⸩)))
  expect "a function something falls into: flags live at its ret" (same (fns
    (kr ⸨prog| movl %eax, %eax ⸩) (kr ⸨prog| movl $0, %ecx; ret ⸩)))
  expect "a function entered by a jump from another: flags live at its ret" (same (fns
    (kr ⸨prog| jmp .Lg ⸩) (kr ⸨prog| .Lg: movl $0, %ecx; ret ⸩)))
  expect "a function after one that returns: flags dead at its ret" (yields "xorl %ecx, %ecx" (fns
    (kr ⸨prog| ret ⸩) (kr ⸨prog| movl $0, %ecx; ret ⸩)))
  -- Code labels referred to other than as direct branch targets: the whole program is refused.
  -- Each fixture passes `check`, and `g` has a self-move the pass would delete otherwise.
  let g := kr ⸨prog| movq %rbx, %rbx; ret ⸩
  expect "control: g's self-move is deleted" (rewritten (fns (kr ⸨prog| ret ⸩) g) "movq %rbx")
  expect "jump table: the program is refused" (refused (fns
    (kr ⸨prog| movq %rbx, %rbx; .L1: ret; .L2: ret ⸩) g
    [.kraken (.label ".Ltab"), entry ".L1", entry ".L2" 1]))
  expect "a PC-relative word not at its table's offset: the program is refused" (refused (fns
    (kr ⸨prog| .L1: ret ⸩) g [.kraken (.label ".Ltab"), entry ".L1" 1]))
  expect "lea of a code label: the program is refused" (refused (fns
    (kr ⸨prog| leaq .L1(%rip), %rax; .L1: ret ⸩) g))
  expect "a data word naming a code label: the program is refused" (refused (fns
    (kr ⸨prog| .L1: ret ⸩) g [.kraken (.word 8 (.label ".L1"))]))
  expect "a PC-relative word naming a code label: the program is refused" (refused (fns
    (kr ⸨prog| .L1: ret ⸩) g [.kraken (.word 4 (.sub (.label ".L1") .before_current_instruction))]))
  expect "a read of code bytes: the program is refused" (refused (fns
    (kr ⸨prog| movzbl .L1(%rip), %eax; .L1: ret ⸩) g))
  expect "two code labels' addresses compared: the program is refused" (refused (fns
    (kr ⸨prog| leaq .L1(%rip), %rax; leaq .L2(%rip), %rcx; .L1: nop; .L2: cmpq %rax, %rcx; ret ⸩) g))
  expect "a branch to a label plus an offset: the program is refused" (refusesAll (fn [
    .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.add (.label ".L1") (.int64 1))
      .after_current_instruction)) false) false),
    .label ".L1", ins (.mov .W64 (r64 .rbx) (.reg (r64 .rbx))), ret]))
  expect "a code label plus an offset in data: the program is refused" (refusesAll (fns
    (kr ⸨prog| .L1: ret ⸩) g [.kraken (.word 8 (.add (.label ".L1") (.int64 1)))]))
  expect "a difference of code labels of two functions: the program is refused" (refusesAll (fns
    (kr ⸨prog| .La: ret ⸩) (kr ⸨prog| .Lb: movq %rbx, %rbx; ret ⸩)
    [.kraken (.word 4 (.sub (.label ".Lb") (.label ".La")))]))
  -- Codex round 2: an alias just before `g:` names `g`'s bytes.
  expect "a read through an alias before a function: the program is refused" (refused (fns
    (kr ⸨prog| movzbl .Lalias(%rip), %eax; ret; .Lalias: ⸩) g))
  -- Codex round 2 (round 4: in `.rodata`, with a deletable instruction inside the distance).
  expect "a difference of code labels in one function: the program is refused" (refused (fns
    (kr ⸨prog| movq %rbx, %rbx; ret ⸩) (kr ⸨prog| movq %rbx, %rbx; .Lafter: ret ⸩)
    [.kraken (.word 4 (.sub (.label ".Lafter") (.label "g")))]))
  -- Codex round 2: raw bytes may encode a jump into another function.
  expect "opaque bytes in code: the program is refused" (refused (fns
    (kr ⸨prog| ret ⸩ ++ [Item.kraken (.byteArray ⟨#[0xeb, 0x04]⟩)])
    (kr ⸨prog| movl %esi, %eax; addl %edi, %eax; ret ⸩)))
  -- Codex round 3: an alias followed by alignment that emits nothing (`.Lalias` is at offset
  -- 8, so an 8-byte alignment adds no padding).
  expect "an alias across an alignment: the program is refused" (refused (fns
    (kr ⸨prog| movzbl .Lalias(%rip), %eax; ret; .Lalias: ⸩ ++ [Item.align 3 .explicit]) g))
  -- Codex round 3: an alias at the end of a `.text` fragment, another executable section in
  -- between, `g` in the next `.text` fragment.
  let extra : SectionName := .custom ".text.extra" { exec := true }
  let frag := fns (kr ⸨prog| movzbl .Lalias(%rip), %eax; ret; .Lalias: ⸩) []
  let frag : X86Asm.Program := { frag with
    sections := frag.sections ++ [⟨extra, Item.kraken (.label "h") :: kr ⸨prog| ret ⸩⟩,
      ⟨.text, Item.kraken (.label "g2") :: g⟩],
    symbols := frag.symbols ++ ["h", "g2"].map fun n =>
      { name := n, type := .function, definition := some (.atLabel (.bytes 0)) } }
  expect "an alias across section fragments: the program is refused" (refused frag)
  -- Codex round 3: `.long g - .` read directly as a value.
  expect "a PC-relative word read as a value: the program is refused" (refused (fns
    (kr ⸨prog| movl .Ltab(%rip), %eax; ret ⸩) g
    [.kraken (.label ".Ltab"), .kraken (.word 4 (.sub (.label "g") .before_current_instruction))]))
  -- Codex round 3: a two-byte read through an alias spanning into the next function.
  expect "a wide read through an alias: the program is refused" (refused (fns
    (kr ⸨prog| movzwl .Lalias(%rip), %eax; ret; .Lalias: nop ⸩) g))
  -- Codex round 4: an absolute numeric load (`f` at 0x401000 in a non-PIE image reads itself).
  expect "an absolute numeric memory operand: the program is refused" (refused (fns
    (kr ⸨prog| movq %rbx, %rbx; movzbl 0x401000, %eax; ret ⸩) g))
  -- A `%fs:`-relative operand (the stack protector's canary) is not an address in the image.
  expect "a %fs:-relative load: rewritten" (rewritten (fns
    (kr ⸨prog| movq %rbx, %rbx; movq %fs:40, %rax; ret ⸩) g) "movq %rbx")
  -- Codex (PR #20 round 2): a `%gs:`-relative operand with a plain label is still an image
  -- address (with a zero `%gs` base, `.Lanchor-256` may reach another section).
  let anchor :=
    let base := fns (kr ⸨prog| movq %rbx, %rbx; movzbl %gs:.Lanchor-256, %eax; ret ⸩) g
    let dat : Section :=
      ⟨.data, [.kraken (.label ".Lanchor"), .kraken (.word 8 (ConstExpr.int64 0))]⟩
    ({ base with sections := base.sections ++ [dat] } : X86Asm.Program)
  expect "a %gs:-relative label minus an offset: the program is refused" (refused anchor)
  -- Codex (PR #20 round 4): `%gs:x@dtpoff` is a module offset, not a thread-pointer offset.
  let dtp :=
    let base := fns (kr ⸨prog| movq %rbx, %rbx; movl %gs:x@dtpoff, %eax; ret ⸩) g
    let tdata : Section := ⟨.tdata, [Item.align 3 .explicit, .kraken (.label "x"), .kraken (.word 8 (ConstExpr.int64 0))]⟩
    let xs : Symbol := { name := "x", binding := .local, type := .tlsObject, definition := some (.atLabel (.bytes 8) 3) }
    ({ base with sections := base.sections ++ [tdata], symbols := base.symbols ++ [xs] } : X86Asm.Program)
  expect "a %gs:x@dtpoff operand: the program is refused"
    ((match check { codeModel := .pic } dtp with | .ok _ => true | .error _ => false) &&
      refusesAll dtp && sameFor { codeModel := .pic } dtp)
  -- Codex round 4: a data word whose addend points from `.rodata` back into `.text`.
  let slot := fun (k : Int64) => [Item.kraken (A := x86_64) (.label ".Lslot"),
    .kraken (.word 8 (ConstExpr.sub (.label ".Lslot") (.int64 k))), .kraken (.word 8 (ConstExpr.int64 0))]
  let peek := kr ⸨prog| movq %rbx, %rbx; nop; movq .Lslot(%rip), %rax; movzbl (%rax), %eax; ret ⸩
  expect "a data word pointing out of its section: the program is refused"
    (refused (fns peek g (slot 256)))
  expect "a data word pointing inside its section: rewritten"
    (rewritten (fns peek g (slot (-8))) "movq %rbx")
  -- (`check` rejects this word's shape as well; the analysis refuses it on its own.)
  expect "`. - 256` in data: the program is refused" (refusesAll (fns peek g
    [.kraken (.label ".Lslot"), .kraken (.word 8 (.sub .before_current_instruction (.int64 256)))]))
  expect "a data label minus an offset in an instruction: the program is refused" (refused (fns
    (kr ⸨prog| movzbl .Lslot-1(%rip), %eax; ret ⸩) g (slot 0)))
  expect "a data label plus an offset inside its section: rewritten"
    (rewritten (fns (kr ⸨prog| movzbl .Lslot+15(%rip), %eax; ret ⸩) g (slot 0)) "movq %rbx")
  -- Codex round 4: `jmp *%rdi` in a local helper may enter `g`, whose caller (of the helper,
  -- not of `g`) reads CF after the call: `g`'s `ret` keeps the flags (and the program has no
  -- other rewrite).
  expect "an indirect jump: flags live at every ret" (same (fns
    (kr ⸨prog| cmpq %rsi, %rdx; call .Lh; setb %al; movzbl %al, %eax; ret; .Lh: jmp *%rdi ⸩)
    (kr ⸨prog| movl $0, %eax; ret ⸩)))
  expect "the same with a direct return: flags dead at g's ret" (yields "xorl %eax, %eax" (fns
    (kr ⸨prog| cmpq %rsi, %rdx; call .Lh; setb %al; movzbl %al, %eax; ret; .Lh: ret ⸩)
    (kr ⸨prog| movl $0, %eax; ret ⸩)))
  expect "an indirect call: flags live at every ret" (same (fns
    (kr ⸨prog| call *%rdi; ret ⸩) (kr ⸨prog| movl $0, %eax; ret ⸩)))
  -- Codex round 5: a `ret` to a pushed value is an indirect branch too (`pushq %rdi; ret` with
  -- `%rdi` holding `g`); a balanced `push`/`pop` before a `ret` is not.
  expect "a ret to a pushed value: flags live at every ret" (same (fns
    (kr ⸨prog| cmpq %rsi, %rdx; call .Lh; setb %al; movzbl %al, %eax; ret; .Lh: pushq %rdi; ret ⸩)
    (kr ⸨prog| movl $0, %eax; ret ⸩)))
  expect "a balanced push and pop: flags dead at g's ret" (yields "xorl %eax, %eax" (fns
    (kr ⸨prog| pushq %rbx; popq %rbx; ret ⸩) (kr ⸨prog| movl $0, %eax; ret ⸩)))
  -- Codex round 5: a distance from `.rodata` to `.data` may change with the code's size.
  let dist := fun (sec : SectionName) =>
    let base := fns (kr ⸨prog| movq %rbx, %rbx; movq .Lw(%rip), %rax; ret ⸩) g
      [.kraken (.label ".Lw"), .kraken (.word 8 (ConstExpr.sub (.label ".Ldata") .before_current_instruction))]
    let dat : Section := ⟨sec, [.kraken (.label ".Ldata"), .kraken (.word 8 (ConstExpr.int64 0))]⟩
    ({ base with sections := base.sections ++ [dat] } : X86Asm.Program)
  expect "a distance across data sections: the program is refused" (refused (dist .data))
  expect "a distance within one data section: rewritten" (rewritten (dist .rodata) "movq %rbx")
  -- Codex round 5: return addresses subtracted (outside the precondition: code addresses are
  -- observed as numbers); not detected, and rewritten.
  expect "precondition: return-address arithmetic is not detected"
    (rewritten (fn ⸨prog| call .Lra; movq %rax, %rcx; movq %rbx, %rbx; call .Lra; subq %rcx, %rax;
      ret; .Lra: movq (%rsp), %rax; ret ⸩) "movq %rbx" { abiFlags := false })
  -- Codex round 6: two `lea`s of a `.rodata` and a `.data` address subtracted (outside the
  -- precondition: a distance between sections is observed as a number); not detected, and
  -- rewritten.
  let leas :=
    let base := fns (kr ⸨prog| movq %rbx, %rbx; leaq .Ldata(%rip), %rax; leaq .Lro(%rip), %rcx;
      subq %rcx, %rax; ret ⸩) g [.kraken (.label ".Lro"), .kraken (.word 8 (ConstExpr.int64 0))]
    let dat : Section :=
      ⟨.data, [.kraken (.label ".Ldata"), .kraken (.word 8 (ConstExpr.int64 0))]⟩
    ({ base with sections := base.sections ++ [dat] } : X86Asm.Program)
  expect "precondition: a distance between sections computed at run time is not detected"
    (rewritten leas "movq %rbx" { abiFlags := false })
  -- Codex round 7: an aligned load from `.rodata` with no `.align` (outside the precondition: the
  -- alignment it relies on is not declared, so it depends on the code's size); not detected.
  expect "precondition: undeclared data alignment is not detected"
    (rewritten (fns (kr ⸨prog| movq %rbx, %rbx; movaps .Lvec(%rip), %xmm0; ret ⸩) g
      [.kraken (.label ".Lvec"), .kraken (.word 8 (ConstExpr.int64 0)),
        .kraken (.word 8 (ConstExpr.int64 0))]) "movq %rbx" { abiFlags := false })
  -- Codex round 4: a function that reads the code bytes at its saved return address is outside
  -- the precondition (the program never reads its own code bytes as data); the pass does not
  -- detect it and rewrites.
  expect "precondition: a read of code bytes through a return address is not detected"
    (rewritten (fn ⸨prog| pushq %rcx; call .Lpeek; movq %rbx, %rbx; popq %rcx; ret;
      .Lpeek: movq (%rsp), %rax; movzbl (%rax), %eax; ret ⸩) "movq %rbx" { abiFlags := false })
  -- An exported label just before `g` is an entry another object may call: `g`'s `ret` keeps
  -- the flags.
  let alt : X86Asm.Program := { fns (kr ⸨prog| ret ⸩)
      (Item.kraken (.label "g") :: kr ⸨prog| movl $0, %eax; ret ⸩) with
    sections := [⟨.text, [.kraken (.label "f")] ++ kr ⸨prog| ret ⸩ ++
      [.kraken (.label "alt"), .kraken (.label "g")] ++ kr ⸨prog| movl $0, %eax; ret ⸩⟩] }
  let altSyms : List Symbol := alt.symbols ++
    [{ name := "alt", definition := some (.atLabel (.bytes 0)) }]
  expect "an exported alias before a function: flags live at its ret"
    (same { alt with symbols := altSyms })
  expect "the same without the alias: flags dead at its ret"
    (yields "xorl %eax, %eax" { alt with sections := [⟨.text, [.kraken (.label "f")] ++ kr ⸨prog| ret ⸩ ++
      [.kraken (.label "g")] ++ kr ⸨prog| movl $0, %eax; ret ⸩⟩] })

/-! ## The differential test -/

structure Rng where
  s : UInt64

def Rng.next (g : Rng) : Nat × Rng :=
  let s := g.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 33).toNat, ⟨s⟩)

abbrev G := StateM Rng

def rnd (n : Nat) : G Nat := do
  let (x, g) := (← get).next
  set g
  return x % n

def pick {α : Type} (a : Array α) (h : 0 < a.size := by decide) : G α := do
  return a[(← rnd a.size) % a.size]'(Nat.mod_lt _ h)

def regs : Array Reg64 := #[.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]
def conds : Array CondCode := #[.o, .no, .c, .nc, .z, .nz, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g]
def aluOps : Array AluOp := #[.add, .sub, .and, .or, .xor, .cmp, .test]

def lbl (k : Nat) : Label := s!".L{k}"

def smallImm : G Int64 := do
  match ← rnd 4 with
  | 0 => return 0
  | 1 => return 1
  | 2 => return -1
  | _ => return Int64.ofInt ((← rnd 200 : Nat) - 100 : Int)

/-- A random register instruction. -/
def randomRun : G RInstr := do
  let d ← pick regs
  let a ← pick regs
  let wide := (← rnd 2) == 0
  let op ← pick aluOps
  match ← rnd 6 with
  | 0 => if wide then return .mov .W64 (r64 d) (.imm (← smallImm))
         else return .mov .W32 (r32 d) (.imm (← smallImm))
  | 1 => if wide then return .alu op .W64 (r64 d) (.reg (r64 a))
         else return .alu op .W32 (r32 d) (.reg (r32 a))
  | 2 => if wide then return .alu op .W64 (r64 d) (.imm (← smallImm))
         else return .alu op .W32 (r32 d) (.imm (← smallImm))
  | 3 => if wide then return .inc .W64 (r64 d) else return .dec .W32 (r32 d)
  | 4 =>
    let i ← pick regs
    let idx := if (← rnd 2) == 0 then none else some (i, Width.W32)
    return .lea .W64 (r64 d) a idx (Int64.ofInt ((← rnd 64 : Nat) - 32 : Int))
  | _ => if wide then return .mov .W64 (r64 d) (.reg (r64 a))
         else return .mov .W32 (r32 d) (.reg (r32 a))

/-- A random pattern in segment `cur` of `n` (jumps go to labels `.Lk`, `cur ≤ k < n`, which
are after it). -/
def pattern (cur n : Nat) : G (List Directive) := do
  let d ← pick regs
  let a ← pick regs
  let b ← pick regs
  let tgt := do return lbl (cur + (← rnd (n - cur)))
  let cc ← pick conds
  match ← rnd 18 with
  | 0 => return [ins (.mov .W32 (r32 d) (.imm 0))]
  | 1 => return [ins (.mov .W64 (r64 d) (.imm 0))]
  | 2 => return [ins (.alu .cmp .W64 (r64 d) (.imm 0)), .instr (jccInstr cc (← tgt))]
  | 3 =>
    let k : Int64 := if (← rnd 2) == 0 then 1 else -1
    let op := if (← rnd 2) == 0 then AluOp.add else .sub
    return [ins (if (← rnd 2) == 0 then .alu op .W64 (r64 d) (.imm k)
      else .alu op .W32 (r32 d) (.imm k))]
  | 4 => return [ins (.mov .W64 (r64 d) (.reg (r64 d)))]
  | 5 => return [ins (.mov .W64 (r64 d) (.reg (r64 a))), ins (.alu .add .W64 (r64 d) (.reg (r64 b)))]
  | 6 => return [ins (.mov .W64 (r64 d) (.reg (r64 a))),
      ins (.alu .add .W64 (r64 d) (.imm (Int64.ofInt ((← rnd 2000 : Nat) - 1000 : Int))))]
  | 7 => return [ins (.shl .W64 (r64 d) (Int64.ofNat (1 + (← rnd 3)))),
      ins (.alu .add .W64 (r64 d) (.reg (r64 b)))]
  | 8 => return [ins (.mov .W32 (r32 d) (.reg (r32 a))), ins (.mov .W32 (r32 d) (.reg (r32 d)))]
  | 9 => return [.instr (jmpInstr (← tgt))]
  | 10 => return [.instr (jccInstr cc (← tgt)), .instr (jmpInstr (← tgt))]
  | 11 => return [.instr (jccInstr cc (← tgt))]
  | 12 => return [if (← rnd 2) == 0 then .instr (.regular .W64 .W64
        (.mov (.mem { base := some (.reg .rsp), idx := none, disp := .int64 (-8) }) (.regOrMem (.reg (r64 d)))) false)
      else .instr (.regular .W64 .W64
        (.mov (.reg (r64 d)) (.regOrMem (.mem { base := some (.reg .rsp), idx := none, disp := .int64 (-8) }))) false)]
  | 13 => return [ins (.mov .W32 (r32 d) (.reg (r32 a))), ins (.alu .add .W32 (r32 d) (.reg (r32 b)))]
  | 14 => return [ins (.mov .W32 (r32 d) (.reg (r32 a))),
      ins (.alu .add .W32 (r32 d) (.imm (Int64.ofInt ((← rnd 2000 : Nat) - 1000 : Int))))]
  | 15 => return [ins (.shl .W32 (r32 d) (Int64.ofNat (1 + (← rnd 3)))),
      ins (.alu .add .W32 (r32 d) (.reg (r32 b)))]
  | _ => return [ins (← randomRun)]

/-- A random function: segments of patterns, segment `k` ending with the label `.Lk`, then
`ret`. -/
def randomFn : G _root_.Program := do
  let n := 1 + (← rnd 5)
  let mut p : _root_.Program := [.label "f"]
  for k in [0:n] do
    let m ← rnd 4
    for _ in [0:m] do
      p := p ++ (← pattern k n)
    if (← rnd 3) == 0 then p := p ++ [.instr (jmpInstr (lbl k))]
    p := p ++ [.label (lbl k)]
  return p ++ [.instr (.regular .W64 .W64 .ret false)]

def retAddr : Int64 := 0x5eed0

def randomState : G MachineData := do
  let w := do return UInt64.ofNat ((← rnd (2 ^ 30)) * 2 ^ 34 + (← rnd (2 ^ 30)))
  let v ← (List.range 11).mapM fun _ => w
  let v := v.toArray
  let rs : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11]
  let regs : Reg64s := (rs.zip v.toList).foldl (init := ({} : Reg64s).set64 .rsp 0x1000)
    fun m (r, x) => m.set64 r x.toBitVec
  let f := do return (← rnd 2) == 0
  let status : StatusFlags := ⟨← f, ← f, ← f, ← f, ← f, ← f⟩
  let dmem := Mem.storeInt (Mem.storeInt {} 0x1000 8 retAddr.toInt) 0xff8 8 ((← rnd 1000000) : Nat)
  return { regs, status, dmem }

/-- The stops a run reaches, in order, by their index in the program, with the states there,
and the state it returns in. -/
partial def trace (p : _root_.Program) (s : MachineData) (fuel : Nat := 10000) :
    Except String (List (Nat × MachineData) × MachineData) :=
  let e := Program.fakeLayout p
  let stops : Std.HashMap Int64 Nat := (List.range p.length).foldl (init := {}) fun m k =>
    match e.program[k]? with
    | some c => if c.size > 0 && isStop p c.directive then m.insert (e.addrOf k) k else m
    | none => m
  let start := @Kraken.Labels.label! e.labels "f"
  let rec go (st : MachineState) (acc : List (Nat × MachineData)) : Nat →
      Except String (List (Nat × MachineData) × MachineData)
    | 0 => .error "out of fuel"
    | fuel + 1 =>
      if st.pc == retAddr then .ok (acc.reverse, st.data) else do
      let acc := match stops[st.pc]? with
        | some d => (d, st.data) :: acc
        | none => acc
      let st' ← (Executable.step e st .done).run (hash st.data.regs)
      go st' acc fuel
  go ⟨s, start⟩ [] fuel

/-- The original's index of every kept directive of a plan's output: the stop sites. -/
def siteMap (bs : List Block) : Std.HashMap Nat Nat :=
  (bs.foldl (init := (({} : Std.HashMap Nat Nat), 0, 0)) fun (m, o, n) b => match b with
    | .keep _ => (m.insert n o, o + 1, n + 1)
    | .rw old new => (m, o + old.length, n + new.length)).1

/-- The states agree on what the observation relation compares at the stop `d`. -/
def agreeAt (cfg : Config) (d : Directive) (s t : MachineData) : Bool :=
  let L := stopLive cfg d
  { s with status := t.status } == t &&
    (!L.cf || s.status.cf == t.status.cf) && (!L.pf || s.status.pf == t.status.pf) &&
    (!L.af || s.status.af == t.status.af) && (!L.zf || s.status.zf == t.status.zf) &&
    (!L.sf || s.status.sf == t.status.sf) && (!L.of || s.status.of == t.status.of)

def showP (p : _root_.Program) : String :=
  "; ".intercalate (p.map fun
    | .instr i => Kraken.X64.ATT.instr i
    | .label l => l ++ ":"
    | _ => "?")


def differential (cfg : Config) (count : Nat) (seed : UInt64) : T Unit := do
  let mut g : Rng := ⟨seed⟩
  let mut changed := 0
  let mut bad := 0
  for i in [0:count] do
    let (p, g') := randomFn.run g
    let (s, g'') := randomState.run g'
    g := g''
    let pl := plan cfg p
    let (q, site) := if pl.ok cfg p then (pl.output, siteMap pl.blocks)
      else (p, (List.range p.length).foldl (init := {}) fun m k => m.insert k k)
    if q != optimise cfg p then modify (·.push s!"peephole: differential #{i}: plan and optimise differ")
    if q != p then changed := changed + 1
    let ok := match trace p s, trace q s with
      | .ok (tp, fp), .ok (tq, fq) =>
        tp.length == tq.length &&
          (tp.zip tq).all (fun ((k, a), (k', b)) =>
            site[k']? == some k && p[k]? == q[k']? && agreeAt cfg (p.getD k ret) a b) &&
          agreeAt cfg ret fp fq
      | _, _ => false
    unless ok do
      bad := bad + 1
      if bad ≤ 3 then
        modify (·.push s!"peephole: differential {repr cfg} #{i}: {showP p} => {showP q}")
  expect s!"differential {repr cfg}: only {changed} of {count} functions changed" (changed * 2 > count)

def run : T Unit := do
  ruleTests
  refusalTests
  differential {} 1500 1
  differential { size := true } 1500 2
  differential { abiRet := true } 1500 3
  differential { abiRet := true, size := true } 1500 4

end PeepholeTests
