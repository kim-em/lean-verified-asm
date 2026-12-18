/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import VersoManual
import X86Asm
import AArch64Asm

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 0
set_option linter.verso.markup.emph false

#doc (Manual) "The last stage of a verified C compiler, for x86-64 and AArch64" =>
%%%
authors := ["Kim Morrison"]
shortTitle := "lean-verified-asm"
%%%

A C compiler ends by handing assembly to the GNU tools. `as` turns it into an
object file, and `ld` (usually run by `gcc`) links that with the C library
and with code other compilers built. Proofs of compiler correctness usually
stop at "the compiler printed the right assembly text". Whatever `as` and
`ld` then do with that text is trusted. That gap is real. `as` quietly
rewrites some inputs, a symbol reference that is correct in an executable
can bind to the wrong definition in a shared library, and on AArch64 a
conditional branch that is too far from its target is an assembler error.

[lean-verified-asm](https://github.com/kim-em/lean-verified-asm) is a Lean 4
library for that last stage. It sits between the compiler core,
[lean-verified-c-compiler](https://github.com/kim-em/lean-verified-c-compiler),
and the GNU tools. The compiler does not write assembly text. It builds a
structured program value of sections, labels, instructions, data and
symbols, in Lean or as JSON for the command-line tool. The library then
does three things with it.

- It *checks* the program, for a chosen code model: a position-dependent
  executable, a PIE or a shared library. The checks are structural (labels,
  symbols, sections, data, CFI), per instruction (it encodes, and its CPU
  features are enabled), on ranges (branches the assembler will not relax,
  and data words the assembler resolves itself), and on references (each
  one is of a kind that links correctly under the code model, given what
  the symbol table says). They also refuse the forms GNU `as` is known to
  rewrite silently into something with another meaning. A program that
  fails is refused, with a diagnostic that names the item. What only the
  final link decides, such as where an undefined symbol is defined, is
  left to the caller.
- It *prints* GNU assembler source for a checked program. On x86-64 it can
  also write the ELF object file directly. Either way, the result is for
  `gcc` and `ld` to link with ordinary C. Passing the checker does not guarantee that
  the direct writer can write the object. `as` encodes a few accepted
  instructions differently from the encoder, with the same meaning: it
  writes `xchgq %rax, %rax` as a one-byte `nop`, for example. The direct
  writer refuses a program holding one, naming the `as` path instead.
- It *supplies building blocks*: function frames, calls and varargs, block
  copies, jump tables, constant pools, builtins and more. They are Lean
  functions that return real instructions, and most come with a theorem
  about what those instructions do, under the formal instruction semantics
  of [Kraken](https://github.com/AeneasVerif/kraken). A few configurations
  have no proof yet; the section on building blocks says which.

Much of what is usually trusted about the GNU tools is tested here. On
x86-64 the encoder is proved consistent with a decoder, and the encoder
and printer are compared with GNU `as` and `objdump` on tens of thousands
of generated cases in every CI run. The linker is covered less
systematically: by black-box probes, and by harnesses that link and run
generated code. What the theorems assume about `ld` and the loader is
stated as hypotheses. The building blocks are proved against Kraken's
semantics, and Kraken's semantics are fuzzed against hardware and an
emulator. The last sections say what is proved, what is tested and what is
trusted.

There are two targets: x86-64 with the System V ABI, and AArch64 with the
AAPCS64, both on Linux and ELF. They share one program type, one checker
framework and one JSON format. x86-64 is far ahead. AArch64 has the
integer instructions: the encoder, decoder, encoding oracle, layout with
branch relaxation, the program checker and printer, the JSON codec and the
command-line backend, tested end to end by linking hand-built fixture
programs with C and running them. Since milestone 16 it also has the
program structure: references through the GOT, the three code models with
their checker rules and emitters, and the link model with its range and
lowering theorems, proved relative to the model. The data oracle checks
the objects' layout and the link oracle selected behaviours of linked
programs; neither checks the model against a linked image. The compiler core
emits x86-64 only for now; AArch64 is a target of this library, not yet of
the compiler. Since milestone 17 it has the integer part of frames and
calls, and since milestone 19 the integer building blocks, with proofs of
their contracts and of the frame and call contracts. Floating point,
atomics and thread-local storage, and hardening come in the milestones
between, and the direct ELF writer for AArch64 is milestone 22.

```
   C source
      │  lean-c-frontend, lean-verified-c-compiler
      ▼
   a Program value: sections, labels, instructions, data, symbols
      │  (built in Lean, or read from JSON by the lean-verified-asm CLI)
      ▼
   lean-verified-asm:  check  ──refused──▶  diagnostics
      │                  │
      │  print           │  write the ELF object directly (x86-64)
      ▼                  ▼
   GNU as source       .o file
      │  as              │
      ▼                  │
   .o file ◀─────────────┘
      │  gcc / ld, with C code built by GCC
      ▼
   executable or shared library
```

# Structure of the library
%%%
tag := "layers"
%%%

The repository is one Lake package with three libraries. `VerifiedAsm` is
the architecture-neutral core. It is written over an interface,
{name VerifiedAsm.Arch}`Arch`, which says what an architecture's
instructions and data words are and how to print them. `X86Asm` and
`AArch64Asm` instantiate it. Neither imports the other, and a CI check
keeps the core free of anything architecture-specific. Instructions are
Kraken's own types. This library defines no instruction language of its
own, so Kraken's semantics is the meaning of every instruction.

```
                    VerifiedAsm  (architecture-neutral core)
   Program over an Arch: sections, items, symbols, names; the printer;
   the structural checker; JSON and its round trip; the ELF writer;
   machine-code fragments; the CLI driver and its exit codes
              /                                       \
   X86Asm  (x86-64, System V)               AArch64Asm  (AArch64, AAPCS64)
   encoder, decoder, inverse theorem;       encoder, decoder, encoding
   checker and CPU features; code models    oracle; layout and branch
   and the link model; frames, calls,       relaxation; the program
   varargs, blocks, builtins, jump tables,  checker and printer; JSON
   atomics, TLS, hardening; peephole        and the CLI backend; code
   pass; direct ELF output                  models and the link model;
                                            integer frames, calls,
                                            blocks, builtins, jump
                                            tables, with proofs
              \                                       /
                 Kraken  (kim-em/kraken, a fork of AeneasVerif/kraken)
   instruction ASTs, printers and parsers; executable semantics fuzzed
   against hardware and emulators; SysV and AAPCS64 call predicates;
   a separation logic; scalar SSE via lean-hardware-float
```

The phase-safe API makes the order of operations a matter of types.
{name X86Asm.check}`X86Asm.check` takes a {name X86Asm.Target}`Target`
(code model, CPU features, hardening options) and a program, and returns
every error or a {name X86Asm.CheckedProgram}`CheckedProgram`, which
carries the proof that the checkers found nothing.
{name X86Asm.print}`X86Asm.print` and the object writer take only a
`CheckedProgram`. `AArch64Asm` has the same shape:
{name AArch64Asm.check}`AArch64Asm.check` and
{name AArch64Asm.print}`AArch64Asm.print`.

# A first program
%%%
tag := "first"
%%%

Here is `hello, world` for x86-64. The instructions are written in Kraken's
AT&T syntax, which Kraken's parser turns into its instruction type when
the page is built. The string is data in a mergeable string section. The
symbol table says that `main` is a global function that ends at
`.Lmain_end`, and that `puts` is defined elsewhere.

```lean
/-- Kraken directives (instructions and labels) as program items. -/
def x86Code (p : _root_.Program) : List X86Asm.Item := p.map .kraken

def hello : X86Asm.Program where
  sections := [
    { name := .rodataStr,
      items := [VerifiedAsm.Item.label ".Lmsg", VerifiedAsm.Item.cstring "hello, world"] },
    { name := .text,
      items := [VerifiedAsm.Item.align 4 .explicit] ++ x86Code ⸨prog|
        main:
          subq $8, %rsp
          leaq .Lmsg(%rip), %rdi
          call puts@PLT
          xorl %eax, %eax
          addq $8, %rsp
          ret
        .Lmain_end:
      ⸩ } ]
  symbols := [
    { name := "main", type := .function,
      definition := some (.atLabel (.untilLabel ".Lmain_end") 4) },
    { name := "puts", type := .function } ]

/-- Print a checked program, or each error on a line of its own. -/
def x86Report (r : Except (Array X86Asm.Error) X86Asm.CheckedProgram) : IO Unit :=
  match r with
  | .ok c => IO.print (X86Asm.print c)
  | .error es => for e in es do IO.println e
```

Checking it for a position-dependent executable (the default
{name X86Asm.Target}`Target`) succeeds, and the checked program prints as
GNU `as` source. The program asked for explicit fill in its alignment, so
the padding is printed as no-op patterns rather than left to `as`, which
pads large gaps with a jump.

```lean (name := hello1)
#eval x86Report (X86Asm.check {} hello)
```
```leanOutput hello1
	.globl main
	.type main, @function
	.globl puts
	.section .rodata.str1.1,"aMS",@progbits,1
.Lmsg:
	.ascii "hello, world\000"
	.section .text,"ax",@progbits
	.p2align 1, 0x90
	.p2alignw 2, 0x9066
	.p2alignl 4, 0x00401f0f
main:
	subq $8, %rsp
	lea .Lmsg(%rip), %rdi
	call puts@PLT
	xorl %eax, %eax
	addq $8, %rsp
	ret
.Lmain_end:
	.size main, .Lmain_end-main
	.section .note.GNU-stack,"",@progbits
```

The checker also accepts it for a PIE and for a shared library. The
string is reached `%rip`-relative and `puts` through the PLT, which is
right under all three code models.

```lean (name := hello2)
#eval [VerifiedAsm.CodeModel.nonPic, .pie, .pic].map fun cm =>
  (X86Asm.check { codeModel := cm } hello).toBool
```
```leanOutput hello2
[true, true, true]
```
```lean -show
#guard [VerifiedAsm.CodeModel.nonPic, .pie, .pic].all fun cm =>
  (X86Asm.check { codeModel := cm } hello).toBool
#guard match X86Asm.emit {} hello with
  | .ok s => (s.splitOn "call puts@PLT").length == 2
  | .error _ => false
```

The text goes to `as` and then to `gcc` like any compiler's output. The
encoder gives the bytes that the direct object writer uses. An instruction
that refers to a symbol becomes bytes with a fixup: here `call puts@PLT`
leaves four zero bytes for an `R_X86_64_PLT32` relocation against `puts`,
with addend −4. The object writer turns the fixups into ELF relocations.

```lean (name := enc1)
/-- Bytes in hexadecimal. -/
def hex (bs : List UInt8) : String :=
  " ".intercalate (bs.map fun b =>
    let s := Nat.toDigits 16 b.toNat
    String.ofList (if s.length < 2 then '0' :: s else s))

#eval (X86Asm.Encode.encode ⸨instr| addq $1, %rax ⸩).map (hex ·.bytes)
#eval (X86Asm.Encode.encode ⸨instr| call puts@PLT ⸩).map fun f => (hex f.bytes, f.fixups)
```
```leanOutput enc1
Except.ok "48 83 c0 01"
```
```leanOutput enc1
Except.ok ("e8 00 00 00 00", [{ offset := 1, kind := X86Asm.Encode.RelocKind.plt32, symbol := "puts", addend := -4 }])
```
```lean -show
#guard (X86Asm.Encode.encode ⸨instr| addq $1, %rax ⸩).toOption.map (·.bytes) == some [0x48, 0x83, 0xc0, 0x01]
```

# AArch64, and a branch that relaxation rewrites
%%%
tag := "aarch64"
%%%

The AArch64 program type is the same core type over the AArch64
{name AArch64Asm.aarch64}`Arch` instance, with Kraken's AArch64
instructions. One difference from x86-64 matters to a compiler. GNU `as`
relaxes an x86-64 `jcc` that is too far for a one-byte displacement. AArch64
`as` does not relax branches: a conditional branch beyond its range
(±1 MiB for `cbz` and `b.cond`, ±32 KiB for `tbz`) is an error. So
{name AArch64Asm.check}`AArch64Asm.check` lays the program out, and rewrites
each conditional branch to a local label in a section of the same name that
does not reach. It becomes the inverted branch over an unconditional `b`,
which reaches ±128 MiB. The exception is `b.al` and `b.nv`, which always
branch: each becomes a single `b`. The layout is repeated until nothing
changes. A conditional branch to a label that is global, weak, or in a
section of another name is refused. A literal target, such as
`b.eq #8`, is relative to the instruction and is never relaxed. It is
accepted when the encoder can encode it, unless relaxation inserts code in
its section, where it would no longer land where it did.

In this function the `.zero` stands in for a megabyte of code between the
`cbz` and its target.

```lean
/-- An AArch64 instruction as a program item. -/
def a64 (i : Kraken.AArch64.Instr) : AArch64Asm.Item := .instr i

def far : AArch64Asm.Program where
  sections := [ { name := .text, items := [
      .label "f",
      a64 ⸨instr| cbz x0, .Lzero ⸩,
      a64 ⸨instr| add x0, x0, #1 ⸩,
      a64 ⸨instr| ret ⸩,
      .zero 0x100000,
      .label ".Lzero",
      a64 ⸨instr| ret ⸩,
      .label ".Lf_end" ] } ]
  symbols := [
    { name := "f", type := .function,
      definition := some (.atLabel (.untilLabel ".Lf_end")) } ]

/-- Print a checked AArch64 program, or each error on a line of its own. -/
def a64Report (r : Except (Array AArch64Asm.Error) AArch64Asm.CheckedProgram) : IO Unit :=
  match r with
  | .ok c => IO.print (AArch64Asm.print c)
  | .error es => for e in es do IO.println e
```

The checked program has `cbnz x0, #8; b .Lzero` in place of the `cbz`. The
`#8` is relative to the instruction, so the `cbnz` skips the `b`.

```lean (name := far1)
#eval a64Report (AArch64Asm.check {} far)
```
```leanOutput far1
	.globl f
	.type f, @function
	.section .text,"ax",@progbits
f:
	cbnz x0, #8
	b .Lzero
	add x0, x0, #1
	ret
	.zero 1048576
.Lzero:
	ret
.Lf_end:
	.size f, .Lf_end-f
	.section .note.GNU-stack,"",@progbits
```
```lean -show
#guard match AArch64Asm.emit {} far with
  | .ok s => (s.splitOn "\tcbnz x0, #8\n\tb .Lzero\n").length == 2
  | .error _ => false
```

What is proved about relaxation is reachability.
{name AArch64Asm.Layout.relaxFlags_fixpoint}`Layout.relaxFlags_fixpoint`
says that when the iteration stops, every branch it left alone reaches its
target at the final layout. A checked program needs no further relaxation,
so {name AArch64Asm.CheckedProgram.condBranches_reach}`CheckedProgram.condBranches_reach`
says that every candidate branch, a conditional branch to a local label in
a section of its name, reaches its target:

```lean (name := far2)
#check @AArch64Asm.CheckedProgram.condBranches_reach
```
```leanOutput far2
AArch64Asm.CheckedProgram.condBranches_reach : ∀ (c : AArch64Asm.CheckedProgram) (x : AArch64Asm.Layout.Candidate),
  x ∈ AArch64Asm.Layout.candidates c.program →
    AArch64Asm.Layout.Candidate.reaches (AArch64Asm.Layout.layout c.program fun x => false) x = true
```

That the rewrite keeps the program's meaning is not proved yet.
{name AArch64Asm.Layout.invert_interp}`Layout.invert_interp` proves the
condition's part: the inverted condition holds exactly when the original
does not, for every condition but `al` and `nv`. The statement under
Kraken's semantics, that the branch over a branch steps to the same state
as the original branch, is still to do.

The test `tests/aarch64/layout.sh` assembles the relaxed test programs with
GNU `as` and checks that every label and section lands where the layout
says. It also checks that `as` rejects each branch one word past its range,
so the ranges are the assembler's.

The AArch64 encoder produces 32-bit words, with fixups for the AArch64
relocations:

```lean (name := enc2)
#eval (AArch64Asm.Encode.encode ⸨instr| add x0, x1, #4095 ⸩).map (hex ·.bytes)
```
```leanOutput enc2
Except.ok "20 fc 3f 91"
```

# What the checker refuses
%%%
tag := "refusals"
%%%

The checker's job is to refuse programs that would not mean, after `as`
and `ld`, what their value says, as far as that can be decided from one
object and its symbol table. Here are four refusals.

*A direct reference in a shared library.* `get` reads the global `counter`
`%rip`-relative. In an executable or a PIE that is right: a global defined
in the executable is the one every reference binds to. In a shared library a
default-visibility global can be interposed. Another module's definition
may win at run time, and then a direct reference would read the wrong
`counter`. So under `pic` the checker refuses it. Making `counter` hidden,
or loading its address from the GOT, fixes it.

```lean (name := ref1)
def counterProgram (vis : VerifiedAsm.Visibility) : X86Asm.Program where
  sections := [
    { name := .data, items := [VerifiedAsm.Item.align 2 .explicit,
        VerifiedAsm.Item.label "counter", VerifiedAsm.Item.int 4 0] },
    { name := .text, items := x86Code ⸨prog|
        get:
          movl counter(%rip), %eax
          ret
        .Lget_end:
      ⸩ } ]
  symbols := [
    { name := "get", type := .function,
      definition := some (.atLabel (.untilLabel ".Lget_end")) },
    { name := "counter", type := .object, visibility := vis,
      definition := some (.atLabel (.bytes 4) 2) } ]

#eval x86Report (X86Asm.check { codeModel := .pic } (counterProgram .default))
#eval (X86Asm.check { codeModel := .pie } (counterProgram .default)).toBool
#eval (X86Asm.check { codeModel := .pic } (counterProgram .hidden)).toBool
```
```leanOutput ref1
sections[1].items[1]: preemptibleDirect "counter"
```
```leanOutput ref1
true
```
```leanOutput ref1
true
```
```lean -show
#guard !(X86Asm.check { codeModel := .pic } (counterProgram .default)).toBool
#guard (X86Asm.check { codeModel := .pie } (counterProgram .default)).toBool
#guard (X86Asm.check { codeModel := .pic } (counterProgram .hidden)).toBool
-- The GOT form is accepted under every code model.
def counterGot : X86Asm.Program :=
  { counterProgram .default with
    sections := [
      { name := .data, items := [VerifiedAsm.Item.align 2 .explicit,
          VerifiedAsm.Item.label "counter", VerifiedAsm.Item.int 4 0] },
      { name := .text, items := x86Code ⸨prog|
          get:
            movq counter@GOTPCREL(%rip), %rax
            movl (%rax), %eax
            ret
          .Lget_end:
        ⸩ }] }
#guard [VerifiedAsm.CodeModel.nonPic, .pie, .pic].all fun cm =>
  (X86Asm.check { codeModel := cm } counterGot).toBool
```

*A CPU feature that is not enabled.* `popcnt` is not in the x86-64
baseline. On a CPU without it, the instruction faults. The checker accepts
it only when the target lists the feature (`--features=popcnt` in the CLI).

```lean (name := ref2)
def popProgram : X86Asm.Program where
  sections := [ { name := .text, items := x86Code ⸨prog|
        f:
          popcntl %edi, %eax
          ret
        .Lf_end:
      ⸩ } ]
  symbols := [ { name := "f", type := .function,
                 definition := some (.atLabel (.untilLabel ".Lf_end")) } ]

#eval x86Report (X86Asm.check {} popProgram)
#eval (X86Asm.check { features := [.popcnt] } popProgram).toBool
```
```leanOutput ref2
sections[0].items[1]: needs CPU feature popcnt
```
```leanOutput ref2
true
```

*Something `as` would silently rewrite.* Asked for a section `.text.hot`
with flags `"a"`, as here, GNU `as` makes it `"ax"` without a warning, so
the data would come out of `as` as code. (Other flags get other treatment:
`"aw"` gets a warning.) The checker does not depend on those details. It
requires a section in the `.text.…` family to have exactly the flags of
`.text`, and refuses this one.

```lean (name := ref3)
def textHot : X86Asm.Program where
  sections := [ { name := .custom ".text.hot" {}, items := [VerifiedAsm.Item.int 4 1] } ]
  symbols := []

#eval x86Report (X86Asm.check {} textHot)
```
```leanOutput ref3
sections[0]: sectionFamilyFlags ".text.hot"
```

*An AArch64 instruction after odd-sized data.* AArch64 instructions are
four-byte words. Here `.Lx` follows one byte of data, so it is at offset 5,
which is not a multiple of 4. `as` pads with three bytes before the `ret`,
so the `ret` moves away from the label, and it refuses the `b.eq`, whose
encoding cannot name a target that is not a word. The checker reports
both. Its offsets are those of its layout after relaxation, and a branch
to a misaligned target never reaches, so the layout counts the `b.eq` as
relaxed, at 8 bytes: hence 9 rather than 5.

```lean (name := ref4)
def oddData : AArch64Asm.Program where
  sections := [ { name := .text, items := [
      .label "k",
      a64 ⸨instr| b.eq .Lx ⸩,
      VerifiedAsm.Item.int 1 7,
      .label ".Lx",
      a64 ⸨instr| ret ⸩,
      .label ".Lk_end" ] } ]
  symbols := [ { name := "k", type := .function,
                 definition := some (.atLabel (.untilLabel ".Lk_end")) } ]

#eval a64Report (AArch64Asm.check {} oddData)
```
```leanOutput ref4
sections[0].items[4]: an instruction at section offset 9, not a multiple of 4 (GNU as would pad before it; align the data before it)
sections[0].items[1]: b.eq .Lx: the target ".Lx" is at offset 9 of its section, not a multiple of 4
```
```lean -show
#guard !(X86Asm.check {} popProgram).toBool
#guard !(X86Asm.check {} textHot).toBool
#guard !(AArch64Asm.check {} oddData).toBool
#guard ((AArch64Asm.Layout.finalLayout oddData).labels[".Lx"]?).map (·.2) == some 9
-- `xchgq %rax, %rax` passes the checker, and the direct writer refuses it (`as` writes a `nop`).
def selfXchg : X86Asm.Program where
  sections := [ { name := .text, items := x86Code ⸨prog|
        g:
          xchgq %rax, %rax
          ret
        .Lg_end:
      ⸩ } ]
  symbols := [ { name := "g", type := .function,
                 definition := some (.atLabel (.untilLabel ".Lg_end")) } ]
#guard (X86Asm.check {} selfXchg).toBool
#guard !(X86Asm.emitObject {} selfXchg).toBool
```

`docs/ASM.md`, "Checking", lists the structural rules, and the
per-architecture documents list the rest. Many came from probing GNU `as`
and `ld` as black boxes. The probes are recorded beside the rules.

# Verified building blocks
%%%
tag := "blocks"
%%%

A compiler backend needs some code sequences that are easy to get subtly
wrong: prologues and epilogues with their CFI, argument passing and
`va_list`, block copies, jump tables, loads from a constant pool. This
library provides them as Lean functions that return a fragment of Kraken
code, mostly together with a precondition, a postcondition, the registers
and flags it may clobber, and a proof. There are no pseudo-instructions
and no expansion pass: the compiler puts the returned instructions in its
program.

{name X86Asm.Block.copy}`Block.copy` copies `n` bytes between two memory
operands. Below its threshold it is unrolled into the widest moves that
fit. Here 15 bytes are moved as 8, 4, 2 and 1, through the scratch
register `%rax`.

```lean (name := copy1)
#eval match X86Asm.Block.copy { n := 15, src := ⟨.rsi, 0⟩, dst := ⟨.rdi, 0⟩ } with
  | .ok v => IO.print (Kraken.X64.toATT v.prog)
  | .error e => IO.println e
```
```leanOutput copy1
movq (%rsi), %rax
movq %rax, (%rdi)
movl 8(%rsi), %eax
movl %eax, 8(%rdi)
movw 12(%rsi), %ax
movw %ax, 12(%rdi)
movb 14(%rsi), %al
movb %al, 14(%rdi)
```

Its contract is {name X86Asm.Block.CopyArgs.spec}`CopyArgs.spec`. It
assumes the request is accepted (`a.ok = true`) and the layout is well
formed, and it covers both the unrolled and the `rep movs` forms. A
request is refused, with its reasons, if for example its size is 2 GiB or
more, the unrolled form would use an operand's base register or `%rsp` as
scratch, or the unrolled form would be over 4096 bytes.

```lean (name := copy2)
#check @X86Asm.Block.CopyArgs.spec
```
```leanOutput copy2
X86Asm.Block.CopyArgs.spec : ∀ (a : X86Asm.Block.CopyArgs),
  a.ok = true →
    ∀ [l : Kraken.WellFormedLayout a.prog] (g : X86Asm.Block.CopyGhost),
      FragmentSpec a.prog (a.pre g) fun s s' => a.post g s s' ∧ a.clobbers.Agree s s'
```

`FragmentSpec p pre post` is a statement about Kraken's executable
semantics. From any state satisfying `pre`, running `p` reaches its end in
a state satisfying `post`. Here `pre` says the direction flag is clear and
memory splits into the source bytes `bs`, `n` writable destination bytes
and the rest, which satisfies a predicate `R`. `post` says the source
still holds `bs`, the destination now holds `bs`, and the rest of memory
again satisfies `R`. That is a frame predicate, not byte-for-byte
preservation; taking `R` to be equality with the old contents gives that.
The registers, flags and direction flag outside the clobbers are as
before.

The other blocks have contracts of the same kind. A few:

- {name X86Asm.Frame.function_correct}`Frame.function_correct`: for a
  static frame (no dynamic area, no realignment, and under a page), and a
  label-closed body with a proof that it runs to its end from the frame
  invariant and re-establishes it, together with a postcondition that the
  epilogue does not disturb: the prologue, body and epilogue, started in a
  state satisfying Kraken's System V call predicate, reach the return
  address in a state satisfying its return predicate and the body's
  postcondition.
- {name X86Asm.Call.classify_gpRegs}`Call.classify_gpRegs`: the shared
  argument classifier uses exactly the first `gpUsed` integer argument
  registers, in order.
- {name X86Asm.Link.dataAddr_correct}`Link.dataAddr_correct`: under every
  code model, the code that loads a symbol's address leaves in the
  register the address the link model binds the symbol to, directly or
  through the GOT. Its premises are about the link, not established by the
  code: a well-formed link model whose indirection agrees with the code
  model, a layout that puts every label where the model defines it, a
  binding for the symbol, and, on the GOT path, the symbol's GOT slot
  already holding that address (a loader assumption).
- {name X86Asm.Peephole.refines}`Peephole.refines`: the optional peephole
  pass refines the program, one stretch of straight-line control at a
  time. The theorem's runs stop at the program's end or on arriving at a
  stop, such as a `call` or a `ret`, before executing it; it says nothing
  about execution across calls and returns. Given a rewrite plan the
  pass's checker accepts, if every such run of the original program from
  a block reaches an exit in a state satisfying some predicate, then every
  such run of the output from the same block and state reaches the
  corresponding exit in a state that agrees with one satisfying the
  predicate. Where the configuration says so, the status flags may differ
  at a `ret` and at calls of the functions it names as following the
  ABI.

```lean -show
example := @X86Asm.Frame.function_correct
example := @X86Asm.Call.classify_gpRegs
example := @X86Asm.Link.dataAddr_correct
example := @X86Asm.Peephole.refines
```

Some configurations the generators accept have no proof yet: realigned
frames (with a slot aligned to more than 16 bytes), static frames of a
page or more (the probed allocation itself is proved), and the
general-dynamic TLS sequence with its padding prefixes, which Kraken does
not execute. `STATUS.md` lists these and the other gaps; the harnesses
test them.

These are x86-64's. On AArch64, milestone 14 proved the three
feasibility theorems (a prologue, body and epilogue with a frame record,
an `adrp` and `ldr` load from a constant pool, and a jump-table dispatch),
and milestone 19 the integer building blocks (block copy and set, jump
tables, the builtins, `Select`, `Const.movImm`) and the frame, call and
`va_start` contracts. The floating-point blocks (18), atomics and TLS
(20), hardening (21) and direct ELF output (22) are still to come.

# Proved, tested and trusted
%%%
tag := "trust"
%%%

*Proved.* On x86-64,
{name X86Asm.Decode.encode_resolve_decode}`Decode.encode_resolve_decode`
says that the encoder and the decoder agree. For every Kraken instruction,
layout, address and resolution of the GOT, PLT and TLS references: if the
encoder succeeds and its fixups resolve, the decoder reads the bytes back
as the instruction's normal form and uses all of them.

```lean (name := inv1)
#check @X86Asm.Decode.encode_resolve_decode
```
```leanOutput inv1
@X86Asm.Decode.encode_resolve_decode : ∀ {i : Instr} {bs : X86Asm.Encode.BranchSize} {mv : Bool}
  {f : X86Asm.Encode.Fragment},
  X86Asm.Encode.encode i bs mv = Except.ok f →
    ∀ {L : Kraken.Label → Option Int} {R : SymModifier → Kraken.Label → Option Int} {pc : Int} {bytes : List UInt8},
      X86Asm.Encode.Fragment.resolve L pc f R = Except.ok bytes →
        ∃ n',
          X86Asm.Decode.normalise L pc i bs mv R = Except.ok n' ∧
            X86Asm.Decode.decodeList bytes = Except.ok (n', bytes.length)
```

{name X86Asm.checkInstr_ok_iff}`checkInstr_ok_iff` says the instruction
checker accepts a form exactly when it encodes and its CPU features are
enabled. The building blocks' contracts above (with the gaps listed
there), the link model's lowering and range theorems, the peephole pass,
and the JSON round trip
{name X86Asm.JsonFmt.fromJson_toJson}`JsonFmt.fromJson_toJson` are proved
too. On AArch64 the relaxation theorems, the instruction checker's
characterisation, the JSON round trip, and the link model's range and
lowering theorems are proved. The link-model theorems are stated relative
to the model; that its addresses are the linked image's, and that the
linker's veneers and PLT entries behave as `Veneer` says, are assumptions,
not proved. The AArch64 link oracle and `tests/aarch64/veneer.sh` give
evidence for selected behaviours these rely on, by running linked samples
and checking where branches go, but neither compares a model with a linked
image. The encoder's inverse theorem is proved too (milestone 19):
{name AArch64Asm.Decode.Inverse.encode_resolveWith_decode}`encode_resolveWith_decode`
says that when an encoded instruction's fixups resolve, decoding the bytes
gives the instruction back up to normalisation (a symbolic branch, for
instance, comes back with its resolved displacement). So are the
contracts of the AArch64 frames, calls and `va_start`
({name AArch64Asm.Frame.function_correct}`Frame.function_correct` and its
companions) and of the integer building blocks. The proofs depend only on Lean's three standard axioms. `sorry`,
`axiom`, `@[extern]`, `@[implemented_by]` and
`native_decide` are forbidden, and CI audits the theorems' dependencies
transitively.

```lean -show
example := @X86Asm.checkInstr_ok_iff
example := @X86Asm.JsonFmt.fromJson_toJson
```

*Tested against the GNU tools.* The decoder is written from the Intel and
Arm manuals, and a proof that the encoder and decoder agree cannot show
that both read the manual right. So oracles compare them with GNU `as`,
`objdump` and `readelf`, used as black boxes, on sampled instances.

- The x86-64 encoding oracle generates about 28,000 instances in every CI
  run, and about 1.4 million nightly, without consulting the encoder. Each
  is assembled by `as`, and three things are checked separately. The
  relocations must match ours: same symbol, type and addend. The bytes
  must equal ours, or be a documented alternative encoding, or decode with
  our decoder to the same instruction; this never excuses a relocation.
  And `objdump` must disassemble each to the original instruction, except
  for the listed alternatives, where `as` chooses a different instruction
  with the same effect (`xchg %ax, %ax` is `66 90`, a `nop`). A generated set of unencodable samples must be refused
  by our checker and rejected by `as`; the ones only binutils 2.46
  rejects are checked only against 2.46 or later. The relocated bytes are
  compared after resolving both sides with our own resolver, not `ld`'s.
- The AArch64 oracle generates samples of every encoding class, at both
  ends of every field. For each sample the encoder accepts, `as`'s word and
  relocations must equal ours exactly; there are no alternative encodings.
  `objdump` of `as`'s object and of our words must agree line by line,
  which compares the two disassemblies with each other, not with the input.
  Both sides, resolved at placements at and past the ends of each field's
  range, must give the same word. The samples that refer to external
  symbols, and 47 far ones, are linked with `ld`, and each linked word must
  equal ours. Each sample the encoder refuses must be rejected by `as` or
  be a documented refusal of a form `as` accepts.
- The data oracle assembles random data sections and compares every
  symbol's bytes, relocations and attributes with the program.
- On x86-64 the linker is not compared systematically. Its relocation
  arithmetic and ranges are checked by spot probes, and the link model
  states its assumptions as hypotheses.
- The harnesses link generated code with C compiled by GCC and run it:
  calls and varargs in both directions, frames (callee-saved registers,
  stack alignment, unwinding with `_Unwind_Backtrace`, and the unwind table
  at every instruction), block copies of every size from 0 to 512, the
  builtins against GCC's, jump tables in all three code models, shared
  libraries with symbol interposition, thread-local storage, atomics, the
  dynamic stack and the hardening options. CI runs them again from the
  direct ELF object, compared with the one `as` writes, and again with the
  peephole pass. On AArch64, programs written by the command-line tool
  (a framed function calling C, a loop, a global through `adrp` and
  `:lo12:`, bit manipulation, and branches that relaxation rewrites) are
  linked with C, non-PIC and PIE, and run, on Arm hardware in CI and
  under QEMU locally, each result compared with C's. The AArch64 link
  oracle links code-model samples, built by the emitters, as non-PIC and
  PIE executables and as a shared library whose globals an executable
  interposes, and compares every access with C. It also checks the ELF
  hygiene of every output (no text relocations, a non-executable stack),
  and asserts selected cases of the `ld` behaviours the checker's rules
  rest on, not every one in every link type: a change in `ld` elsewhere
  would not fail CI (`docs/ASM-aarch64.md`, "What GNU `ld` does").

The checker's guarantee, that an accepted program assembles to exactly the
object it describes, is tested this way, not proved. It is a guarantee
about one object: whether the final link succeeds, for example whether
every undefined symbol is defined somewhere, or whether the whole-link
conditions behind `--assume-copy-relocs` hold, is the caller's.

*Trusted.* Kraken's semantics, as the meaning of every instruction. It is
fuzzed against hardware and Intel SDE on x86-64, and its scalar SSE
instructions come from the bit-exact
[lean-hardware-float](https://github.com/kim-em/lean-hardware-float). The
floating-point contracts assume the default floating-point environment.
Also trusted: Kraken's printer for the forms the checker allows, the
link model's assumptions about the linker and loader (they are hypotheses
of its theorems), Lean core's JSON parser and printer, and the Lean
kernel. GNU `as` and `ld` are trusted to behave as they did in the
tests. ELF loading and CFI are covered by tests, not proofs. `STATUS.md` lists what is not yet proved, such as the
realigned frame prologue.

# JSON and the command line
%%%
tag := "json"
%%%

A compiler written in another language can target the library through the
`lean-verified-asm` command-line tool. A program in JSON mirrors the Lean
value one to one. Here is the start of `hello, world`:

```
{ "format": "lean-verified-asm", "version": 1, "target": "x86_64",
  "symbols": [
    {"name": "main", "type": "function",
     "definition": {"atLabel": {"size": {"untilLabel": ".Lmain_end"}, "log2Align": 4}}},
    {"name": "puts", "type": "function"} ],
  "sections": [
    {"name": ".rodata.str1.1", "items": [{"label": ".Lmsg"}, {"cstring": "hello, world"}]},
    {"name": ".text", "items": [
      {"align": 4},
      {"label": "main"},
      {"instr": {"op": "sub", "size": 64, "dst": "rsp", "src": {"imm": 8}}},
      ...
```

The tool decodes it, runs the same checker as the Lean API, and writes the
assembler source or the object. An AArch64 program has `"target": "aarch64"`
and Kraken's AArch64 instructions, and goes through the same tool:

```
lake exe lean-verified-asm tests/json/valid/hello.json -o hello.s --target=x86_64 --pie
gcc -pie hello.s -o hello
lake exe lean-verified-asm tests/json/aarch64/valid/hello.json -o hello-a64.s --target=aarch64 --pie
gcc -pie hello-a64.s -o hello-a64      # on an AArch64 machine
```

Options choose the code model (`--pie`, `--pic`), CPU features, CET and
the stack protector, and `--emit=obj` for the direct object. The exit code
says what went wrong. A checker refusal is exit 4, with every error and
its position. `schema/program.schema.json` is a JSON Schema for the
format, with a branch per target. On AArch64 the tool writes assembler
source only; the options it does not support yet, such as `--emit=obj`,
exit 2.

# Status
%%%
tag := "status"
%%%

The x86-64 target has the whole pipeline: the checker, the printer, the
direct ELF writer, the building blocks, the peephole pass, and the oracles
and harnesses above. Most building blocks have proved contracts, and
`STATUS.md` lists the gaps. AArch64 has completed milestones 14, 15, 16, 17
and 19 of 14 to 22: the three feasibility theorems and the Kraken
groundwork (14), its encoder, decoder, encoding oracle, layout and branch
relaxation, checker, JSON codec, CLI backend and end-to-end tests (15), its
program structure: the GOT, the code models with their checker rules and
emitters, the link model with its range and lowering theorems, and the data
and link oracles (16), the integer part of frames and calls, with their
contracts stated (17), and the integer building blocks with their proofs,
the proofs of the frame and call contracts, and the encoder's inverse
theorem (19). Then come floating point (18), atomics and thread-local
storage (20), hardening (21), and the peephole pass and direct ELF output
(22).

The compiler core, lean-verified-c-compiler, has completed its milestones
1 to 3. Its driver `lean-cc` compiles a first slice of C, with that slice
proved end to end against the C semantics and Kraken x86-64, and it emits
its assembly through this library's printer, pinned at an earlier commit.
Still open on this side are this repository's milestone-2 integration
gate (one program through the compiler core and this library, with the
adapter written on the compiler's side once asked for) and a declarative
specification of `Program.check` that the compiler has asked for
([#14](https://github.com/kim-em/lean-verified-asm/issues/14)), to prove
that its emission never fails.

The repository's `README.md` explains how to build, test and use the
library. `PLAN.md` is the design, `STATUS.md` says what is done, and
`docs/ASM.md` is the guide for backend authors.
