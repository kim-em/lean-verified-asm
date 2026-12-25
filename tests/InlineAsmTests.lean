/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.InlineAsm
import BlockInvariantsTests
import Lean.Data.Json

/-!
# Inline-asm unit tests

* the lexer (statements, comments, separators, positions);
* `parseTemplate`: refusals and their positions, prefix merging, case folding;
* `Att.parseInstr`: the relaxations and refusals;
* `parseTemplate` on the instructions Kraken lacks (`opaques`, as their bytes) and an unknown
  mnemonic before bad operands;
* `checkClobbers`: register names at every width, stores, the red zone's bounds, `%rsp`, the
  direction flag, unknown names, `implicitCc`, flags read that are not set on every path (made
  undefined, zero counts, counts in `%cl`, jumps to known targets, indirect jumps), the
  write sets of `opaques`, uninterpreted data;
* **the write set against Kraken's semantics.** Every instruction of the inline-asm corpus
  (`tests/inline-asm/corpus.json`, the accepted templates) and of `extra` below (the integer,
  SSE and FMA operations the encoder accepts, at several widths and operand forms) is run for one step
  of `Executable.step` from `LXA_INLINE_STATES` (default 200) pseudo-random states each, and
  every general-purpose register, vector register, the status flags, the direction flag, the
  segment bases, memory and the program counter that change must be in `Footprint.effects`
  (memory: every changed byte inside the declared explicit stores, at the addresses computed
  in the state, or for dynamic and implicit stores only some store declared, which is enough
  since every such store needs `"memory"`; the program counter: only a branch may leave the
  fall-through); conversely, every general-purpose register of the write set must change in
  some run of an instruction that completes one (the runs include `directed` states, so that a
  write made only on a condition random states almost never meet is witnessed), unless its
  operands make that impossible (`unchangeable`), so that the set is no wider than the semantics; and `InlineAsm.flagUse`
  (`flagProblems`): changing the flags an instruction
  does not read changes nothing but the flags, nor those it sets, nor a flag that stays defined
  when that flag is kept, and neither those it sets nor those that stay defined vary with the
  resolution of Kraken's nondeterminism (as a flag the semantics leaves undefined does). Runs that fault (a load outside the filled window, a division error, an
  out-of-range jump) are skipped; every instruction must complete at least one run, except
  `ud2` and `hlt`. Instructions naming a label are not run (the synthetic layout defines none;
  Kraken panics on an unresolved label). Every shift and rotate by `%cl` of `extra` is also run
  at every masked count and some it masks (`countSweep`, `countTests`), so each count, the zero
  count and the width boundaries included, is covered deterministically.
-/

namespace InlineAsmTests

open X86Asm X86Asm.InlineAsm X86Asm.Footprint VerifiedAsm
open BlockInvariantsTests (G rand below stepOnce fill gpr allGprs allMms randFlags randZmm toU64)

abbrev T := StateT (Array String) IO

def check (name : String) (ok : Bool) (msg : String := "") : T Unit := do
  unless ok do modify (·.push s!"inline asm: {name} {msg}")

def parseT (t : String) (clobbers : List String := []) (fs : FeatureSet := []) :
    IO (Except Error (Array Item)) :=
  pure (parseTemplate t clobbers fs)

def kindOf (r : Except Error (Array Item)) : String :=
  match r with
  | .ok items => s!"ok {items.size}"
  | .error e => e.refusal.kind

def posOf? (r : Except Error (Array Item)) : Option (Nat × Nat) :=
  match r with
  | .error { pos := some p, .. } => some (p.line, p.column)
  | _ => none

/-! ## The lexer -/

def lexed (t : String) : List String :=
  match lex t with
  | .ok ss => ss.toList.map Stmt.text
  | .error _ => ["<error>"]

def lexerTests : T Unit := do
  check "lex empty" (lexed "" == [])
  check "lex blank" (lexed " \n\t ;; \n" == [])
  check "lex separators" (lexed "a\n\tb; c;d" == ["a", "b", "c", "d"])
  check "lex hash" (lexed "a # b; c\nd" == ["a", "d"])
  check "lex block" (lexed "a /* x\n; y */ b" == ["a   b"])
  check "lex block glue" (lexed "n/**/op" == ["n op"])
  check "lex hash then slash-star" (lexed "a # /*\nb" == ["a", "b"])
  check "lex string keeps separators" (lexed ".ascii \"a;#b\"; c" == [".ascii \"a;#b\"", "c"])
  check "lex char constant" (lexed "movb $'#, %al; nop" == ["movb $'#, %al", "nop"])
  check "lex tab" (lexed "movl\t%eax" == ["movl %eax"])
  check "lex unterminated" (match lex "a /* b" with | .error (2, .unterminatedComment) => true | _ => false)
  check "lex unterminated string" (match lex "a \"b" with | .error (2, .stringLiteral) => true | _ => false)
  check "lex offsets" (match lex "  ab\n c" with
    | .ok #[s1, s2] => s1.map (·.2) == #[2, 3] && s2.map (·.2) == #[6]
    | _ => false)

/-! ## The template parser -/

def parserTests : T Unit := do
  let r ← parseT ""
  check "barrier" (kindOf r == "ok 0")
  let r ← parseT "nop\n\tnop; nop"
  check "three nops" (kindOf r == "ok 3")
  let r ← parseT "lock; incl (%rdi)"
  check "lock merge" (match r with
    | .ok #[.kraken (.instr (.regular _ _ (.inc _) true))] => true | _ => false) (kindOf r)
  let r ← parseT "lock\n\tlock incl (%rdi)"
  check "lock twice" (r matches .error _) (kindOf r)
  let r ← parseT "NOP; MovL %EAX, %ECX"
  check "case folding" (kindOf r == "ok 2") (kindOf r)
  let r ← parseT "movl $1, %eax\n\tcpuid"
  check "cpuid" (match r with
    | .ok #[.kraken (.instr _), .kraken (.byteArray b)] => b.toList == [0x0f, 0xa2]
    | _ => false) (kindOf r)
  for (t, bs) in [("pause", [0xf3, 0x90]), ("LFENCE", [0x0f, 0xae, 0xe8]),
      ("sfence", [0x0f, 0xae, 0xf8]), ("rdtsc", [0x0f, 0x31])] do
    let r ← parseT t
    check s!"opaque {t}" (match r with
      | .ok #[.kraken (.byteArray b)] => b.toList == (bs : List UInt8) | _ => false) (kindOf r)
  let r ← parseT "rdtscp"
  check "rdtscp needs its feature" (kindOf r == "rejected") (kindOf r)
  let r ← parseT "rdtscp" [] [.rdtscp]
  check "rdtscp" (match r with
    | .ok #[.kraken (.byteArray b)] => b.toList == [0x0f, 0x01, 0xf9] | _ => false) (kindOf r)
  let r ← parseT "nop; rdtsc %eax"
  check "opaque operand" (kindOf r == "unsupportedInstruction" && posOf? r == some (1, 6))
    s!"{kindOf r} {posOf? r}"
  let r ← parseT "lock; cpuid"
  check "opaque prefix" (kindOf r == "unsupportedPrefix") (kindOf r)
  -- An unknown mnemonic is reported before its operands are read.
  let r ← parseT "TEST0 out:%ecx in:%edi"
  check "unknown mnemonic first" (kindOf r == "unknownMnemonic" && posOf? r == some (1, 1))
    s!"{kindOf r} {posOf? r}"
  let r ← parseT "nop\n  frob (%rax,,)"
  check "unknown mnemonic first, line 2" (kindOf r == "unknownMnemonic" && posOf? r == some (2, 3))
    s!"{kindOf r} {posOf? r}"
  let r ← parseT "frob \"hello\""
  check "unknown mnemonic before a string" (kindOf r == "unknownMnemonic" && posOf? r == some (1, 1))
    s!"{kindOf r} {posOf? r}"
  let r ← parseT "frob 'a"
  check "unknown mnemonic before a character" (kindOf r == "unknownMnemonic") (kindOf r)
  let r ← parseT "frob: nop"
  check "label before the mnemonic check" (kindOf r == "labelDefinition") (kindOf r)
  let r ← parseT ".frob \"a\""
  check "directive before the mnemonic check" (kindOf r == "directive") (kindOf r)
  let r ← parseT "movl $'a, %eax"
  check "known mnemonic with a character" (kindOf r == "characterConstant") (kindOf r)
  let r ← parseT "lock; incl (%rdi)"
  check "prefix statement is not a mnemonic" (kindOf r == "ok 1") (kindOf r)
  let r ← parseT "movl %eax"
  check "known mnemonic, bad operands" (kindOf r == "unsupportedInstruction") (kindOf r)
  let r ← parseT "  movl $1, %eax ; 1:"
  check "label position" (kindOf r == "labelDefinition" && posOf? r == some (1, 19)) s!"{posOf? r}"
  let r ← parseT "foo$bar: nop"
  check "label with $" (kindOf r == "labelDefinition") (kindOf r)
  let r ← parseT ".Lfoo$bar: nop"
  check "local label with $" (kindOf r == "labelDefinition") (kindOf r)
  let r ← parseT "addr32; movl symbol, %eax"
  check "standalone addr32" (kindOf r == "foldedPrefix") (kindOf r)
  let r ← parseT "data16; nop"
  check "standalone data16" (kindOf r == "foldedPrefix") (kindOf r)
  let r ← parseT "notrack; jmp *%rax"
  check "standalone notrack" (kindOf r == "ok 1") (kindOf r)
  let r ← parseT "rep; stosb"
  check "standalone rep" (kindOf r == "ok 1") (kindOf r)
  let r ← parseT "repe; cmpsb"
  check "standalone repe" (kindOf r == "unsupportedPrefix") (kindOf r)
  let r ← parseT "rex64; nop"
  check "standalone rex64" (kindOf r == "unsupportedPrefix" || kindOf r == "unknownMnemonic") (kindOf r)
  let r ← parseT "fs; movl (%rax), %ecx"
  check "standalone fs" (kindOf r == "unsupportedPrefix") (kindOf r)
  let r ← parseT "addr32 movl symbol, %eax"
  check "addr32 in the statement" (kindOf r == "ok 1") (kindOf r)
  let r ← parseT "addl $1_0, %eax"
  check "number position" (kindOf r == "unsupportedNumber" && posOf? r == some (1, 7)) s!"{posOf? r}"
  let r ← parseT "movq %r8d, %rax"
  check "operand error position" (kindOf r == "unsupportedInstruction") s!"{kindOf r}"
  let r ← parseT "nop" ["eflags"]
  check "unknown clobber" (kindOf r == "unknownClobber")
  let r ← parseT "popcntq %rax, %rcx" [] [.popcnt]
  check "features" (kindOf r == "ok 1") (kindOf r)
  let r ← parseT "❰ default ❱"
  check "non-ASCII" (kindOf r == "unsupportedCharacter")
  -- `5--5` parses (as `5 - (-5)`, as for `as`), but the printer does not render arithmetic.
  let r ← parseT "pushq $5--5"
  check "double minus" (kindOf r == "formIssues") (kindOf r)
  let r ← parseT "movl $1, %eax; mov $1, (%rax)"
  check "ambiguous suffix" (kindOf r == "ambiguousSuffix" && posOf? r == some (1, 16))
    s!"{kindOf r} {posOf? r}"
  let r ← parseT "nop; {vex} nop"
  check "pseudo-prefix" (kindOf r == "pseudoPrefix" && posOf? r == some (1, 6)) s!"{posOf? r}"

/-! ## The AT&T parser -/

/-- The printing of what `t` parses to, or the refusal's kind. -/
def att (t : String) : String :=
  match Att.parseInstr t with
  | .ok i => Att.print i
  | .error e => refusalOf e.kind |>.kind

def attTests : T Unit := do
  let cases : List (String × String) :=
    [ ("addl %ecx, %eax", "addl %ecx, %eax"),
      ("ADDL %ECX,%EAX", "addl %ecx, %eax"),
      ("addl\t% ecx ,  %eax", "addl %ecx, %eax"),
      ("mov %eax, %ebx", "movl %eax, %ebx"),
      ("mov $1, (%rax)", "ambiguousSuffix"),
      ("movl $0x10, %eax", "movl $16, %eax"),
      ("movl $010, %eax", "movl $8, %eax"),
      ("movl $0b101, %eax", "movl $5, %eax"),
      ("movl $-0x80, %eax", "movl $-128, %eax"),
      ("movq $9223372036854775808, %rax", "unsupportedNumber"),
      ("movq $-9223372036854775808, %rax", "movq $-9223372036854775808, %rax"),
      ("movl 0(%rax), %ecx", "movl (%rax), %ecx"),
      ("movl (%rax,%rbx), %ecx", "movl (%rax,%rbx,1), %ecx"),
      ("movl (,%rbx,4), %ecx", "movl (,%rbx,4), %ecx"),
      ("movl (%eax), %ecx", "movl (%eax), %ecx"),
      ("movl (%eax,%rbx), %ecx", "syntax"),
      ("movl (%ax), %ecx", "syntax"),
      ("movq foo(%rip), %rax", "movq foo(%rip), %rax"),
      ("movq foo@gotpcrel(%rip), %rax", "movq foo@GOTPCREL(%rip), %rax"),
      ("movq %fs:0, %rax", "movq %fs:0, %rax"),
      ("movq %es:0, %rax", "syntax"),
      ("leaq 8(%rax,%rbx,4), %rcx", "lea 8(%rax,%rbx,4), %rcx"),
      ("movzbl %al, %eax", "movzx %al, %eax"),
      ("movzbl (%rax), %eax", "movzbl (%rax), %eax"),
      ("movslq %eax, %rax", "movsx %eax, %rax"),
      ("movzbl %ax, %eax", "unsupportedInstruction"),
      ("bsfq %rax, %rbx", "bsf %rax, %rbx"),
      ("bsfl %rax, %rbx", "unsupportedInstruction"),
      ("cmovzq %rax, %rbx", "cmove %rax, %rbx"),
      ("setnae %al", "setb %al"),
      ("jz foo", "je foo"),
      ("jz .+2", "unsupportedInstruction"),
      ("sall $2, %eax", "shll $2, %eax"),
      ("sarq %rax", "sarq $1, %rax"),
      ("xchgq (%rdx), %rax", "xchgq %rax, (%rdx)"),
      ("cqo", "cqto"), ("cdqe", "cltq"),
      ("retq", "ret"), ("callq *%rax", "call *%rax"), ("retl", "unsupportedInstruction"),
      ("jmp .+5", "jmp .+5"), ("{disp32} jmp .+1000", "{disp32} jmp .+1000"),
      ("{disp32} jmp .+5", "unsupportedInstruction"),
      ("call bar@PLT", "call bar@PLT"),
      ("notrack jmp *(%rax)", "notrack jmp *(%rax)"),
      ("lock cmpxchgq %rcx, (%rdi)", "lock cmpxchgq %rcx, (%rdi)"),
      ("rep movsb", "rep movsb"), ("addr32 rep stosq", "addr32 rep stosq"),
      ("jecxz foo", "jecxz foo"),
      ("data16 nop", "data16 nop"), ("{disp8} nopl 0(%rax)", "{disp8} nopl 0(%rax)"),
      ("pushq $5--5", "pushq $5--5"),
      ("movq %rax, %xmm0", "movq %rax, %xmm0"),
      ("cvtsi2sdq %rax, %xmm1", "cvtsi2sd %rax, %xmm1"),
      ("cvtsi2sd (%rax), %xmm1", "unsupportedInstruction"),
      ("mov %rax, %xmm1", "unsupportedInstruction"),
      ("addll %ecx, %eax", "unknownMnemonic"), ("jmpq foo", "unsupportedInstruction"),
      ("jmpq *%rax", "jmp *%rax"), ("callq foo", "call foo"), ("leaveq", "leave"),
      ("seteb %al", "sete %al"), ("movsxb %al, %ecx", "unknownMnemonic"),
      ("movl%eax, %ecx", "syntax"), ("movl $1,%eax", "movl $1, %eax"),
      ("rep addr32 movsb", "addr32 rep movsb"), ("addr32 movl (%eax), %ecx", "movl (%eax), %ecx"),
      ("addr32 movl (%rax), %ecx", "unsupportedInstruction"),
      ("movl $-0, %eax", "movl $0, %eax"), ("movq -0(%rax), %rax", "movq (%rax), %rax"),
      ("imul $3, %eax, %ebx", "imull $3, %eax, %ebx"),
      ("cpuid", "unknownMnemonic"), ("repe cmpsb", "unsupportedPrefix"),
      ("{vex} nop", "pseudoPrefix"), ("movabsq $1, %rax", "movabs"),
      ("mov.s %eax, %ebx", "mnemonicSuffix"), ("addl $1_0, %eax", "unsupportedNumber"),
      ("jmp 1f", "localLabelReference"), ("movl $4/2, %eax", "unsupportedCharacter"),
      ("movl $(4), %eax", "syntax"), ("nop nop", "unsupportedInstruction"),
      ("addl %ecx", "unsupportedInstruction"), ("addl %ecx,, %eax", "syntax"),
      ("movl $foo@bogus, %eax", "syntax"), ("% eax", "syntax"), ("", "syntax"),
      -- Quoted names (issue #56): the printer quotes names that are not plain.
      ("movq \"$1\"(%rip), %rax", "movq \"$1\"(%rip), %rax"),
      ("movq $\"a b\"+4, %rax", "movq $\"a b\"+4, %rax"),
      ("call \"$f\"@plt", "call \"$f\"@PLT"), ("je \"9\"", "je \"9\""),
      ("jmp \"%rax\"", "jmp \"%rax\""), ("movq \"foo\"(%rip), %rax", "movq foo(%rip), %rax"),
      ("movq .foo(%rip), %rax", "movq \".foo\"(%rip), %rax"),
      ("movq \".\"(%rip), %rax", "movq \".\"(%rip), %rax"),
      ("movq \"q\\\"x\\\\y\"(%rip), %rax", "movq \"q\\\"x\\\\y\"(%rip), %rax"),
      ("movq \"a\\\\\"(%rip), %rax", "syntax"), ("movq \"a\\x\"(%rip), %rax", "syntax"),
      ("movq \"a@b\"(%rip), %rax", "unsupportedCharacter"), ("movq \"ab(%rip), %rax", "syntax"),
      ("movq \"\"(%rip), %rax", "syntax"), ("\"movq\" %rax, %rbx", "syntax") ]
  for (t, want) in cases do
    check s!"att `{t}`" (att t == want) s!"gives `{att t}`, expected `{want}`"
  -- The table is the printer's: every sample is filed under the mnemonic it prints.
  check "att table" (Att.table.size > 300) s!"{Att.table.size}"
  check "att prefixes" (Att.printedPrefixes ==
    ["lock", "addr32", "rep", "notrack", "data16", "{disp8}", "{disp32}"]) s!"{Att.printedPrefixes}"

/-! ## Clobbers -/

def items! (t : String) (fs : FeatureSet := []) : IO (Array Item) := do
  match ← parseT t [] fs with
  | .ok i => return i
  | .error e => throw (IO.userError s!"{t}: {e}")

def issues (items : Array Item) (outs : List Output) (cl : List String) : List ClobberIssue :=
  match checkClobbers items outs cl with
  | .ok () => []
  | .error (.issues es) => es.toList.map (·.issue)
  | .error (.unknownClobber _) => [.stackPointer, .stackPointer]

def clobberTests : T Unit := do
  for n in ["rax", "eax", "ax", "al", "ah", "%eax"] do
    check s!"name {n}" (Clobber.ofName? n == some (.gpr .rax))
  for n in ["r8", "r8d", "r8w", "r8b"] do
    check s!"name {n}" (Clobber.ofName? n == some (.gpr .r8))
  check "name xmm7" (Clobber.ofName? "xmm7" == some (.vec 7))
  check "name zmm31" (Clobber.ofName? "zmm31" == some (.vec 31))
  check "name xmm32" (Clobber.ofName? "xmm32" == none)
  check "name xmm01" (Clobber.ofName? "xmm01" == none)
  check "name st(1)" (Clobber.ofName? "st(1)" == some (.other "st(1)"))
  check "name cc" (Clobber.ofName? "cc" == some .cc)
  check "name bogus" (Clobber.ofName? "bogus" == none)
  let i ← items! "movb $1, %ah"
  check "ah is rax" (issues i [] ["eax"] == [])
  check "ah needs rax" (issues i [] ["rbx"] == [.gpr .rax])
  check "ah output" (issues i [.ofReg (_root_.Reg.ah)] [] == [])
  -- Any store needs "memory"; there is no memory-output exemption.
  let i ← items! "movl %eax, 8(%rdi)"
  let a8 : _root_.AddrExpr := { base := some (.reg .rdi), idx := none, disp := .int64 8 }
  check "mem needs memory" (issues i [] [] == [.memory (.addr .W64 a8 4)])
  check "mem clobber" (issues i [] ["memory"] == [])
  -- The red zone: [%rsp-128, %rsp), 64-bit addressing, a literal displacement.
  let rz (t : String) (cl : List String) : IO (List String) := do
    return (issues (← items! t) [] cl).map fun | .memory _ => "memory" | .redzone _ => "redzone" | _ => "other"
  check "redzone" ((← rz "movq %rax, -8(%rsp)" ["redzone"]) == [])
  check "redzone not memory" ((← rz "movq %rax, -8(%rsp)" ["memory"]) == ["redzone"])
  check "redzone bottom" ((← rz "movq %rax, -128(%rsp)" ["redzone"]) == [])
  check "below the red zone" ((← rz "movq %rax, -136(%rsp)" ["redzone"]) == ["memory"])
  check "straddling the bottom" ((← rz "movq %rax, -132(%rsp)" []) == ["memory", "redzone"])
  check "straddling the top" ((← rz "movq %rax, -4(%rsp)" ["memory"]) == ["redzone"])
  check "above %rsp" ((← rz "movq %rax, 8(%rsp)" ["redzone"]) == ["memory"])
  check "above %rsp, memory only" ((← rz "movq %rax, 8(%rsp)" ["memory"]) == ["redzone"])
  check "lock or barrier" ((← rz "lock orl $0, (%rsp)" ["cc", "memory"]) == ["redzone"])
  check "32-bit %esp" ((← rz "movq %rax, -8(%esp)" ["redzone"]) == ["memory"])
  check "indexed from %rsp" ((← rz "movq %rax, -8(%rsp,%rcx,1)" []) == ["memory", "redzone"])
  check "through another register" ((← rz "movq %rax, -8(%rbp)" ["redzone"]) == ["memory"])
  -- Once %rsp is mentioned, any register may hold an address derived from it.
  check "derived from %rsp" ((← rz "leaq -8(%rsp), %rax; movq %rbx, (%rax)" ["rax", "memory"]) ==
    ["redzone"])
  check "derived from %rsp, both" ((← rz "leaq -8(%rsp), %rax; movq %rbx, (%rax)"
    ["rax", "memory", "redzone"]) == [])
  check "derived through a copy" ((← rz "movq %rsp, %rcx; movq %rcx, %rdx; movq %rbx, 8(%rdx)"
    ["rcx", "rdx", "memory"]) == ["redzone"])
  check "derived, string store" ((← rz "movq %rsp, %rdi; stosb" ["rdi", "memory"]) == ["redzone"])
  check "derived, %rip store" ((← rz "movq %rsp, %rcx; movq %rcx, foo(%rip)" ["rcx", "memory"]) ==
    ["redzone"])
  -- The rule is for the whole block, whatever the order.
  check "store before the mention" ((← rz "movq %rbx, (%rax); movq %rsp, %rcx" ["rcx", "memory"]) ==
    ["redzone"])
  check "backward jump" ((← rz "movq %rbx, (%rax); leaq -8(%rsp), %rax; jmp .-8" ["rax", "memory"]) ==
    ["redzone"])
  check "frame pointer" ((← rz "movq %rax, -8(%rbp)" ["memory"]) == ["redzone"])
  check "frame pointer, 32-bit name" ((← rz "movl %ebp, %ecx; movq %rax, (%rcx)" ["rcx", "memory"]) ==
    ["redzone"])
  check "frame pointer, both" ((← rz "movq %rax, -8(%rbp)" ["memory", "redzone"]) == [])
  check "no stack name" ((← rz "movq %rbx, (%rax); movq %rbx, (%rcx)" ["memory"]) == [])
  check "bts absolute" ((← rz "btsq %rax, 0" ["cc", "memory"]) == [])
  check "bts with a stack name" ((← rz "movq %rsp, %rax; btsq %rax, 0" ["rax", "cc", "memory"]) ==
    ["redzone"])
  check "string store with a stack name" ((← rz "movq %rbp, %rdi; stosb" ["rdi", "memory"]) ==
    ["redzone"])
  -- Bit-string writes with a register index may write any word.
  check "bts register index" ((← rz "btsl %ecx, (%rdi)" ["cc"]) == ["memory"])
  check "bts register index from %rsp" ((← rz "btsq %rcx, -8(%rsp)" ["cc", "redzone"]) == ["memory"])
  check "bts immediate index" ((← rz "btsl $3, -8(%rsp)" ["cc", "redzone"]) == [])
  check "flags alias" (issues (← items! "addl %ecx, %eax") [.gpr .rax] ["flags"] == [])
  -- `pop` computes its address after the increment: from %rsp, the write is dynamic.
  let i ← items! "popq 8(%rsp)"
  check "pop to an address from %rsp" (match i with
    | #[.kraken (.instr x)] => ((effects x).mems matches [.dynamic ..]) | _ => false)
  let i ← items! "popq 8(%rdi)"
  check "pop to another address" (match i with
    | #[.kraken (.instr x)] => ((effects x).mems matches [.addr _ _ 8]) | _ => false)
  let i ← items! "pushq %rax; popq %rax"
  check "push/pop" (issues i [.gpr .rax] ["memory", "rsp", "redzone"] == [.stackPointer, .stackPointer])
  -- `push` writes below %rsp: refused, and its store needs "redzone" too.
  check "push needs redzone" (issues i [.gpr .rax] ["memory"] |>.any (· matches .redzone _))
  let i ← items! "std; cld; jmp foo"
  check "std cld" (issues i [] [] == [])
  let i ← items! "std; jmp foo; cld"
  check "std branch" (issues i [] [] == [.directionFlagAtBranch])
  let i ← items! "std"
  check "std left set" (issues i [] [] == [.directionFlagLeftSet])
  let i ← items! "rep movsb"
  check "rep movsb" (issues i [.gpr .rsi, .gpr .rdi] [] == [.gpr .rcx, .memory (.implicit "string store through %rdi")])
  let i ← items! "movsb"
  check "movsb no rcx" (issues i [.gpr .rsi, .gpr .rdi] ["memory"] == [])
  let i ← items! "addl %ecx, %eax"
  check "flags" (issues i [.gpr .rax] [] == [.flags])
  check "unknown name" (checkClobbers i [] ["flags!"] matches .error (.unknownClobber _))
  -- `implicitCc`: the flags count as clobbered, as GCC treats every asm on x86.
  let implicitIssues (items : Array Item) (outs : List Output) (cl : List String) :
      List ClobberIssue :=
    match checkClobbers items outs cl (implicitCc := true) with
    | .ok () => []
    | .error (.issues es) => es.toList.map (·.issue)
    | .error (.unknownClobber _) => [.stackPointer, .stackPointer]
  check "implicit cc" (implicitIssues i [.gpr .rax] [] == [])
  check "implicit cc, registers still checked" (implicitIssues i [] [] == [.gpr .rax])
  -- Flags are never an input: a read needs an earlier setting in the block, either way.
  let i ← items! "adcl %ecx, %eax"
  check "adc reads CF" (issues i [.gpr .rax] ["cc"] == [.flagsInput [.cf]])
  check "adc reads CF, implicit" (implicitIssues i [.gpr .rax] [] == [.flagsInput [.cf]])
  let i ← items! "addl %ecx, %eax; adcl %ebx, %edx"
  check "add then adc" (implicitIssues i [.gpr .rax, .gpr .rdx] [] == [])
  let i ← items! "incl %eax; adcl %ebx, %edx"
  check "inc leaves CF" (implicitIssues i [.gpr .rax, .gpr .rdx] [] == [.flagsInput [.cf]])
  let i ← items! "sete %al"
  check "sete reads ZF" (issues i [.gpr .rax] [] == [.flagsInput [.zf]])
  let i ← items! "cmpl %ecx, %edx; cmovgl %ecx, %eax"
  check "cmp then cmov" (implicitIssues i [.gpr .rax] [] == [])
  let i ← items! "btl $3, %ecx; cmovgl %ecx, %eax"
  check "bt sets only CF" (implicitIssues i [.gpr .rax] [] == [.flagsInput [.zf, .sf, .of]])
  let i ← items! "shll %cl, %eax; setc %dl"
  check "shift by %cl may set nothing" (implicitIssues i [.gpr .rax, .gpr .rdx] [] ==
    [.flagsInput [.cf]])
  -- A shift or rotate by `%cl` keeps some flags defined: unchanged for a zero count, set
  -- otherwise.
  let regs := [.gpr .rax, .gpr .rbx, .gpr .rdx]
  for (t, exp) in [
      ("testl %eax, %eax; shll %cl, %edx; setz %al", []),
      ("testl %eax, %eax; shll %cl, %edx; setp %al", []),
      ("testl %eax, %eax; shll %cl, %edx; sets %al", []),
      ("testl %eax, %eax; shll %cl, %edx; seto %al", [.flagsInput [.of]]),
      ("addl %eax, %eax; shll %cl, %edx; setc %al", []),
      ("addl %eax, %eax; shrq %cl, %rdx; setc %al", []),
      ("addl %eax, %eax; shlb %cl, %dl; setc %al", [.flagsInput [.cf]]),
      ("addl %eax, %eax; shrw %cl, %dx; setc %al", [.flagsInput [.cf]]),
      ("addl %eax, %eax; sarb %cl, %dl; setc %al", []),
      ("addl %eax, %eax; shlb %cl, %dl; setz %al", []),
      ("addl %eax, %eax; rolb %cl, %dl; setc %al", []),
      ("addl %eax, %eax; rorq %cl, %rdx; setc %al", []),
      ("addl %eax, %eax; rolb %cl, %dl; seto %al", [.flagsInput [.of]]),
      ("addl %eax, %eax; shldl %cl, %ebx, %edx; setc %al", []),
      ("addl %eax, %eax; shrdq %cl, %rbx, %rdx; setz %al", []),
      ("addl %eax, %eax; shldl %cl, %ebx, %edx; seto %al", [.flagsInput [.of]]),
      ("addl %eax, %eax; shldw %cl, %bx, %dx; setz %al", [.flagsInput [.zf]]),
      ("addl %eax, %eax; shll %cl, %edx; adcl %ebx, %ebx", []),
      ("addl %eax, %eax; shldl %cl, %ebx, %edx; setp %al", []),
      ("addl %eax, %eax; shrdq %cl, %rbx, %rdx; sets %al", []),
      ("shll %cl, %edx; setz %al", [.flagsInput [.zf]]),
      -- `bt` preserves `ZF` but does not set it: still undefined after the shift.
      ("btl $0, %eax; shll %cl, %edx; setz %al", [.flagsInput [.zf]])] do
    check s!"by %cl: {t}" (implicitIssues (← items! t) regs [] == exp)
  -- The flags each `%cl` form keeps defined, exactly, at every width.
  let regOf : String → String
    | "b" => "%al" | "w" => "%ax" | "l" => "%eax" | _ => "%rax"
  let srcOf : String → String
    | "w" => "%bx" | "l" => "%ebx" | _ => "%rbx"
  let all4 : List Flag := [.cf, .sf, .zf, .pf]
  let matrix : List (String × List Flag) :=
    (["b", "w", "l", "q"].flatMap fun sz =>
      let r := regOf sz
      let wide := sz == "l" || sz == "q"
      [(s!"shl{sz} %cl, {r}", if wide then all4 else [.sf, .zf, .pf]),
       (s!"shr{sz} %cl, {r}", if wide then all4 else [.sf, .zf, .pf]),
       (s!"sar{sz} %cl, {r}", all4),
       (s!"rol{sz} %cl, {r}", [.cf]), (s!"ror{sz} %cl, {r}", [.cf]),
       (s!"rcl{sz} %cl, {r}", []), (s!"rcr{sz} %cl, {r}", [])]) ++
    (["w", "l", "q"].flatMap fun sz =>
      let e := if sz == "w" then [] else all4
      [(s!"shld{sz} %cl, {srcOf sz}, {regOf sz}", e), (s!"shrd{sz} %cl, {srcOf sz}, {regOf sz}", e)]) ++
    [("shll $3, %eax", []), ("rolb $1, %al", [])]
  check "stays defined: matrix size" (matrix.length == 36)
  for (t, exp) in matrix do
    let ok := match ← items! t with
      | #[.kraken (.instr i)] => (flagUse i).staysDefined == exp
      | _ => false
    check s!"stays defined: {t}" ok
  let i ← items! "shll $1, %eax; seto %dl"
  check "shift by 1 sets OF" (implicitIssues i [.gpr .rax, .gpr .rdx] [] == [])
  let i ← items! "shll $2, %eax; seto %dl"
  check "shift by 2 leaves OF undefined" (implicitIssues i [.gpr .rax, .gpr .rdx] [] ==
    [.flagsInput [.of]])
  let i ← items! "shll $32, %eax; setc %dl"
  check "shift by 32 is by 0" (implicitIssues i [.gpr .rax, .gpr .rdx] [] == [.flagsInput [.cf]])
  -- A flag an instruction leaves undefined is no longer set.
  let i ← items! "testl %eax, %eax; shll $2, %ecx; seto %dl"
  check "shift by 2 undefines OF" (implicitIssues i [.gpr .rcx, .gpr .rdx] [] ==
    [.flagsInput [.of]])
  let i ← items! "testl %eax, %eax; shll $2, %ecx; setz %dl"
  check "shift by 2 sets ZF" (implicitIssues i [.gpr .rcx, .gpr .rdx] [] == [])
  let i ← items! "testl %eax, %eax; andl %ecx, %ecx; setz %dl"
  check "and sets ZF" (implicitIssues i [.gpr .rcx, .gpr .rdx] [] == [])
  let i ← items! "addl %eax, %eax; andl %ecx, %ecx; adcl %ebx, %ebx"
  check "and keeps no flag but sets CF" (implicitIssues i [.gpr .rax, .gpr .rcx, .gpr .rbx] [] == [])
  let i ← items! "testl %eax, %eax; imull %ecx, %ecx; setz %dl"
  check "imul undefines ZF" (implicitIssues i [.gpr .rcx, .gpr .rdx] [] == [.flagsInput [.zf]])
  let i ← items! "testl %eax, %eax; btl $3, %ecx; setz %dl"
  check "bt keeps ZF" (implicitIssues i [.gpr .rdx] [] == [])
  let i ← items! "testl %eax, %eax; incl %ecx; setc %dl"
  check "inc keeps CF" (implicitIssues i [.gpr .rcx, .gpr .rdx] [] == [])
  let i ← items! "sarb $8, %al; setc %dl"
  check "sar by the width sets CF" (implicitIssues i [.gpr .rax, .gpr .rdx] [] == [])
  let i ← items! "shrb $8, %al; setc %dl"
  check "shr by the width leaves CF undefined" (implicitIssues i [.gpr .rax, .gpr .rdx] [] ==
    [.flagsInput [.cf]])
  let i ← items! "testl %eax, %eax; shll $0, %ecx; seto %dl"
  check "shift by 0 keeps OF" (implicitIssues i [.gpr .rcx, .gpr .rdx] [] == [])
  let i ← items! "rcll $0, %eax"
  check "rcl by 0 reads nothing" (implicitIssues i [.gpr .rax] [] == [])
  let i ← items! "rclb $9, %al"
  check "rcl of a byte by 9 reads nothing" (implicitIssues i [.gpr .rax] [] == [])
  let i ← items! "rclw $17, %ax"
  check "rcl of a word by 17 reads nothing" (implicitIssues i [.gpr .rax] [] == [])
  let i ← items! "testl %eax, %eax; rclb $9, %al; seto %dl"
  check "rcl of a byte by 9 undefines OF" (implicitIssues i [.gpr .rax, .gpr .rdx] [] ==
    [.flagsInput [.of]])
  let i ← items! "testl %eax, %eax; rclb $9, %al; setc %dl"
  check "rcl of a byte by 9 keeps CF" (implicitIssues i [.gpr .rax, .gpr .rdx] [] == [])
  let i ← items! "rcll $3, %eax"
  check "rcl by 3 reads CF" (implicitIssues i [.gpr .rax] [] == [.flagsInput [.cf]])
  -- A backward jump re-enters the block at its target with the flags set at the jump: to
  -- `seto` here, after `shll $2` has made `OF` undefined.
  let i ← items! "testl %eax, %eax; seto %al; shll $2, %ecx; jmp .-6"
  check "backward jump" (implicitIssues i [.gpr .rax, .gpr .rcx] [] == [.flagsInput [.of]])
  -- The same loop reading `ZF`, which `shll $2` sets: the back edge to `setz` drops `OF` from
  -- its entry flags but keeps `ZF`, and the block is accepted.
  let i ← items! "testl %eax, %eax; setz %al; shll $2, %ecx; jmp .-6"
  check "backward jump keeps ZF" (implicitIssues i [.gpr .rax, .gpr .rcx] [] == [])
  check "backward jump weakens the entry" (match (flagsBefore (flowItems i (jumpLandings i)))[1]? with
    | some fl => fl.contains .zf && !fl.contains .of
    | none => false)
  -- To `testl`, which sets `OF` again before `seto`.
  let i ← items! "testl %eax, %eax; seto %al; shll $2, %ecx; jmp .-8"
  check "backward jump to the setting" (implicitIssues i [.gpr .rax, .gpr .rcx] [] == [])
  -- A forward jump skips `imull` (which makes `ZF` undefined), and does not fall through.
  let i ← items! "testl %eax, %eax; jmp .+5; imull %ecx, %ecx; sete %al"
  check "forward jump over an undefining" (implicitIssues i [.gpr .rax, .gpr .rcx] [] == [])
  let i ← items! "testl %eax, %eax; jmp .+2; imull %ecx, %ecx; sete %al"
  check "forward jump to the undefining" (implicitIssues i [.gpr .rax, .gpr .rcx] [] ==
    [.flagsInput [.zf]])
  -- A jump out of the block leaves it: what follows the jump runs only from a jump to it.
  let i ← items! "imull %ecx, %ecx; jmp .+100; sete %al"
  check "jump out" (implicitIssues i [.gpr .rax, .gpr .rcx] [] == [])
  let i ← items! "jmp .+7; sete %al; jmp .+100; imull %ecx, %ecx; jmp .-8"
  check "jump back to the read" (implicitIssues i [.gpr .rax, .gpr .rcx] [] ==
    [.flagsInput [.zf]])
  -- An instruction `as` encodes with another length (`xchgq %rax, %rax`, `as`'s one-byte
  -- `nop`) leaves the layout unknown: the jump may reach `sete` directly, and is refused.
  let i ← items! "jmp .+5; xchgq %rax, %rax; testl %eax, %eax; sete %al"
  check "jump over an as-length difference" (implicitIssues i [.gpr .rax] [] ==
    [.flagsInput [.zf], .branchIntoInstruction])
  -- So does one naming a symbol, whose length `as` may decide from the code around the block
  -- (`jmp f@PLT` is two bytes next to a hidden definition of `f`).
  let i ← items! "jmp .+7; jmp f@PLT; testl %eax, %eax; sete %al"
  check "jump over a symbolic jump" (implicitIssues i [.gpr .rax] [] ==
    [.flagsInput [.zf], .branchIntoInstruction])
  let i ← items! "jmp .+8; addl $c, %ecx; testl %eax, %eax; sete %al"
  check "jump over a symbolic immediate" (implicitIssues i [.gpr .rax, .gpr .rcx] [] ==
    [.flagsInput [.zf], .branchIntoInstruction])
  -- Nothing in a template can add padding between its items: every directive is refused, and
  -- among items given directly an alignment or `nopalign` leaves the layout unknown.
  for d in [".align 16", ".p2align 4", ".balign 8", ".nops 3", ".fill 2, 1, 0x90", ".skip 2",
      ".space 2", ".org 8", ".code16"] do
    check s!"directive {d}" (kindOf (← parseT s!"nop; {d}; nop") == "directive")
  let i ← items! "jmp .+3; nop"
  check "jump with an alignment" (issues (i.push (Item.align 4 .explicit)) [] [] ==
    [.branchIntoInstruction])
  check "jump with nopalign" (issues (i.push (.kraken (.instr
    (.regular .W64 .W64 (.nopalign 16 none) false)))) [] [] |>.contains .branchIntoInstruction)
  -- A near jump to an in-block read: `{disp32} jmp .+133` is five bytes and lands on `sete`,
  -- past 128 `nop`s, so `sete` reads the flags on entry.
  let near := String.intercalate "; "
    (["{disp32} jmp .+133"] ++ List.replicate 128 "nop" ++ ["sete %al"])
  check "near jump to a read" (implicitIssues (← items! near) [.gpr .rax] [] ==
    [.flagsInput [.zf]])
  -- After `testl`, the same jump skips an `imull` (which makes `ZF` undefined) and 125 `nop`s.
  let near := String.intercalate "; "
    (["testl %eax, %eax", "{disp32} jmp .+133", "imull %ecx, %ecx"] ++ List.replicate 125 "nop" ++
      ["sete %al"])
  check "near jump over an undefining" (implicitIssues (← items! near) [.gpr .rax, .gpr .rcx] [] == [])
  -- Many branches to unknown targets share one meet.
  let many := String.intercalate "; "
    (["testl %eax, %eax"] ++ List.replicate 3000 "jne foo" ++ ["sete %al"])
  check "many unknown branches" (implicitIssues (← items! many) [.gpr .rax] [] == [])
  -- A long straight-line block is analysed in linear time.
  let long := String.intercalate "; " (List.replicate 5000 "addl %eax, %eax" ++ ["adcl %ebx, %ebx"])
  check "long block" (implicitIssues (← items! long) [.gpr .rax, .gpr .rbx] [] == [])
  -- An item reached only through a jump to an unknown target gets the flags after the jump.
  let i ← items! "testl %eax, %eax; jmp *%rdx; sete %al"
  check "reached only by an indirect jump" (implicitIssues i [.gpr .rax] [] == [])
  -- An indirect jump may still reach every item.
  let i ← items! "testl %eax, %eax; seto %al; shll $2, %ecx; jmp *%rdx"
  check "indirect jump" (implicitIssues i [.gpr .rax, .gpr .rcx] [] == [.flagsInput [.of]])
  -- So may every branch when the layout is not fixed (a relaxable `jne`).
  let i ← items! "testl %eax, %eax; seto %al; jne foo; shll $2, %ecx; jmp .-8"
  check "jump with a relaxable branch" (implicitIssues i [.gpr .rax, .gpr .rcx] [] ==
    [.flagsInput [.of], .branchIntoInstruction])
  let i ← items! "testl %eax, %eax; jne foo; sete %al"
  check "set before a branch" (implicitIssues i [.gpr .rax] [] == [])
  -- A forward branch may skip a later setting.
  let i ← items! "jmp foo; testl %eax, %eax; sete %al"
  check "set after a branch" (implicitIssues i [.gpr .rax] [] == [.flagsInput [.zf]])
  let i ← items! "jne foo"
  check "jne reads ZF" (implicitIssues i [] [] == [.flagsInput [.zf]])
  -- Instructions Kraken lacks, as their bytes, with their SDM write sets.
  let i ← items! "cpuid"
  check "cpuid writes" (issues i [] [] == [.gpr .rax, .gpr .rbx, .gpr .rcx, .gpr .rdx])
  check "cpuid outputs" (issues i [.gpr .rax, .gpr .rbx, .gpr .rcx, .gpr .rdx] [] == [])
  check "cpuid clobbers" (issues i [.gpr .rax, .gpr .rcx, .gpr .rdx] ["ebx"] == [])
  let i ← items! "lfence; rdtsc"
  check "rdtsc writes" (issues i [.gpr .rax] [] == [.gpr .rdx])
  let i ← items! "rdtscp" [.rdtscp]
  check "rdtscp writes" (issues i [.gpr .rax, .gpr .rdx] [] == [.gpr .rcx])
  let i ← items! "pause; sfence"
  check "pause and sfence write nothing" (issues i [] [] == [])
  -- A jump to a constant displacement must not land inside an item.
  let i ← items! "sfence; jmp .-2"
  check "jump into sfence" (issues i [] [] == [.branchIntoInstruction])
  let i ← items! "sfence; jmp .-3"
  check "jump to sfence" (issues i [] [] == [])
  let i ← items! "sfence; jmp .-4"
  check "jump before the block" (issues i [] [] == [])
  let i ← items! "jmp .+3; nop; nop; nop"
  check "jump to a nop" (issues i [] [] == [])
  let i ← items! "jmp .+3; movl $1, %eax"
  check "jump into movl" (issues i [.gpr .rax] [] == [.branchIntoInstruction])
  let i ← items! "jmp .+7; movl $1, %eax"
  check "jump to the end" (issues i [.gpr .rax] [] == [])
  let i ← items! "{disp32} jmp .+1000; nop"
  check "near jump out" (issues i [] [] == [])
  let i ← items! "jne foo; jmp .-2"
  check "jump past a relaxable branch" (implicitIssues i [] [] |>.contains .branchIntoInstruction)
  -- An indirect branch in a block with an integer `%rip` displacement.
  let i ← items! "leaq 1(%rip), %rax; jmp *%rax"
  check "indirect jump with a %rip offset" (issues i [.gpr .rax] [] == [.indirectBranchWithRipOffset])
  let i ← items! "movq (%rip), %rcx; call *%rax"
  check "indirect call with a %rip offset" (issues i [.gpr .rcx] [] |>.contains .indirectBranchWithRipOffset)
  let i ← items! "leaq foo+8(%rip), %rax; jmp *%rax"
  check "indirect jump with a symbol" (issues i [.gpr .rax] [] == [])
  let i ← items! "jmp *%rax"
  check "indirect jump alone" (issues i [] [] == [])
  let i ← items! "leaq -4(%rip), %rax"
  check "%rip offset alone" (issues i [.gpr .rax] [] == [])
  -- Other data is not interpreted.
  check "bytes" (issues #[.kraken (.byteArray ⟨#[0x90]⟩)] [] [] == [.uninterpreted])
  check "empty bytes" (issues #[.kraken (.byteArray ⟨#[]⟩), .zero 0] [] [] == [])
  check "zeros" (issues #[.zero 4] [] [] == [.uninterpreted])

/-! ## The write set against Kraken's semantics -/

/-- Instructions beyond the corpus, so that every operation the encoder accepts is run. -/
def extra : List String :=
  [ "movb $-1, (%rdi)", "movw %ax, 2(%rsi)", "movq 8(%rsi), %rax", "movsbw %al, %dx",
    "movswq (%rsi), %r9", "movzbw %ch, %ax", "pushq $7", "pushq (%rsi)", "popq (%rdi)",
    "leave", "leavew", "setb (%rdi)", "cmovgel %ecx, %edx", "cbtw", "cwtl", "cltq", "cwtd",
    "cltd", "cqto", "movsw", "movsl", "movsq", "rep movsw", "stosb", "stosw", "stosq",
    "rep stosl", "leal 4(%rsi,%rdi,8), %r10d", "leaw (%rax), %bx", "adcl $3, (%rdi)",
    "sbbb %al, %ah", "andw $0xff0, %cx", "orb $1, (%rsi)", "xorq (%rsi), %r11", "incw %dx",
    "decb (%rdi)", "negb %bh", "cmpq $5, (%rdi)", "testb $1, %al", "mulb %cl", "imulb %dl",
    "divb %cl", "idivw %cx", "idivb %cl", "movb $1, %ch", "movb %al, %dh", "imulw (%rsi), %ax", "notb (%rdi)", "shlb $3, %al", "shrw %cl, %dx",
    "sarl $31, (%rdi)", "rclq $1, %rax", "rcrb %cl, %bl", "rolq $13, %r12", "rorw %cl, (%rsi)",
    "shldl %cl, %ebx, %eax", "shrdw $3, %ax, (%rdi)", "bswap %r12d", "bsfw %cx, %dx",
    "btw %ax, %cx", "btrl $4, (%rdi)", "btcq %rax, %rbx", "xchgb %al, %ah", "xchgw %cx, (%rsi)",
    "xaddb %al, %bl", "cmpxchgb %cl, (%rdi)", "cmpxchgq %rcx, %rdx",
    "cmpxchgq %rax, %rdx", "cmpxchgw %ax, %dx", "cmpxchgl %eax, %edx", "cmpxchgq %rax, %rax",
    "cmpxchgl %eax, %eax", "cmpxchgb %al, %ah", "rorxq $5, %rax, %rbx",
    "shlxl %ecx, %eax, %edx", "shrxq %rcx, (%rsi), %r8", "sarxq %rdx, %rax, %r9", "cld", "std",
    "ret", "nop", "jmp *%rax", "call *%rcx",
    "mfence", "prefetcht1 (%rsi)", "prefetcht2 8(%rdi)", "tzcntw %ax, %cx", "lzcntq (%rsi), %rax",
    "popcntl %ecx, %edx", "adoxl %eax, %edx",
    "movaps %xmm1, %xmm2", "movapd (%rsi), %xmm3", "movups %xmm4, (%rdi)", "movdqa %xmm5, %xmm6",
    "movdqu %xmm7, 16(%rdi)", "addps %xmm1, %xmm2", "subps (%rsi), %xmm3", "andps %xmm1, %xmm0",
    "andnpd %xmm2, %xmm3", "orpd %xmm4, %xmm5", "xorpd %xmm6, %xmm7", "paddd %xmm1, %xmm2",
    "pand %xmm3, %xmm4", "pandn %xmm5, %xmm6", "por %xmm7, %xmm8", "pxor %xmm9, %xmm10",
    "movd %eax, %xmm11", "movd %xmm12, (%rdi)", "movq %xmm13, %rbx", "movq %xmm14, %xmm15",
    "movss (%rsi), %xmm1", "movss %xmm1, (%rdi)", "movsd %xmm2, %xmm3", "movsd %xmm4, 8(%rdi)",
    "addss %xmm1, %xmm2", "subsd (%rsi), %xmm3", "mulss %xmm4, %xmm5", "divsd %xmm6, %xmm7",
    "sqrtss %xmm8, %xmm9", "minsd %xmm10, %xmm11", "maxss %xmm12, %xmm13", "cvtss2sd %xmm1, %xmm2",
    "cvtsd2ss %xmm3, %xmm4", "comiss %xmm1, %xmm2", "ucomiss (%rsi), %xmm3", "comisd %xmm4, %xmm5",
    "cvtsi2sdq %rax, %xmm1", "cvtsi2ssl (%rsi), %xmm2", "cvttss2si %xmm3, %ecx",
    "cvttsd2si (%rsi), %r8d", "vfmsub132ss %xmm1, %xmm2, %xmm3", "vfnmadd213sd (%rsi), %xmm4, %xmm5",
    "vfnmsub231ss %xmm6, %xmm7, %xmm8",
    -- Shifts and rotates at the counts where the flags they set change (`shiftSets`).
    "shlb $9, %al", "shrw $16, %cx", "sarb $8, %dl", "shrq $1, %rax", "shll $31, %ebx",
    "rolb $8, %al", "rorb $1, %cl", "rclb $9, %al", "rcrq $1, %rax", "rclw $17, %dx",
    "shldw $16, %ax, %bx", "shrdw $17, %cx, %dx", "shldl $1, %eax, %ebx", "shrdq $63, %rax, %rbx",
    "negl %eax", "imull $3, %eax, %ecx", "seto %al", "setpe %bl", "cmovlq %rax, %rbx",
    "cmovbew %cx, %dx", "sbbq $1, %rax", "adcxq %rax, %rbx", "bsrq %rax, %rbx",
    "cmpxchg16b (%rdi)", "sarw $16, %ax", "sarb $31, %cl", "shrb $8, %al", "rclb $0, %al",
    "rcrb $18, %al", "rcrw $17, %ax", "rclw $16, %dx", "rcll $31, %eax", "rolw $16, %ax",
    "rorb $0, %al", "shlq $0, %rbx", "shrq $64, %rax", "rolq $0, %rdx", "shldw $0, %cx, %bx",
    "shrdq $64, %rax, %rbx", "shll $0, %ecx", "xchgw %ax, %ax", "xchgl %eax, %eax",
    "shldl $0, %eax, %ebx", "shrdw $16, %cx, %dx", "rcll %cl, %eax",
    "rolq %cl, %rax", "sarl %cl, %edx", "btsl $5, %eax", "incb %al", "imulq %rcx",
    "bsfl %eax, %ecx", "tzcntl %eax, %ecx", "adoxq %rax, %rbx", "divl %ecx",
    -- Shifts and rotates by `%cl` at every width, for the flags that stay defined.
    "shlb %cl, %al", "shlw %cl, %dx", "shll %cl, %ebx", "shlq %cl, (%rdi)", "shrb %cl, (%rsi)",
    "shrl %cl, %eax", "shrq %cl, %rdx", "sarb %cl, %al", "sarw %cl, %dx", "sarq %cl, %rbx",
    "rolb %cl, %al", "rolw %cl, %dx", "roll %cl, (%rdi)", "rorb %cl, %bl", "rorl %cl, %eax",
    "rorq %cl, %rdx", "rclb %cl, %al", "rclw %cl, %dx", "rclq %cl, %rbx", "rcrw %cl, %ax",
    "rcrl %cl, %edx", "rcrq %cl, (%rdi)", "shldw %cl, %ax, %bx", "shldq %cl, %rax, (%rdi)",
    "shrdw %cl, %cx, (%rsi)", "shrdl %cl, %ebx, %eax", "shrdq %cl, %rax, %rbx",
    "sarw %cl, 8(%rdi)", "rcll %cl, (%rsi)" ]

/-- The corpus's accepted templates (`expect: accept`), as `(template, features)`. -/
def corpusTemplates : IO (List (String × FeatureSet)) := do
  let text ← IO.FS.readFile "tests/inline-asm/corpus.json"
  let .ok (.arr es) := Lean.Json.parse text | throw (IO.userError "corpus.json: not an array")
  return es.toList.filterMap fun e =>
    match e.getObjValAs? String "template", e.getObjValAs? String "expect" with
    | .ok t, .ok "accept" =>
      let fs := match e.getObjValAs? (Array String) "features" with
        | .ok a => a.toList.filterMap Feature.parse?
        | .error _ => []
      some (t, fs)
    | _, _ => none

/-- The address of an explicit memory operand in state `s`, when it is a literal displacement
from registers (`none`: `%rip`-relative or symbolic, checked for presence only). -/
def effAddr (s : MachineData) (aw : Width) (a : AddrExpr) : Option UInt64 := do
  let .int64 d := a.disp | none
  let b ← match a.base with
    | none => some 0
    | some (.reg r) => some (gpr s r)
    | some .rip => none
  let x := match a.idx with
    | some ⟨r, sc⟩ => gpr s r * sc.bytes.toUInt64
    | none => 0
  let ea := b + x + toU64 d.toInt
  let ea := if aw == .W32 then ea &&& 0xffffffff else ea
  return ea + (match a.seg with | some .fs => s.fsBase | some .gs => s.gsBase | none => 0)

open Kraken.X64 in
/-- Whether every memory change from `s` to `s'` lies in the declared explicit stores: `s.dmem`
with the declared byte ranges overwritten by their bytes in `s'` must be `s'.dmem`. With a
dynamic or implicit store, or an address `effAddr` cannot compute, only whether memory
changed at all is checked (the clobber check asks `"memory"` for every such store). -/
def memOk (s s' : MachineData) (mems : List Footprint.MemWrite) : Bool :=
  if s.dmem == s'.dmem then true
  else if mems.isEmpty then false
  else
    let ranges := mems.mapM fun
      | .addr aw a n => (effAddr s aw a).map (·, n)
      | _ => none
    match ranges with
    | none => true
    | some rs =>
      let expected := rs.foldl (fun m (ea, n) =>
        match Mem.loadBytes s'.dmem ea.toBitVec n with
        | some bs => Mem.storeBytes m ea.toBitVec bs
        | none => m) s.dmem
      expected == s'.dmem

open Kraken.X64 in
/-- One step of `i` from `s`: what changed that `effects i` does not allow, and the
general-purpose registers that changed. `none`: the step faulted (skipped). -/
def stepRun (i : Instr) (s : MachineData) : Option (List String × List Reg64) :=
  let p : _root_.Program := [.instr i, .instr (.regular .W64 .W64 (.nop 1) false)]
  let e := p.fakeLayout
  match stepOnce e { data := s, pc := e.startAddr } with
  | .error _ => none
  | .ok st =>
    let s' := st.data
    let eff := effects i
    some <| (·, allGprs.filter fun r => gpr s r != gpr s' r) <|
      (allGprs.filterMap fun r =>
        if gpr s r != gpr s' r && !eff.gprs.contains r then some s!"{reprStr r} changed" else none) ++
      (allMms.filterMap fun r =>
        if s.zmms.get512 r != s'.zmms.get512 r && !eff.vecs.contains (mmIndex r) then
          some s!"{reprStr r} changed" else none) ++
      (if s.status != s'.status && !eff.flags then ["the flags changed"] else []) ++
      (match eff.df with
        | none => if s.df != s'.df then ["DF changed"] else []
        | some b => if s'.df != b then ["DF is not as declared"] else []) ++
      (if s.fsBase != s'.fsBase || s.gsBase != s'.gsBase then ["a segment base changed"] else []) ++
      (if memOk s s' eff.mems then [] else ["memory changed outside the declared stores"]) ++
      (if st.pc != e.addrOf 1 && !eff.branch then ["the program counter left the fall-through"]
       else [])

/-- What changed in one step of `i` from `s` that `effects i` does not allow (`stepRun`). -/
def stepProblems (i : Instr) (s : MachineData) : Option (List String) :=
  (stepRun i s).map (·.1)

open Kraken.X64 in
/-- `s`'s flags, with those outside `keep` from `other`. -/
def mixFlags (s other : StatusFlags) (keep : List Flag) : StatusFlags :=
  let pick (f : Flag) (a b : Bool) := if keep.contains f then a else b
  ⟨pick .cf s.cf other.cf, pick .pf s.pf other.pf, pick .af s.af other.af,
   pick .zf s.zf other.zf, pick .sf s.sf other.sf, pick .of s.of other.of⟩

open Kraken.X64 in
def flagOf (s : StatusFlags) : Flag → Bool
  | .cf => s.cf | .pf => s.pf | .af => s.af | .zf => s.zf | .sf => s.sf | .of => s.of

open Kraken.X64 in
/-- What `flagUse i` gets wrong from `s`: one step of `i` from `s` and from `s` with the flags
it does not read replaced by `other`, under the same resolution of Kraken's nondeterminism,
must agree on everything but the flags, and on the flags `i` sets; for each flag `f` that stays
defined, one step from `s` and from `s` with the flags other than `f` and those read replaced
by `other` must agree on `f`; one step from `s` under two resolutions (so that a flag Kraken
leaves undefined differs) must agree on the flags it sets and on those that stay defined; and
the flags it preserves must be unchanged. `none`: a step faulted (skipped). -/
def flagProblems (i : Instr) (s : MachineData) (other : StatusFlags) (seed : UInt64) :
    Option (List String) :=
  let p : _root_.Program := [.instr i, .instr (.regular .W64 .W64 (.nop 1) false)]
  let e := p.fakeLayout
  let fu := flagUse i
  let run (d : MachineData) (h : UInt64) := (e.step { data := d, pc := e.startAddr } .done).run h
  let h := hash s.regs
  let s' := { s with status := mixFlags s.status other fu.reads }
  match run s h, run s' h, run s (h ^^^ seed) with
  | .ok a, .ok b, .ok c =>
    let noFlags (st : MachineState) : MachineData :=
      { st.data with status := ⟨false, false, false, false, false, false⟩ }
    some <|
      (if noFlags a != noFlags b || a.pc != b.pc then ["a flag it does not read changed the result"]
       else []) ++
      (fu.sets.filterMap fun f =>
        if flagOf a.data.status f != flagOf b.data.status f then
          some s!"{f.name} depends on a flag it does not read" else none) ++
      (fu.sets.filterMap fun f =>
        if flagOf a.data.status f != flagOf c.data.status f then
          some s!"{f.name} is undefined" else none) ++
      ((fu.preserves.filter (!fu.sets.contains ·)).filterMap fun f =>
        if flagOf a.data.status f != flagOf s.status f || flagOf c.data.status f != flagOf s.status f
        then some s!"{f.name} is not preserved" else none) ++
      (fu.staysDefined.filterMap fun f =>
        let d := { s with status := mixFlags s.status other (f :: fu.reads) }
        match run d h with
        | .ok b' =>
          if flagOf a.data.status f != flagOf b'.data.status f then
            some s!"{f.name} depends on a flag other than itself it does not read"
          else if flagOf a.data.status f != flagOf c.data.status f then
            some s!"{f.name} does not stay defined"
          else none
        | .error _ => some "a flag it does not read changed whether it faults")
  | .error _, .error _, _ => none
  | .ok _, .error _, _ | .error _, .ok _, _ => some ["a flag it does not read changed whether it faults"]
  | _, _, .error _ => none

/-- The filled window `[base, base + 8192)`. -/
def base : UInt64 := 0x100000

open Kraken.X64 in
/-- Prebuilt random contents of the window, shared by the random states (building 8 KiB per
state would dominate the test's time). -/
def memPool : Array DataMem :=
  ((List.range 16).mapM fun _ => fill ∅ base 8192).run' 0x9e3779b97f4a7c15 |>.toArray

open Kraken.X64 in
/-- Prebuilt random vector registers, shared likewise. -/
def zmmPool : Array RegZmms :=
  ((List.range 16).mapM fun _ => do
    let mut zmms : RegZmms := {}
    for r in allMms do zmms := zmms.set512 r (← randZmm)
    return zmms).run' 0x243f6a8885a308d3 |>.toArray

/-- A random state: each register a pointer into the window, a small number or random; `%rsp`
in the middle of the window; memory one of `memPool`, the vector registers one of `zmmPool`. -/
def randState : G MachineData := do
  let d := memPool[← below memPool.size]!
  let mut regs : Reg64s := {}
  for r in allGprs do
    let v ← match ← below 4 with
      | 0 | 1 => pure (base + (← below 4096).toUInt64)
      | 2 => pure (← below 64).toUInt64
      | _ => rand
    regs := regs.set64 r v.toBitVec
  regs := regs.set64 .rsp (base + 4096 + 8 * (← below 64).toUInt64).toBitVec
  let zmms := zmmPool.getD (← below zmmPool.size) {}
  return { regs, zmms, status := ← randFlags, df := (← below 2) == 0, fsBase := base,
           gsBase := base + 256, dmem := d }

open Kraken.X64 in
/-- A general-purpose register of `effects i` that no run of `i` can change, by what the
instruction's operands are rather than by chance (the no-wider check exempts it): only ever the
base register of a register destination that the instruction writes back unchanged, and never
for a 32-bit operand, whose write clears the upper half. These are an `xchg` of a register with
itself; a `cmpxchg` whose source is the accumulator (its destination is then written only
with its own value); a shift or a double shift by an immediate whose masked count is 0; and a
rotate by an immediate that is a multiple of its period (the width, plus one through the carry;
only the masked count 0 for 64-bit operands). -/
def unchangeable (i : Instr) (r : Reg64) : Bool :=
  match i with
  | .regular _ w op _ =>
    w != .W32 &&
    let masked (c : ShiftCountExpr) : Option Nat :=
      match c with
      | .imm8 e => (X86.constValue e).map fun v =>
        v.toInt.toNat % 256 &&& (if w == .W64 then 63 else 31)
      | .cl => none
    let rot (carry : Bool) (c : ShiftCountExpr) :=
      (masked c).any (· % (w.bits + if carry then 1 else 0) == 0)
    let shift (c : ShiftCountExpr) := masked c == some 0
    match op with
    | .xchg (.reg q) q' => q == q' && r == q.base
    -- With the accumulator as the source, the destination is written only when it equals the
    -- accumulator, with the accumulator: unchanged. (With `%ah`–`%dh` as the destination its
    -- base is the accumulator's, which a failed comparison writes.)
    | .cmpxchg (.reg q) (.low .rax _) =>
      r == q.base && (q.base != .rax || q matches .low .rax _)
    | .rol (.reg q) c | .ror (.reg q) c => r == q.base && rot false c
    | .rcl (.reg q) c | .rcr (.reg q) c => r == q.base && rot true c
    | .shl (.reg q) c | .shr (.reg q) c | .sar (.reg q) c
    | .shld (.reg q) _ c | .shrd (.reg q) _ c => r == q.base && shift c
    | _ => false
  | .avx .. => false

open Kraken.X64 in
/-- The directed states `semanticTests` also runs `i` from: for a `cmpxchg` with a register
destination `.low d _` and source `.low t _`, `s` with the accumulator equal to the destination
and, unless the source is one of the two, the source different from it, so that the write of
the destination (made only on equality, which random states almost never give) is witnessed. -/
def directed (i : Instr) (s : MachineData) : List MachineData :=
  match i with
  | .regular _ _ (.cmpxchg (.reg (.low d _)) (.low t _)) _ =>
    let regs := s.regs.set64 .rax (s.regs.get64 d)
    let regs := if t == .rax || t == d then regs else regs.set64 t (regs.get64 d + 1)
    [{ s with regs }]
  | _ => []

def statesPerInstr : IO Nat := do
  return ((← IO.getEnv "LXA_INLINE_STATES").bind String.toNat?).getD 200

def semanticTests : T Unit := do
  let n ← statesPerInstr
  let allFs : FeatureSet := [.popcnt, .lzcnt, .bmi1, .cx16, .adx, .bmi2, .fma]
  let templates := (← corpusTemplates) ++ extra.map (·, allFs)
  let mut seed : UInt64 := 0x243f6a8885a308d3
  let mut count := 0
  for (t, fs) in templates do
    let items ← match ← parseT t [] fs with
      | .ok items => pure items
      | .error e => check s!"semantics: {t}" false s!"refused: {e}"; continue
    for it in items do
      let .kraken (.instr i) := it | continue
      count := count + 1
      -- The synthetic layout defines no labels (Kraken panics on an unresolved one).
      if !(X86.instrRefs i).isEmpty then continue
      let mut ran := 0
      let mut bad : List String := []
      let mut changed : List Reg64 := []
      for _ in [0:n] do
        let (s, seed') := randState.run seed
        seed := seed'
        for s in s :: directed i s do
          match stepRun i s with
          | none => pure ()
          | some (ps, rs) => ran := ran + 1; bad := bad ++ ps; changed := changed ++ rs
        let ((other, h), seed') := (do return (← randFlags, ← rand)).run seed
        seed := seed'
        if let some ps := flagProblems i s other h then bad := bad ++ ps
      let shown := x86_64.printInstr i
      check s!"semantics: {shown}" bad.isEmpty s!"{bad.eraseDups}"
      let exempt :=
        (match i with | .regular _ _ .ud2 _ | .regular _ _ .hlt _ => true | _ => false)
      check s!"semantics: {shown}" (ran > 0 || exempt) "never completed a step"
      let unseen := (effects i).gprs.eraseDups.filter fun r =>
        !changed.contains r && !unchangeable i r
      check s!"semantics, no wider: {shown}" (unseen.isEmpty || ran == 0)
        s!"{unseen.map reprStr} never changed"
  check "semantics: instruction count" (count > 200) s!"{count}"

/-- The counts in `%cl` a shift or rotate of operand width `w` is run at: every masked count (0
to 31, 0 to 63 for 64-bit operands), and counts the hardware masks to them (32, 33, 63 to 65,
127, 128, 255). -/
def countSweep (w : Width) : List UInt64 :=
  ((List.range (if w == .W64 then 64 else 32)).map (·.toUInt64)) ++
    [32, 33, 63, 64, 65, 127, 128, 255]

/-- Every shift and rotate by `%cl` of `extra`, memory forms included, run deterministically at
each count of `countSweep` (in `%cl`, the rest of `%rcx` random) from 4 random states each,
with `%rdi` and `%rsi` inside the filled window so that memory forms complete: every run must
complete, and `stepProblems` and `flagProblems` find nothing (so the zero-count preservation and
the width boundaries of `flagUse`, `staysDefined` included, are run for every form). -/
def countTests : T Unit := do
  let forms := extra.filter fun t =>
    (t.splitOn "%cl, ").length > 1 && ["sh", "sa", "ro", "rc"].any (t.startsWith ·)
  check "count boundaries: forms" (forms.length == 36) s!"{forms.length}"
  let mut seed : UInt64 := 0x13198a2e03707344
  for t in forms do
    let items ← match ← parseT t [] [] with
      | .ok items => pure items
      | .error e => check s!"count boundaries: {t}" false s!"refused: {e}"; continue
    let #[.kraken (.instr i)] := items | check s!"count boundaries: {t}" false "not one instruction"; continue
    let w := match i with | .regular _ w _ _ => w | .avx .. => .W64
    for c in countSweep w do
      for _ in [0:4] do
        let ((s, other, h), seed') := (do return (← randState, ← randFlags, ← rand)).run seed
        seed := seed'
        let rcx := (gpr s .rcx &&& ~~~0xff) ||| c
        let regs := ((s.regs.set64 .rcx rcx.toBitVec).set64 .rdi (base + 256).toBitVec).set64 .rsi
          (base + 512).toBitVec
        let s := { s with regs }
        match stepProblems i s, flagProblems i s other h with
        | some [], some [] => pure ()
        | none, _ | _, none => check s!"count boundaries: {t}, count {c}" false "did not complete"
        | some ps, some qs => check s!"count boundaries: {t}, count {c}" false s!"{(ps ++ qs).eraseDups}"

def run : T Unit := do
  lexerTests
  parserTests
  attTests
  clobberTests
  semanticTests
  countTests

end InlineAsmTests
