/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.InlineAsm
import BlockInvariantsTests
import Kraken.X64.Parser
import Lean.Data.Json

/-!
# Inline-asm unit tests

* the lexer (statements, comments, separators, positions);
* `parseTemplate` with Kraken's run-time parser: refusals and their positions, prefix merging,
  case folding;
* `checkClobbers`: register names at every width, memory outputs, the red zone, `%rsp`, the
  direction flag, unknown names;
* **the write set against Kraken's semantics.** Every instruction of the inline-asm corpus
  (`tests/inline-asm/corpus.json`, the accepted templates) and of `extra` below (the integer,
  SSE and FMA operations the encoder accepts, at several widths and operand forms) is run for one step
  of `Executable.step` from `LXA_INLINE_STATES` (default 200) pseudo-random states each, and
  every general-purpose register, vector register, the status flags, the direction flag, the
  segment bases, memory and the program counter that change must be in `InlineAsm.effects`
  (memory: only some write is declared; the program counter: only a branch may leave the
  fall-through). Runs that fault (a load outside the filled window, a division error, an
  out-of-range jump) are skipped; every instruction must complete at least one run, except
  `ud2` and `hlt`. Instructions naming a label are not run (the synthetic layout defines none;
  Kraken panics on an unresolved label).
-/

namespace InlineAsmTests

open X86Asm X86Asm.InlineAsm VerifiedAsm
open BlockInvariantsTests (G rand below stepOnce fill gpr allGprs allMms randFlags randZmm)

abbrev T := StateT (Array String) IO

def check (name : String) (ok : Bool) (msg : String := "") : T Unit := do
  unless ok do modify (·.push s!"inline asm: {name} {msg}")

def parseT (t : String) (clobbers : List String := []) (fs : FeatureSet := []) :
    IO (Except Error (Array Item)) :=
  parseTemplate Kraken.X64.Parser.parse t clobbers fs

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
  check "cpuid" (kindOf r == "unknownMnemonic" && posOf? r == some (2, 2)) s!"{kindOf r} {posOf? r}"
  let r ← parseT "  movl $1, %eax ; 1:"
  check "label position" (kindOf r == "labelDefinition" && posOf? r == some (1, 19)) s!"{posOf? r}"
  let r ← parseT "addl $1_0, %eax"
  check "number position" (kindOf r == "unsupportedNumber" && posOf? r == some (1, 7)) s!"{posOf? r}"
  let r ← parseT "movq %r8d, %rax"
  check "operand error position" (kindOf r == "unsupportedInstruction") s!"{kindOf r}"
  let r ← parseT "nop" ["eflags"]
  check "unknown clobber" (kindOf r == "unknownClobber")
  let r ← parseT "popcntq %rax, %rcx" [] [.popcnt]
  check "features" (kindOf r == "ok 1") (kindOf r)
  -- `❰ … ❱` is Kraken's antiquotation syntax: refused before it reaches the parser.
  let r ← parseT "❰ default ❱"
  check "antiquotation" (kindOf r == "unsupportedCharacter")
  let r ← parseT "nop -- x"
  check "lean comment" (kindOf r == "doubleMinus")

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
  -- A memory output: its address, exactly.
  let i ← items! "movl %eax, 8(%rdi)"
  let a8 : _root_.AddrExpr := { base := some (.reg .rdi), idx := none, disp := .int64 8 }
  let a0 : _root_.AddrExpr := { base := some (.reg .rdi), idx := none, disp := .int64 0 }
  check "mem output" (issues i [.mem a8] [] == [])
  check "mem other address" (issues i [.mem a0] [] == [.memory (.addr a8 4)])
  check "mem clobber" (issues i [] ["memory"] == [])
  -- The red zone: wholly below %rsp.
  let i ← items! "movq %rax, -8(%rsp)"
  check "redzone" (issues i [] ["redzone"] == [])
  check "redzone not memory" ((issues i [] ["memory"]).length == 1)
  let i ← items! "movq %rax, -4(%rsp)"
  check "straddling the red zone is memory" (issues i [] ["memory"] == [])
  let i ← items! "pushq %rax; popq %rax"
  check "push/pop" (issues i [.gpr .rax] ["memory", "rsp"] == [.stackPointer, .stackPointer])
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
    "divb %cl", "idivw %cx", "imulw (%rsi), %ax", "notb (%rdi)", "shlb $3, %al", "shrw %cl, %dx",
    "sarl $31, (%rdi)", "rclq $1, %rax", "rcrb %cl, %bl", "rolq $13, %r12", "rorw %cl, (%rsi)",
    "shldl %cl, %ebx, %eax", "shrdw $3, %ax, (%rdi)", "bswap %r12d", "bsfw %cx, %dx",
    "btw %ax, %cx", "btrl $4, (%rdi)", "btcq %rax, %rbx", "xchgb %al, %ah", "xchgw %cx, (%rsi)",
    "xaddb %al, %bl", "cmpxchgb %cl, (%rdi)", "cmpxchgq %rcx, %rdx", "rorxq $5, %rax, %rbx",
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
    "vfnmsub231ss %xmm6, %xmm7, %xmm8" ]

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

open Kraken.X64 in
/-- One step of `i` from `s`, and what changed that `effects i` does not allow. `none`: the
step faulted (skipped). -/
def stepProblems (i : Instr) (s : MachineData) : Option (List String) :=
  let p : _root_.Program := [.instr i, .instr (.regular .W64 .W64 (.nop 1) false)]
  let e := p.fakeLayout
  match stepOnce e { data := s, pc := e.startAddr } with
  | .error _ => none
  | .ok st =>
    let s' := st.data
    let eff := effects i
    some <|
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
      (if s.dmem != s'.dmem && eff.mems.isEmpty then ["memory changed"] else []) ++
      (if st.pc != e.addrOf 1 && !eff.branch then ["the program counter left the fall-through"]
       else [])

/-- The filled window `[base, base + 8192)`. -/
def base : UInt64 := 0x100000

open Kraken.X64 in
/-- A random state: each register a pointer into the window, a small number or random; `%rsp`
in the middle of the window. -/
def randState : G MachineData := do
  let d ← fill ∅ base 8192
  let mut regs : Reg64s := {}
  for r in allGprs do
    let v ← match ← below 4 with
      | 0 | 1 => pure (base + (← below 4096).toUInt64)
      | 2 => pure (← below 64).toUInt64
      | _ => rand
    regs := regs.set64 r v.toBitVec
  regs := regs.set64 .rsp (base + 4096 + 8 * (← below 64).toUInt64).toBitVec
  let mut zmms : RegZmms := {}
  for r in allMms do zmms := zmms.set512 r (← randZmm)
  return { regs, zmms, status := ← randFlags, df := (← below 2) == 0, fsBase := base,
           gsBase := base + 256, dmem := d }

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
      for _ in [0:n] do
        let (s, seed') := randState.run seed
        seed := seed'
        match stepProblems i s with
        | none => pure ()
        | some ps => ran := ran + 1; bad := bad ++ ps
      let shown := x86_64.printInstr i
      check s!"semantics: {shown}" bad.isEmpty s!"{bad.eraseDups}"
      let exempt :=
        (match i with | .regular _ _ .ud2 _ | .regular _ _ .hlt _ => true | _ => false)
      check s!"semantics: {shown}" (ran > 0 || exempt) "never completed a step"
  check "semantics: instruction count" (count > 200) s!"{count}"

def run : T Unit := do
  lexerTests
  parserTests
  clobberTests
  semanticTests

end InlineAsmTests
