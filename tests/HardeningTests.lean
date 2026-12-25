/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Interface
import X86Asm.Jump.Table
import Kraken.X64.Parser

/-!
# Unit tests of the hardening checks

`Hardening.shstkIssues` on functions the frame layer emits (every kind of frame, protected or
not, dynamic areas, early epilogues: all compatible) and on hand-written patterns each of which
must be refused for its own reason (`push`+`ret`, popping the return address, stack switching,
`longjmp`-like `%rsp` loads, writes of the return-address slot, `leave` without a frame
pointer, a `ret` at an unknown depth, a tail call with the stack not unwound, disagreeing states
at a label, and one negative case per conservative rule of `docs/ASM-x86_64.md`, "Hardening"), with
positive cases next to them (TLS padding, a dynamic frame's stores, section entries
concatenated, the accepted forms of a function's address). `Jump.tableChecked` dispatches
built by `Jump.checkCode` and `Jump.code`, in every form and CET mode, are refused (no SHSTK
with switch tables).
`Hardening.protectorIssues` on protected and unprotected functions, broken checks, the same
dispatches (followed into their cases; mangled ones refused) and lost stack facts; the CET
note's bits; `Target.frame`/`fnOptions` through `emit`. A fixture the frame layer refuses to
build fails the test (it is not replaced by an empty program).
-/

namespace HardeningTests

open X86Asm VerifiedAsm X86Asm.Frame
open Kraken.X64.Parser

abbrev T := StateT (Array String) IO

def check (name : String) (ok : Bool) : T Unit :=
  unless ok do modify (·.push name)

def symbols (names : List String) : List Symbol :=
  names.map (fun n => { name := n, type := .function, definition := some (.atLabel (.bytes 0)) }) ++
    [{ name := "__stack_chk_fail", type := .function }, { name := "ext", type := .function }]

/-- A one-function program: `items` in `.text`, `name` a global function. -/
def prog1 (name : String) (items : List Item) : X86Asm.Program :=
  { sections := [{ name := .text, items }], symbols := symbols [name] }

def kr (p : _root_.Program) : List Item := p.map (Item.kraken (A := x86_64))

def raw (name : String) (p : _root_.Program) : X86Asm.Program :=
  prog1 name (.kraken (.label name) :: kr p)

/-- `raw` with more items in `.rodata` and more function entries. -/
def rawWith (name : String) (p : _root_.Program) (rodata : _root_.Program)
    (entries : List String := []) : X86Asm.Program :=
  { sections := [{ name := .text, items := .kraken (.label name) :: kr p },
      { name := .rodata, items := kr rodata }],
    symbols := symbols (name :: entries) }

/-- A fixture: a fragment the frame layer builds, or a recorded failure (and no code). -/
def fixture (what : String) (e : Except String Fragment) : T Fragment :=
  match e with
  | .ok f => pure f
  | .error err => do modify (·.push s!"fixture {what}: {err}"); pure { prog := [] }

/-- The function `f` with frame `cfg` and body `body`; a construction failure fails the test. -/
def fn (what : String) (cfg : FrameConfig) (body : List FnPart) (opts : FnOptions := {}) :
    T X86Asm.Program :=
  match functionWith cfg "f" body opts with
  | .ok items => pure (prog1 "f" items)
  | .error err => do
    modify (·.push s!"fixture {what}: {err}")
    pure { sections := [], symbols := [] }

def checkedCfg (what : String) (cfg : FrameConfig) : T CheckedFrameConfig :=
  match cfg.checked with
  | .ok c => pure c
  | .error err => do modify (·.push s!"fixture {what}: {err}"); pure default

/-- The issues' reasons. -/
def why (p : X86Asm.Program) : List String := (Hardening.shstkIssues p).map (·.2)

def has (ws : List String) (reason : String) : Bool :=
  ws.any fun w => (w.splitOn reason).length > 1

def refuses (p : X86Asm.Program) (reason : String) : Bool := has (why p) reason

def jmpExt : _root_.Program := ⸨prog| jmp ❰RelRegOrMem.rel (.sub (.label "ext") .after_current_instruction)❱ ⸩
def callExt : _root_.Program := ⸨prog| call ❰RelRegOrMem.rel (.sub (.sym .plt "ext") .after_current_instruction)❱ ⸩
def callFail : _root_.Program :=
  ⸨prog| call ❰RelRegOrMem.rel (.sub (.sym .plt "__stack_chk_fail") .after_current_instruction)❱ ⸩
/-- A call through `f`'s GOT slot, `call *f@GOTPCREL(%rip)` (`CodeModel.call` for a name defined
elsewhere). -/
def callGot (f : Kraken.Label) : _root_.Program := CodeModel.call .pie true f
/-- `call *f@GOTPCREL(%eip)`: the GOT form at a 32-bit address size (the slot's address is
truncated). -/
def callGotEip (f : Kraken.Label) : _root_.Program :=
  [.instr (.regular .W32 .W64 (.call (.mem (Emit.ripRel (.sym .got f))) false) false)]

/-- The protector issues' reasons at the first `jmp` of the first section. -/
def atJmp (p : X86Asm.Program) : List String :=
  let isJmp (it : Item) : Bool := it matches .kraken (.instr (.regular _ _ (.jmp ..) _))
  let jpos := (p.sections.head?.map (·.items)).getD [] |>.findIdx? isJmp
  (Hardening.protectorIssues p).filterMap fun (pos, w) =>
    if jpos.any (fun j => pos == .item 0 j) then some w else none

def run : T Unit := do
  -- Compatible: the frame layer's functions.
  let dyn : FrameConfig := { dynamic := true, saved := [.rbx], slots := [{ size := 8 }, { size := 16 }] }
  let cd ← checkedCfg "dyn" dyn
  let dynBody ← fixture "dynBody" do
    return (← mark cd 0) ++ (← dynAlloc cd (.reg .rdi) .rax ".La") ++
      (← dynAlloc cd (.imm 9000) .rcx ".Lb" 6) ++ (← release cd 0) ++
      (← dynAlloc cd (.imm 100) .rdx ".Lc")
  let dynA : FrameConfig := { dyn with alloca := true }
  let cda ← checkedCfg "dynA" dynA
  let allocaBody ← fixture "allocaBody" do
    return (← alloca cda (.reg .rdi) .rax ".La") ++ (← dynAlloc cda (.imm 9000) .rcx ".Lb" 6) ++
      (← alloca cda (.imm 100) .rdx ".Lc")
  let cfgs : List FrameConfig := [{}, { leaf := true }, { slots := [{ size := 24 }] },
    { framePointer := true, saved := [.rbx, .r12] }, { slots := [{ size := 64, log2Align := 6 }] },
    { slots := [{ size := 10000 }], saved := [.r15] }, { leaf := true, slots := [{ size := 40 }] },
    { stackProtector := true, slots := [{ size := 32 }] }, { stackProtector := true, leaf := true },
    { stackProtector := true, slots := [{ size := 64, log2Align := 6 }], saved := [.rbx] }]
  for (cfg, k) in cfgs.zipIdx do
    check s!"shstk: frame {k}" (why (← fn s!"frame {k}" cfg []) == [])
    check s!"shstk: frame {k} with endbr"
      (why (← fn s!"frame {k}" cfg [] { endbr := true }) == [])
  check "shstk: dynamic frame" (why (← fn "dyn" dyn [.code dynBody]) == [])
  check "shstk: alloca frame" (why (← fn "alloca" dynA [.code allocaBody]) == [])
  let dynSp := { dyn with stackProtector := true }
  check "shstk: protected dynamic frame" (why (← fn "dynSp" dynSp [.code dynBody]) == [])
  let early : List FnPart := [.code { prog := ⸨prog|
        testq %rdi, %rdi
        je .Lcont
      ⸩ }, .earlyReturn, .code { prog := [.label ".Lcont"] }]
  check "shstk: early epilogue" (why (← fn "early" dyn (early ++ [.code dynBody])) == [])
  check "shstk: protected early epilogue"
    (why (← fn "early" dynSp (early ++ [.code dynBody])) == [])
  -- Stores after allocations and releases are known to stay below the return address.
  let stores ← fixture "stores" do
    return (← mark cd 0) ++ (← dynAlloc cd (.reg .rdi) .rax ".La") ++ (← release cd 0) ++
      { prog := ⸨prog| movq %rax, (%rsp); movq %rax, 16(%rsp) ⸩ } ++
      (← dynAlloc cd (.reg .rdi) .rax ".Lb") ++ { prog := ⸨prog| movq %rax, (%rsp); movq %rax, 8(%rsp) ⸩ }
  check "shstk: stores in a dynamic frame" (why (← fn "stores" dyn [.code stores]) == [])
  check "shstk: hand-written leaf" (why (raw "g" ⸨prog| movl $7, %eax; ret ⸩) == [])
  check "shstk: loop" (why (raw "g" ⸨prog|
      xorl %eax, %eax
    .Lloop:
      addq $1, %rax
      cmpq %rdi, %rax
      jb .Lloop
      ret ⸩) == [])
  check "shstk: tail call" (why (raw "g" (⸨prog| pushq %rbx; popq %rbx ⸩ ++ jmpExt)) == [])
  check "shstk: call to a function entry" (why (rawWith "g" (⸨prog|
      pushq %rbx
      call ❰RelRegOrMem.rel (.sub (.label "h") .after_current_instruction)❱
      popq %rbx
      ret
    h:
      ret ⸩) [] ["h"]) == [])
  -- Jump tables: any indirect jump turns SHSTK off, `Jump.tableChecked`'s dispatch included
  -- (and its table holds local code addresses). The protector scan follows the dispatch into
  -- its cases (`protSwitch` below).
  let r : Jump.Regs := ⟨.rdi, .rax, by decide, by decide, by decide⟩
  let jcases : List Kraken.Label := [".Lc0", ".Lc1"]
  let caseCode : _root_.Program := ⸨prog|
    .Lc0:
      popq %rbx
      ret
    .Lc1:
      movl $1, %eax
      popq %rbx
      ret
    .Ld:
      movl $2, %eax
      popq %rbx
      ret ⸩
  let tbl (form : Jump.Form) : _root_.Program := [.label ".LT"] ++ Jump.entries form jcases
  let disp (form : Jump.Form) (cet : Jump.Cet) : _root_.Program :=
    ⸨prog| pushq %rbx ⸩ ++ Jump.checkCode r.idx 2 ".Ld" ++ Jump.code form ".LT" r cet
  let indirect := "an indirect jump (a switch table included)"
  for form in [Jump.Form.abs, .rel] do
    for cet in [Jump.Cet.off, .notrack, .endbr] do
      let ws := why (rawWith "g" (disp form cet ++ caseCode) (tbl form))
      check s!"shstk: jump table {repr form} {repr cet} refused" (has ws indirect)
      check s!"shstk: jump table {repr form} {repr cet}, case addresses refused"
        (has ws "refers to the code address \".Lc0\"")
  check "shstk: indirect tail call" (refuses (raw "g" ⸨prog| jmp *%rax ⸩) indirect)
  -- The protector follows the dispatch: the case `.Lc0` returns through its own canary check,
  -- which it passes only with the dispatch's state (the canary at `8(%rsp)`).
  let pstore : _root_.Program := ⸨prog|
      pushq %rbx
      subq $16, %rsp
      movq %fs:40, %r11
      movq %r11, 8(%rsp)
      xorl %r11d, %r11d ⸩
  let pcheck : _root_.Program := ⸨prog|
      movq 8(%rsp), %r11
      xorq %fs:40, %r11
      jne .Lf
      addq $16, %rsp
      popq %rbx
      ret ⸩
  let pcases : _root_.Program := [.label ".Lc0"] ++ pcheck ++ ⸨prog|
    .Lc1:
      movl $1, %eax
      jmp .Lret
    .Ld:
      movl $2, %eax
    .Lret: ⸩ ++ pcheck ++ [.label ".Lf"] ++ callFail
  let protSwitch (dispatch : _root_.Program) (rodata : _root_.Program) : X86Asm.Program :=
    rawWith "g" (pstore ++ dispatch ++ pcases) rodata
  let pdisp (form : Jump.Form) (cet : Jump.Cet) : _root_.Program :=
    Jump.checkCode r.idx 2 ".Ld" ++ Jump.code form ".LT" r cet
  let pn (p : X86Asm.Program) : Nat := (Hardening.protectorIssues p).length
  let notTail := "the stack-protector check does not follow it"
  for form in [Jump.Form.abs, .rel] do
    for cet in [Jump.Cet.off, .notrack, .endbr] do
      let p := protSwitch (pdisp form cet) (tbl form)
      check s!"protector: jump table {repr form} {repr cet}" (pn p == 0)
      check s!"protector: jump table {repr form} {repr cet}, shadow stack refused"
        (refuses p indirect)
    -- The dispatch is followed only as `Jump.tableChecked` emits it.
    check s!"protector: dispatch without the bounds check {repr form}"
      (has (atJmp (protSwitch (Jump.code form ".LT" r .off) (tbl form))) notTail)
    check s!"protector: bound above the table's length {repr form}" (has (atJmp
      (protSwitch (Jump.checkCode r.idx 3 ".Ld" ++ Jump.code form ".LT" r .off) (tbl form)))
      "with fewer than 3 entries")
    let textItems := Item.kraken (.label "g") :: kr (pstore ++ pdisp form .off ++ pcases)
    let inData : X86Asm.Program := { sections := [{ name := .text, items := textItems },
      { name := .data, items := kr (tbl form) }], symbols := symbols ["g"] }
    check s!"protector: table in writable data {repr form}"
      (has (atJmp inData) "not a label defined once in .rodata")
    check s!"protector: table label defined twice {repr form}"
      (has (atJmp (protSwitch (pdisp form .off) (tbl form ++ tbl form))) "not a label defined once")
    check s!"protector: label inside the dispatch {repr form}" (has (atJmp (protSwitch
      (Jump.checkCode r.idx 2 ".Ld" ++ [.label ".Lin"] ++ Jump.code form ".LT" r .off)
      (tbl form))) notTail)
  check "protector: absolute dispatch with the wrong scale" (has (atJmp (protSwitch ⸨prog|
      cmpq $2, %rdi
      jae .Ld
      jmp *.LT(,%rdi,4) ⸩ (tbl .abs))) notTail)
  check "protector: absolute dispatch against relative entries"
    (has (atJmp (protSwitch (pdisp .abs .off) (tbl .rel))) "with fewer than 2 entries")
  for (what, load) in [("scale 8", ⸨prog| movslq (%rax,%rdi,8), %rdi ⸩),
      ("32-bit load", ⸨prog| movl (%rax,%rdi,4), %edi ⸩),
      ("other register", ⸨prog| movslq (%rax,%rsi,4), %rdi ⸩)] do
    check s!"protector: relative dispatch, {what}" (pn (protSwitch (⸨prog|
        cmpq $2, %rdi
        jae .Ld
        leaq .LT(%rip), %rax ⸩ ++ load ++ ⸨prog|
        leaq (%rax,%rdi), %rdi
        jmp *%rdi ⸩) (tbl .rel)) > 0)
    check s!"protector: relative dispatch, {what}, at the jump" (has (atJmp (protSwitch (⸨prog|
        cmpq $2, %rdi
        jae .Ld
        leaq .LT(%rip), %rax ⸩ ++ load ++ ⸨prog|
        leaq (%rax,%rdi), %rdi
        jmp *%rdi ⸩) (tbl .rel))) notTail)
  let as32 : Instr := .regular .W32 .W64 (.lea (.low .rdi .W64)
    ⟨some (.reg .rax), some ⟨.rdi, .W8⟩, .int64 0, none⟩) false
  check "protector: relative dispatch, 32-bit address size" (has (atJmp (protSwitch (⸨prog|
      cmpq $2, %rdi
      jae .Ld
      leaq .LT(%rip), %rax
      movslq (%rax,%rdi,4), %rdi ⸩ ++ [.instr as32] ++ ⸨prog|
      jmp *%rdi ⸩) (tbl .rel))) notTail)
  -- (P2) The shadow-stack refusals of indirect jumps and calls, local calls and unmodelled
  -- stores are syntactic: also in code the scan never reaches (here between a `ret` and the
  -- label the `je` reaches).
  for (what, dead, reason) in [("indirect jump", ⸨prog| jmp *%rax ⸩, indirect),
      ("indirect call", ⸨prog| call *%rax ⸩, "an indirect call"),
      ("pop to memory", ⸨prog| popq (%rdi) ⸩, "pops to memory"),
      ("local call", ⸨prog| call .Lx ⸩, "a code label that is not a function entry"),
      ("bit-string store", ⸨prog| btsq %rax, (%rdi) ⸩, "bit string with a register index"),
      ("32-bit stos", [.instr (.regular .W32 .W8 (.stos false) false)], "a string store"),
      ("32-bit rep stos", [.instr (.regular .W32 .W64 (.stos true) false)], "a string store"),
      ("32-bit movs", [.instr (.regular .W32 .W32 (.movs false) false)], "a string store"),
      ("32-bit rep movs", [.instr (.regular .W32 .W8 (.movs true) false)], "a string store"),
      ("unnamed relative jump", [.instr (.regular .W64 .W64 (.jmp (.rel (.int64 16)) false) false)],
        "a relative jump to an unnamed address")] do
    let p := raw "g" (⸨prog|
        testq %rdi, %rdi
        je .Lx
        ret ⸩ ++ dead ++ ⸨prog|
      .Lx:
        ret ⸩)
    check s!"shstk: unreached {what}" (refuses p reason)
    -- (A `pop` also moves `%rsp` at no known state.)
    check s!"shstk: unreached {what}, only that" ((why p).length == if what == "pop to memory" then 2 else 1)
  check "shstk: 16-bit rep stos, reached" (refuses (raw "g"
    ([.instr (.regular .W16 .W8 (.stos true) false)] ++ ⸨prog| ret ⸩)) "a string store")
  check "shstk: 64-bit rep stos" (why (raw "g" (⸨prog| rep stosb ⸩ ++ ⸨prog| ret ⸩)) == [])
  -- (P3) A reached unnamed relative jump: one shadow-stack issue, and a protector issue.
  let unnamed := raw "g" [.instr (.regular .W64 .W64 (.jmp (.rel (.int64 16)) false) false)]
  check "shstk: unnamed relative jump reported once"
    (((why unnamed).filter (· == "a relative jump to an unnamed address")).length == 1)
  check "protector: unnamed relative jump" (has (atJmp unnamed) notTail)
  -- (P1) The protector follows no indirect jump but a recognised dispatch: an indirect tail
  -- call is an error even after the canary check at the entry depth (make it call + ret).
  let ptail (pre : _root_.Program) : X86Asm.Program := raw "g" (⸨prog|
      subq $24, %rsp
      movq %fs:40, %r11
      movq %r11, 8(%rsp)
      xorl %r11d, %r11d ⸩ ++ pre ++ ⸨prog|
      addq $24, %rsp
      jmp *%rax
    .Lf: ⸩ ++ callFail)
  check "protector: indirect tail call after the check" (has (atJmp (ptail ⸨prog|
      movq 8(%rsp), %r11
      xorq %fs:40, %r11
      jne .Lf ⸩)) notTail)
  check "protector: indirect jump without the check" (has (atJmp (ptail [])) notTail)
  check "protector: indirect jump in a frame" (has (atJmp (raw "g" ⸨prog|
      pushq %rbx
      jmp *%rax ⸩)) notTail)
  -- An indirect tail call made as an ordinary call in the live frame, then the check: accepted.
  check "protector: indirect call, then the check and ret" ((Hardening.protectorIssues (raw "g" (⸨prog|
      subq $24, %rsp
      movq %fs:40, %r11
      movq %r11, 8(%rsp)
      xorl %r11d, %r11d
      call *%rax
      movq 8(%rsp), %r11
      xorq %fs:40, %r11
      jne .Lf
      addq $24, %rsp
      ret
    .Lf: ⸩ ++ callFail))).isEmpty)
  -- Lost facts reach a local target through a direct jump: the indirect jump there (item 4:
  -- after `g`, the `movq`, the `jmp` and `.Lt`) has its own jump-site issue.
  let lostDown := raw "g" ⸨prog|
      movq %rdi, %rsp
      jmp .Lt
    .Lt:
      jmp *%rax ⸩
  check "protector: lost facts carried by a direct jump"
    ((Hardening.protectorIssues lostDown).any fun (pos, w) =>
      pos == .item 0 4 && has [w] "after the stack facts were lost")
  -- A target reached by a known-state jump first and a lost-state jump second: the lost
  -- facts win, and the indirect jump there (item 6) reports them.
  let lostSecond := raw "g" ⸨prog|
      testq %rdi, %rdi
      je .Lt
      movq %rdi, %rsp
      jmp .Lt
    .Lt:
      jmp *%rax ⸩
  check "protector: lost jump after a known jump to the same target"
    ((Hardening.protectorIssues lostSecond).any fun (pos, w) =>
      pos == .item 0 6 && has [w] "after the stack facts were lost")
  -- A call to `label + offset` at a known depth: the unnamed-target refusal is the only issue at
  -- the call.
  let cOff : Instr := .regular .W64 .W64 (.call (.rel (.sub (.add (.label "h") (.int64 4))
    .after_current_instruction)) false) false
  let pCall := rawWith "g" ([.instr cOff] ++ ⸨prog|
      ret
    h:
      ret ⸩) [] ["h"]
  check "shstk: call to label + offset, the only issue"
    (((Hardening.shstkIssues pCall).filter (·.1 == .item 0 1)).map (·.2) ==
      ["a call to an unnamed address"])
  -- In a section that is not code, a branch to `label + offset` is still a code reference.
  let textGH : List Item := kr (⸨prog| g: ret ⸩ ++ ⸨prog| h: ret ⸩)
  let roOff : List Item := [.instr cOff]
  let pData : X86Asm.Program := { sections := [{ name := .text, items := textGH },
    { name := .rodata, items := roOff }], symbols := symbols ["g", "h"] }
  check "shstk: call to label + offset outside code" (refuses pData "refers to the code address")
  -- An unnamed relative jump to `label + offset`: one shadow-stack issue at the jump.
  let jOff : Instr := .regular .W64 .W64 (.jmp (.rel (.sub (.add (.label "h") (.int64 4))
    .after_current_instruction)) false) false
  let pOff := rawWith "g" ([.instr jOff] ++ ⸨prog|
    h:
      ret ⸩) [] ["h"]
  check "shstk: jump to label + offset, one issue"
    (((Hardening.shstkIssues pOff).filter (·.1 == .item 0 1)).length == 1)
  check "shstk: jump to label + offset, reason" (refuses pOff "a relative jump to an unnamed address")
  -- (P3) A jump-site issue also after the stack facts are lost.
  check "protector: indirect jump after lost facts" (has (atJmp (raw "g" ⸨prog|
      movq %rdi, %rsp
      jmp *%rax ⸩)) "after the stack facts were lost")
  -- (P1) Indirect calls and other indirect jumps: refused.
  check "shstk: indirect call" (refuses (raw "g" ⸨prog| pushq %rbx; call *%rax; popq %rbx; ret ⸩)
    "an indirect call")
  check "shstk: indirect call through memory" (refuses (raw "g" ⸨prog|
      pushq %rbx
      call *8(%rdi)
      popq %rbx
      ret ⸩) "an indirect call")
  -- A call through a name's GOT slot is a direct call to the name: accepted to a function
  -- defined elsewhere or to a function entry, refused to a local non-entry label; one through
  -- the GOT to `__stack_chk_fail` is the failure call (it does not return).
  check "shstk: call through the GOT" (why (raw "g" (⸨prog| pushq %rbx ⸩ ++ callGot "ext" ++
    ⸨prog| popq %rbx; ret ⸩)) == [])
  -- The call-site issue, and no code-reference issue for its `@GOTPCREL` as well.
  let gotLocal := why (raw "g" (callGot ".Lhelper" ++ ⸨prog|
      ret
    .Lhelper:
      ret ⸩))
  check "shstk: call through the GOT to a local label"
    (has gotLocal "a code label that is not a function entry" &&
      !has gotLocal "refers to the code address")
  -- Both sides of the code-reference filter, for a function entry `h` of this program: a call
  -- through its GOT slot is a named call (accepted); a load of its GOT slot takes its address
  -- by a form `entryRef` does not accept (refused).
  check "shstk: call through the GOT to a local function entry" (why (rawWith "g" (⸨prog|
      pushq %rbx ⸩ ++ callGot "h" ++ ⸨prog|
      popq %rbx
      ret
    h:
      ret ⸩) [] ["h"]) == [])
  check "shstk: a GOT load of a local function entry" (refuses (rawWith "g" (Emit.loadSeq .got "h" .rax ++
    ⸨prog|
      ret
    h:
      ret ⸩) [] ["h"]) "refers to the code address")
  -- At a 32-bit address size the GOT form is an unknown indirect call (the truncated slot
  -- address need not be `f`'s slot), also for `__stack_chk_fail`.
  check "shstk: call through the GOT at a 32-bit address size" (refuses (raw "g" (⸨prog|
      pushq %rbx ⸩ ++ callGotEip "ext" ++ ⸨prog| popq %rbx; ret ⸩)) "an indirect call")
  check "protector: no failure call through the GOT at a 32-bit address size"
    ((Hardening.protectorIssues (raw "g" (⸨prog|
      subq $24, %rsp
      movq %fs:40, %r11
      movq %r11, 8(%rsp)
      xorl %r11d, %r11d
      movq 8(%rsp), %r11
      xorq %fs:40, %r11
      jne .Lf
      addq $24, %rsp
      ret
    .Lf: ⸩ ++ callGotEip "__stack_chk_fail"))).length == 1)
  -- The failure call does not return: `.Lok` is reached only by the jump, at the entry depth,
  -- and its `ret` is accepted. The same code with a returning call (`ext`) also falls into
  -- `.Lok` with `%rsp` 8 bytes lower, a conflicting join: refused.
  let afterCall (f : Kraken.Label) : X86Asm.Program := raw "g" (⸨prog|
      testq %rdi, %rdi
      je .Lok
      subq $8, %rsp ⸩ ++ callGot f ++ ⸨prog|
    .Lok:
      ret ⸩)
  check "shstk: call through the GOT to __stack_chk_fail does not return"
    (why (afterCall "__stack_chk_fail") == [])
  check "shstk: a returning call through the GOT falls through" (why (afterCall "ext") != [])
  check "protector: the failure call through the GOT" ((Hardening.protectorIssues (raw "g" (⸨prog|
      subq $24, %rsp
      movq %fs:40, %r11
      movq %r11, 8(%rsp)
      xorl %r11d, %r11d
      movq 8(%rsp), %r11
      xorq %fs:40, %r11
      jne .Lf
      addq $24, %rsp
      ret
    .Lf: ⸩ ++ callGot "__stack_chk_fail"))).isEmpty)
  -- Incompatible patterns, each for its reason.
  check "shstk: push+ret" (refuses (raw "g" ⸨prog| pushq %rdi; ret ⸩) "ret with the return address not at %rsp")
  check "shstk: pop return address" (refuses (raw "g" ⸨prog| popq %rax; jmp *%rax ⸩) "pops the return address")
  check "shstk: mov to %rsp" (refuses (raw "g" ⸨prog| movq %rdi, %rsp; ret ⸩) "stack switching")
  check "shstk: xchg %rsp" (refuses (raw "g" ⸨prog| xchgq %rdi, %rsp; ret ⸩) "stack switching")
  -- The conversions to an integer write a general-purpose register (`Hardening.writes`).
  check "shstk: cvttsd2si to %rsp" (refuses (raw "g" ⸨prog| cvttsd2si %xmm0, %rsp; ret ⸩)
    "stack switching")
  check "shstk: cvttss2si to %rsp" (refuses (raw "g" ⸨prog| cvttss2si (%rdi), %rsp; ret ⸩)
    "stack switching")
  check "shstk: cvttsd2si to %rbp drops the frame pointer" (refuses (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      cvttsd2si %xmm0, %rbp
      leave
      ret ⸩) "leave without a frame pointer")
  check "shstk: scalar SSE and conversions to other registers" (why (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      addsd %xmm1, %xmm0
      ucomisd 16(%rsp), %xmm0
      cvtsi2sdq %rsp, %xmm2
      cvttsd2si %xmm0, %eax
      cvttss2siq -8(%rbp), %rcx
      leave
      ret ⸩) == [])
  check "shstk: longjmp" (refuses (raw "g" ⸨prog| movq (%rdi), %rsp; jmp *8(%rdi) ⸩) "longjmp-like")
  check "shstk: write return address" (refuses (raw "g" ⸨prog| movq %rdi, (%rsp); ret ⸩)
    "writes the return-address slot")
  check "shstk: write return address below pushes" (refuses (raw "g" ⸨prog|
      pushq %rbx
      movq %rdi, 8(%rsp)
      popq %rbx
      ret ⸩) "writes the return-address slot")
  check "shstk: write return address via %rbp" (refuses (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      movq %rdi, 8(%rbp)
      popq %rbp
      ret ⸩) "writes the return-address slot")
  -- (#238) Frame addresses derived from `%rsp` and the frame pointer are followed, with their
  -- offsets: in registers (`lea`, copies, constants added), in frame cells (a spill and its
  -- reload) and as the destination of a string store.
  check "shstk: write return address through a derived pointer" (refuses (raw "g" ⸨prog|
      leaq -16(%rsp), %rdi
      movq %rax, 16(%rdi)
      ret ⸩) "writes the return-address slot")
  check "shstk: rep stos over the return address" (refuses (raw "g" ⸨prog|
      subq $64, %rsp
      movq %rsp, %rdi
      movl $80, %ecx
      rep stosb
      addq $64, %rsp
      ret ⸩) "a string store through %rdi may write the return-address slot")
  check "shstk: rep stos up to the return address" (why (raw "g" ⸨prog|
      subq $64, %rsp
      movq %rsp, %rdi
      movl $8, %ecx
      xorl %eax, %eax
      rep stosq
      addq $64, %rsp
      ret ⸩) == [])
  check "shstk: rep stos of an unknown count from below the slot" (why (raw "g" ⸨prog|
      subq $64, %rsp
      movq %rsp, %rdi
      movq %rsi, %rcx
      rep stosb
      addq $64, %rsp
      ret ⸩) == [])
  check "shstk: store below the slot through a derived pointer" (why (raw "g" ⸨prog|
      leaq -16(%rsp), %rdi
      movq %rax, (%rdi)
      movq %rax, 8(%rdi)
      ret ⸩) == [])
  check "shstk: a constant added through a register" (refuses (raw "g" ⸨prog|
      leaq -16(%rsp), %rdi
      movq $16, %rcx
      addq %rcx, %rdi
      ret ⸩) "derives a pointer that may be into the return-address slot")
  check "shstk: a write through a pointer moved by a constant" (refuses (raw "g" ⸨prog|
      leaq -16(%rsp), %rdi
      addq $8, %rdi
      movq %rax, 8(%rdi)
      ret ⸩) "writes the return-address slot")
  check "shstk: lea from a derived pointer into the slot" (refuses (raw "g" ⸨prog|
      leaq -16(%rsp), %rax
      leaq 16(%rax), %rcx
      ret ⸩) "takes an address that may be in the return-address slot")
  check "shstk: a runtime offset from a derived pointer, checked at its anchor" (why (raw "g" ⸨prog|
      leaq -16(%rsp), %rax
      leaq (%rax,%rdx), %rcx
      movb %dl, (%rcx)
      movb %dl, 8(%rax,%rdx)
      ret ⸩) == [])
  check "shstk: a runtime offset from an anchor in the slot" (refuses (raw "g" ⸨prog|
      leaq -16(%rsp), %rax
      movb %dl, 16(%rax,%rdx)
      ret ⸩) "writes the return-address slot")
  check "shstk: write return address through a copy of the frame pointer" (refuses (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      movq %rbp, %rax
      movq %rdi, 8(%rax)
      popq %rbp
      ret ⸩) "writes the return-address slot")
  check "shstk: write return address through a spilled pointer" (refuses (raw "g" ⸨prog|
      subq $24, %rsp
      movq %rsp, %rax
      movq %rax, 8(%rsp)
      movq 8(%rsp), %rcx
      movq %rdx, 24(%rcx)
      addq $24, %rsp
      ret ⸩) "writes the return-address slot")
  check "shstk: a callee-saved derived pointer survives a call" (refuses (raw "g" (⸨prog|
      pushq %rbx
      leaq -8(%rsp), %rbx ⸩ ++ ⸨prog| call ext ⸩ ++ ⸨prog|
      movq %rax, 16(%rbx)
      popq %rbx
      ret ⸩)) "writes the return-address slot")
  check "shstk: a sweep up from above the slot" (why (raw "g" ⸨prog|
      leaq 8(%rsp), %rdi
      movl $2, %ecx
      rep stosq
      ret ⸩) == [])
  check "shstk: after std, a sweep is checked in both directions" (refuses (raw "g" ⸨prog|
      std
      leaq 8(%rsp), %rdi
      movl $2, %ecx
      rep stosq
      cld
      ret ⸩) "a string store through %rdi may write the return-address slot")
  -- (#238, review) Losing precision never makes a frame address untracked: different frame
  -- addresses joined, a store of one through another pointer (which may alias a cell), a fall-
  -- through entry, and the contract a callee keeps.
  check "shstk: different frame addresses joined" (refuses (raw "g" ⸨prog|
      leaq -16(%rsp), %rdi
      testq %rsi, %rsi
      je .L1
      leaq -24(%rsp), %rdi
    .L1:
      movq %rax, 16(%rdi)
      ret ⸩) "writes the return-address slot, or may")
  check "shstk: a frame address joined with an argument is still checked" (refuses (raw "g" ⸨prog|
      testq %rsi, %rsi
      je .L1
      leaq -16(%rsp), %rdi
    .L1:
      movq %rax, 16(%rdi)
      ret ⸩) "writes the return-address slot")
  check "shstk: a frame address joined with a constant is still checked" (refuses (raw "g" ⸨prog|
      xorl %edi, %edi
      testq %rsi, %rsi
      je .L1
      leaq -16(%rsp), %rdi
    .L1:
      movq %rax, 16(%rdi)
      ret ⸩) "writes the return-address slot")
  check "shstk: frame addresses joined are passed to a callee" (why (raw "g" (⸨prog|
      subq $8, %rsp
      leaq -16(%rsp), %rdi
      testq %rsi, %rsi
      je .L1
      leaq -24(%rsp), %rdi
    .L1: ⸩ ++ callExt ++ ⸨prog|
      addq $8, %rsp
      ret ⸩)) == [])
  check "shstk: a lost frame address passed to a callee" (refuses (raw "g" (⸨prog|
      subq $8, %rsp
      leaq -16(%rsp), %rdi
      addq %rcx, %rdi
      testq %rsi, %rsi
      je .L1
      leaq -24(%rsp), %rdi
    .L1: ⸩ ++ callExt ++ ⸨prog|
      addq $8, %rsp
      ret ⸩)) "passes a frame address the check has lost track of to a callee")
  check "shstk: a lost frame address stored where the check does not follow" (refuses (raw "g" ⸨prog|
      leaq -16(%rsp), %rax
      addq %rcx, %rax
      testq %rsi, %rsi
      je .L1
      leaq -24(%rsp), %rax
    .L1:
      movq %rax, (%rdx)
      ret ⸩) "stores a frame address the check has lost track of")
  check "shstk: a frame address stored through an alias forgets the cells" (refuses (raw "g" ⸨prog|
      subq $24, %rsp
      movq %rsp, %rax
      movq %rax, 8(%rsp)
      leaq 16(%rsp), %rdx
      movq %rdx, (%rdi)
      movq 8(%rsp), %rcx
      movq %rbx, 8(%rcx)
      addq $24, %rsp
      ret ⸩) "writes the return-address slot, or may")
  check "shstk: other data stored through an alias keeps the cells" (why (raw "g" ⸨prog|
      subq $24, %rsp
      movq %rsp, %rax
      movq %rax, 8(%rsp)
      movq $0, (%rdi)
      movq 8(%rsp), %rcx
      movq %rbx, (%rcx)
      addq $24, %rsp
      ret ⸩) == [])
  check "shstk: a fall-through entry keeps the direction flag" (refuses
    (prog1 "g" ([.kraken (.label "g")] ++ kr ⸨prog| std ⸩ ++ [.cfi .startproc] ++ kr ⸨prog|
      leaq 8(%rsp), %rdi
      movl $2, %ecx
      rep stosq
      cld
      ret ⸩)) "a string store through %rdi may write the return-address slot")
  check "shstk: a fall-through entry keeps frame addresses" (refuses
    (prog1 "g" ([.kraken (.label "g")] ++ kr ⸨prog| leaq -16(%rsp), %rdi ⸩ ++
      [.cfi .startproc] ++ kr ⸨prog|
      movq %rax, 16(%rdi)
      ret ⸩)) "writes the return-address slot")
  check "shstk: a return with a callee-saved register clobbered" (refuses (raw "g" ⸨prog|
      movq %rdi, %rbx
      ret ⸩) "returns with %rbx not known to hold its value at the function's entry")
  check "shstk: a callee-saved register restored from its copy" (why (raw "g" ⸨prog|
      subq $24, %rsp
      movq %rbx, 8(%rsp)
      movq %rdi, %rbx
      movq 8(%rsp), %rbx
      addq $24, %rsp
      ret ⸩) == [])
  check "shstk: a copy of a callee-saved register overwritten" (refuses (raw "g" ⸨prog|
      pushq %rbx
      movq %rdi, %rbx
      movq $0, (%rsp)
      popq %rbx
      ret ⸩) "returns with %rbx not known to hold its value at the function's entry")
  check "shstk: a return with the direction flag set" (refuses (raw "g" ⸨prog|
      std
      ret ⸩) "returns with the direction flag not known clear")
  check "shstk: a caller-saved derived pointer after a call is still checked" (refuses (raw "g" (⸨prog|
      subq $8, %rsp
      leaq -8(%rsp), %rdi ⸩ ++ callExt ++ ⸨prog|
      movq %rax, 16(%rdi)
      addq $8, %rsp
      ret ⸩)) "writes the return-address slot")
  check "shstk: add past the return address" (refuses (raw "g" ⸨prog| addq $8, %rsp; ret ⸩)
    "above the return address")
  check "shstk: leave without frame pointer" (refuses (raw "g" ⸨prog| leave; ret ⸩) "leave without a frame pointer")
  check "shstk: unknown depth" (refuses
    { sections := [{ name := .text, items := kr ⸨prog| .Lx: ret ⸩ }], symbols := [] }
    "ret at an unknown stack depth")
  check "shstk: tail call not unwound" (refuses (raw "g" (⸨prog| pushq %rbx ⸩ ++ jmpExt)) "a tail call")
  check "shstk: states disagree" (refuses (raw "g" ⸨prog|
      testq %rdi, %rdi
      je .Lj
      pushq %rax
    .Lj:
      ret ⸩) "different stack states")
  check "shstk: and without frame pointer" (refuses (raw "g" ⸨prog| andq $-16, %rsp; ret ⸩)
    "without a frame pointer")
  -- (P1) Calls to code labels that are not function entries.
  check "shstk: call/pop PC idiom" (refuses (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      call .Lpc
    .Lpc:
      popq %rax
      leave
      ret ⸩) "a code label that is not a function entry")
  check "shstk: local call" (refuses (raw "g" ⸨prog|
      call .Lhelper
      ret
    .Lhelper:
      ret ⸩) "a code label that is not a function entry")
  -- (P2) Fall-through into a function entry.
  check "shstk: fall-through into a global label" (refuses (rawWith "g" ⸨prog|
      pushq %rbx
    h:
      ret ⸩ [] ["h"]) "falls through into a function entry")
  check "shstk: fall-through into .cfi_startproc" (refuses
    (prog1 "g" ([.kraken (.label "g")] ++ kr ⸨prog| pushq %rbx ⸩ ++ [.cfi .startproc] ++
      kr ⸨prog| ret ⸩)) "falls through into a function entry")
  -- (P2) Every explicit store, and `pop` to memory after the increment.
  check "shstk: movups to the return address" (refuses (raw "g" ⸨prog| movups %xmm0, (%rsp); ret ⸩)
    "writes the return-address slot")
  check "shstk: movups overlapping the return address" (refuses (raw "g" ⸨prog|
      subq $8, %rsp
      movups %xmm0, (%rsp)
      addq $8, %rsp
      ret ⸩) "writes the return-address slot")
  check "shstk: cmpxchg16b on the return address" (refuses (raw "g" ⸨prog|
      subq $8, %rsp
      cmpxchg16b (%rsp)
      addq $8, %rsp
      ret ⸩) "writes the return-address slot")
  check "shstk: pop to memory" (refuses (raw "g" ⸨prog|
      pushq %rbx
      pushq %rbx
      popq (%rsp)
      popq %rbx
      ret ⸩) "pops to memory")
  check "shstk: bit-string store with a register offset" (refuses (raw "g" ⸨prog|
      subq $32, %rsp
      btsq %rax, 16(%rsp)
      addq $32, %rsp
      ret ⸩) "a dynamically addressed store (bit string with a register index)")
  -- Through any register (issue #155, round 2): `memWrites` omits the footprint's dynamic
  -- stores, and `unmodelledStore_of_dynamic` is why that loses none.
  check "shstk: bit-string store through %rdi with a register offset" (refuses (raw "g" ⸨prog|
      btsq %rcx, (%rdi)
      ret ⸩) "a dynamically addressed store (bit string with a register index)")
  check "shstk: bit-string store with an immediate offset" (why (raw "g" ⸨prog|
      subq $32, %rsp
      btsq $3, 16(%rsp)
      addq $32, %rsp
      ret ⸩) == [])
  check "shstk: bit-string store to the return address" (refuses (raw "g" ⸨prog|
      btsq $3, (%rsp)
      ret ⸩) "writes the return-address slot")
  let st32 : Instr := .regular .W32 .W64 (.mov (.mem ⟨some (.reg .rsp), none, .int64 (-64), none⟩)
    (.regOrMem (.reg (.low .rax .W64)))) false
  check "shstk: store at a 32-bit address size" (refuses (raw "g" ([.instr st32] ++ ⸨prog| ret ⸩))
    "a store at a 32- or 16-bit address size")
  -- (P2) Stores from `%rsp` at an unknown depth.
  check "shstk: store after an unbounded subtraction" (refuses (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      subq %rdi, %rsp
      movq %rax, 8(%rsp)
      leave
      ret ⸩) "writes the return-address slot, or may")
  check "shstk: store after a release of an unknown mark" (refuses (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      subq $16, %rsp
      movq -8(%rbp), %rsp
      movq %rax, 8(%rsp)
      leave
      ret ⸩) "writes the return-address slot, or may")
  -- The mark is at depth 64 (`%rbp`, `%rbx`, 40 bytes of slots): `56(%rsp)` is the return address.
  let relStore ← fixture "relStore" do
    return (← mark cd 0) ++ (← dynAlloc cd (.reg .rdi) .rax ".La") ++ (← release cd 0) ++
      { prog := ⸨prog| movq %rax, 56(%rsp) ⸩ }
  check "shstk: store to the return address after a release"
    (refuses (← fn "relStore" dyn [.code relStore]) "writes the return-address slot")
  -- A store at `%rsp` after an allocation may be the mark slot (a zero-size allocation): the
  -- release then restores an unknown depth.
  let markHit ← fixture "markHit" do
    return (← mark cd 0) ++ (← dynAlloc cd (.reg .rdi) .rax ".La") ++
      { prog := ⸨prog| movq %rax, (%rsp) ⸩ } ++ (← release cd 0) ++
      { prog := ⸨prog| movq %rax, (%rsp) ⸩ }
  check "shstk: store after a release of a possibly overwritten mark"
    (refuses (← fn "markHit" dyn [.code markHit]) "writes the return-address slot, or may")
  check "shstk: release of a mark a call may have overwritten" (refuses (raw "g" (⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      subq $48, %rsp
      movq %rsp, -48(%rbp)
      leaq -16(%rbp), %rsp
    ⸩ ++ callExt ++ ⸨prog|
      movq -48(%rbp), %rsp
      movq %rax, 8(%rsp)
      leave
      ret ⸩)) "writes the return-address slot, or may")
  -- The subtraction is bounded (`cmpq $N, %rdi; jb`), so `%rsp` only moves down and the
  -- mark's slot stays in the live frame.
  check "shstk: release of an intact mark" (why (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      subq $48, %rsp
      movq %rsp, -48(%rbp)
      cmpq $4096, %rdi
      jb .Lsub
      jmp .Lrel
    .Lsub:
      subq %rdi, %rsp
    .Lrel:
      movq -48(%rbp), %rsp
      movq %rax, 8(%rsp)
      leave
      ret ⸩) == [])
  -- The bound is lost when a conversion overwrites the bounded register, and a comparison of
  -- scalars between the `cmpq` and the `jb` replaces its flags.
  check "shstk: bound lost to cvttsd2si" (refuses (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      subq $48, %rsp
      movq %rsp, -48(%rbp)
      cmpq $4096, %rdi
      jb .Lsub
      jmp .Lrel
    .Lsub:
      cvttsd2si %xmm0, %rdi
      subq %rdi, %rsp
    .Lrel:
      movq -48(%rbp), %rsp
      movq %rax, 8(%rsp)
      leave
      ret ⸩) "writes the return-address slot, or may")
  check "shstk: bound lost to ucomisd" (refuses (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      subq $48, %rsp
      movq %rsp, -48(%rbp)
      cmpq $4096, %rdi
      ucomisd %xmm1, %xmm0
      jb .Lsub
      jmp .Lrel
    .Lsub:
      subq %rdi, %rsp
    .Lrel:
      movq -48(%rbp), %rsp
      movq %rax, 8(%rsp)
      leave
      ret ⸩) "writes the return-address slot, or may")
  -- A write of `%ch` writes `%rcx` (issue #155): the bound on `%rcx` is lost.
  check "shstk: bound lost to a write of %ch" (refuses (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      subq $48, %rsp
      movq %rsp, -48(%rbp)
      cmpq $4096, %rcx
      jb .Lsub
      jmp .Lrel
    .Lsub:
      movb $1, %ch
      subq %rcx, %rsp
    .Lrel:
      movq -48(%rbp), %rsp
      movq %rax, 8(%rsp)
      leave
      ret ⸩)
    "writes the return-address slot, or may")
  -- The implicit writes are Kraken's, no wider (issue #155): `stos` without `rep` keeps `%rcx`,
  -- `cmpxchg` keeps `%rdx`, `cqto` keeps `%rax` and `mulb` keeps `%rdx`, so the bound survives
  -- each.
  check "shstk: bound kept across stosb" (why (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      subq $48, %rsp
      movq %rsp, -48(%rbp)
      cmpq $4096, %rcx
      jb .Lsub
      jmp .Lrel
    .Lsub:
      stosb
      subq %rcx, %rsp
    .Lrel:
      movq -48(%rbp), %rsp
      movq %rax, 8(%rsp)
      leave
      ret ⸩) == [])
  check "shstk: bound kept across cmpxchg" (why (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      subq $48, %rsp
      movq %rsp, -48(%rbp)
      cmpq $4096, %rdx
      jb .Lsub
      jmp .Lrel
    .Lsub:
      cmpxchgq %rbx, (%rdi)
      subq %rdx, %rsp
    .Lrel:
      movq -48(%rbp), %rsp
      movq %rax, 8(%rsp)
      leave
      ret ⸩) == [])
  check "shstk: bound kept across cqto" (why (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      subq $48, %rsp
      movq %rsp, -48(%rbp)
      cmpq $4096, %rax
      jb .Lsub
      jmp .Lrel
    .Lsub:
      cqto
      subq %rax, %rsp
    .Lrel:
      movq -48(%rbp), %rsp
      movq %rax, 8(%rsp)
      leave
      ret ⸩) == [])
  check "shstk: bound kept across mulb" (why (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      subq $48, %rsp
      movq %rsp, -48(%rbp)
      cmpq $4096, %rdx
      jb .Lsub
      jmp .Lrel
    .Lsub:
      mulb %cl
      subq %rdx, %rsp
    .Lrel:
      movq -48(%rbp), %rsp
      movq %rax, 8(%rsp)
      leave
      ret ⸩) == [])
  -- An unbounded subtraction may move `%rsp` anywhere, above the mark's slot included: the
  -- mark is dropped and the release restores an unknown depth.
  check "shstk: release after an unbounded subtraction" (refuses (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      subq $48, %rsp
      movq %rsp, -48(%rbp)
      subq %rdi, %rsp
      movq -48(%rbp), %rsp
      movq %rax, 8(%rsp)
      leave
      ret ⸩) "writes the return-address slot, or may")
  -- A mark whose slot an upward move of `%rsp` deallocates is stale (a signal frame may
  -- overwrite the slot): the release from it restores an unknown depth, so the final
  -- `addq`/`popq`/`ret` are refused instead of passing at the depth the mark recorded.
  -- A mark saved below `%rsp` (here also below the red zone) is not recorded: the release
  -- from it restores an unknown depth.
  check "shstk: mark saved below %rsp" (why (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      movq %rsp, -200(%rbp)
      movq -200(%rbp), %rsp
      popq %rbp
      ret ⸩) != [])
  check "shstk: release of a mark whose slot was deallocated" (why (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      subq $16, %rsp
      movq %rsp, -8(%rbp)
      addq $16, %rsp
      movq -8(%rbp), %rsp
      addq $16, %rsp
      popq %rbp
      ret ⸩) != [])
  -- (P1) A call may write the caller's outgoing arguments: every mark is forgotten (here one
  -- saved in the first outgoing-argument slot, `(%rsp)` = `-40(%rbp)`).
  check "shstk: mark in an outgoing-argument slot across a call" (refuses (raw "g" (⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      subq $48, %rsp
      movq %rsp, (%rsp)
    ⸩ ++ callExt ++ ⸨prog|
      movq -40(%rbp), %rsp
      pushq %rax
      leave
      ret ⸩)) "pushes at an unknown stack depth")
  check "shstk: indexed store from %rsp" (refuses (raw "g" ⸨prog|
      subq $64, %rsp
      movq %rax, (%rsp,%rdi,8)
      addq $64, %rsp
      ret ⸩) "writes the return-address slot")
  for (what, a) in [("slot", ⸨prog| leaq 8(%rbp), %rax ⸩), ("inside the slot", ⸨prog| leaq 12(%rbp), %rax ⸩),
      ("from %rsp", ⸨prog| leaq 8(%rsp), %rax ⸩), ("indexed", ⸨prog| leaq (%rsp,%rdi), %rax ⸩)] do
    check s!"shstk: address of the return-address slot, {what}" (refuses (raw "g" (⸨prog|
        pushq %rbp
        movq %rsp, %rbp ⸩ ++ a ++ ⸨prog|
        popq %rbp
        ret ⸩)) "takes an address that may be in the return-address slot")
  check "shstk: address at an unknown depth" (refuses (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      subq %rdi, %rsp
      leaq 8(%rsp), %rax
      leave
      ret ⸩) "takes an address that may be in the return-address slot")
  check "shstk: address below the return-address slot" (why (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      leaq -8(%rbp), %rax
      leaq (%rsp), %rcx
      popq %rbp
      ret ⸩) == [])
  check "shstk: copy of %rsp at the entry" (refuses (raw "g" ⸨prog| movq %rsp, %rax; ret ⸩)
    "copies %rsp")
  check "shstk: push of %rsp at the entry" (refuses (raw "g" ⸨prog| pushq %rsp; popq %rax; ret ⸩)
    "copies %rsp")
  -- A general-register source of a vector operation is a copy (`Hardening.copiesRsp`); a
  -- memory source based on `%rsp` is a load.
  check "shstk: cvtsi2sdq %rsp at the entry" (refuses (raw "g" ⸨prog| cvtsi2sdq %rsp, %xmm0; ret ⸩)
    "copies %rsp")
  check "shstk: cvtsi2ssq %rsp at the entry" (refuses (raw "g" ⸨prog| cvtsi2ssq %rsp, %xmm9; ret ⸩)
    "copies %rsp")
  check "shstk: movq %rsp, %xmm at the entry" (refuses (raw "g" ⸨prog| movq %rsp, %xmm1; ret ⸩)
    "copies %rsp")
  check "shstk: cvtsi2sdq from the stack is a load" (why (raw "g" ⸨prog|
      cvtsi2sdq (%rsp), %xmm0
      cvtsi2ssl 8(%rsp), %xmm1
      ucomisd (%rsp), %xmm0
      ret ⸩) == [])
  check "shstk: cvtsi2sdq %rsp below the slot" (why (raw "g" ⸨prog|
      subq $8, %rsp
      cvtsi2sdq %rsp, %xmm0
      addq $8, %rsp
      ret ⸩) == [])
  -- (P1) Entries of one section are one stream: a fall-through crosses them.
  check "shstk: fall-through between section entries" (refuses
    { sections := [{ name := .text, items := .kraken (.label "g") :: kr ⸨prog| pushq %rbx ⸩ },
        { name := .data, items := [] },
        { name := .text, items := kr ⸨prog| h: ret ⸩ }], symbols := symbols ["g", "h"] }
    "falls through into a function entry")
  check "shstk: bytes reached in the next section entry" (refuses
    { sections := [{ name := .text, items := .kraken (.label "g") :: kr ⸨prog| pushq %rbx ⸩ },
        { name := .text, items := [.kraken (.byteArray ⟨#[0xc3]⟩)] ++ kr ⸨prog| popq %rbx; ret ⸩ }],
      symbols := symbols ["g"] } "executes bytes")
  check "shstk: section entries" (why
    { sections := [{ name := .text, items := .kraken (.label "g") :: kr ⸨prog| pushq %rbx ⸩ },
        { name := .text, items := kr ⸨prog| popq %rbx; ret ⸩ }], symbols := symbols ["g"] } == [])
  -- (P2) A local `__stack_chk_fail` is an ordinary function: the code after a call to it is
  -- reached.
  let localFail (code : _root_.Program) : X86Asm.Program :=
    { sections := [{ name := .text, items := .kraken (.label "g") :: kr (⸨prog| endbr64 ⸩ ++ code ++ ⸨prog|
        __stack_chk_fail:
          endbr64
          ret ⸩) }],
      symbols := ["g", "__stack_chk_fail"].map fun n =>
        { name := n, type := .function, definition := some (.atLabel (.bytes 0)) } }
  let lf := localFail (callFail ++ ⸨prog|
      pushq %rdi
      ret ⸩)
  check "shstk: local __stack_chk_fail returns" (refuses lf "ret with the return address not at %rsp")
  check "emit: local __stack_chk_fail, IBT only" (match emit { cet := true } lf with
    | .ok s => (s.splitOn "\t.long 1\n").length == 2 && (s.splitOn "\t.long 3\n").length == 1
    | .error _ => false)
  -- (P1) Code addresses that escape. The only accepted references to a code label other than
  -- direct branches and calls are `leaq f(%rip)`, `movq $f`/`movl $f` (non-PIC) and `.quad f`,
  -- of a function entry `f`, classified by the whole operand.
  let esc := "refers to the code address"
  let withH (code : _root_.Program) (data : _root_.Program := []) : X86Asm.Program :=
    { sections := [{ name := .text, items := .kraken (.label "g") :: kr (code ++ jmpExt ++ ⸨prog|
          h:
          .Lin:
            ret ⸩) },
        { name := .data, items := kr data }], symbols := symbols ["g", "h"] }
  check "shstk: case label address taken" (refuses (rawWith "g" (⸨prog|
      leaq .Lc0(%rip), %rsi ⸩ ++ disp .abs .off ++ caseCode) (tbl .abs)) s!"{esc} \".Lc0\"")
  check "shstk: address inside a function" (refuses (withH ⸨prog| leaq h+4(%rip), %rdi ⸩) esc)
  check "shstk: address of a function entry" (why (withH ⸨prog| leaq h(%rip), %rdi ⸩) == [])
  check "shstk: address of a local label" (refuses (withH ⸨prog| leaq .Lin(%rip), %rdi ⸩) esc)
  check "shstk: indexed lea of a function entry" (refuses (withH ⸨prog| leaq h(,%rdi,1), %rax ⸩) esc)
  check "shstk: based load from a function entry" (refuses (withH ⸨prog| movq h(%rdi), %rax ⸩) esc)
  check "shstk: load from a function entry" (refuses (withH ⸨prog| movq h(%rip), %rax ⸩) esc)
  let movAbs := withH ⸨prog| movq $h, %rax ⸩
  check "shstk: movq $f, non-PIC" ((Hardening.shstkIssues movAbs .nonPic).isEmpty)
  check "shstk: movq $f, PIE" (refuses movAbs esc)
  check "shstk: movl $f, non-PIC"
    ((Hardening.shstkIssues (withH ⸨prog| movl $h, %eax ⸩) .nonPic).isEmpty)
  check "shstk: movq $f+4" (has ((Hardening.shstkIssues (withH ⸨prog| movq $h+4, %rax ⸩)
    .nonPic).map (·.2)) esc)
  check "shstk: .quad f" (why (withH [] [.word 8 (.label "h")]) == [])
  check "shstk: .quad f+4" (refuses (withH [] [.word 8 (.add (.label "h") (.int64 4))]) esc)
  check "shstk: .long f - ." (refuses (withH [] [.word 4 (.sub (.label "h") .before_current_instruction)]) esc)
  check "shstk: label difference" (refuses (withH [] [.word 8 (.sub (.label ".Lin") (.label "h"))]) esc)
  check "shstk: .quad of a local label" (refuses (withH [] [.word 8 (.label ".Lin")]) esc)
  -- A pointer to a table in labelled `.rodata`: the table's entries are local code addresses.
  check "shstk: table pointer in .rodata" (refuses (rawWith "g" (disp .abs .off ++ caseCode)
    (tbl .abs ++ [.label ".Lp", .word 8 (.label ".LT")])) s!"{esc} \".Lc0\"")
  -- (P2) Bytes, words and zeros in executed code; the TLS GD padding is accepted.
  check "shstk: bytes in code" (refuses (prog1 "g" ([.kraken (.label "g")] ++
    [.kraken (.byteArray ⟨#[0xc3]⟩)])) "executes bytes")
  check "shstk: word in code" (refuses (prog1 "g" ([.kraken (.label "g")] ++
    [.kraken (.word 4 (.int64 0xc3))] ++ kr ⸨prog| ret ⸩)) "executes a data word")
  check "shstk: zeros in code" (refuses (prog1 "g" ([.kraken (.label "g"), .zero 4] ++
    kr ⸨prog| ret ⸩)) "executes zero bytes")
  check "shstk: lone TLS prefix byte" (refuses (prog1 "g" ([.kraken (.label "g")] ++
    [.kraken (.byteArray Emit.gdPrefix)] ++ kr ⸨prog| ret ⸩)) "executes bytes")
  let gd : List Item := (Emit.tlsAddrSeq .generalDynamic "tv" .rax).map Item.kraken
  check "shstk: TLS general-dynamic padding" (why (prog1 "g" ([.kraken (.label "g")] ++
    kr ⸨prog| pushq %rbx ⸩ ++ gd ++ kr ⸨prog| popq %rbx; ret ⸩)) == [])
  check "shstk: bytes after a jump are not executed" (why (prog1 "g" ([.kraken (.label "g")] ++
    kr jmpExt ++ [.kraken (.byteArray ⟨#[0xc3]⟩)])) == [])
  check "shstk: compatible" (Hardening.shstkCompatible (← fn "dyn" dyn [.code dynBody]))
  -- The stack-protector shape.
  let prot (cfg : FrameConfig) (body : List FnPart) : T (List String) := do
    return (Hardening.protectorIssues (← fn "prot" cfg body)).map (·.2)
  for (cfg, k) in cfgs.zipIdx do
    let issues ← prot cfg []
    check s!"protector: frame {k}" (if cfg.stackProtector then issues == [] else issues.length == 1)
  check "protector: dynamic, early epilogue" ((← prot dynSp (early ++ [.code dynBody])) == [])
  check "protector: unprotected early epilogue"
    ((← prot dyn (early ++ [.code dynBody])).length == 2)
  let store : _root_.Program := ⸨prog|
      subq $24, %rsp
      movq %fs:40, %r11
      movq %r11, 8(%rsp)
      xorl %r11d, %r11d
    ⸩
  let tail : _root_.Program := ⸨prog|
    .Lf:
    ⸩ ++ callFail
  let good := raw "g" (store ++ ⸨prog|
      movq 8(%rsp), %r11
      xorq %fs:40, %r11
      jne .Lf
      addq $24, %rsp
      ret
    ⸩ ++ tail)
  check "protector: hand-written check" (Hardening.protectorIssues good == [])
  check "protector: hand-written check, shadow stack" (why good == [])
  let pissues (p : X86Asm.Program) : Nat := (Hardening.protectorIssues p).length
  check "protector: no canary saved" (pissues (raw "g" (⸨prog|
      subq $24, %rsp
      movq 8(%rsp), %r11
      xorq %fs:40, %r11
      jne .Lf
      addq $24, %rsp
      ret
    ⸩ ++ tail)) == 1)
  check "protector: canary overwritten" (pissues (raw "g" (store ++ ⸨prog|
      movq %rdi, 8(%rsp)
      movq 8(%rsp), %r11
      xorq %fs:40, %r11
      jne .Lf
      addq $24, %rsp
      ret
    ⸩ ++ tail)) == 1)
  check "protector: compared value not the saved canary" (pissues (raw "g" (store ++ ⸨prog|
      movq 16(%rsp), %r11
      xorq %fs:40, %r11
      jne .Lf
      addq $24, %rsp
      ret
    ⸩ ++ tail)) == 1)
  check "protector: guard compared with itself" (pissues (raw "g" (store ++ ⸨prog|
      movq %fs:40, %r11
      xorq %fs:40, %r11
      jne .Lf
      addq $24, %rsp
      ret
    ⸩ ++ tail)) == 1)
  check "protector: label between check and ret" (pissues (raw "g" (store ++ ⸨prog|
      movq 8(%rsp), %r11
      xorq %fs:40, %r11
      jne .Lf
    .Lbypass:
      addq $24, %rsp
      ret
    ⸩ ++ tail)) == 1)
  check "protector: branch not to the failure call" (pissues (raw "g" (store ++ ⸨prog|
      movq 8(%rsp), %r11
      xorq %fs:40, %r11
      jne .Lf
      addq $24, %rsp
      ret
    .Lf:
      ret ⸩)) == 2)
  check "protector: wrong guard offset" (pissues (raw "g" (store ++ ⸨prog|
      movq 8(%rsp), %r11
      xorq %fs:48, %r11
      jne .Lf
      addq $24, %rsp
      ret
    ⸩ ++ tail)) == 1)
  let checkTail : _root_.Program := ⸨prog|
      movq 8(%rsp), %r11
      xorq %fs:40, %r11
      jne .Lf
      addq $24, %rsp
      ret
    ⸩ ++ tail
  -- (P1) Reached bytes the check cannot interpret are a protector issue themselves, and forget
  -- the guard register, the saved canary and the stack depth (so the `addq` after them loses
  -- the stack facts: a third issue).
  check "protector: bytes between the guard load and its store" (pissues (prog1 "g"
    ([.kraken (.label "g")] ++ kr ⸨prog|
      subq $24, %rsp
      movq %fs:40, %r11 ⸩ ++ [.kraken (.byteArray ⟨#[0x4d, 0x31, 0xdb]⟩)] ++ kr (⸨prog|
      movq %r11, 8(%rsp)
    ⸩ ++ checkTail))) == 3)
  check "protector: bytes after the canary store" (pissues (prog1 "g"
    ([.kraken (.label "g")] ++ kr store ++ [.kraken (.word 4 (.int64 0))] ++ kr checkTail)) == 3)
  -- (P2) A local `__stack_chk_fail` is not the runtime's: neither `ret` is guarded.
  let lfp := localFail (store ++ checkTail)
  check "protector: local __stack_chk_fail" (pissues lfp == 2)
  check "emit: local __stack_chk_fail, protector errors"
    (match emit { stackProtector := true } lfp with
      | .ok _ => false
      | .error es => es.size == 2 && es.all (· matches .stackProtector ..))
  -- (P1) A store the scan does not model forgets the canary: `popq 8(%rsp)` after a push
  -- writes the canary's slot (its address is computed after the increment).
  check "protector: pop to memory onto the canary" (pissues (raw "g" (store ++ ⸨prog|
      pushq %rax
      popq 8(%rsp) ⸩ ++ checkTail)) == 1)
  -- (P2) Scalar vector stores have their own widths: `movss` at 4 bytes below the canary leaves
  -- it intact, `movsd` there overlaps it.
  check "protector: movss below the canary" (pissues (raw "g" (store ++ ⸨prog|
      movss %xmm0, 4(%rsp) ⸩ ++ checkTail)) == 0)
  check "protector: movsd overlapping the canary" (pissues (raw "g" (store ++ ⸨prog|
      movsd %xmm0, 4(%rsp) ⸩ ++ checkTail)) == 1)
  -- (P1) Stack facts lost on a reachable path are a protector issue, even with no `ret` after
  -- them, and a lost fall-through is not joined away at a label.
  check "protector: lost state before a tail call" (pissues (raw "g" (store ++ ⸨prog|
      movq %rdi, %rsp ⸩ ++ jmpExt)) == 1)
  -- (The lost `movq`, the unguarded `ret`, and the failure label `.Lf`, which the `jne` reaches
  -- with the lost facts.)
  check "protector: lost fall-through joined with a jump" (pissues (raw "g" (store ++ ⸨prog|
      testq %rdi, %rdi
      jne .Lj
      movq %rdi, %rsp
    .Lj: ⸩ ++ checkTail)) == 3)
  check "protector: conflicting join" (pissues (raw "g" (store ++ ⸨prog|
      testq %rdi, %rdi
      je .Lj
      pushq %rax
    .Lj: ⸩ ++ jmpExt)) == 1)
  -- (P1) Marks only from fully modelled stores: a mark saved at a 32-bit address size is not
  -- one, so the release restores an unknown depth and the `%rsp`-relative check fails.
  let markProt (save : List Instr) : X86Asm.Program := raw "g" (⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      subq $48, %rsp ⸩ ++ save.map .instr ++ ⸨prog|
      movq %fs:40, %r11
      movq %r11, 8(%rsp)
      cmpq $4096, %rdi
      jb .Lsub
      jmp .Lchk
    .Lsub:
      subq %rdi, %rsp
      movq -48(%rbp), %rsp
    .Lchk:
      movq 8(%rsp), %r11
      xorq %fs:40, %r11
      jne .Lf
      leave
      ret ⸩ ++ tail)
  let saveAt (as : Width) : Instr := .regular as .W64 (.mov
    (.mem ⟨some (.reg .rbp), none, .int64 (-48), none⟩) (.regOrMem (.reg (.low .rsp .W64)))) false
  check "protector: mark from a 64-bit store" (pissues (markProt [saveAt .W64]) == 0)
  -- A call into local code that is not a function entry (here just before a valid check) is
  -- not followed by the protector scan, which would otherwise credit the `ret` there with the
  -- caller's state: an issue, also when the call goes through the GOT.
  let localCheck (call : _root_.Program) : X86Asm.Program := raw "g" (⸨prog|
      subq $24, %rsp
      movq %fs:40, %r11
      movq %r11, 8(%rsp)
      xorl %r11d, %r11d ⸩ ++ call ++ ⸨prog|
    .Lx:
      movq 8(%rsp), %r11
      xorq %fs:40, %r11
      jne .Lf
      addq $24, %rsp
      ret
    .Lf: ⸩ ++ callFail)
  let intoLocal (p : X86Asm.Program) : Bool :=
    has ((Hardening.protectorIssues p).map (·.2)) "a call into local code"
  check "protector: a call into local non-entry code" (intoLocal (localCheck ⸨prog| call .Lx ⸩))
  check "protector: a GOT call into local non-entry code" (intoLocal (localCheck (callGot ".Lx")))
  check "protector: a call to an unnamed address"
    (intoLocal (localCheck [.instr (.regular .W64 .W64 (.call (.rel (.sub (.add (.label ".Lx")
      (.int64 1)) .after_current_instruction)) false) false)]))
  check "protector: a call to a function defined elsewhere is not into local code"
    (!intoLocal (localCheck callExt))
  check "protector: no mark from a 32-bit address-size store"
    (pissues (markProt [saveAt .W32]) == 1)
  let rel32 : Instr := .regular .W32 .W64 (.mov (.reg (.low .rsp .W64))
    (.regOrMem (.mem ⟨some (.reg .rbp), none, .int64 (-48), none⟩))) false
  check "shstk: release at a 32-bit address size" (refuses (raw "g" (⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      subq $48, %rsp
      movq %rsp, -48(%rbp) ⸩ ++ [.instr rel32] ++ ⸨prog|
      leave
      ret ⸩)) "writes %rsp at a 32- or 16-bit address size")
  -- The note bits, through `emit`.
  let protCfg : FrameConfig := { slots := [{ size := 16 }] }
  let t : Target := { cet := true, stackProtector := true }
  let p ← fn "emit" (t.frame protCfg) [] t.fnOptions
  match emit t p with
  | .ok s =>
    check "emit: SHSTK bit" ((s.splitOn "\t.long 3\n").length == 2)
    check "emit: endbr64" ((s.splitOn "endbr64").length == 2)
    check "emit: canary" ((s.splitOn "%fs:40").length == 3)
  | .error es => check s!"emit: protected function: {es.map toString}" false
  -- `FnPart.earlyReturn` is the early epilogue: with the canary check in a protected frame.
  -- (Taken conditionally: code after an unconditional return is unreachable, so the scan
  -- could not locate the canary at the final epilogue.)
  let early : List FnPart := [.code { prog := ⸨prog|
        testq %rdi, %rdi
        je .Lcont
      ⸩ }, .earlyReturn, .code { prog := [.label ".Lcont"] }]
  match emit t (← fn "emit" (t.frame protCfg) early t.fnOptions) with
  | .ok s => check "emit: protected earlyReturn" ((s.splitOn "%fs:40").length == 4 &&
      (s.splitOn ".cfi_remember_state").length == 3)
  | .error es => check s!"emit: protected earlyReturn: {es.map toString}" false
  match emit {} (← fn "emit" protCfg early) with
  | .ok s => check "emit: earlyReturn" ((s.splitOn "%fs:40").length == 1 &&
      (s.splitOn ".cfi_remember_state").length == 2)
  | .error es => check s!"emit: earlyReturn: {es.map toString}" false
  match emit { cet := true } (raw "g" ⸨prog| endbr64; pushq %rdi; ret ⸩) with
  | .ok s =>
    check "emit: IBT only" ((s.splitOn "\t.long 1\n").length == 2 && (s.splitOn "\t.long 3\n").length == 1)
  | .error es => check s!"emit: push+ret: {es.map toString}" false
  match emit { stackProtector := true } (← fn "emit" protCfg []) with
  | .ok _ => check "emit: unprotected under --stack-protector" false
  | .error es => check "emit: protector error" (es.size == 1 &&
      es.all (· matches .stackProtector ..))

-- A non-convergence is reported at the section's first item that is not a comment.
#guard Hardening.firstPos #[(.item 0 0, Item.comment "c"), (.item 0 1, Item.comment ""),
  (.item 0 2, Item.kraken (.label "f"))] == .item 0 2
#guard Hardening.firstPos #[(.item 1 0, Item.comment "c")] == .item 1 0
#guard Hardening.firstPos #[] == .item 0 0

end HardeningTests
