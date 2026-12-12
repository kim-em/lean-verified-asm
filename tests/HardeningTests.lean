/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Interface
import Kraken.X64.Parser

/-!
# Unit tests of the hardening checks

`Hardening.shstkIssues` on functions the frame layer emits (every kind of frame, protected or
not, dynamic areas, early epilogues: all compatible) and on hand-written patterns each of which
must be refused for its own reason (`push`+`ret`, popping the return address, stack switching,
`longjmp`-like `%rsp` loads, writes of the return-address slot, `leave` without a frame
pointer, a `ret` at an unknown depth, a tail call with the stack not unwound, disagreeing states
at a label, and one negative case per conservative rule of `docs/ASM.md`, "Hardening"), with
positive cases next to them (jump tables, TLS padding, a dynamic frame's stores);
`Hardening.protectorIssues` on protected and unprotected functions and broken checks; the CET
note's bits; `Target.frame`/`fnOptions` through `emit`. A fixture the frame layer refuses to
build fails the test (it is not replaced by an empty program).
-/

namespace HardeningTests

open LeanX86Asm LeanX86Asm.Frame
open Kraken.X64.Parser

abbrev T := StateT (Array String) IO

def check (name : String) (ok : Bool) : T Unit :=
  unless ok do modify (·.push name)

def symbols (names : List String) : List Symbol :=
  names.map (fun n => { name := n, type := .function, definition := some (.atLabel (.bytes 0)) }) ++
    [{ name := "__stack_chk_fail", type := .function }, { name := "ext", type := .function }]

/-- A one-function program: `items` in `.text`, `name` a global function. -/
def prog1 (name : String) (items : List (Item x86_64)) : Program x86_64 :=
  { sections := [{ name := .text, items }], symbols := symbols [name] }

def kr (p : _root_.Program) : List (Item x86_64) := p.map (Item.kraken (A := x86_64))

def raw (name : String) (p : _root_.Program) : Program x86_64 :=
  prog1 name (.kraken (.label name) :: kr p)

/-- `raw` with more items in `.rodata` and more function entries. -/
def rawWith (name : String) (p : _root_.Program) (rodata : _root_.Program)
    (entries : List String := []) : Program x86_64 :=
  { sections := [{ name := .text, items := .kraken (.label name) :: kr p },
      { name := .rodata, items := kr rodata }],
    symbols := symbols (name :: entries) }

/-- A fixture: a fragment the frame layer builds, or a recorded failure (and no code). -/
def fixture (what : String) (e : Except String Fragment) : T Fragment :=
  match e with
  | .ok f => pure f
  | .error err => do modify (·.push s!"fixture {what}: {err}"); pure { prog := [] }

/-- The function `f` with frame `cfg` and body `body`; a construction failure fails the test. -/
def fn (what : String) (cfg : FrameConfig) (body : Fragment) (opts : FnOptions := {}) :
    T (Program x86_64) :=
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
def why (p : Program x86_64) : List String := (Hardening.shstkIssues p).map (·.2)

def has (ws : List String) (reason : String) : Bool :=
  ws.any fun w => (w.splitOn reason).length > 1

def refuses (p : Program x86_64) (reason : String) : Bool := has (why p) reason

def jmpExt : _root_.Program := ⸨prog| jmp ❰RelRegOrMem.rel (.sub (.label "ext") .after_current_instruction)❱ ⸩
def callExt : _root_.Program := ⸨prog| call ❰RelRegOrMem.rel (.sub (.sym .plt "ext") .after_current_instruction)❱ ⸩
def callFail : _root_.Program :=
  ⸨prog| call ❰RelRegOrMem.rel (.sub (.sym .plt "__stack_chk_fail") .after_current_instruction)❱ ⸩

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
    check s!"shstk: frame {k}" (why (← fn s!"frame {k}" cfg { prog := [] }) == [])
    check s!"shstk: frame {k} with endbr"
      (why (← fn s!"frame {k}" cfg { prog := [] } { endbr := true }) == [])
  check "shstk: dynamic frame" (why (← fn "dyn" dyn dynBody) == [])
  check "shstk: alloca frame" (why (← fn "alloca" dynA allocaBody) == [])
  let dynSp := { dyn with stackProtector := true }
  check "shstk: protected dynamic frame" (why (← fn "dynSp" dynSp dynBody) == [])
  let early (cfg : FrameConfig) : T Fragment := do
    let c ← checkedCfg "early" cfg
    return { prog := ⸨prog|
        testq %rdi, %rdi
        je .Lcont
      ⸩ } ++ (if cfg.stackProtector then protectedEpilogue c ".Lssp_fail.f" (last := false)
        else epilogue c (last := false)) ++ { prog := [.label ".Lcont"] }
  check "shstk: early epilogue" (why (← fn "early" dyn ((← early dyn) ++ dynBody)) == [])
  check "shstk: protected early epilogue"
    (why (← fn "early" dynSp ((← early dynSp) ++ dynBody)) == [])
  -- Stores after allocations and releases are known to stay below the return address.
  let stores ← fixture "stores" do
    return (← mark cd 0) ++ (← dynAlloc cd (.reg .rdi) .rax ".La") ++ (← release cd 0) ++
      { prog := ⸨prog| movq %rax, (%rsp); movq %rax, 16(%rsp) ⸩ } ++
      (← dynAlloc cd (.reg .rdi) .rax ".Lb") ++ { prog := ⸨prog| movq %rax, (%rsp); movq %rax, 8(%rsp) ⸩ }
  check "shstk: stores in a dynamic frame" (why (← fn "stores" dyn stores) == [])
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
  check "shstk: indirect tail call at the entry depth" (why (raw "g" ⸨prog| jmp *%rax ⸩) == [])
  check "shstk: indirect call" (why (raw "g" ⸨prog| pushq %rbx; call *%rax; popq %rbx; ret ⸩) == [])
  -- Jump tables: each case gets the dispatch's state.
  let absTable : _root_.Program := ⸨prog| .LT: ⸩ ++ [.word 8 (.label ".Lc0"), .word 8 (.label ".Lc1")]
  let absCases : _root_.Program := ⸨prog|
    .Lc0:
      popq %rbx
      ret
    .Lc1:
      movl $1, %eax
      popq %rbx
      ret ⸩
  let absDispatch : _root_.Program := ⸨prog|
      pushq %rbx
      jmp *.LT(,%rdi,8)
    ⸩
  check "shstk: absolute jump table" (why (rawWith "g" (absDispatch ++ absCases) absTable) == [])
  let relTable : _root_.Program := ⸨prog| .LR: ⸩ ++
    [.word 4 (.sub (.add (.label ".Lc0") (.int64 0)) .before_current_instruction),
     .word 4 (.sub (.add (.label ".Lc1") (.int64 4)) .before_current_instruction)]
  let relDispatch : _root_.Program := ⸨prog|
      pushq %rbx
      leaq .LR(%rip), %rax
      movslq (%rax,%rdi,4), %rdi
      leaq (%rax,%rdi), %rdi
      jmp *%rdi
    ⸩
  check "shstk: relative jump table" (why (rawWith "g" (relDispatch ++ absCases) relTable) == [])
  -- Incompatible patterns, each for its reason.
  check "shstk: push+ret" (refuses (raw "g" ⸨prog| pushq %rdi; ret ⸩) "ret with the return address not at %rsp")
  check "shstk: pop return address" (refuses (raw "g" ⸨prog| popq %rax; jmp *%rax ⸩) "pops the return address")
  check "shstk: mov to %rsp" (refuses (raw "g" ⸨prog| movq %rdi, %rsp; ret ⸩) "stack switching")
  check "shstk: xchg %rsp" (refuses (raw "g" ⸨prog| xchgq %rdi, %rsp; ret ⸩) "stack switching")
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
  -- (P1) Indirect jumps: only a tail call at the entry depth, or a recognised table.
  check "shstk: indirect jump with a frame" (refuses (raw "g" ⸨prog| pushq %rbx; jmp *%rax ⸩)
    "not a recognised jump-table dispatch")
  check "shstk: indirect jump and a taken local address" (refuses (raw "g" ⸨prog|
      leaq .Lx(%rip), %rax
      jmp *%rax
    .Lx:
      ret ⸩) "an indirect jump, and a code label")
  check "shstk: indirect call and a taken local address" (refuses (raw "g" ⸨prog|
      leaq .Lx(%rip), %rax
      call *%rax
      ret
    .Lx:
      ret ⸩) "an indirect call, and a code label")
  check "shstk: taken address inside a function" (refuses (rawWith "g" ⸨prog|
      leaq h+4(%rip), %rax
      jmp *%rax
    h:
      ret ⸩ [] ["h"]) "an indirect jump, and a code label")
  -- A case with the dispatch's state (`%rbx` pushed) that returns without popping.
  let badCases : _root_.Program := ⸨prog|
    .Lc0:
      popq %rbx
      ret
    .Lc1:
      ret ⸩
  check "shstk: jump-table case state" (refuses (rawWith "g" (absDispatch ++ badCases) absTable)
    "ret with the return address not at %rsp")
  check "shstk: relative jump-table case state"
    (refuses (rawWith "g" (relDispatch ++ badCases) relTable) "ret with the return address not at %rsp")
  check "shstk: jump table with more data after it" (refuses
    (rawWith "g" (absDispatch ++ absCases) (absTable ++ [.word 8 (.int64 0)]))
    "not a recognised jump-table dispatch")
  check "shstk: jump table entries also loaded" (refuses (rawWith "g" (⸨prog|
      movq .LT(,%rsi,8), %rax
      call *%rax
    ⸩ ++ absDispatch ++ absCases) absTable) "an indirect call, and a code label")
  check "shstk: relative dispatch broken up" (refuses (rawWith "g" (⸨prog|
      pushq %rbx
      leaq .LR(%rip), %rax
      movslq (%rax,%rdi,4), %rdi
      addq $16, %rdi
      leaq (%rax,%rdi), %rdi
      jmp *%rdi
    ⸩ ++ absCases) relTable) "not a recognised jump-table dispatch")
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
  check "shstk: pop to the return address" (refuses (raw "g" ⸨prog|
      pushq %rbx
      popq (%rsp)
      ret ⸩) "writes the return-address slot")
  check "shstk: pop below the return address" (why (raw "g" ⸨prog|
      pushq %rbx
      pushq %rbx
      popq (%rsp)
      popq %rbx
      ret ⸩) == [])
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
  check "shstk: store to the return address after a release" (refuses (← fn "relStore" dyn relStore)
    "writes the return-address slot")
  -- A store at `%rsp` after an allocation may be the mark slot (a zero-size allocation): the
  -- release then restores an unknown depth.
  let markHit ← fixture "markHit" do
    return (← mark cd 0) ++ (← dynAlloc cd (.reg .rdi) .rax ".La") ++
      { prog := ⸨prog| movq %rax, (%rsp) ⸩ } ++ (← release cd 0) ++
      { prog := ⸨prog| movq %rax, (%rsp) ⸩ }
  check "shstk: store after a release of a possibly overwritten mark"
    (refuses (← fn "markHit" dyn markHit) "writes the return-address slot, or may")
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
  check "shstk: release of an intact mark" (why (raw "g" (⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      subq $48, %rsp
      movq %rsp, -48(%rbp)
    ⸩ ++ callExt ++ ⸨prog|
      movq -48(%rbp), %rsp
      movq %rax, 8(%rsp)
      leave
      ret ⸩)) == [])
  check "shstk: indexed store from %rsp" (refuses (raw "g" ⸨prog|
      subq $64, %rsp
      movq %rax, (%rsp,%rdi,8)
      addq $64, %rsp
      ret ⸩) "writes the return-address slot")
  check "shstk: address of the return-address slot" (refuses (raw "g" ⸨prog|
      pushq %rbp
      movq %rsp, %rbp
      leaq 8(%rbp), %rax
      popq %rbp
      ret ⸩) "takes the address of the return-address slot")
  check "shstk: copy of %rsp at the entry" (refuses (raw "g" ⸨prog| movq %rsp, %rax; ret ⸩)
    "copies %rsp")
  -- (P2) Bytes, words and zeros in executed code; the TLS GD padding is accepted.
  check "shstk: bytes in code" (refuses (prog1 "g" ([.kraken (.label "g")] ++
    [.kraken (.byteArray ⟨#[0xc3]⟩)])) "executes bytes")
  check "shstk: word in code" (refuses (prog1 "g" ([.kraken (.label "g")] ++
    [.kraken (.word 4 (.int64 0xc3))] ++ kr ⸨prog| ret ⸩)) "executes a data word")
  check "shstk: zeros in code" (refuses (prog1 "g" ([.kraken (.label "g"), .zero 4] ++
    kr ⸨prog| ret ⸩)) "executes zero bytes")
  check "shstk: lone TLS prefix byte" (refuses (prog1 "g" ([.kraken (.label "g")] ++
    [.kraken (.byteArray Emit.gdPrefix)] ++ kr ⸨prog| ret ⸩)) "executes bytes")
  let gd : List (Item x86_64) := (Emit.tlsAddrSeq .generalDynamic "tv" .rax).map Item.kraken
  check "shstk: TLS general-dynamic padding" (why (prog1 "g" ([.kraken (.label "g")] ++
    kr ⸨prog| pushq %rbx ⸩ ++ gd ++ kr ⸨prog| popq %rbx; ret ⸩)) == [])
  check "shstk: bytes after a jump are not executed" (why (prog1 "g" ([.kraken (.label "g")] ++
    kr jmpExt ++ [.kraken (.byteArray ⟨#[0xc3]⟩)])) == [])
  check "shstk: compatible" (Hardening.shstkCompatible (← fn "dyn" dyn dynBody))
  -- The stack-protector shape.
  let prot (cfg : FrameConfig) (body : Fragment) : T (List String) := do
    return (Hardening.protectorIssues (← fn "prot" cfg body)).map (·.2)
  for (cfg, k) in cfgs.zipIdx do
    let issues ← prot cfg { prog := [] }
    check s!"protector: frame {k}" (if cfg.stackProtector then issues == [] else issues.length == 1)
  check "protector: dynamic, early epilogue" ((← prot dynSp ((← early dynSp) ++ dynBody)) == [])
  check "protector: unprotected early epilogue" ((← prot dyn ((← early dyn) ++ dynBody)).length == 2)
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
  let pissues (p : Program x86_64) : Nat := (Hardening.protectorIssues p).length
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
  -- The note bits, through `emit`.
  let protCfg : FrameConfig := { slots := [{ size := 16 }] }
  let t : Target := { cet := true, stackProtector := true }
  let p ← fn "emit" (t.frame protCfg) { prog := [] } t.fnOptions
  match emit t p with
  | .ok s =>
    check "emit: SHSTK bit" ((s.splitOn "\t.long 3\n").length == 2)
    check "emit: endbr64" ((s.splitOn "endbr64").length == 2)
    check "emit: canary" ((s.splitOn "%fs:40").length == 3)
  | .error es => check s!"emit: protected function: {es.map toString}" false
  match emit { cet := true } (raw "g" ⸨prog| endbr64; pushq %rdi; ret ⸩) with
  | .ok s =>
    check "emit: IBT only" ((s.splitOn "\t.long 1\n").length == 2 && (s.splitOn "\t.long 3\n").length == 1)
  | .error es => check s!"emit: push+ret: {es.map toString}" false
  match emit { stackProtector := true } (← fn "emit" protCfg { prog := [] }) with
  | .ok _ => check "emit: unprotected under --stack-protector" false
  | .error es => check "emit: protector error" (es.size == 1 &&
      es.all (· matches .stackProtector ..))

end HardeningTests
