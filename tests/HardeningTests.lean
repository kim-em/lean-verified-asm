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
at a label); `Hardening.protectorIssues` on protected and unprotected functions and broken
checks; the CET note's bits; `Target.frame`/`fnOptions` through `emit`.
-/

namespace HardeningTests

open LeanX86Asm LeanX86Asm.Frame
open Kraken.X64.Parser

def check (name : String) (ok : Bool) : StateT (Array String) IO Unit :=
  unless ok do modify (·.push name)

/-- A one-function program: `items` in `.text`, `name` a global function. -/
def prog1 (name : String) (items : List (Item x86_64)) : Program x86_64 :=
  { sections := [{ name := .text, items }],
    symbols := [{ name, type := .function, definition := some (.atLabel (.bytes 0)) },
                { name := "__stack_chk_fail", type := .function }, { name := "ext", type := .function }] }

def raw (name : String) (p : _root_.Program) : Program x86_64 :=
  prog1 name (.kraken (.label name) :: p.map (Item.kraken (A := x86_64)))

def fn (cfg : FrameConfig) (body : Fragment) (opts : FnOptions := {}) : Program x86_64 :=
  match functionWith cfg "f" body opts with
  | .ok items => prog1 "f" items
  | .error _ => { sections := [], symbols := [] }

def checkedCfg (cfg : FrameConfig) : CheckedFrameConfig :=
  match cfg.checked with | .ok c => c | .error _ => default

def frag (e : Except String Fragment) : Fragment := match e with | .ok f => f | .error _ => {prog := []}

/-- The issues' reasons. -/
def why (p : Program x86_64) : List String := (Hardening.shstkIssues p).map (·.2)

def refuses (p : Program x86_64) (reason : String) : Bool :=
  (why p).any fun w => (w.splitOn reason).length > 1

def run : StateT (Array String) IO Unit := do
  -- Compatible: the frame layer's functions.
  let dyn : FrameConfig := { dynamic := true, saved := [.rbx], slots := [{ size := 8 }, { size := 16 }] }
  let cd := checkedCfg dyn
  let dynBody := frag (mark cd 0) ++ frag (dynAlloc cd (.reg .rdi) .rax ".La") ++
    frag (dynAlloc cd (.imm 9000) .rcx ".Lb" 6) ++ frag (release cd 0) ++
    frag (alloca cd (.imm 100) .rdx ".Lc")
  let cfgs : List FrameConfig := [{}, { leaf := true }, { slots := [{ size := 24 }] },
    { framePointer := true, saved := [.rbx, .r12] }, { slots := [{ size := 64, log2Align := 6 }] },
    { slots := [{ size := 10000 }], saved := [.r15] }, { leaf := true, slots := [{ size := 40 }] },
    { stackProtector := true, slots := [{ size := 32 }] }, { stackProtector := true, leaf := true },
    { stackProtector := true, slots := [{ size := 64, log2Align := 6 }], saved := [.rbx] }]
  for (cfg, k) in cfgs.zipIdx do
    check s!"shstk: frame {k}" (why (fn cfg { prog := [] }) == [])
    check s!"shstk: frame {k} with endbr" (why (fn cfg { prog := [] } { endbr := true }) == [])
  check "shstk: dynamic frame" (why (fn dyn dynBody) == [])
  let dynSp := { dyn with stackProtector := true }
  check "shstk: protected dynamic frame" (why (fn dynSp dynBody) == [])
  let early (cfg : FrameConfig) : Fragment :=
    { prog := ⸨prog|
        testq %rdi, %rdi
        je .Lcont
      ⸩ } ++ (if cfg.stackProtector then protectedEpilogue (checkedCfg cfg) ".Lssp_fail.f" (last := false)
        else epilogue (checkedCfg cfg) (last := false)) ++ { prog := [.label ".Lcont"] }
  check "shstk: early epilogue" (why (fn dyn (early dyn ++ dynBody)) == [])
  check "shstk: protected early epilogue" (why (fn dynSp (early dynSp ++ dynBody)) == [])
  check "shstk: hand-written leaf" (why (raw "g" ⸨prog| movl $7, %eax; ret ⸩) == [])
  check "shstk: loop" (why (raw "g" ⸨prog|
      xorl %eax, %eax
    .Lloop:
      addq $1, %rax
      cmpq %rdi, %rax
      jb .Lloop
      ret ⸩) == [])
  check "shstk: tail call" (why (raw "g" ⸨prog|
      pushq %rbx
      popq %rbx
      jmp ❰RelRegOrMem.rel (.sub (.label "ext") .after_current_instruction)❱ ⸩) == [])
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
    { sections := [{ name := .text, items := ⸨prog| .Lx: ret ⸩.map (Item.kraken (A := x86_64)) }],
      symbols := [] } "ret at an unknown stack depth")
  check "shstk: tail call not unwound" (refuses (raw "g" ⸨prog|
      pushq %rbx
      jmp ❰RelRegOrMem.rel (.sub (.label "ext") .after_current_instruction)❱ ⸩) "a tail call")
  check "shstk: states disagree" (refuses (raw "g" ⸨prog|
      testq %rdi, %rdi
      je .Lj
      pushq %rax
    .Lj:
      ret ⸩) "different stack states")
  check "shstk: and without frame pointer" (refuses (raw "g" ⸨prog| andq $-16, %rsp; ret ⸩)
    "without a frame pointer")
  check "shstk: compatible" (Hardening.shstkCompatible (fn dyn dynBody))
  -- The stack-protector shape.
  let prot (cfg : FrameConfig) (body : Fragment) : List String :=
    (Hardening.protectorIssues (fn cfg body)).map (·.2)
  for (cfg, k) in cfgs.zipIdx do
    let issues := prot cfg { prog := [] }
    check s!"protector: frame {k}" (if cfg.stackProtector then issues == [] else issues.length == 1)
  check "protector: dynamic, early epilogue" (prot dynSp (early dynSp ++ dynBody) == [])
  check "protector: unprotected early epilogue" ((prot dyn (early dyn ++ dynBody)).length == 2)
  let good := raw "g" ⸨prog|
      movq 8(%rsp), %r11
      xorq %fs:40, %r11
      jne .Lf
      ret
    .Lf:
      call ❰RelRegOrMem.rel (.sub (.sym .plt "__stack_chk_fail") .after_current_instruction)❱ ⸩
  check "protector: hand-written check" (Hardening.protectorIssues good == [])
  let labelInBetween := raw "g" ⸨prog|
      movq 8(%rsp), %r11
      xorq %fs:40, %r11
      jne .Lf
    .Lbypass:
      ret
    .Lf:
      call ❰RelRegOrMem.rel (.sub (.sym .plt "__stack_chk_fail") .after_current_instruction)❱ ⸩
  check "protector: label between check and ret" ((Hardening.protectorIssues labelInBetween).length == 1)
  let wrongTarget := raw "g" ⸨prog|
      movq 8(%rsp), %r11
      xorq %fs:40, %r11
      jne .Lf
      ret
    .Lf:
      ret ⸩
  check "protector: branch not to the failure call" ((Hardening.protectorIssues wrongTarget).length == 2)
  let notGuard := raw "g" ⸨prog|
      movq 8(%rsp), %r11
      xorq %fs:48, %r11
      jne .Lf
      ret
    .Lf:
      call ❰RelRegOrMem.rel (.sub (.sym .plt "__stack_chk_fail") .after_current_instruction)❱ ⸩
  check "protector: wrong guard offset" ((Hardening.protectorIssues notGuard).length == 1)
  -- The note bits, through `emit`.
  let protCfg : FrameConfig := { slots := [{ size := 16 }] }
  let t : Target := { cet := true, stackProtector := true }
  let p := fn (t.frame protCfg) { prog := [] } t.fnOptions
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
  match emit { stackProtector := true } (fn protCfg { prog := [] }) with
  | .ok _ => check "emit: unprotected under --stack-protector" false
  | .error es => check "emit: protector error" (es.size == 1 &&
      es.all (· matches .stackProtector ..))

end HardeningTests
