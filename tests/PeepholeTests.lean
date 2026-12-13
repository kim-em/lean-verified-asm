/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm
import Kraken.X64.Parser

/-!
# Peephole pass tests (`lake test`)

* **The rules**: each rule fires on a small function, and does not when its side condition
  fails (a live flag, a label in between, an escaping code address).
* **The differential test** (PLAN, Testing item 5): random functions made of the instructions
  the pass rewrites, other register instructions, forward jumps, labels, stack loads and stores
  (stops) and a final `ret`, are run under Kraken's semantics (`Executable.step`, at Kraken's
  `Program.fakeLayout`, which gives the original and the output different layouts) from random
  states, before and after `Peephole.optimise`. At every stop the two runs reach, in order, the
  stops must be the same directive and the states must agree on everything the observation
  relation compares (all of it, except the status flags at `ret` under `Config.abiFlags`); and
  both runs must return. The test also requires most functions to change, so that it exercises
  the rules.
-/

open LeanX86Asm LeanX86Asm.Peephole
open Kraken.X64.Parser

namespace PeepholeTests

abbrev T := StateT (Array String) IO

def expect (name : String) (ok : Bool) : T Unit :=
  unless ok do modify (·.push s!"peephole: {name}")

/-! ## The rules -/

def kr (p : _root_.Program) : List (Item x86_64) := p.map (Item.kraken (A := x86_64))

def fn (p : _root_.Program) (data : List (Item x86_64) := []) : Program x86_64 :=
  { sections := [{ name := .text, items := .kraken (.label "f") :: kr p }] ++
      (if data.isEmpty then [] else [{ name := .rodata, items := data }]),
    symbols := [{ name := "f", type := .function, definition := some (.atLabel (.bytes 0)) }] }

/-- The function's text after `peephole`, or the errors of `check`. -/
def opt (p : Program x86_64) (cfg : Config := {}) : String :=
  match check {} p with
  | .ok c => (peephole c cfg).program.print {}
  | .error e => s!"{e.map toString}"

def same (p : Program x86_64) (cfg : Config := {}) : Bool :=
  match check {} p with
  | .ok c => (peephole c cfg).program.print {} == p.print {}
  | .error _ => false

def has (s t : String) : Bool := (s.splitOn t).length > 1

def ruleTests : T Unit := do
  expect "mov $0 -> xor" (has (opt (fn ⸨prog| movl $0, %eax; ret ⸩)) "xorl %eax, %eax")
  expect "movq $0 -> xorl" (has (opt (fn ⸨prog| movq $0, %rax; ret ⸩)) "xorl %eax, %eax")
  expect "mov $0 kept: flags live" (same (fn ⸨prog|
    cmpq %rdi, %rsi; movl $0, %eax; je .L1; .L1: ret ⸩))
  expect "mov $0 kept: flags live at ret without abiFlags"
    (same (fn ⸨prog| movl $0, %eax; ret ⸩) { abiFlags := false })
  expect "cmp $0 -> test" (has (opt (fn ⸨prog| cmpq $0, %rdi; je .L1; .L1: ret ⸩))
    "testq %rdi, %rdi")
  expect "cmp $0 kept: AF live at a store" (same (fn ⸨prog|
    cmpq $0, %rdi; movq %rax, -8(%rsp); ret ⸩))
  expect "add $1 -> inc (size)" (has (opt (fn ⸨prog| addq $1, %rax; ret ⸩) { size := true })
    "incq %rax")
  expect "add $1 kept without size" (same (fn ⸨prog| addq $1, %rax; ret ⸩))
  expect "sub $1 -> dec (size)" (has (opt (fn ⸨prog| subl $1, %ecx; ret ⸩) { size := true })
    "decl %ecx")
  expect "add $1 kept: CF live" (same (fn ⸨prog| addq $1, %rax; jc .L1; .L1: ret ⸩)
    { size := true })
  expect "add $-1 -> dec (size)" (has (opt (fn ⸨prog| addq $-1, %rax; ret ⸩) { size := true })
    "decq %rax")
  expect "mov; add -> lea" (has (opt (fn ⸨prog| movq %rsi, %rax; addq %rdi, %rax; ret ⸩))
    "lea (%rsi,%rdi,1), %rax")
  expect "mov; add $k -> lea" (has (opt (fn ⸨prog| movq %rsi, %rax; addq $16, %rax; ret ⸩))
    "lea 16(%rsi), %rax")
  expect "shl; add -> lea" (has (opt (fn ⸨prog| shlq $3, %rax; addq %rdi, %rax; ret ⸩))
    "lea (%rdi,%rax,8), %rax")
  expect "mov; add kept: d = b" (same (fn ⸨prog| movq %rsi, %rax; addq %rax, %rax; ret ⸩))
  expect "mov; add kept: flags live" (same (fn ⸨prog|
    movq %rsi, %rax; addq %rdi, %rax; jz .L1; .L1: ret ⸩))
  expect "mov r, r deleted" (!has (opt (fn ⸨prog| movq %rbx, %rbx; ret ⸩)) "movq %rbx")
  expect "movl r, r after a 32-bit write deleted" (!has (opt (fn ⸨prog|
    movl %edx, %eax; movl %eax, %eax; ret ⸩)) "movl %eax, %eax")
  expect "movl r, r kept alone" (same (fn ⸨prog| movl %eax, %eax; ret ⸩))
  expect "jmp to the next label deleted" (!has (opt (fn ⸨prog| jmp .L1; .L1: ret ⸩)) "jmp")
  expect "jcc over jmp inverted" (has (opt (fn ⸨prog|
    testq %rdi, %rdi; je .L1; jmp .L2; .L1: movl $1, %eax; .L2: ret ⸩)) "jne .L2")
  expect "no window across .loc" (same
    { fn ⸨prog| ret ⸩ with
      sections := [{ name := .text, items := [.kraken (.label "f"),
        .kraken (.instr (RInstr.mov .W64 (.low .rsi .W64) (.reg (.low .rax .W64))).toInstr),
        .loc 1 2 3,
        .kraken (.instr (RInstr.alu .add .W64 (.low .rsi .W64) (.reg (.low .rdi .W64))).toInstr),
        .kraken (.instr (.regular .W64 .W64 .ret false))]}],
      files := ["a.c"] })
  -- A data word with the distance between two code labels: the code's numeric layout escapes.
  expect "escaping code address: no change" (same (fn ⸨prog|
    .L0: movl $0, %eax; .L9: ret ⸩
    [.kraken (.label ".Ltab"), .kraken (.word 4 (.sub (.label ".L9") (.label ".L0")))]))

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

def ins (i : RInstr) : Directive := .instr i.toInstr
def r64 (r : Reg64) : Reg .W64 := .low r .W64
def r32 (r : Reg64) : Reg .W32 := .low r .W32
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
  match ← rnd 15 with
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

/-- The stops a run reaches, in order, with the states there, and the state it returns in. -/
partial def trace (p : _root_.Program) (s : MachineData) (fuel : Nat := 10000) :
    Except String (List (Directive × MachineData) × MachineData) :=
  let e := Program.fakeLayout p
  let stops : Std.HashMap Int64 Directive := (List.range p.length).foldl (init := {}) fun m k =>
    match e.program[k]? with
    | some c => if c.size > 0 && isStop p c.directive then m.insert (e.addrOf k) c.directive else m
    | none => m
  let start := @Kraken.Labels.label! e.labels "f"
  let rec go (st : MachineState) (acc : List (Directive × MachineData)) : Nat →
      Except String (List (Directive × MachineData) × MachineData)
    | 0 => .error "out of fuel"
    | fuel + 1 =>
      if st.pc == retAddr then .ok (acc.reverse, st.data) else do
      let acc := match stops[st.pc]? with
        | some d => (d, st.data) :: acc
        | none => acc
      let st' ← (Executable.step e st .done).run (hash st.data.regs)
      go st' acc fuel
  go ⟨s, start⟩ [] fuel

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

def ret : Directive := .instr (.regular .W64 .W64 .ret false)

def differential (cfg : Config) (count : Nat) (seed : UInt64) : T Unit := do
  let mut g : Rng := ⟨seed⟩
  let mut changed := 0
  let mut bad := 0
  for i in [0:count] do
    let (p, g') := randomFn.run g
    let (s, g'') := randomState.run g'
    g := g''
    let q := optimise cfg p
    if q != p then changed := changed + 1
    let ok := match trace p s, trace q s with
      | .ok (tp, fp), .ok (tq, fq) =>
        tp.length == tq.length &&
          (tp.zip tq).all (fun ((d, a), (d', b)) => d == d' && agreeAt cfg d a b) &&
          agreeAt cfg ret fp fq
      | _, _ => false
    unless ok do
      bad := bad + 1
      if bad ≤ 3 then
        modify (·.push s!"peephole: differential {repr cfg} #{i}: {showP p} => {showP q}")
  expect s!"differential {repr cfg}: only {changed} of {count} functions changed" (changed * 2 > count)

def run : T Unit := do
  ruleTests
  differential {} 1500 1
  differential { size := true } 1500 2
  differential { abiFlags := false } 1500 3
  differential { abiFlags := false, size := true } 1500 4

end PeepholeTests
