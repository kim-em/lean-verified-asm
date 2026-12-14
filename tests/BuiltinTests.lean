/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Builtin.Spec
import X86Asm.Builtin.Float
import X86Asm.Builtin.Convert
import X86Asm.Const.Zero
import X86Asm.Select.Spec
import X86Asm.Check
import VerifiedAsm.Program.Print

/-!
# Unit tests of the builtins, `fabs`/`fneg`, `fmin`/`fmax`, the unsigned conversions, `Const.zero`
and Select

The printed instructions, the instruction checker's verdicts (feature gating of `lzcnt` and
`tzcnt`), the checked constructors, and runs of the blocks in Kraken's executable semantics
(`Executable.eval` at a synthetic layout) on concrete inputs, compared with independent
`Nat` computations. The GCC-linked comparison is `tests/builtins/run.sh`.
-/

namespace BuiltinTests

open X86Asm VerifiedAsm

def check (name : String) (ok : Bool) : StateT (Array String) IO Unit :=
  unless ok do modify (·.push name)

def text (p : _root_.Program) : String :=
  String.join (({ prog := p : Fragment }.items.flatMap (Print.item .text)).map (· ++ "\n"))

/-- The checker's verdict on every instruction of `p` with features `fs`. -/
def verdicts (fs : FeatureSet) (p : _root_.Program) : List String :=
  p.filterMap fun
    | .instr i => some (match checkInstr fs i with | .ok _ => "ok" | .error e => toString e)
    | _ => none

/-- Run `p` from `s` to its end in Kraken's semantics (synthetic layout). -/
def run (p : _root_.Program) (s : MachineData) : Option MachineData :=
  let e := p.fakeLayout
  let stop := e.addrOf p.length
  match e.eval { data := s, pc := e.startAddr } (fun st => st.pc == stop) with
  | .ok st => some st.data
  | .error _ => none

def start (regs : List (Reg64 × UInt64))
    (flags : StatusFlags := ⟨false, false, false, false, false, false⟩) : MachineData :=
  { regs := regs.foldl (fun r (x, v) => r.set64 x v.toBitVec) {}, status := flags }

def get (s : Option MachineData) (r : Reg64) : Option Nat := s.map (·.regs.get64 r |>.toNat)

def clzNat (w x : Nat) : Nat := if x % 2 ^ w = 0 then w else w - (Nat.log2 (x % 2 ^ w) + 1)
def ctzNat (w x : Nat) : Nat :=
  let x := x % 2 ^ w
  if x = 0 then w else (List.range w).find? (fun i => x / 2 ^ i % 2 = 1) |>.getD w

/-- The value of a `w`-bit result `v` in a register that held `old`. -/
def mergeNat (w old v : Nat) : Nat := if w = 16 then old / 2 ^ 16 * 2 ^ 16 + v else v

def values : List Nat :=
  [0, 1, 2, 3, 0x80, 0x8000, 0xffff, 0x10000, 0x12345, 0x80000000, 0xffffffff, 0x100000000,
    0x8000000000000000, 0xffffffffffffffff, 0xdead0000beef0000, 0x0000f00000000000]

def bitsOf : OpWidth → Nat | .w16 => 16 | .w32 => 32 | .w64 => 64

def run_ : StateT (Array String) IO Unit := do
  -- Printing.
  check "print clz bsr 32" <| text (Builtin.clzBsrProg .w32 .rax .rdi .rcx) ==
    "\tbsr %edi, %eax\n\tmovl $63, %ecx\n\tcmove %ecx, %eax\n\txorl $31, %eax\n"
  check "print clz bsr 16" <| text (Builtin.clzBsrProg .w16 .r8 .r8 .r9) ==
    "\tbsr %r8w, %r8w\n\tmovl $31, %r9d\n\tcmove %r9w, %r8w\n\txorw $15, %r8w\n"
  check "print ctz bsf 64" <| text (Builtin.ctzBsfProg .w64 .rax .rdi .rdi) ==
    "\tbsf %rdi, %rax\n\tmovl $64, %edi\n\tcmove %rdi, %rax\n"
  check "print lzcnt" <| text (Builtin.clzLzcntProg .w64 .rax .rdi) == "\tlzcnt %rdi, %rax\n"
  check "print tzcnt" <| text (Builtin.ctzTzcntProg .w16 .rax .rdi) == "\ttzcnt %di, %ax\n"
  check "print bswap" <| text (Builtin.bswapProg .w16 .rsi ++ Builtin.bswapProg .w32 .rsi ++
    Builtin.bswapProg .w64 .r12) == "\trolw $8, %si\n\tbswap %esi\n\tbswap %r12\n"
  check "print trap" <| text Builtin.trapProg == "\tud2\n"
  check "print select gpr" <| text (Select.gprProg .le .w32 .rax .rdi) == "\tcmovle %edi, %eax\n"
  check "print select xmm" <| text (Select.xmmProg .be .mm1 .mm15 ".Ls") ==
    "\tja .Ls\n\tmovaps %xmm15, %xmm1\n.Ls:\n"
  -- The checker: lzcnt/tzcnt need their features; the baseline forms need none.
  check "check lzcnt off" <| verdicts [] (Builtin.clzLzcntProg .w32 .rax .rdi) ==
    ["needs CPU feature lzcnt"]
  check "check lzcnt on" <| verdicts [.lzcnt] (Builtin.clzLzcntProg .w32 .rax .rdi) == ["ok"]
  check "check tzcnt off" <| verdicts [.lzcnt] (Builtin.ctzTzcntProg .w64 .rax .rdi) ==
    ["needs CPU feature bmi1"]
  check "check tzcnt on" <| verdicts [.bmi1] (Builtin.ctzTzcntProg .w64 .rax .rdi) == ["ok"]
  for w in OpWidth.all do
    for p in [Builtin.clzBsrProg w .r15 .rax .rbx, Builtin.ctzBsfProg w .rax .rax .r9,
        Builtin.bswapProg w .r11, Select.gprProg .p w .r12 .rdx, Builtin.trapProg,
        Select.xmmProg .l .mm0 .mm9 ".L1"] do
      check s!"check baseline {repr w} {text p}" <| (verdicts [] p).all (· == "ok")
  -- Checked constructors.
  check "clz tmp = dst" <| match Builtin.clz false .w64 .rax .rdi .rax with
    | .error _ => true | .ok _ => false
  check "clz lzcnt ignores tmp" <| match Builtin.clz true .w64 .rax .rdi .rax with
    | .ok v => v.prog == Builtin.clzLzcntProg .w64 .rax .rdi | .error _ => false
  check "ctz tmp = dst" <| match Builtin.ctz false .w32 .r9 .r9 .r9 with
    | .error _ => true | .ok _ => false
  check "clz tmp = %rsp" <| match Builtin.clz false .w32 .rax .rdi .rsp with
    | .error _ => true | .ok _ => false
  check "ctz tmp = %rsp" <| match Builtin.ctz false .w64 .rax .rdi .rsp with
    | .error _ => true | .ok _ => false
  check "ctz tzcnt ignores tmp = %rsp" <| match Builtin.ctz true .w64 .rax .rdi .rsp with
    | .ok _ => true | .error _ => false
  check "clz baseline accepts other tmp" <| match Builtin.clz false .w64 .rax .rdi .rcx with
    | .ok v => v.prog == Builtin.clzBsrProg .w64 .rax .rdi .rcx | .error _ => false
  check "negate involutive" <| Select.allCondCodes.all fun cc => cc.negate.negate == cc
  -- Runs in Kraken's semantics.
  for w in OpWidth.all do
    let n := bitsOf w
    for x in values do
      let old : Nat := 0xa5a5a5a5a5a5a5a5
      let s := start [(.rdi, .ofNat x), (.rax, .ofNat old), (.rcx, 7)]
      let lo := x % 2 ^ n
      check s!"clz bsr {n} {x}" <|
        get (run (Builtin.clzBsrProg w .rax .rdi .rcx) s) .rax == some (mergeNat n old (clzNat n x))
      check s!"clz lzcnt {n} {x}" <|
        get (run (Builtin.clzLzcntProg w .rax .rdi) s) .rax == some (mergeNat n old (clzNat n x))
      check s!"ctz bsf {n} {x}" <|
        get (run (Builtin.ctzBsfProg w .rax .rdi .rcx) s) .rax == some (mergeNat n old (ctzNat n x))
      check s!"ctz tzcnt {n} {x}" <|
        get (run (Builtin.ctzTzcntProg w .rax .rdi) s) .rax == some (mergeNat n old (ctzNat n x))
      -- src = dst and src = tmp.
      let s' := start [(.rdi, .ofNat x)]
      check s!"clz alias dst {n} {x}" <|
        get (run (Builtin.clzBsrProg w .rdi .rdi .rcx) s') .rdi == some (mergeNat n x (clzNat n x))
      check s!"ctz alias tmp {n} {x}" <|
        get (run (Builtin.ctzBsfProg w .rax .rdi .rdi) s) .rax == some (mergeNat n old (ctzNat n x))
      let swapped := (List.range (n / 8)).foldl (fun acc i => acc * 256 + lo / 2 ^ (8 * i) % 256) 0
      check s!"bswap {n} {x}" <|
        get (run (Builtin.bswapProg w .rdi) s) .rdi == some (mergeNat n x swapped)
  -- Select: `z` taken and not taken, at each width; `cmovl` with SF != OF.
  for w in OpWidth.all do
    let n := bitsOf w
    let s := start [(.rax, 0x1111222233334444), (.rdi, 0x5555666677778888)]
      ⟨false, false, false, true, false, false⟩
    check s!"select z taken {n}" <| get (run (Select.gprProg .z w .rax .rdi) s) .rax ==
      some (mergeNat n 0x1111222233334444 (0x5555666677778888 % 2 ^ n))
    check s!"select nz not taken {n}" <| get (run (Select.gprProg .nz w .rax .rdi) s) .rax ==
      some (mergeNat n 0x1111222233334444 (0x1111222233334444 % 2 ^ n))
  let sl := start [(.rbx, 1), (.rsi, 2)] ⟨false, false, false, false, true, false⟩
  check "select l" <| get (run (Select.gprProg .l .w64 .rbx .rsi) sl) .rbx == some 2
  check "select ge" <| get (run (Select.gprProg .ge .w64 .rbx .rsi) sl) .rbx == some 1
  let x : MachineData := { (start [] ⟨true, false, false, false, false, false⟩) with
    zmms := ({} : RegZmms).set512 .mm2 (.ofNat 512 (2 ^ 300 + 5))
      |>.set512 .mm1 (.ofNat 512 (2 ^ 200 + 7)) }
  let xmm (cc : CondCode) :=
    (run (Select.xmmProg cc .mm1 .mm2 ".Ls") x).map (·.zmms.get512 .mm1 |>.toNat)
  check "select xmm c taken" <| xmm .c == some (2 ^ 200 + 5)
  check "select xmm nc not taken" <| xmm .nc == some (2 ^ 200 + 7)
  -- fabs/fneg and Const.zero.
  check "print fabs f32" <| text (Builtin.fabsProg .f32 .mm0 .rax .mm1) ==
    "\tmovl $2147483647, %eax\n\tmovd %eax, %xmm1\n\tandps %xmm1, %xmm0\n"
  check "print fneg f32" <| text (Builtin.fnegProg .f32 .mm3 .r9 .mm12) ==
    "\tmovl $-2147483648, %r9d\n\tmovd %r9d, %xmm12\n\txorps %xmm12, %xmm3\n"
  check "print fabs f64" <| text (Builtin.fabsProg .f64 .mm15 .r11 .mm8) ==
    "\tmovq $-129, %r11\n\tbswap %r11\n\tmovq %r11, %xmm8\n\tandpd %xmm8, %xmm15\n"
  check "print fneg f64" <| text (Builtin.fnegProg .f64 .mm0 .rdx .mm2) ==
    "\tmovl $128, %edx\n\tbswap %rdx\n\tmovq %rdx, %xmm2\n\txorpd %xmm2, %xmm0\n"
  check "print zero" <| text (Const.zeroProg .mm7) == "\txorps %xmm7, %xmm7\n"
  for fw in Builtin.FloatWidth.all do
    for p in [Builtin.fabsProg fw .mm0 .rax .mm1, Builtin.fnegProg fw .mm9 .r15 .mm15,
        Const.zeroProg .mm15] do
      check s!"check float {repr fw} {text p}" <| (verdicts [] p).all (· == "ok")
  let x0 : Feasibility.ConstPool.LegacyXmm := ⟨.mm0, rfl⟩
  let x1 : Feasibility.ConstPool.LegacyXmm := ⟨.mm1, rfl⟩
  check "fabs scr = dst" <| match Builtin.fabs .f64 x0 .rax x0 with
    | .error _ => true | .ok _ => false
  check "fneg tmp = %rsp" <| match Builtin.fneg .f32 x0 .rsp x1 with
    | .error _ => true | .ok _ => false
  check "fneg ok" <| match Builtin.fneg .f32 x0 .rcx x1 with
    | .ok v => v.prog == Builtin.fnegProg .f32 .mm0 .rcx .mm1 | .error _ => false
  check "isPosZero" <| Const.isPosZero (.f64 0) && Const.isPosZero (.f32 0) &&
    !Const.isPosZero (.f64 0x8000000000000000) && !Const.isPosZero (.f32 0x80000000)
  -- Runs: the low lane of %xmm0 (with garbage in bits 127:lane and 511:128), scratch %xmm1.
  let hiGarbage : Nat := 0xdeadbeef * 2 ^ 400 + 0x1234 * 2 ^ 130
  let floats : List (Builtin.FloatWidth × Nat) :=
    [(.f32, 0), (.f32, 0x80000000), (.f32, 0x7fc00000), (.f32, 0xffc00001), (.f32, 0xbf800000),
     (.f64, 0), (.f64, 0x8000000000000000), (.f64, 0xfff8000000000001), (.f64, 0x3ff0000000000000),
     (.f64, 0xffefffffffffffff)]
  for (fw, bits) in floats do
    let n := match fw with | .f32 => 32 | .f64 => 64
    let mid : Nat := (0x55aa55aa55aa55aa55aa55aa * 2 ^ n) % 2 ^ 128
    let v := hiGarbage + mid + bits
    let s : MachineData := { (start [(.rax, 0x1234)]) with
      zmms := ({} : RegZmms).set512 .mm0 (.ofNat 512 v) |>.set512 .mm1 (.ofNat 512 (2 ^ 500)) }
    let out (p : _root_.Program) := (run p s).map (·.zmms.get512 .mm0 |>.toNat)
    let sign := 2 ^ (n - 1)
    let absBits := bits % sign
    let negBits := if bits ≥ sign then bits - sign else bits + sign
    check s!"fabs {repr fw} {bits}" <|
      out (Builtin.fabsProg fw .mm0 .rax .mm1) == some (hiGarbage / 2 ^ 128 * 2 ^ 128 + absBits)
    check s!"fneg {repr fw} {bits}" <|
      out (Builtin.fnegProg fw .mm0 .rax .mm1) == some (hiGarbage + mid + negBits)
    check s!"zero {repr fw} {bits}" <|
      out (Const.zeroProg .mm0) == some (hiGarbage / 2 ^ 128 * 2 ^ 128)
  -- fmin/fmax and the unsigned conversions.
  check "print fmin f64" <| text (Builtin.minmaxProg .f64 false .mm0 .mm1 .mm2 ".Ln" ".Ld") ==
    "\tucomisd %xmm1, %xmm0\n\tjp .Ln\n\tmovaps %xmm1, %xmm2\n\tminsd %xmm0, %xmm2\n" ++
    "\tminsd %xmm1, %xmm0\n\torps %xmm0, %xmm2\n\tmovsd %xmm2, %xmm0\n\tjmp .Ld\n.Ln:\n" ++
    "\tucomisd %xmm0, %xmm0\n\tjnp .Ld\n\taddsd %xmm1, %xmm0\n\tucomisd %xmm1, %xmm1\n" ++
    "\tjp .Ld\n\tmovsd %xmm1, %xmm0\n.Ld:\n"
  check "print u64ToFloat f32" <| text (Builtin.u64ToFloatProg .f32 .mm0 .rdi .rax ".Ld") ==
    "\tmovl %edi, %eax\n\tandl $1, %eax\n\taddq %rax, %rax\n\torq %rdi, %rax\n" ++
    "\tshrq $1, %rax\n\ttestq %rdi, %rdi\n\tcmovns %rdi, %rax\n\tcvtsi2ss %rax, %xmm0\n" ++
    "\tjns .Ld\n\taddss %xmm0, %xmm0\n.Ld:\n"
  check "print floatToU64 f64" <| text (Builtin.floatToU64Prog .f64 .rax .rcx .mm0 .mm1 .mm2) ==
    "\tmovl $57411, %ecx\n\tbswap %rcx\n\tmovq %rcx, %xmm1\n\tmovaps %xmm0, %xmm2\n" ++
    "\tsubsd %xmm1, %xmm2\n\tcvttsd2si %xmm2, %rcx\n\tmovl $128, %eax\n\tbswap %rax\n" ++
    "\txorq %rax, %rcx\n\tcvttsd2si %xmm0, %rax\n\tucomisd %xmm1, %xmm0\n\tcmovae %rcx, %rax\n"
  for fw in Builtin.FloatWidth.all do
    for p in [Builtin.minmaxProg fw false .mm0 .mm1 .mm2 ".Ln" ".Ld",
        Builtin.minmaxProg fw true .mm15 .mm8 .mm7 ".Ln" ".Ld",
        Builtin.u32ToFloatProg fw .mm3 .rdi .r11, Builtin.u64ToFloatProg fw .mm9 .r8 .rax ".Ld",
        Builtin.floatToU32Prog fw .r10 .mm4, Builtin.floatToU64Prog fw .rax .r9 .mm12 .mm1 .mm15] do
      check s!"check fp {repr fw} {text p}" <| (verdicts [] p).all (· == "ok")
  let x2 : Feasibility.ConstPool.LegacyXmm := ⟨.mm2, rfl⟩
  check "fmin t = x" <| (Builtin.fmin .f64 x0 x1 x1 ".Ln" ".Ld").toBool == false
  check "fmax x = d" <| (Builtin.fmax .f32 x0 x0 x2 ".Ln" ".Ld").toBool == false
  check "fmin labels" <| (Builtin.fmin .f64 x0 x1 x2 ".Ln" ".Ln").toBool == false
  check "fmax ok" <| match Builtin.fmax .f32 x0 x1 x2 ".Ln" ".Ld" with
    | .ok v => v.prog == Builtin.minmaxProg .f32 true .mm0 .mm1 .mm2 ".Ln" ".Ld" | .error _ => false
  check "u32ToFloat %rsp" <| (Builtin.u32ToFloat .f32 x0 .rdi .rsp).toBool == false
  check "u64ToFloat tmp = src" <| (Builtin.u64ToFloat .f64 x0 .rdi .rdi ".Ld").toBool == false
  check "u64ToFloat ok" <| (Builtin.u64ToFloat .f64 x0 .rdi .rax ".Ld").toBool
  check "floatToU32 %rsp" <| (Builtin.floatToU32 .f64 .rsp x0).toBool == false
  check "floatToU64 dst = tmp" <| (Builtin.floatToU64 .f64 .rax .rax x0 x1 x2).toBool == false
  check "floatToU64 t1 = src" <| (Builtin.floatToU64 .f64 .rax .rcx x0 x0 x2).toBool == false
  check "floatToU64 ok" <| (Builtin.floatToU64 .f32 .rax .rcx x0 x1 x2).toBool
  -- Runs, with garbage above the lane: `%xmm0` (and `%xmm1`) hold the operands.
  let laneOut (fw : Builtin.FloatWidth) (p : _root_.Program) (a b : Nat) (regs : List (Reg64 × UInt64))
      : Option Nat :=
    let n := match fw with | .f32 => 32 | .f64 => 64
    let s : MachineData := { (start regs) with
      zmms := ({} : RegZmms).set512 .mm0 (.ofNat 512 (hiGarbage + a))
        |>.set512 .mm1 (.ofNat 512 (hiGarbage * 3 + b)) |>.set512 .mm2 (.ofNat 512 (2 ^ 300)) }
    (run p s).map fun s' => (s'.zmms.get512 .mm0).toNat - hiGarbage / 2 ^ n * 2 ^ n
  -- (width, isMax, a, b, result), bit patterns.
  let minmaxCases : List (Builtin.FloatWidth × Bool × Nat × Nat × Nat) :=
    [(.f64, false, 0x3ff0000000000000, 0x4000000000000000, 0x3ff0000000000000),
     (.f64, true, 0x3ff0000000000000, 0x4000000000000000, 0x4000000000000000),
     (.f64, false, 0, 0x8000000000000000, 0x8000000000000000),
     (.f64, false, 0x8000000000000000, 0, 0x8000000000000000),
     (.f64, true, 0, 0x8000000000000000, 0),
     (.f64, true, 0x8000000000000000, 0, 0),
     (.f64, false, 0x7ff8000000000000, 0xbff0000000000000, 0xbff0000000000000),
     (.f64, true, 0x3ff0000000000000, 0x7ff0000000000001, 0x3ff0000000000000),
     (.f64, false, 0x7ff0000000000001, 0xfff8000000000002, 0x7ff8000000000001),
     (.f64, true, 0xfff0000000000000, 0x7ff0000000000000, 0x7ff0000000000000),
     (.f32, false, 0x3f800000, 0xbf800000, 0xbf800000),
     (.f32, true, 0x80000000, 0, 0),
     (.f32, false, 0, 0x80000000, 0x80000000),
     (.f32, true, 0x7f800001, 0x00000001, 0x00000001),
     (.f32, false, 0xffc00000, 0x7f800001, 0xffc00000)]
  for (fw, isMax, a, b, r) in minmaxCases do
    check s!"minmax {repr fw} {isMax} {a} {b}" <|
      laneOut fw (Builtin.minmaxProg fw isMax .mm0 .mm1 .mm2 ".Ln" ".Ld") a b [] == some r
  -- (width, n, result): u64 to float (round to nearest even, with the sticky bit).
  let u64Cases : List (Builtin.FloatWidth × UInt64 × Nat) :=
    [(.f64, 0, 0), (.f64, 1, 0x3ff0000000000000), (.f64, 0xffffffffffffffff, 0x43f0000000000000),
     (.f64, 0x8000000000000001, 0x43e0000000000000), (.f64, 0x8000000000000c01, 0x43e0000000000002),
     (.f64, 0x8000000000000400, 0x43e0000000000000), (.f64, 0x8000000000000c00, 0x43e0000000000002),
     (.f32, 0x8000008000000001, 0x5f000001), (.f32, 0x8000008000000000, 0x5f000000),
     (.f32, 0xffffffffffffffff, 0x5f800000), (.f32, 0x7fffffffffffffff, 0x5f000000)]
  for (fw, n, r) in u64Cases do
    check s!"u64ToFloat {repr fw} {n}" <|
      laneOut fw (Builtin.u64ToFloatProg fw .mm0 .rdi .rax ".Ld") 0 0 [(.rdi, n)] == some r
  check "u32ToFloat f64" <| laneOut .f64 (Builtin.u32ToFloatProg .f64 .mm0 .rdi .rax) 0 0
    [(.rdi, 0x12345678ffffffff)] == some 0x41efffffffe00000
  check "u32ToFloat f32" <| laneOut .f32 (Builtin.u32ToFloatProg .f32 .mm0 .rdi .rax) 0 0
    [(.rdi, 0xb2d05e00)] == some 0x4f32d05e
  -- (width, x, result): float to u64 and u32 (out-of-range results as documented).
  let regOut (p : _root_.Program) (x : Nat) : Option Nat :=
    let s : MachineData := { (start [(.rax, 0x1234), (.rcx, 0x5678)]) with
      zmms := ({} : RegZmms).set512 .mm0 (.ofNat 512 (hiGarbage + x)) }
    get (run p s) .rax
  let toU64Cases : List (Builtin.FloatWidth × Nat × Nat) :=
    [(.f64, 0x3ff8000000000000, 1), (.f64, 0x43e0000000000000, 0x8000000000000000),
     (.f64, 0x43efffffffffffff, 0xfffffffffffff800), (.f64, 0x43dfffffffffffff, 0x7ffffffffffffc00),
     (.f64, 0x43f0000000000000, 0), (.f64, 0x7ff0000000000000, 0),
     (.f64, 0x7ff8000000000000, 0x8000000000000000), (.f64, 0xbff0000000000000, 0xffffffffffffffff),
     (.f64, 0xbfefffffffffffff, 0), (.f64, 0xc3e0000000000000, 0x8000000000000000),
     (.f64, 0x0000000000000001, 0),
     (.f32, 0x5f000000, 0x8000000000000000), (.f32, 0x5f7fffff, 0xffffff0000000000),
     (.f32, 0x5f800000, 0), (.f32, 0x4f32d05e, 3000000000), (.f32, 0xff800000, 0x8000000000000000)]
  for (fw, x, r) in toU64Cases do
    check s!"floatToU64 {repr fw} {x}" <|
      regOut (Builtin.floatToU64Prog fw .rax .rcx .mm0 .mm1 .mm2) x == some r
  let toU32Cases : List (Builtin.FloatWidth × Nat × Nat) :=
    [(.f64, 0x41efffffffe00000, 0xffffffff), (.f32, 0x4f32d05e, 3000000000),
     (.f64, 0xbff0000000000000, 0xffffffffffffffff), (.f64, 0x41f0000000000000, 0x100000000),
     (.f32, 0x7fc00000, 0x8000000000000000)]
  for (fw, x, r) in toU32Cases do
    check s!"floatToU32 {repr fw} {x}" <| regOut (Builtin.floatToU32Prog fw .rax .mm0) x == some r
  -- trap: Kraken stops with #UD.
  let e := Builtin.trapProg.fakeLayout
  check "trap #UD" <| match e.eval { data := {}, pc := e.startAddr } (fun _ => false) with
    | .error msg => msg == "#UD: Invalid opcode" | .ok _ => false

/-- The terminal contract composes: a `trap` placed after any program `p` (reached, say, by a
bounds check's jump to its label) runs to a `ud2` of the whole program, where it faults. -/
example (p : _root_.Program) [l : Kraken.WellFormedLayout (p ++ Builtin.trapProg)]
    (s : MachineData) :
    Eventually (step1 (p ++ Builtin.trapProg).toExecutable)
      (fun st => Builtin.AtUd2 (p ++ Builtin.trapProg) st ∧ st.data = s)
      ⟨s, (p ++ Builtin.trapProg).toExecutable.addrOf p.length⟩ :=
  eventually_weaken _ _ _ _ (fun _ ⟨h, hs, _⟩ => ⟨h, hs⟩)
    ((Builtin.trapTerminal Unit).run_in (lt := layoutRight l) (Sub.right p Builtin.trapProg) ()
      s trivial)

end BuiltinTests
