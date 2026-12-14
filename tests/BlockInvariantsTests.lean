/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Frame.Code
import Kraken.X64.Parser

/-!
# Block invariants (property test of the frame blocks)

Each frame block of milestone 11 (`Frame.enter`, `Frame.epilogue`, `Frame.protectedEpilogue`,
`Frame.mark`, `Frame.release`, `Frame.dynAlloc`/`Frame.alloca`, the canary store and check) is
run in Kraken's executable semantics (`Executable.step` at the synthetic layout
`Program.fakeLayout`, one instruction at a time) from many pseudo-random states (an xorshift
generator; `LXA_BLOCK_STATES` states per configuration, default 300, and a seed varied by
`LXA_BLOCK_SEED`), in dynamic and protected
frames with and without callee-saved registers, leaf and not. For every run:

1. every general-purpose register outside the fragment's `clobbers.gprs`, every ZMM register,
   `fsBase`, `gsBase` and DF are unchanged, and the flags too unless `clobbers.flags`;
2. no memory byte outside the block's write region changes (`dynAlloc`, `release`, the canary
   check and the epilogues: none; `mark`: the mark slot; the canary store: the canary slot;
   `enter`: the save area below the return address). The memory is filled with random bytes
   over the stack window the block may use and over `%fs:0..64` (the guard is the random word
   at `%fs:0x28`); Kraken's memory is a map, so any access outside the filled windows faults,
   and the run is reported as a failure;
3. the block's result: `dynAlloc`'s `%rsp = ((rsp - size) &&& -2^k) - O`, `%dst = %rsp + O`,
   `2^k ∣ %dst`, `%dst + size ≤ rsp`, `16 ∣ %rsp`; `release` after `mark` (with allocations in
   between) restores `%rsp`; the canary check sets ZF exactly when the slot holds the guard, and
   reaches its failure label exactly when it does not; the epilogue returns with `%rsp` and every
   callee-saved register as they were at the entry, before `enter`;
4. the CFI: the fragment's `.cfi_*` directives are interpreted alongside the run, and at every
   instruction boundary the CFA computed from the rule (`%rsp`/`%rbp` + offset) is the entry
   `%rsp + 8`, the return address is at `CFA - 8`, every callee-saved register the rule says is
   saved at `CFA + off` has its entry value there, and every other one holds its entry value.
   `dynAlloc` keeps the body's rule unchanged.

Deliberately broken hand-written blocks (an undeclared register or flag write, a write outside
the region, a wrong `.cfi_def_cfa_offset` or `.cfi_offset`, a dynamic allocation that does not
align, a CFA rule change, a canary check without its branch, an epilogue that does not restore a
register, a release from the wrong slot) must each be reported by these checks.
-/

namespace BlockInvariantsTests

open X86Asm VerifiedAsm X86Asm.Frame
open Kraken.X64.Parser

/-! ## Pseudo-random numbers (xorshift64) -/

abbrev G := StateM UInt64

def rand : G UInt64 := modifyGet fun (x : UInt64) =>
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  let x := x ^^^ (x <<< 17)
  (x, x)

def below (n : Nat) : G Nat := return (← rand).toNat % n

instance : Inhabited Reg64 := ⟨.rax⟩

def pick {α : Type} [Inhabited α] (l : List α) : G α := return l[← below l.length]!

/-! ## Machine states -/

def allGprs : List Reg64 :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

def allMms : List RegMm :=
  [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13, .mm14,
   .mm15, .mm16, .mm17, .mm18, .mm19, .mm20, .mm21, .mm22, .mm23, .mm24, .mm25, .mm26, .mm27,
   .mm28, .mm29, .mm30, .mm31]

def gpr (s : MachineData) (r : Reg64) : UInt64 := UInt64.ofBitVec (s.regs.get64 r)

def setGpr (s : MachineData) (r : Reg64) (v : UInt64) : MachineData :=
  { s with regs := s.regs.set64 r v.toBitVec }

def toU64 (i : Int) : UInt64 := UInt64.ofBitVec (BitVec.ofInt 64 i)

def load8 (m : DataMem) (a : UInt64) : Option UInt64 :=
  (Mem.loadInt m a.toBitVec 8).map toU64

def store8 (m : DataMem) (a v : UInt64) : DataMem := Mem.storeInt m a.toBitVec 8 v.toNat

/-- Fill `[lo, lo + n)` with random bytes. -/
def fill (m : DataMem) (lo : UInt64) (n : Nat) : G DataMem := do
  let mut m := m
  let mut w : UInt64 := 0
  for i in [0:n] do
    if i % 8 == 0 then w ← rand
    m := m.insert (lo + i.toUInt64).toBitVec (w >>> (8 * (i % 8)).toUInt64).toUInt8
  return m

def randFlags : G StatusFlags := do
  let x ← rand
  return ⟨x &&& 1 != 0, x &&& 2 != 0, x &&& 4 != 0, x &&& 8 != 0, x &&& 16 != 0, x &&& 32 != 0⟩

def randZmm : G (BitVec 512) := do
  let mut v : Nat := 0
  for _ in [0:8] do v := v * 2 ^ 64 + (← rand).toNat
  return BitVec.ofNat 512 v

/-- A byte range `[lo, lo + n)`. -/
abbrev Window := UInt64 × Nat

def inWin (a : UInt64) (w : Window) : Bool := (a - w.1).toNat < w.2

/-- A state with its filled memory: the stack window `[lo, hi)` and `[fs, fs + 64)`. -/
structure Mach where
  s : MachineData
  lo : UInt64
  hi : UInt64

def Mach.wins (m : Mach) : List Window :=
  [(m.lo, (m.hi - m.lo).toNat), (m.s.fsBase, 64)]

/-- Fill the stack below the window down to `lo` (exclusive of what is already filled). -/
def Mach.extend (m : Mach) (lo : UInt64) : G Mach := do
  if lo < m.lo then
    let d ← fill m.s.dmem lo (m.lo - lo).toNat
    return { m with s := { m.s with dmem := d }, lo }
  else return m

def Mach.set (m : Mach) (s : MachineData) : Mach := { m with s }

/-! ## Running -/

def stepOnce (e : Executable) (s : MachineState) : Except String MachineState :=
  (e.step s .done).run (hash s.data.regs)

/-- The states of a run from `s` until `stop` holds (both included), one per instruction. -/
def trace (e : Executable) (s : MachineState) (stop : Int64 → Bool) (fuel : Nat := 200000) :
    Except String (Array MachineState) := do
  let mut st := s
  let mut acc := #[s]
  for _ in [0:fuel] do
    if stop st.pc then return acc
    st ← stepOnce e st
    acc := acc.push st
  throw "out of fuel"

structure Run where
  exe : Executable
  states : Array MachineState
  first : MachineData
  final : MachineState

/-- Run `p` from `s` until `stop e pc`. -/
def runP (p : _root_.Program) (s : MachineData) (stop : Executable → Int64 → Bool) :
    Except String Run := do
  let e := p.fakeLayout
  let tr ← trace e { data := s, pc := e.startAddr } (stop e)
  return { exe := e, states := tr, first := s, final := tr[tr.size - 1]?.getD ⟨s, 0⟩ }

def atIndex (n : Nat) : Executable → Int64 → Bool := fun e pc => pc == e.addrOf n

/-! ## The checks -/

/-- Property 1: registers, ZMMs, segment bases, DF and flags outside the clobbers. -/
def regProblems (cl : Clobbers) (s s' : MachineData) : List String :=
  allGprs.filterMap (fun r =>
    if cl.gprs.contains r || gpr s r == gpr s' r then none
    else some s!"{reprStr r} changed but is not clobbered") ++
  (if cl.vecs.isEmpty then
    allMms.filterMap fun r => if s.zmms.get512 r == s'.zmms.get512 r then none
      else some s!"{reprStr r} changed but is not clobbered"
   else []) ++
  (if s.fsBase != s'.fsBase then ["fsBase changed"] else []) ++
  (if s.gsBase != s'.gsBase then ["gsBase changed"] else []) ++
  (if s.df != s'.df then ["DF changed"] else []) ++
  (if !cl.flags && s.status != s'.status then ["flags changed but are not clobbered"] else [])

/-- Property 2: no byte of the windows outside `allowed` changes, and no byte appears. -/
def memProblems (wins allowed : List Window) (s s' : MachineData) : List String := Id.run do
  let mut out : Array String := #[]
  if s.dmem.size != s'.dmem.size then out := out.push "memory gained bytes"
  for (lo, n) in wins do
    for i in [0:n] do
      let a := lo + i.toUInt64
      unless allowed.any (inWin a) do
        if s.dmem.get? a.toBitVec != s'.dmem.get? a.toBitVec then
          if out.size < 3 then out := out.push s!"byte at {a} changed outside the write region"
  return out.toList

/-! ### CFI -/

/-- An unwind row: the CFA rule and the registers saved at `CFA + off`. -/
structure Row where
  cfaReg : Nat
  cfaOff : Int
  saved : List (Nat × Int) := []
  deriving Repr, Inhabited

def Row.same (a b : Row) : Bool :=
  a.cfaReg == b.cfaReg && a.cfaOff == b.cfaOff && a.saved.length == b.saved.length &&
    a.saved.all (b.saved.contains ·)

/-- The row at a function's entry (the x86-64 CIE): CFA = `%rsp + 8`, every register unchanged. -/
def cie : Row := { cfaReg := dwarfRsp, cfaOff := 8 }

def Row.setSaved (r : Row) (reg : Nat) (o : Option Int) : Row :=
  { r with saved := r.saved.filter (·.1 != reg) ++ (match o with | some o => [(reg, o)] | none => []) }

/-- The row before each directive `0..n` (the row at directive `j`'s address, if it is an
instruction): the CFI attached to indices `≤ j`, in emission order. -/
def interp (init : Row) (cfi : List (Nat × CfiDirective)) (n : Nat) : Except String (Array Row) := do
  if cfi.any (·.1 > n) then throw "CFI attached beyond the fragment"
  let mut row := init
  let mut stk : List Row := []
  let mut rows : Array Row := #[]
  for j in [0:n+1] do
    for (k, d) in cfi do
      if k == j then
        match d with
        | .defCfa r o => row := { row with cfaReg := r, cfaOff := o }
        | .defCfaRegister r => row := { row with cfaReg := r }
        | .defCfaOffset o => row := { row with cfaOff := o }
        | .offset r o => row := row.setSaved r (some o)
        | .adjustCfaOffset d => row := { row with cfaOff := row.cfaOff + d }
        | .relOffset r o => row := row.setSaved r (some (o - row.cfaOff))
        | .restore r => row := row.setSaved r (cie.saved.lookup r)
        | .rememberState => stk := row :: stk
        | .restoreState => match stk with
          | r :: rs => row := r; stk := rs
          | [] => throw ".cfi_restore_state without .cfi_remember_state"
        | .startproc | .endproc => throw ".cfi_startproc/.cfi_endproc inside a fragment"
    rows := rows.push row
  return rows

/-- The function's entry: `%rsp`, the return address and the callee-saved registers' values. -/
structure Ctx where
  rsp0 : UInt64
  ret : UInt64
  entry : MachineData

def dwarfName (r : Nat) : String :=
  match CalleeSaved.all.find? (·.dwarf == r) with
  | some c => c.name
  | none => s!"r{r}"

/-- Property 4 at one boundary. -/
def rowProblems (ctx : Ctx) (row : Row) (s : MachineData) : List String :=
  let base := if row.cfaReg == dwarfRsp then some (gpr s .rsp)
    else if row.cfaReg == dwarfRbp then some (gpr s .rbp) else none
  match base with
  | none => [s!"CFA register {row.cfaReg} is neither %rsp nor %rbp"]
  | some b =>
    let cfa := b + toU64 row.cfaOff
    (if cfa != ctx.rsp0 + 8 then [s!"CFA {cfa} is not the entry %rsp + 8 ({ctx.rsp0 + 8})"] else []) ++
    (if load8 s.dmem (cfa - 8) != some ctx.ret then ["the return address is not at CFA - 8"] else []) ++
    (row.saved.filterMap fun (r, _) =>
      if CalleeSaved.all.any (·.dwarf == r) then none else some s!"rule for non-callee-saved {r}") ++
    CalleeSaved.all.filterMap fun r =>
      let v := gpr ctx.entry r.reg64
      match row.saved.lookup r.dwarf with
      | some off => if load8 s.dmem (cfa + toU64 off) == some v then none
        else some s!"%{r.name}'s entry value is not at CFA{off}"
      | none => if gpr s r.reg64 == v then none
        else some s!"%{r.name} (same-value rule) does not hold its entry value"

/-- The directive index (`≤ n`) whose row applies at `pc`: the instruction at `pc`, or `n` at
the end. -/
def indexOf (p : _root_.Program) (addrs : Array Int64) (n : Nat) (pc : Int64) : Option Nat :=
  (List.range (n + 1)).find? fun j => addrs[j]! == pc &&
    (j == n || match p[j]? with | some (.instr _) => true | _ => false)

/-- Property 4 along a run of `f.prog` (possibly followed by more code): every state whose `pc`
is inside the fragment or at its end. Also returns the rows. -/
def cfiProblems (ctx : Ctx) (init : Row) (f : Fragment) (r : Run) : List String :=
  let n := f.prog.length
  match interp init f.cfi n with
  | .error e => [e]
  | .ok rows =>
    let addrs := ((List.range (n + 1)).map r.exe.addrOf).toArray
    let ps := r.states.toList.flatMap fun st =>
      match indexOf f.prog addrs n st.pc with
      | some j => (rowProblems ctx rows[j]! st.data).map (s!"CFI before directive {j}: " ++ ·)
      | none => []
    ps.take 3

/-- Properties 1, 2 and 4 of a run of `f`. -/
def generic (ctx : Ctx) (wins allowed : List Window) (init : Row) (f : Fragment) (r : Run) :
    List String :=
  regProblems f.clobbers r.first r.final.data ++ memProblems wins allowed r.first r.final.data ++
    cfiProblems ctx init f r

def need (b : Bool) (msg : String) : List String := if b then [] else [msg]

def ud2 : _root_.Program := ⸨prog| ud2 ⸩

/-! ## The blocks -/

/-- `enter` from the entry state (`m.s`, `%rsp ≡ 8 mod 16`, return address at `%rsp`). -/
def checkEnter (cfg : FrameConfig) (ctx : Ctx) (m : Mach) (f : Fragment) :
    List String × Option MachineData :=
  match runP f.prog m.s (atIndex f.prog.length) with
  | .error e => ([s!"run failed: {e}"], none)
  | .ok r =>
    let s' := r.final.data
    let save : Window := (ctx.rsp0 - (8 * cfg.saves).toUInt64, 8 * cfg.saves)
    (generic ctx m.wins [save] cie f r ++
      need (cfg.realign || gpr s' .rsp == ctx.rsp0 - cfg.frameBytes.toUInt64) "wrong body %rsp" ++
      need (!cfg.fp || gpr s' .rbp == ctx.rsp0 - 8) "wrong %rbp" ++
      need (cfg.useRedZone || cfg.leaf && cfg.frameSize == 0 || gpr s' .rsp % 16 == 0)
        "body %rsp not 16-byte aligned",
     some s')

/-- The canary store, at the end of the prologue. -/
def checkStore (cfg : FrameConfig) (ctx : Ctx) (row : Row) (m : Mach) (guard : UInt64) :
    List String × Option MachineData :=
  let f : Fragment := { prog := cfg.canaryStore, clobbers := { gprs := [dynScratch], flags := true } }
  match runP f.prog m.s (atIndex f.prog.length) with
  | .error e => ([s!"run failed: {e}"], none)
  | .ok r =>
    let s' := r.final.data
    let slot := gpr m.s .rsp + cfg.canaryOffset.toUInt64
    (generic ctx m.wins [(slot, 8)] row f r ++
      need (load8 s'.dmem slot == some guard) "the slot does not hold the guard" ++
      need (gpr s' .r11 == 0) "the guard is left in %r11" ++
      need (gpr m.s .rsp ≤ slot && slot + 8 ≤ ctx.rsp0 - (8 * cfg.saves).toUInt64)
        "the canary slot is not between the body %rsp and the save area",
     some s')

/-- The canary check, as `check; ud2; fail: ud2`; the run stops at the fall-through or at
`fail`. `slot` is where the store put the canary. -/
def checkCanary (ctx : Ctx) (row : Row) (m : Mach) (f : Fragment) (slot guard : UInt64) :
    List String :=
  let fail := ".Lbi_fail"
  let p := f.prog ++ ud2 ++ [.label fail] ++ ud2
  let n := f.prog.length
  match runP p m.s (fun e pc => pc == e.addrOf n || pc == e.addrOf (n + 2)) with
  | .error e => [s!"run failed: {e}"]
  | .ok r =>
    let s' := r.final.data
    let eq := load8 m.s.dmem slot == some guard
    generic ctx m.wins [] row f r ++
      need (s'.status.zf == eq) s!"ZF is {s'.status.zf} with canary equal {eq}" ++
      need ((r.final.pc == r.exe.addrOf (n + 2)) == !eq) s!"fail label reached iff the canary differs (equal {eq})"

/-- `dynAlloc`/`alloca` (any fragment `f` claiming to be one) from `m.s`. -/
def checkDyn (ctx : Ctx) (row : Row) (m : Mach) (f : Fragment) (size k O : Nat) (dst : Reg64) :
    List String :=
  match runP f.prog m.s (atIndex f.prog.length) with
  | .error e => [s!"run failed: {e}"]
  | .ok r =>
    let s' := r.final.data
    let rsp := gpr m.s .rsp
    let rsp' := gpr s' .rsp
    let want := ((rsp - size.toUInt64) &&& (0 - (2 ^ k : Nat).toUInt64)) - O.toUInt64
    let rows := match interp row f.cfi f.prog.length with
      | .ok rows => rows.all (·.same row)
      | .error _ => false
    generic ctx m.wins [] row f r ++
      need (rsp' == want) s!"%rsp {rsp'}, expected {want}" ++
      need (gpr s' dst == rsp' + O.toUInt64) "%dst is not %rsp + O" ++
      need (gpr s' dst % (2 ^ k : Nat).toUInt64 == 0) "%dst is not aligned" ++
      need ((gpr s' dst).toNat + size ≤ rsp.toNat) "the block is not below the old %rsp" ++
      need (rsp' % 16 == 0) "%rsp is not 16-byte aligned" ++
      need rows "the CFA rule changes"

/-- A generic body fragment that must keep memory outside `allowed`. -/
def checkBody (ctx : Ctx) (row : Row) (m : Mach) (f : Fragment) (allowed : List Window := []) :
    List String × Option MachineData :=
  match runP f.prog m.s (atIndex f.prog.length) with
  | .error e => ([s!"run failed: {e}"], none)
  | .ok r => (generic ctx m.wins allowed row f r, some r.final.data)

/-- An epilogue (ending in `ret`, possibly preceded by the canary check), as `f; fail: ud2`.
`fails`: the run must end at `fail`; otherwise it must return. -/
def checkEpi (ctx : Ctx) (row : Row) (m : Mach) (f : Fragment) (fails : Bool) : List String :=
  let n := f.prog.length
  let p := f.prog ++ [.label ".Lbi_fail"] ++ ud2
  match runP p m.s (fun e pc => pc == ctx.ret.toInt64 || pc == e.addrOf n) with
  | .error e => [s!"run failed: {e}"]
  | .ok r =>
    let s' := r.final.data
    generic ctx m.wins [] row f r ++
      if fails then
        need (r.final.pc == r.exe.addrOf n) "did not reach the failure label" ++
        need (gpr s' .rsp == gpr m.s .rsp) "%rsp moved before the failure call"
      else
        need (r.final.pc == ctx.ret.toInt64) "did not return" ++
        need (gpr s' .rsp == ctx.rsp0 + 8) "%rsp not restored" ++
        CalleeSaved.all.filterMap fun c =>
          if gpr s' c.reg64 == gpr ctx.entry c.reg64 then none else some s!"%{c.name} not restored"

/-! ## Scenarios -/

/-- A function entry: random registers, flags, ZMMs, `%fs` area (with the guard at `0x28`),
`%rsp ≡ 8 mod 16` with the return address there, and the frame's stack filled. -/
def entry (cfg : FrameConfig) : G (Ctx × Mach × UInt64) := do
  let rsp0 : UInt64 := 0x7ff000000000 + 16 * (← below (2 ^ 24)).toUInt64 + 8
  let ret : UInt64 := 0x400000 + (← below (2 ^ 20)).toUInt64
  let fs : UInt64 := 0x10000000 + 64 * (← below (2 ^ 16)).toUInt64
  let lo := rsp0 - (cfg.frameBytes + 2 ^ cfg.maxLog2Align + 512).toUInt64
  let hi := rsp0 + 64
  let mut d : DataMem := ∅
  d ← fill d lo (hi - lo).toNat
  d := store8 d rsp0 ret
  d ← fill d fs 64
  let mut regs : Reg64s := {}
  for r in allGprs do regs := regs.set64 r (← rand).toBitVec
  regs := regs.set64 .rsp rsp0.toBitVec
  let mut zmms : RegZmms := {}
  for r in allMms do zmms := zmms.set512 r (← randZmm)
  let s : MachineData :=
    { regs, zmms, status := ← randFlags, df := false, fsBase := fs, gsBase := ← rand, dmem := d }
  return ({ rsp0, ret, entry := s }, { s, lo, hi }, (load8 d (fs + 0x28)).getD 0)

/-- Randomise what the body may change: the caller-saved registers, the pushed callee-saved
registers and the flags. -/
def bodyRandomise (cfg : FrameConfig) (s : MachineData) : G MachineData := do
  let keep : List Reg64 := .rsp :: (if cfg.fp then [.rbp] else []) ++
    ((CalleeSaved.all.filter (!cfg.pushes.contains ·)).map (·.reg64))
  let mut s := s
  for r in allGprs do
    unless keep.contains r do s := setGpr s r (← rand)
  return { s with status := ← randFlags }

def sizeEdges : List Nat :=
  [0, 1, 7, 8, 15, 16, 17, 100, 1000, 4080, 4095, 4096, 4097, 8191, 8192, 8193, 12287, 12288,
   12289, 16384, 20480, 20481]

def randSize : G Nat := do
  match ← below 3 with
  | 0 => pick sizeEdges
  | 1 => below 512
  | _ => below (5 * 4096 + 2)

/-- Random `dynAlloc` arguments: a size, register or constant, a destination and an alignment. -/
structure DynArgs where
  size : Nat
  reg : Option Reg64
  dst : Reg64
  log2Align : Nat

/-- The registers the body may write: the caller-saved ones and the pushed callee-saved ones. -/
def writable (cfg : FrameConfig) : List Reg64 :=
  allGprs.filter fun r => r != .rsp && r != .rbp &&
    (CalleeSaved.all.all (·.reg64 != r) || cfg.pushes.any (·.reg64 == r))

def randDyn (cfg : FrameConfig) : G DynArgs := do
  let size ← randSize
  let reg ← if (← below 2) == 0 then pure none
    else some <$> pick ((writable cfg).filter (· != .r11))
  let dst ← pick (writable cfg)
  return { size, reg, dst, log2Align := ← below 13 }

def DynArgs.k (a : DynArgs) : Nat := max 4 a.log2Align
def DynArgs.dynSize (a : DynArgs) : DynSize := match a.reg with
  | some r => .reg r
  | none => .imm a.size
/-- The bytes below `%rsp` an allocation may use. -/
def DynArgs.span (a : DynArgs) (O : Nat) : Nat := a.size + 2 ^ a.k + O + 256
/-- Put the size in its register. -/
def DynArgs.prep (a : DynArgs) (s : MachineData) : MachineData :=
  match a.reg with
  | some r => setGpr s r a.size.toUInt64
  | none => s

def frag (e : Except String Fragment) : Fragment :=
  match e with | .ok f => f | .error _ => { prog := ud2 }

/-- One random state of one configuration: every block of the frame. Problems are prefixed with
the block's name. -/
def scenario (c : CheckedFrameConfig) (t : Nat) : G (List String) := do
  let cfg := c.cfg
  let (ctx, m0, guard) ← entry cfg
  let tag (b : String) (ps : List String) := ps.map (s!"{b}: " ++ ·)
  let en := enter c
  let bodyRow := match interp cie en.cfi en.prog.length with
    | .ok rows => rows[rows.size - 1]!
    | .error _ => cie
  let (pe, s1?) := checkEnter cfg ctx m0 en
  let some s1 := s1? | return tag "enter" pe
  let mut out := tag "enter" pe
  let mut m := m0.set s1
  let slot := gpr s1 .rsp + cfg.canaryOffset.toUInt64
  if cfg.stackProtector then
    let (ps, s2?) := checkStore cfg ctx bodyRow m guard
    let some s2 := s2? | return out ++ tag "canaryStore" ps
    out := out ++ tag "canaryStore" ps
    m := m.set s2
  let rspB := gpr m.s .rsp
  m := m.set (← bodyRandomise cfg m.s)
  let O := outgoingArea cfg
  if cfg.dynamic then
    -- mark, then release from a lower %rsp
    let mk := frag (mark c 0)
    let markSlot := gpr m.s .rbp + toU64 (cfg.rbpOffset 0)
    let (ps, s3) := checkBody ctx bodyRow m mk [(markSlot, 8)]
    out := out ++ tag "mark" (ps ++ need (s3.bind (load8 ·.dmem markSlot) == some rspB)
      "the slot does not hold %rsp")
    if let some s3 := s3 then
      let ml := m.set s3
      let low := rspB - 16 * (← below 257).toUInt64
      let (ps, s4) := checkBody ctx bodyRow (ml.set (setGpr ml.s .rsp low)) (frag (release c 0))
      out := out ++ tag "release" (ps ++ need (s4.map (gpr · .rsp) == some rspB) "%rsp not restored")
    -- dynAlloc and alloca, from a %rsp lowered by earlier allocations
    let allocs : List (String × (DynSize → Reg64 → String → Nat → Except String Fragment)) :=
      [("dynAlloc", fun s d l k => dynAlloc c s d l k),
       ("alloca", fun s d l k => do alloca (← { cfg with alloca := true }.checked) s d l k)]
    for (name, alloc) in allocs do
      let a ← randDyn cfg
      let low := rspB - 16 * (← below 65).toUInt64
      let md ← m.extend (low - (a.span O).toUInt64)
      let f := frag (alloc a.dynSize a.dst ".Lbi_d" a.log2Align)
      out := out ++ tag s!"{name} {a.size} {a.reg.isSome} 2^{a.k} O={O}"
        (checkDyn ctx bodyRow (md.set (a.prep (setGpr md.s .rsp low))) f a.size a.k O a.dst)
    -- mark; two allocations; release
    let a ← randDyn cfg
    let b ← randDyn cfg
    let mc ← m.extend (rspB - (a.span O + b.span O).toUInt64)
    let chain := frag (mark c 0) ++ frag (dynAlloc c a.dynSize a.dst ".Lbi_a" a.log2Align) ++
      { prog := ⸨prog| movq $❰.int64 (.ofNat b.size)❱, %❰Reg.low (b.reg.getD .rax) .W64❱ ⸩,
        clobbers := { gprs := [b.reg.getD .rax] } } ++
      frag (dynAlloc c b.dynSize b.dst ".Lbi_b" b.log2Align) ++ frag (release c 0)
    let (ps, s5) := checkBody ctx bodyRow (mc.set (a.prep mc.s)) chain [(markSlot, 8)]
    out := out ++ tag "mark+dynAlloc+dynAlloc+release"
      (ps ++ need (s5.map (gpr · .rsp) == some rspB) "%rsp not restored")
  -- The epilogue runs from a %rsp lowered by dynamic allocations, if any.
  let drop ← below 300
  let low := if cfg.dynamic then rspB - 16 * drop.toUInt64 else rspB
  let me ← m.extend (low - 256)
  let me := me.set (setGpr me.s .rsp low)
  if cfg.stackProtector then
    let ck := canaryCheck c ".Lbi_fail"
    let bad := (← rand) ||| 1
    let corrupt (mm : Mach) : Mach :=
      mm.set { mm.s with dmem := store8 mm.s.dmem slot (guard ^^^ bad) }
    out := out ++ tag "canaryCheck equal" (checkCanary ctx bodyRow me ck slot guard)
    out := out ++ tag "canaryCheck corrupted" (checkCanary ctx bodyRow (corrupt me) ck slot guard)
    let last := t % 2 == 0
    out := out ++ tag s!"protectedEpilogue last={last}"
      (checkEpi ctx bodyRow me (protectedEpilogue c ".Lbi_fail" last) false)
    out := out ++ tag "protectedEpilogue corrupted"
      (checkEpi ctx bodyRow (corrupt me) (protectedEpilogue c ".Lbi_fail" false) true)
  else
    pure ()
  let last := t % 2 == 1
  out := out ++ tag s!"epilogue last={last}" (checkEpi ctx bodyRow me (epilogue c last) false)
  return out

def checked (cfg : FrameConfig) : Option CheckedFrameConfig :=
  match cfg.checked with | .ok c => some c | .error _ => none

/-- The configurations: dynamic and protected, with and without callee-saved registers, leaf and
not, with several outgoing areas, and a protected frame of more than two pages. -/
def configs : List (String × FrameConfig) :=
  [("dyn leaf", { dynamic := true, leaf := true, slots := [{ size := 8 }] }),
   ("dyn saved O=16", { dynamic := true, saved := [.rbx, .r12, .r15], slots := [{ size := 8 }, { size := 16, purpose := .outgoingArgs }] }),
   ("dyn O=64", { dynamic := true, saved := [.r13, .rbx], slots := [{ size := 8 }, { size := 24, purpose := .outgoingArgs },
        { size := 40, purpose := .outgoingArgs }, { size := 4, log2Align := 2 }] }),
   ("dyn all saved O=48", { dynamic := true, saved := [.rbp, .rbx, .r12, .r13, .r14, .r15], slots := [{ size := 16, log2Align := 4 }, { size := 40, purpose := .outgoingArgs }] }),
   ("dyn protected", { dynamic := true, stackProtector := true, saved := [.r14], slots := [{ size := 8 }, { size := 4, log2Align := 2 }, { size := 100, log2Align := 4 },
        { size := 8, purpose := .outgoingArgs }] }),
   ("dyn protected leaf", { dynamic := true, stackProtector := true, leaf := true, slots := [{ size := 8 }] }),
   ("protected leaf", { stackProtector := true, leaf := true }),
   ("protected saved", { stackProtector := true, saved := [.rbx, .r12], slots := [{ size := 32 }] }),
   ("protected fp", { stackProtector := true, framePointer := true, saved := [.rbx, .rbp], slots := [{ size := 16 }] }),
   ("protected big", { stackProtector := true, saved := [.r15], slots := [{ size := 10000 }] }),
   ("protected realigned", { stackProtector := true, saved := [.rbx], slots := [{ size := 64, log2Align := 6 }] })]

/-- A zero-size `dynAlloc` from a 16-byte-aligned `%rsp` with no outgoing area touches no
memory: the state maps nothing below `%rsp`, so the byte probe (`cmpb $0, -1(%rsp)`) that a
nonzero distance makes would fault, and the run would fail (checked: with the `je` removed it
does). Register and constant sizes. -/
def zeroDistance : G (List String) := do
  let cfg : FrameConfig := { dynamic := true, leaf := true, slots := [{ size := 8 }] }
  let some c := checked cfg | return ["zero distance: configuration rejected"]
  let (ctx, m0, _) ← entry cfg
  let en := enter c
  let row := match interp cie en.cfi en.prog.length with
    | .ok rows => rows[rows.size - 1]!
    | .error _ => cie
  let (pe, s1?) := checkEnter cfg ctx m0 en
  let some s1 := s1? | return pe.map ("zero distance: enter: " ++ ·)
  -- `%rsp` is the slot area's base, 16-byte aligned; forget every byte below it.
  let rsp := gpr s1 .rsp
  let mut mem := s1.dmem
  for i in [0:(rsp - m0.lo).toNat] do mem := mem.erase (m0.lo + i.toUInt64).toBitVec
  let m : Mach := { s := setGpr { s1 with dmem := mem } .rdi 0, lo := rsp, hi := m0.hi }
  let mut out : List String := []
  if rsp % 16 != 0 then out := out ++ ["zero distance: %rsp is not 16-byte aligned"]
  for (what, size) in [("constant", DynSize.imm 0), ("register", DynSize.reg .rdi)] do
    let f := frag (dynAlloc c size .rax ".Lbi_z" 4)
    let ps := checkDyn ctx row m f 0 4 0 .rax
    out := out ++ ps.map (s!"zero distance ({what}): " ++ ·)
    -- Without the `je` that skips the probes, the run must fail.
    let noJe := { f with prog := f.prog.filter fun x => !(x matches .instr (.regular _ _ (.jcc .e _) _)) }
    if noJe.prog.length == f.prog.length || (checkDyn ctx row m noJe 0 4 0 .rax).isEmpty then
      out := out ++ [s!"zero distance ({what}): an allocation that probes anyway is not caught"]
  return out

/-! ## Deliberately broken blocks: each must be reported -/

/-- The checks report problems for a broken block on at least one of a few states. -/
def negatives : G (List (String × Bool)) := do
  let dynCfg : FrameConfig := { dynamic := true, saved := [.rbx, .r12], slots := [{ size := 8 }, { size := 8 }, { size := 16, purpose := .outgoingArgs }] }
  let spCfg : FrameConfig := { stackProtector := true, saved := [.rbx, .r12], slots := [{ size := 32 }] }
  let (some cd, some cs) := (checked dynCfg, checked spCfg) | return [("configs", false)]
  let mut res : List (String × Bool) := []
  let mut found : Array Bool := #[]
  for _ in [0:8] do
    let mut hits : Array Bool := #[]
    -- A body state of each configuration.
    for (c, cfg) in [(cd, dynCfg), (cs, spCfg)] do
      let (ctx, m0, guard) ← entry cfg
      let en := enter c
      let bodyRow := match interp cie en.cfi en.prog.length with
        | .ok rows => rows[rows.size - 1]! | .error _ => cie
      let s1 := (checkEnter cfg ctx m0 en).2.getD m0.s
      let m := m0.set (← bodyRandomise cfg s1)
      let mutCfi (g : CfiDirective → CfiDirective) : Fragment :=
        { en with cfi := en.cfi.map fun (k, d) => (k, g d) }
      -- a wrong .cfi_def_cfa_offset
      hits := hits.push !(checkEnter cfg ctx m0 (mutCfi fun
        | .defCfaOffset o => .defCfaOffset (o + 8) | d => d)).1.isEmpty
      -- a wrong .cfi_offset
      hits := hits.push !(checkEnter cfg ctx m0 (mutCfi fun
        | .offset r o => if r == CalleeSaved.dwarf .rbx then .offset r (o - 8) else .offset r o
        | d => d)).1.isEmpty
      -- an undeclared flag write
      hits := hits.push !(checkBody ctx bodyRow (m.set { m.s with status := ⟨false, false, false, false, false, false⟩ })
        { prog := ⸨prog| cmpq %rsp, %rsp ⸩ }).1.isEmpty
      -- an epilogue that does not restore %r12 (the epilogue of a frame without it)
      let short := (checked { cfg with saved := [.rbx], slots := cfg.slots ++ [{ size := 8 }] }).getD c
      hits := hits.push !(checkEpi ctx bodyRow m (epilogue short) false).isEmpty
      if cfg.stackProtector then
        let s2 := (checkStore cfg ctx bodyRow m guard).2.getD m.s
        let slot := gpr s1 .rsp + cfg.canaryOffset.toUInt64
        let mc := m.set { s2 with dmem := store8 s2.dmem slot (guard ^^^ 0x100) }
        -- a canary check without its branch
        hits := hits.push !(checkCanary ctx bodyRow mc
          { prog := canaryCheckProg cfg.canaryAddr, clobbers := { gprs := [.r11], flags := true } }
          slot guard).isEmpty
      else
        let mk := frag (mark c 0)
        let markSlot := gpr m.s .rbp + toU64 (cfg.rbpOffset 0)
        -- a mark with an undeclared %rax write
        hits := hits.push !(checkBody ctx bodyRow m (mk ++ { prog := ⸨prog| movq $1, %rax ⸩ })
          [(markSlot, 8)]).1.isEmpty
        -- a mark that writes 16 bytes
        hits := hits.push !(checkBody ctx bodyRow m
          (mk ++ { prog := ⸨prog| movq %rsp, ❰.int64 (.ofInt (cfg.rbpOffset 0 + 8))❱(%rbp) ⸩ })
          [(markSlot, 8)]).1.isEmpty
        -- a release from another slot
        let rspB := gpr m.s .rsp
        let s3 := (checkBody ctx bodyRow m mk).2.getD m.s
        let ml := m.set (setGpr s3 .rsp (rspB - 64))
        let (_, s4) := checkBody ctx bodyRow ml (frag (release c 1))
        hits := hits.push (s4.map (gpr · .rsp) != some rspB)
        -- allocations: unaligned, writing below %rsp, changing the CFA rule
        let a ← randDyn cfg
        let a := { a with log2Align := 5 + (← below 8), size := 1 + 16 * (← below 100) }
        let O := outgoingArea cfg
        let md ← m.extend (rspB - (a.span O).toUInt64)
        let md := md.set (a.prep md.s)
        let good := frag (dynAlloc c a.dynSize a.dst ".Lbi_d" a.log2Align)
        hits := hits.push !(checkDyn ctx bodyRow md
          { good with prog := dynAllocProg a.dynSize 4 O ".Lbi_d" ++ dynResult O a.dst } a.size a.k O a.dst).isEmpty
        hits := hits.push !(checkDyn ctx bodyRow md
          (good ++ { prog := ⸨prog| movq %r11, 8(%rsp) ⸩ }) a.size a.k O a.dst).isEmpty
        hits := hits.push !(checkDyn ctx bodyRow md
          { good with cfi := [(0, .defCfaRegister dwarfRsp)] } a.size a.k O a.dst).isEmpty
        hits := hits.push !(checkDyn ctx bodyRow md
          { good with cfi := [(2, .defCfaOffset 24), (good.prog.length, .defCfaOffset 16)] }
          a.size a.k O a.dst).isEmpty
    found := if found.isEmpty then hits else (found.zip hits).map fun (x, y) => x || y
  let names := ["dyn: wrong .cfi_def_cfa_offset", "dyn: wrong .cfi_offset", "dyn: undeclared flags",
    "dyn: missing restore", "dyn: undeclared %rax", "dyn: mark writes 16 bytes",
    "dyn: release from the wrong slot", "dyn: unaligned allocation", "dyn: write below %rsp",
    "dyn: CFA register change", "dyn: CFA offset change",
    "sp: wrong .cfi_def_cfa_offset", "sp: wrong .cfi_offset", "sp: undeclared flags",
    "sp: missing restore", "sp: canary check without jne"]
  res := names.zip found.toList
  if names.length != found.size then res := res ++ [("negative test count", false)]
  return res

def statesPerConfig : IO Nat := do
  return ((← IO.getEnv "LXA_BLOCK_STATES").bind String.toNat?).getD 300

def run : StateT (Array String) IO Unit := do
  let n ← statesPerConfig
  let salt := ((← IO.getEnv "LXA_BLOCK_SEED").bind String.toNat?).getD 0
  let mut seed : UInt64 := 0x9e3779b97f4a7c15 ^^^ (salt.toUInt64 * 0x2545f4914f6cdd1d)
  let mut failures : Array String := #[]
  let mut more := 0
  for (name, cfg) in configs do
    let some c := checked cfg | failures := failures.push s!"block invariants: {name}: rejected"
    for t in [0:n] do
      let (ps, seed') := (scenario c t).run seed
      seed := seed'
      for p in ps do
        if failures.size < 40 then failures := failures.push s!"block invariants: {name} #{t}: {p}"
        else more := more + 1
  let (zd, _) := zeroDistance.run seed
  for p in zd do failures := failures.push s!"block invariants: {p}"
  let (neg, _) := negatives.run seed
  for (name, hit) in neg do
    unless hit do failures := failures.push s!"block invariants: negative test not detected: {name}"
  if more > 0 then failures := failures.push s!"block invariants: ... and {more} more"
  modify (· ++ failures)

end BlockInvariantsTests
