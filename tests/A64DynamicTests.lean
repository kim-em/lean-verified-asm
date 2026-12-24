/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Frame.Function
import AArch64Asm.Frame.DynSpec
import AArch64Asm.Call.Varargs
import AArch64Asm.Interface
import A64AgreeParts

/-!
# Unit tests of the AArch64 dynamic-area blocks

`#guard`s, run at build time (`lake build A64DynamicTests`, and so by `lake test`), on
`AArch64Asm.Frame.Dynamic` (milestone 21, step 21.4), whose contracts
`AArch64Asm.Frame.Proof.Dynamic` proves for every size, alignment and outgoing area: these pin
the code down and run it.

* The text of `Frame.dynAlloc` (a register size with a small outgoing area; a constant size,
  page alignment and an outgoing area of 4 KiB or more), `Frame.mark` and `Frame.release` (a
  slot at most 256 bytes below `x29`, and one further), and the builders' refusals.
* The fragments, in a function, pass `AArch64Asm.check` under every code model (every mask an
  encodable logical immediate, every operand form an encodable one).
* Runs in Kraken's executable semantics, with memory mapped only where the code may read: the
  allocation for sizes around every page boundary, alignments 16, 32 and 4096 and both kinds of
  outgoing area ends with `sp` and `dst` as `dynTarget` and `dynBlock` give them, reads exactly
  `dynProbeAddrs`, writes nothing and changes nothing outside its clobbers; when `C − N` or the
  descent would wrap it reaches its `brk` with `sp` unchanged; a mark, an allocation and the
  release leave `sp` where it was; a release of a mark below `sp` reaches its `brk`.
* The dynamic-area parts of a function body (step 21.5a): `Frame.function` accepts the
  builders' fragments (`FnPart.dynAllocOf`, `allocaOf`, `markOf`, `releaseOf`) and refuses a
  part whose code, clobbers, CFI or labels are not the builder's, or that a code part branches
  into; a dynamic frame's epilogue starts `mov sp, x29`; the function passes `AArch64Asm.check`
  under every code model; and a run of the prologue, a body that marks, allocates twice and
  releases once, and the epilogue returns with `sp`, `x29` and `x30` the caller's.
-/

open Kraken.AArch64 VerifiedAsm AArch64Asm AArch64Asm.Frame

namespace A64DynamicTests

/-- A dynamic frame with an 8-byte local and a 16-byte outgoing area. -/
def dyn : FrameConfig :=
  { dynamic := true, slots := [{ size := 8 }, { size := 16, purpose := .outgoingArgs }] }

/-- A dynamic frame with an outgoing area of more than 4 KiB and a local more than 256 bytes
below `x29`. -/
def dynBig : FrameConfig :=
  { dynamic := true,
    slots := [{ size := 8 }, { size := 5000, purpose := .outgoingArgs }, { size := 1000 }] }

def lines (r : Except String Fragment) : List String := match r with
  | .ok f => f.prog.map Kraken.AArch64.Print.directive
  | .error e => ["error: " ++ e]

def refused (r : Except String Fragment) : Bool := r matches .error _

#guard (geometry dyn).outPad == 16 && (geometry dyn).markFromFp 0 == 16
#guard (geometry dynBig).outPad == 5008 && unscaledMin < (geometry dynBig).markFromFp 0

/-! ## The text -/

#guard lines (dynAlloc dyn (.reg .X0) .X1 ".Ld0") ==
  ["subs x16, sp, x0, uxtx #0", "b.cc .Ld0_trap", "and x16, x16, #-16", "subs x16, x16, #16",
   "b.cs .Ld0_ok", ".Ld0_trap:", "brk #1000", ".Ld0_ok:", "sub x17, sp, x16, uxtx #0",
   "ubfm x16, x17, #12, #63", "and x17, x17, #4095", "cbz x16, .Ld0_rest", ".Ld0_loop:",
   "sub sp, sp, #1, lsl #12", "ldr xzr, [sp]", "sub x16, x16, #1", "cbnz x16, .Ld0_loop",
   ".Ld0_rest:", "cbz x17, .Ld0_done", "sub sp, sp, x17, uxtx #0", "ldr xzr, [sp]", ".Ld0_done:",
   "add x1, sp, #16"]

#guard lines (dynAlloc dynBig (.imm 100000) .X2 ".Ld1" 12) ==
  ["movz x17, #34464, lsl #0", "movk x17, #1, lsl #16", "subs x16, sp, x17, uxtx #0",
   "b.cc .Ld1_trap", "and x16, x16, #-4096", "movz x17, #5008, lsl #0",
   "subs x16, x16, x17, uxtx #0", "b.cs .Ld1_ok", ".Ld1_trap:", "brk #1000", ".Ld1_ok:",
   "sub x17, sp, x16, uxtx #0", "ubfm x16, x17, #12, #63", "and x17, x17, #4095",
   "cbz x16, .Ld1_rest", ".Ld1_loop:", "sub sp, sp, #1, lsl #12", "ldr xzr, [sp]",
   "sub x16, x16, #1", "cbnz x16, .Ld1_loop", ".Ld1_rest:", "cbz x17, .Ld1_done",
   "sub sp, sp, x17, uxtx #0", "ldr xzr, [sp]", ".Ld1_done:", "movz x2, #5008, lsl #0",
   "add x2, sp, x2, uxtx #0"]

#guard lines (mark dyn 0) == ["add x16, sp, #0", "stur x16, [x29, #-16]"]
#guard lines (release dyn 0 ".Lr0") ==
  ["ldur x16, [x29, #-16]", "subs xzr, sp, x16, uxtx #0", "b.ls .Lr0_ok", "brk #1000",
   ".Lr0_ok:", "add sp, x16, #0"]
#guard lines (mark dynBig 0) == "add x16, sp, #0" ::
  s!"movz x17, #{(geometry dynBig).markFromFp 0}, lsl #0" ::
  ["sub x17, x29, x17, uxtx #0", "str x16, [x17]"]
#guard lines (release dynBig 0 ".Lr1") ==
  [s!"movz x17, #{(geometry dynBig).markFromFp 0}, lsl #0", "sub x17, x29, x17, uxtx #0",
   "ldr x16, [x17]", "subs xzr, sp, x16, uxtx #0", "b.ls .Lr1_ok", "brk #1000", ".Lr1_ok:",
   "add sp, x16, #0"]

/-! ## The refusals -/

-- Not a dynamic frame; a scratch or platform register as the destination; a register the frame
-- row keeps (`x29`, a callee-saved register the frame does not save); a scratch size register;
-- a constant of 2^31 or more; an alignment above a page; `alloca` without `FrameConfig.alloca`.
#guard refused (dynAlloc { slots := [{ size := 8 }] } (.reg .X0) .X1 ".L")
#guard [XReg.X16, .X17, .X18, .X29, .X19].all fun d => refused (dynAlloc dyn (.reg .X0) d ".L")
#guard refused (dynAlloc dyn (.reg .X16) .X1 ".L") && refused (dynAlloc dyn (.reg .X17) .X1 ".L")
#guard refused (dynAlloc dyn (.imm (2 ^ 31)) .X1 ".L")
#guard !refused (dynAlloc dyn (.imm (2 ^ 31 - 1)) .X1 ".L")
#guard refused (dynAlloc dyn (.reg .X0) .X1 ".L" 13) &&
  !refused (dynAlloc dyn (.reg .X0) .X1 ".L" 12)
#guard refused (alloca dyn (.reg .X0) .X1 ".L")
#guard !refused (alloca { dyn with alloca := true } (.reg .X0) .X1 ".L")
-- The destination may be the size register.
#guard !refused (dynAlloc dyn (.reg .X0) .X0 ".L")
-- Mark slots: in range, 8 bytes or more, 8-byte aligned, not outgoing arguments, no `alloca`.
#guard refused (mark dyn 2) && refused (mark dyn 1) && refused (release dyn 1 ".L")
#guard refused (mark { dynamic := true, slots := [{ size := 4 }] } 0)
#guard refused (mark { dynamic := true, slots := [{ size := 8, log2Align := 2 }] } 0)
#guard refused (mark { dyn with alloca := true } 0)
#guard refused (mark { slots := [{ size := 8 }] } 0)

/-! ## `AArch64Asm.check` under every code model -/

def fSym : Symbol :=
  { name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Lf_end")) }

def cms : List CodeModel := [.nonPic, .pie, .pic]

/-- The fragments in a function `f`, ending in `ret`. -/
def program (fs : List (Except String Fragment)) : Except String AArch64Asm.Program := do
  let fs ← fs.mapM id
  let items := [Item.kraken (A := aarch64) (.label "f")] ++ fs.flatMap (·.items) ++
    [Item.kraken (A := aarch64) (Emit.ins (.RET (.low (.reg .X30) .W64))), Item.label ".Lf_end"]
  return { sections := [{ name := .text, items }], symbols := [fSym] }

def checks (p : Except String AArch64Asm.Program) : Bool :=
  match p with
  | .error _ => false
  | .ok p => cms.all fun cm => (AArch64Asm.check { codeModel := cm } p) matches .ok _

/-- Every alignment, both size forms, both kinds of outgoing area, marks and releases near and
far from `x29`. -/
def samples : List (Except String Fragment) :=
  ((List.range 13).zipIdx.flatMap fun (la, i) =>
    [dynAlloc dyn (.reg .X0) .X1 s!".La{i}" la, dynAlloc dynBig (.imm 70000) .X3 s!".Lb{i}" la]) ++
  [mark dyn 0, release dyn 0 ".Lr0", mark dynBig 0, release dynBig 0 ".Lr1",
   dynAlloc dyn (.imm 0) .X0 ".Lz"]

#guard checks (program samples)

/-! ## Runs in Kraken's executable semantics -/

/- The runs execute no pointer-authentication instruction, and their code refers to no symbol. -/
attribute [local instance] PACFunction.unimplemented SymbolResolver.empty

/-- A byte span `[lo, hi)` a step asked read or write access to. -/
abbrev Span := Nat × Nat

/-- `Effects.run`, also collecting the spans of every access check on the way. -/
def runEffects (h : UInt64) : Effects → Except String (MachineState × List Span × List Span)
  | .require_read_access p ok => do
    let (s, rs, ws) ← runEffects h (ok ())
    return (s, (p.lower.val, p.upper.val) :: rs, ws)
  | .require_write_access p ok => do
    let (s, rs, ws) ← runEffects h (ok ())
    return (s, rs, (p.lower.val, p.upper.val) :: ws)
  | .require_exec_access _ ok => runEffects h (ok ())
  | @Kraken.Effects.undefined _ _ t cont => runEffects h (cont (t.from_hash h))
  | e => (e.run h).map (·, [], [])

/-- Run `p` from `s` until directive `stop` (the end, or a `brk`), checking that `sp` is
16-byte aligned before every step: the state there, and the spans read and written (in order). -/
def runTo (p : Code) (s : MachineData) (stop : Nat) (fuel : Nat := 100000) :
    Except String (MachineData × List Span × List Span) := do
  let e := Program.fakeLayout p
  let stopAt := e.addrOf stop
  let mut st : MachineState := { data := s, pc := e.startAddr }
  let mut rs : List Span := []
  let mut ws : List Span := []
  for _ in [0:fuel] do
    if st.pc == stopAt then return (st.data, rs.reverse, ws.reverse)
    unless st.data.regs.SP.toNat % 16 == 0 do throw "sp is not 16-byte aligned"
    let (st', r, w) ← runEffects (hash st.data.regs) (e.step st .done)
    st := st'
    rs := r.reverse ++ rs
    ws := w.reverse ++ ws
  throw "out of fuel"

def xregs : List XReg := [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12,
  .X13, .X14, .X15, .X16, .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28,
  .X29, .X30]

/-- The frame pointer of the runs, and the mark slots below it. -/
def fpAt : UInt64 := 0x7000000

/-- The initial state: every register a distinct junk value, `sp = C`, `x0 = N`, `x29` at
`fpAt`; NZCV `1010`; memory mapped on `[lo, C)` (the block and the probes may read there, and
nowhere else) and on the 1 KiB below `x29` (the mark slots). -/
def init (C N lo : Nat) : MachineData :=
  let regs : Reg64s := xregs.zipIdx.foldl (init := { SP := C.toUInt64 })
    fun r (x, i) => r.setXReg x (BitVec.ofNat 64 (0xdead0000 + i))
  let regs := (regs.setXReg .X0 (.ofNat 64 N)).setXReg .X29 fpAt.toBitVec
  let fill (m : DataMem) (a n : Nat) : DataMem := (List.range n).foldl (init := m) fun m i =>
    m.insert (BitVec.ofNat 64 (a + i)) (UInt8.ofNat i)
  { regs, status := ⟨true, false, true, false⟩,
    dmem := fill (fill ∅ lo (C - lo)) (fpAt.toNat - 1024) 1024 }

/-- `alignDown (C − N) 2^k`, and less the outgoing area. -/
def block (C N k : Nat) : Nat := (C - N) / 2 ^ k * 2 ^ k
def target (C N k O : Nat) : Nat := block C N k - O

/-- The spans of 8-byte probes at `as`. -/
def probeSpans (as : List Nat) : List Span := as.map fun a => (a, a + 8)

/-- The allocation of `N` (in `x0`, or a constant) at alignment `2^k` in `cfg`, from `sp = C`:
it ends with `sp = T`, `x1 = D`, having read exactly the probes, written nothing, and changed
nothing outside its clobbers. -/
def allocRuns (cfg : FrameConfig) (C N k : Nat) (imm : Bool) (dst : XReg := .X1) : Bool :=
  let O := (geometry cfg).outPad
  let size : DynSize := if imm then .imm N else .reg .X0
  match dynAlloc cfg size dst ".Ld" k with
  | .error _ => false
  | .ok f =>
    let kk := max 4 k
    let T := target C N kk O
    let s := init C N T
    match runTo f.prog s f.prog.length with
    | .error _ => false
    | .ok (s', rs, ws) =>
      s'.regs.SP.toNat == T && (s'.regs.getXReg dst).toNat == block C N kk &&
      rs == probeSpans (dynProbeAddrs C (C - T)) && ws.isEmpty && s'.dmem == s.dmem &&
      A64AgreeParts.agrees f.clobbers s s'

def C0 : Nat := 0x1000000

-- Sizes around every page boundary of the first three pages, at alignments 16, 32 and 4096,
-- both size forms, with the small outgoing area.
#guard [0, 1, 15, 16, 17, 4064, 4079, 4080, 4081, 4095, 4096, 4097, 8176, 8192, 8193, 12289].all
  fun N => [4, 5, 12].all fun k => [false, true].all fun imm => allocRuns dyn C0 N k imm
-- An `sp` that is not page-aligned, and the outgoing area of more than 4 KiB.
#guard [0, 1, 100, 4096, 9000].all fun N => [0, 12].all fun k =>
  allocRuns dyn (C0 + 0x7f0) N k false && allocRuns dynBig (C0 + 0x7f0) N k true
-- The destination is the size register (`x0`): the size is consumed before the result is
-- written, also by the large outgoing area's `movz x0, #O; add x0, sp, x0, uxtx`.
#guard [0, 1, 100, 4096, 9000].all fun N => [0, 12].all fun k =>
  allocRuns dyn C0 N k false .X0 && allocRuns dynBig C0 N k false .X0 &&
  allocRuns dynBig (C0 + 0x7f0) N k false .X0
-- A zero distance: nothing allocated, nothing probed (`sp` already at the target).
#guard match dynAlloc { dynamic := true } (.reg .X0) .X1 ".Ld" with
  | .ok f => match runTo f.prog (init C0 0 C0) f.prog.length with
    | .ok (s', rs, ws) => s'.regs.SP.toNat == C0 && rs.isEmpty && ws.isEmpty
    | .error _ => false
  | .error _ => false

/-- The allocation reaches its `brk` (at `dynTrapIdx`) with `sp` and memory unchanged, having
read and written nothing. -/
def allocTraps (cfg : FrameConfig) (C N : Nat) (imm : Bool) : Bool :=
  let O := (geometry cfg).outPad
  let size : DynSize := if imm then .imm N else .reg .X0
  match dynAlloc cfg size .X1 ".Ld" with
  | .error _ => false
  | .ok f =>
    let s := init C N C
    f.prog[dynTrapIdx size O]? == some trapInstr &&
    match runTo f.prog s (dynTrapIdx size O) with
    | .error _ => false
    | .ok (s', rs, ws) => s'.regs.SP == s.regs.SP && rs.isEmpty && ws.isEmpty && s'.dmem == s.dmem

-- `C − N` would wrap; `D − O` would.
#guard allocTraps dyn 0x1000 0x1010 false && allocTraps dyn 0x1000 0x1010 true
#guard allocTraps dyn 0x1000 (2 ^ 40) false
#guard allocTraps dyn 0x1000 0x1000 false && allocTraps dyn 0x1000 0xff8 true
#guard allocTraps dynBig 0x1000 0 false
-- At the boundary, no trap: `N = C − O`.
#guard allocRuns dyn 0x1000 0xff0 4 false

/-- A mark of slot `i`, an allocation of `N`, and the release of the mark: `sp` back at `C`, the
slot holding `C`, `x1` the block. -/
def markAllocRelease (cfg : FrameConfig) (i C N : Nat) : Bool :=
  match mark cfg i, dynAlloc cfg (.reg .X0) .X1 ".Ld", release cfg i ".Lr" with
  | .ok m, .ok a, .ok r =>
    let p := m.prog ++ a.prog ++ r.prog
    let O := (geometry cfg).outPad
    let T := target C N 4 O
    let A := fpAt.toNat - (geometry cfg).markFromFp i
    match runTo p (init C N T) p.length with
    | .ok (s', _, ws) =>
      s'.regs.SP.toNat == C && (s'.regs.getXReg .X1).toNat == block C N 4 &&
      ws == [(A, A + 8)] && Mem.loadBytes s'.dmem (.ofNat 64 A) 8 ==
        some (Int.toBytes 8 (Int.ofNat C))
    | .error _ => false
  | _, _, _ => false

#guard [0, 1, 5000, 70000].all fun N =>
  markAllocRelease dyn 0 C0 N && markAllocRelease dynBig 0 C0 N

/-- A release of slot `i` holding `v` from `sp = C`. -/
def releaseFrom (cfg : FrameConfig) (i C v : Nat) (stop : Nat → Nat) :
    Except String (MachineData × List Span × List Span) :=
  match release cfg i ".Lr" with
  | .ok r =>
    let A := fpAt.toNat - (geometry cfg).markFromFp i
    let s := init C 0 C
    let m := (Int.toBytes 8 (Int.ofNat v)).zipIdx.foldl (init := s.dmem) fun m (b, j) =>
      m.insert (BitVec.ofNat 64 (A + j)) b
    let s := { s with dmem := m }
    runTo r.prog s (stop r.prog.length)
  | .error e => throw e

-- A mark at or above `sp` moves `sp` up to it (or leaves it); one below `sp` reaches the `brk`
-- with `sp` unchanged: a release never moves `sp` down.
#guard [dyn, dynBig].all fun cfg => [C0, C0 + 16, C0 + 0x10000].all fun v =>
  match releaseFrom cfg 0 C0 v id with
  | .ok (s', _, ws) => s'.regs.SP.toNat == v && ws.isEmpty
  | .error _ => false
-- Every value below `sp` traps, aligned or not.
#guard [dyn, dynBig].all fun cfg =>
  [C0 - 16, C0 - 1, C0 - 0x10000, C0 - 0x10008 + 1, 0, 1].all fun v =>
  let idx := relTrapIdx ((geometry cfg).markFromFp 0)
  (match release cfg 0 ".Lr" with
    | .ok r => r.prog[idx]? == some trapInstr
    | .error _ => false) &&
  match releaseFrom cfg 0 C0 v fun _ => idx with
  | .ok (s', _, ws) => s'.regs.SP.toNat == C0 && ws.isEmpty
  | .error _ => false

/-! ## The dynamic-area parts in a function body (step 21.5a) -/

/-- `FnPart.code` of one instruction. -/
def ins {w} (op : Operation w) : FnPart := .code { prog := [Emit.ins op] }

/-- A body: mark slot 0, allocate `x0` bytes into `x1`, store `x0` at the block, release the
mark, then an allocation that is never released (the epilogue frees it). -/
def body (cfg : FrameConfig) : Except String (List FnPart) := do
  return [← FnPart.markOf cfg 0, ← FnPart.dynAllocOf cfg (.reg .X0) .X1 ".La",
    ins (.STR (.low (.reg .X0) .W64)
      { base := .low (.reg .X1) .W64, off := .imm { imm := .int64 0, index := none } }),
    ← FnPart.releaseOf cfg 0 ".Lr",
    ← FnPart.dynAllocOf cfg (.imm 5000) .X2 ".Lb"]

def accepted (cfg : FrameConfig) (parts : Except String (List FnPart)) : Bool :=
  match parts with
  | .ok ps => ((Frame.function cfg "f" ps) matches .ok _)
  | .error _ => false

def refusedFn (cfg : FrameConfig) (parts : Except String (List FnPart)) : Bool :=
  match parts with
  | .ok ps => ((Frame.function cfg "f" ps) matches .error _)
  | .error _ => false

#guard accepted dyn (body dyn) && accepted dynBig (body dynBig)
#guard accepted { dyn with alloca := true } do
  return [← FnPart.allocaOf { dyn with alloca := true } (.reg .X0) .X1 ".La"]
-- A dynamic part in a frame without a dynamic area; the fragment of another frame (a different
-- outgoing area), or of another label prefix; an `alloca` part without `FrameConfig.alloca`.
#guard refusedFn { slots := dyn.slots.filter (·.purpose != .outgoingArgs) } (body dyn)
#guard refusedFn dyn (body dynBig)
#guard refusedFn dyn do
  let a ← dynAlloc dyn (.reg .X0) .X1 ".La"
  return [.dynAlloc (.reg .X0) .X1 ".Lother" 4 a]
#guard refusedFn dyn do
  let a ← dynAlloc { dyn with alloca := true } (.reg .X0) .X1 ".La"
  return [.alloca (.reg .X0) .X1 ".La" 4 a]
-- Other clobbers; a CFI directive; a mark of another slot.
#guard refusedFn dyn do
  let a ← dynAlloc dyn (.reg .X0) .X1 ".La"
  return [.dynAlloc (.reg .X0) .X1 ".La" 4 { a with clobbers := { a.clobbers with xregs := [] } }]
#guard refusedFn dyn do
  let m ← mark dyn 0
  return [.mark 0 { m with cfi := [(0, .rememberState)], cfi_le := by simp }]
#guard refusedFn { dyn with slots := dyn.slots ++ [{ size := 8 }] } do
  let m ← mark { dyn with slots := dyn.slots ++ [{ size := 8 }] } 2
  return [.mark 0 m]
-- A TLS-descriptor call marker on a code part's trailing label (review round 1 of the port):
-- `as` would attach it to the next part's first instruction, the mark's `add x16, sp, #0`.
#guard refusedFn { dynamic := true, slots := [{ size := 8 }] } do
  return [.code { prog := [.label ".Ltail"], tlsdescCalls := [(0, "t")] },
    ← FnPart.markOf { dynamic := true, slots := [{ size := 8 }] } 0]
#guard accepted { dynamic := true, slots := [{ size := 8 }] } do
  return [.code { prog := [.label ".Ltail"] },
    ← FnPart.markOf { dynamic := true, slots := [{ size := 8 }] } 0]
-- Label prefixes: not a `.L` label; the prologue's and the stack protector's reserved ones.
#guard ["La", ".Lprobe_x", ".Lssp_ok_x"].all fun l => refusedFn dyn do
  return [← FnPart.dynAllocOf dyn (.reg .X0) .X1 l]
#guard refusedFn dyn do return [← FnPart.releaseOf dyn 0 "r"]
-- A label defined twice by dynamic parts, or also by a code part; a code part's branch into a
-- dynamic part.
#guard refusedFn dyn do
  let a ← FnPart.dynAllocOf dyn (.reg .X0) .X1 ".La"
  return [a, a]
#guard refusedFn dyn do
  return [← FnPart.dynAllocOf dyn (.reg .X0) .X1 ".La", .code { prog := [.label ".La_ok"] }]
#guard refusedFn dyn do
  return [← FnPart.dynAllocOf dyn (.reg .X0) .X1 ".La", ins (.B (.label ".La_ok"))]
-- Nor a direct call into one, past its checks (review round 1): `bl .La_ok`, and `bl` to the
-- part's other labels.
#guard [".La_ok", ".La_trap", ".La_loop", ".La_done"].all fun l => refusedFn dyn do
  return [← FnPart.dynAllocOf dyn (.reg .X0) .X1 ".La", ins (.BL (.label l))]
#guard refusedFn dyn do
  return [← FnPart.releaseOf dyn 0 ".Lr", ins (.BL (.label ".Lr_ok"))]
-- A call to a label no part defines is still a call out of the function.
#guard accepted dyn do
  return [← FnPart.dynAllocOf dyn (.reg .X0) .X1 ".La", ins (.BL (.label "ext"))]
-- Many dynamic parts: their labels are counted once per body (review round 1), so a body of
-- 1000 allocations, each with its own five labels, is checked in one pass over them.
#guard accepted dyn do
  (List.range 1000).mapM fun k => FnPart.dynAllocOf dyn (.reg .X0) .X1 s!".La{k}"
#guard refusedFn dyn do
  let ps ← (List.range 1000).mapM fun k => FnPart.dynAllocOf dyn (.reg .X0) .X1 s!".La{k}"
  return ps ++ [← FnPart.dynAllocOf dyn (.reg .X0) .X1 ".La999"]
-- A code part still may not write `sp`.
#guard refusedFn dyn do
  return [ins (.ADD_e (.low .SP .W64) (.low (.reg .X29) .W64)
    (.imm { imm := .int64 0, shift := .S0 }))]

-- The epilogue of a dynamic frame leaves from `x29` (whatever `sp` the body left), then pops the
-- record.
#guard match FrameConfig.checked dyn with
  | .ok c => ((epilogue c).prog.take 1).map Kraken.AArch64.Print.directive == ["add sp, x29, #0"]
  | .error _ => false

/-- The function `f` with the body of `cfg`, as a program. -/
def fnProgram (cfg : FrameConfig) : Except String AArch64Asm.Program := do
  let items ← Frame.function cfg "f" (← body cfg)
  return { sections := [{ name := .text, items := items ++ [Item.label ".Lf_end"] }],
           symbols := [fSym] }

#guard [dyn, dynBig].all fun cfg => checks (fnProgram cfg)

/-- The code of `f` with the body `ps` (prologue, body, final epilogue), the early epilogues
at their `earlyReturn`s. -/
def fnCodeOf (cfg : FrameConfig) (ps : List FnPart) : Code :=
  let g := geometry cfg
  let early := g.exitFrag (okLabel "f" 0) (last := false)
  let frag : FnPart → Fragment
    | .code f | .dispatch f _ | .dynAlloc _ _ _ _ f | .alloca _ _ _ _ f | .mark _ f
    | .release _ _ f => f
    | .earlyReturn => early
  (g.enter (probeLabel "f")).prog ++ (ps.flatMap fun q => (frag q).prog) ++
    (g.exitFrag (okLabel "f" 0)).prog

/-- A run of `f`'s code (the prologue, the body and the epilogue, up to its `ret`) from
`sp = C` and `x0 = N`: it reaches the `ret` with `sp = C`, and `x29` and `x30` the caller's. -/
def fnRuns (cfg : FrameConfig) (C N : Nat) : Bool :=
  match body cfg with
  | .error _ => false
  | .ok ps =>
    let g := geometry cfg
    let p := fnCodeOf cfg ps
    let s := init C N (C - N - 5000 - 2 * g.outPad - g.N - 64)
    p.getLast? == some (Emit.ins (.RET (.low (.reg .X30) .W64))) &&
    match runTo p s (p.length - 1) with
    | .ok (s', _, _) =>
      s'.regs.SP.toNat == C && s'.regs.getXReg .X29 == s.regs.getXReg .X29 &&
      s'.regs.getXReg .X30 == s.regs.getXReg .X30
    | .error _ => false

#guard [0, 1, 4096, 9000].all fun N => fnRuns dyn C0 N && fnRuns dynBig C0 N

/-! ## Review round 1: the ghost's release, and the static frame from a dynamic body -/

-- Two marks of the same `sp` (slots 0 and 1 at 4096), then a release to the older one (slot 0,
-- position 1): the younger mark is retired by its position, though it saved the same address,
-- and so is the released one (review round 2); both cells go back to the locals. A release to
-- the younger one retires it alone.
def twoMarks : DynGhost := (({} : DynGhost).mark 0 4096).mark 1 4096
#guard twoMarks.marks == [(1, 4096), (0, 4096)]
#guard (twoMarks.release 1 4096).marks == [] && twoMarks.freed 1 == twoMarks.marks
#guard (twoMarks.release 0 4096).marks == [(0, 4096)] && twoMarks.freed 0 == [(1, 4096)]

/-- A variadic dynamic frame with a 32-byte local, and a 16-byte outgoing area. -/
def dynVa : FrameConfig :=
  { dynamic := true, start := some ⟨1, 0⟩,
    slots := [{ size := 32 }, { size := 16, purpose := .outgoingArgs }] }

-- A dynamic frame's local slots are addressed from `x29`, its outgoing slots from `sp`; a static
-- frame's all from `sp`.
#guard (geometry dynVa).slotAddr 0 ==
  ⟨.reg .X29, -(((geometry dynVa).A_b - (geometry dynVa).slotOff 0 : Nat) : Int)⟩
#guard (geometry dynVa).slotAddr 1 == ⟨.SP, 0⟩
#guard (geometry { dynVa with dynamic := false }).slotAddr 0 ==
  ⟨.SP, ((geometry { dynVa with dynamic := false }).slotOff 0 : Int)⟩

/-- The reviewer's case: from entry `sp = E`, the prologue, then an allocation of 32 bytes
(`x0`), then `va_start` into slot 0 (`Geometry.slotAddr 0`): the `va_list`'s stores all land in
slot 0, at `E − N + slotOff 0`, and not in the block below. -/
def vaAfterAlloc (E : Nat) : Bool :=
  let g := geometry dynVa
  match FrameConfig.checked dynVa, dynAlloc dynVa (.reg .X0) .X1 ".Ld",
      g.vaOps (g.slotAddr 0) ⟨.X9, .X10⟩ with
  | .ok _, .ok a, .ok v =>
    let pro := (g.enter (probeLabel "f")).prog
    let s := init E 32 (E - g.N - 32 - 2 * g.outPad - 64)
    match runTo pro s pro.length with
    | .ok (s1, _, _) =>
      let p := a.prog ++ vaStart v
      match runTo p s1 p.length with
      | .ok (s2, _, ws) =>
        let lo := E - g.N + g.slotOff 0
        s2.regs.SP.toNat < E - g.N && !ws.isEmpty &&
          ws.all fun (a, b) => lo ≤ a && b ≤ lo + 32
      | .error _ => false
    | .error _ => false
  | _, _, _ => false

#guard vaAfterAlloc 4096 && vaAfterAlloc C0 && vaAfterAlloc (C0 + 0x7f0)

/-! ## Review round 2: the probe before the dynamic body -/

/-- A dynamic frame whose static body area (one 8-byte local) is under 1 KiB. -/
def dynSmall : FrameConfig := { dynamic := true, slots := [{ size := 8 }] }

-- Its prologue probes the body bottom whatever its size (`prologue_dyn_probe`).
#guard dynSmall.prologue == [.pushRecord 16, .setFp, .down 16, .probe]

/-- The reviewer's case: from entry `sp = E`, the prologue, then an allocation of 4096 bytes:
the allocation's first probe is at most 4096 bytes below the lowest byte the prologue touched.
A smoke test of the generated code: the bound follows from `enter_touches` (a dynamic
prologue's lowest touch is at most its final `sp`), `dynAlloc_touches` (with
`dynCheck_touchFree` for the checks before the descent) and `Stride.chain`. -/
def probeGap (E : Nat) : Bool :=
  let g := geometry dynSmall
  match FrameConfig.checked dynSmall, dynAlloc dynSmall (.imm 4096) .X1 ".La" with
  | .ok _, .ok a =>
    let pro := (g.enter (probeLabel "f")).prog
    let s := init E 4096 (E - g.N - 4096 - 2 * g.outPad - 64)
    match runTo pro s pro.length with
    | .ok (s1, rs, ws) =>
      let low := ((rs ++ ws).map (·.1)).foldl min E
      match runTo a.prog s1 a.prog.length with
      | .ok (_, (p, _) :: _, _) => low ≤ E - g.N && low ≤ p + 4096
      | _ => false
    | .error _ => false
  | _, _ => false

#guard probeGap 65536 && probeGap C0

/-! ## Review round 2: repeated scopes -/

/-- The reviewer's sequence, `mark 0; dynAlloc 16; release 0` twice with fresh labels, in
`dynSmall` (`FrameInvD.twoScopes`). -/
def scopes (cfg : FrameConfig) : Except String (List FnPart) := do
  return [← FnPart.markOf cfg 0, ← FnPart.dynAllocOf cfg (.imm 16) .X1 ".La1",
    ← FnPart.releaseOf cfg 0 ".Lr1", ← FnPart.markOf cfg 0,
    ← FnPart.dynAllocOf cfg (.imm 16) .X1 ".La2", ← FnPart.releaseOf cfg 0 ".Lr2"]

#guard accepted dynSmall (scopes dynSmall)

/-- The two scopes' code from `sp = C`: `sp` back at `C` after each, the slot written once per
mark (at `x29 − markFromFp 0`), holding `C`. -/
def scopesRun (C : Nat) : Bool :=
  match mark dynSmall 0, dynAlloc dynSmall (.imm 16) .X1 ".La1",
      release dynSmall 0 ".Lr1", dynAlloc dynSmall (.imm 16) .X1 ".La2",
      release dynSmall 0 ".Lr2" with
  | .ok m, .ok a1, .ok r1, .ok a2, .ok r2 =>
    let one := m.prog ++ a1.prog ++ r1.prog
    let p := one ++ (m.prog ++ a2.prog ++ r2.prog)
    let A := fpAt.toNat - (geometry dynSmall).markFromFp 0
    let s := init C 16 (C - 16 - (geometry dynSmall).outPad - 64)
    (match runTo p s one.length with
      | .ok (s1, _, _) => s1.regs.SP.toNat == C
      | .error _ => false) &&
    match runTo p s p.length with
    | .ok (s', _, ws) =>
      s'.regs.SP.toNat == C && ws == [(A, A + 8), (A, A + 8)] &&
        Mem.loadBytes s'.dmem (.ofNat 64 A) 8 == some (Int.toBytes 8 (Int.ofNat C))
    | .error _ => false
  | _, _, _, _, _ => false

#guard scopesRun C0 && scopesRun (C0 + 0x7f0) && scopesRun 65536

/-! ## Review round 2: outgoing slots by purpose -/

/-- A zero-sized outgoing-argument slot, at `slotOff = out = 0`, then an 8-byte local. -/
def dynEmptyOut : FrameConfig :=
  { dynamic := true, slots := [{ size := 0, purpose := .outgoingArgs }, { size := 8 }] }

#guard (geometry dynEmptyOut).out == 0 && (geometry dynEmptyOut).slotOff 0 == 0
-- Slot 0 is an outgoing slot, so `sp`-relative though `out ≤ slotOff 0`; slot 1 a local one.
#guard (geometry dynEmptyOut).slotAddr 0 == ⟨.SP, 0⟩
#guard ((geometry dynEmptyOut).slotAddr 1).base == .reg .X29

/-- The reviewer's case: from entry `sp = E`, the prologue and an allocation of 32 bytes; slot
0's address is then the current `sp`, slot 1's its place in the body area, `E − N + slotOff 1`. -/
def emptyOutAfterAlloc (E : Nat) : Bool :=
  let g := geometry dynEmptyOut
  match FrameConfig.checked dynEmptyOut, dynAlloc dynEmptyOut (.reg .X0) .X1 ".Ld" with
  | .ok _, .ok a =>
    let pro := (g.enter (probeLabel "f")).prog
    match runTo (pro ++ a.prog) (init E 32 (E - g.N - 32 - 64)) (pro ++ a.prog).length with
    | .ok (s, _, _) =>
      s.regs.SP.toNat < E - g.N &&
        (g.slotAddr 0).value (regsOf s) == some (s.regs.SP.toNat : Int) &&
        (g.slotAddr 1).value (regsOf s) == some ((E - g.N + g.slotOff 1 : Nat) : Int)
    | .error _ => false
  | _, _ => false

#guard emptyOutAfterAlloc 4096 && emptyOutAfterAlloc C0

/-! ## Review round 3: allocations of no distance, and one context per body -/

/-- Two 8-byte locals and no outgoing area: an allocation of 0 bytes from an aligned `sp` moves
it by nothing (`outPad = 0`). -/
def dynTwo : FrameConfig := { dynamic := true, slots := [{ size := 8 }, { size := 8 }] }

#guard (geometry dynTwo).outPad == 0

-- The ghost: an allocation that moves `sp` by nothing adds no block, so a release to the mark of
-- that `sp` restores the ghost (`DynGhost.release_scope`); one that moves it adds the block.
#guard ((({} : DynGhost).mark 0 4064).allocFrom 4064 ⟨4064, fun _ => True⟩).blocks.isEmpty
#guard ((({} : DynGhost).mark 0 4064).allocFrom 4064 ⟨4048, fun _ => True⟩).blocks.length == 1
#guard (((({} : DynGhost).mark 0 4064).allocFrom 4064 ⟨4064, fun _ => True⟩).release 0
  4064).blocks.isEmpty

/-- The reviewer's sequence, `mark 0; dynAlloc 0; release 0` twice with fresh labels
(`FrameInvD.twoScopes_zero`). -/
def zeroScopes (cfg : FrameConfig) : Except String (List FnPart) := do
  return [← FnPart.markOf cfg 0, ← FnPart.dynAllocOf cfg (.imm 0) .X1 ".La1",
    ← FnPart.releaseOf cfg 0 ".Lr1", ← FnPart.markOf cfg 0,
    ← FnPart.dynAllocOf cfg (.imm 0) .X1 ".La2", ← FnPart.releaseOf cfg 0 ".Lr2"]

#guard accepted dynTwo (zeroScopes dynTwo)

/-- From entry `sp = E`: the prologue, then the two scopes of no bytes. `sp` is `B = E − N`
after the prologue and stays there through both scopes, which read and write only slot 0. -/
def zeroScopesRun (E : Nat) : Bool :=
  let g := geometry dynTwo
  match FrameConfig.checked dynTwo, zeroScopes dynTwo with
  | .ok _, .ok ps =>
    let frag : FnPart → Code
      | .mark _ f | .dynAlloc _ _ _ _ f | .release _ _ f => f.prog
      | _ => []
    let pro := (g.enter (probeLabel "f")).prog
    let body := ps.flatMap frag
    match runTo pro (init E 0 (E - g.N - 64)) pro.length with
    | .ok (s1, _, _) =>
      let A := E - g.P - g.markFromFp 0
      s1.regs.SP.toNat == E - g.N &&
      match runTo body s1 body.length with
      | .ok (s2, _, ws) =>
        s2.regs.SP.toNat == E - g.N && ws == [(A, A + 8), (A, A + 8)]
      | .error _ => false
    | .error _ => false
  | _, _ => false

#guard zeroScopesRun 4096 && zeroScopesRun C0

-- One context per body (`DynCtx`): 512 slots and 512 allocation sites, each part still
-- compared with its builder's fragment. Validation walks the slots once, not once per part.
def wide : FrameConfig :=
  { dynamic := true, slots := (List.range 512).map fun _ => { size := 8 } }

#guard accepted wide do
  (List.range 512).mapM fun k => FnPart.dynAllocOf wide (.reg .X0) .X1 s!".La{k}"

/-! ## Review round 4: a dynamic label that is the function's entry -/

-- `Frame.function dyn ".La_ok"` with an allocation of prefix `.La`, which defines `.La_ok`: the
-- entry label would be defined twice. Refused; the same body under another entry is accepted.
#guard match FnPart.dynAllocOf dyn (.imm 16) .X1 ".La" with
  | .ok p => (Frame.function dyn ".La_ok" [p] matches .error _) &&
      (Frame.function dyn ".Lentry" [p] matches .ok _)
  | .error _ => false

/-! ## Step 21.5b: whole functions, to the return or a trap of the body

`FunctionContractD`'s two outcomes, on whole functions from their entry: the return (`fnRuns`,
above) and a trap of the body (`DynTrapAt`), where the run stops at the dynamic-area part's
`brk`, with `sp` where the part found it. -/

/-- A whole function whose body is `ps`, from `sp = C` and `x0 = N`: the run reaches index `i`
(a `brk`) with `sp = sp'`, and stops there: a run to the `ret` does not get past it. -/
def trapsAt (cfg : FrameConfig) (ps : List FnPart) (C N i sp' : Nat) : Bool :=
  let p := fnCodeOf cfg ps
  let g := geometry cfg
  let s := init C N (C - 5000 - 2 * g.outPad - g.N - 64)
  p[i]?.map Kraken.AArch64.Print.directive == some (Kraken.AArch64.Print.directive trapInstr) &&
  (match runTo p s i with
    | .ok (s', _, _) => s'.regs.SP.toNat == sp'
    | .error _ => false) &&
  (runTo p s (p.length - 1)) matches .error _

/-- `body dyn` with a size that wraps `sp − size`: the first allocation (after the prologue and
the mark) traps at its `brk` (`dynTrapIdx`), with `sp` at the body's `B`. -/
def fnAllocTraps (cfg : FrameConfig) (C : Nat) : Bool :=
  match body cfg, FnPart.markOf cfg 0 with
  | .ok ps, .ok (.mark _ m) =>
    let g := geometry cfg
    let i := (g.enter (probeLabel "f")).prog.length + m.prog.length +
      dynTrapIdx (.reg .X0) cfg.outPad
    trapsAt cfg ps C (C + 1) i (C - g.N)
  | _, _ => false

#guard fnAllocTraps dyn C0 && fnAllocTraps dynBig C0 && fnAllocTraps dyn (C0 + 0x7f0)

/-- Marks used out of order: `mark 0; dynAlloc 32; mark 1; release 0; release 1`. The second
release's mark (the block's `sp`) is below `sp` (back at `B`), so it traps at its `brk`
(`relTrapIdx`), with `sp` at `B`. -/
def lifoParts (cfg : FrameConfig) : Except String (List FnPart) := do
  return [← FnPart.markOf cfg 0, ← FnPart.dynAllocOf cfg (.imm 32) .X1 ".La",
    ← FnPart.markOf cfg 1, ← FnPart.releaseOf cfg 0 ".Lr0", ← FnPart.releaseOf cfg 1 ".Lr1"]

#guard accepted dynTwo (lifoParts dynTwo)

def fnReleaseTraps (C : Nat) : Bool :=
  match lifoParts dynTwo with
  | .ok ps =>
    let g := geometry dynTwo
    let pre := (ps.take 4).flatMap fun
      | .dynAlloc _ _ _ _ f | .mark _ f | .release _ _ f => f.prog
      | _ => []
    let i := (g.enter (probeLabel "f")).prog.length + pre.length + relTrapIdx (g.markFromFp 1)
    trapsAt dynTwo ps C 0 i (C - g.N)
  | .error _ => false

#guard fnReleaseTraps C0 && fnReleaseTraps (C0 + 0x7f0)

-- The same marks in order (`release 1` before `release 0`) return, with `sp` the caller's.
def lifoOk (C : Nat) : Bool :=
  match lifoParts dynTwo with
  | .ok [m0, a, m1, r0, r1] =>
    let p := fnCodeOf dynTwo [m0, a, m1, r1, r0]
    let s := init C 0 (C - 5000 - 2 * (geometry dynTwo).outPad - (geometry dynTwo).N - 64)
    match runTo p s (p.length - 1) with
    | .ok (s', _, _) => s'.regs.SP.toNat == C
    | .error _ => false
  | _ => false

#guard lifoOk C0

end A64DynamicTests
