/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Encode.Lower
import X86Asm.Check

/-!
# Generated instruction instances

Instances of every supported instruction form, for the round-trip tests (`lake test`) and the
encoding oracle (`tests/encoding-oracle.sh`). Registers are enumerated exhaustively in each
operand position (in `large` mode, over every combination of positions); immediates and
displacements are boundary values plus values from a deterministic pseudo-random generator.

Also the three kinds of rejection samples: unencodable forms (GNU `as` rejects them too),
forms that need a disabled CPU feature, and unsupported forms (`as` accepts both of these).

Branch instances may target the label `SELF`, which stands for the instance's own label
(renamed by the oracle, resolved to the instance's address by the round-trip test).
-/

namespace Encoding

open X86Asm X86Asm.Encode

/-- `quick` for CI and `lake test`, `large` for the nightly run. -/
inductive Mode where
  | quick
  | large
  deriving DecidableEq, Repr

/-- An instance: the instruction, the branch form, and whether the oracle can check it with
GNU `as` (Kraken's printer can't express a few forms, such as a `.rel` displacement given as
an unanchored symbol). -/
structure Case where
  instr : Instr
  bs : BranchSize := .near
  /-- Encode a 64-bit `mov` of an immediate to a register as `movabs` (see `encodeNorm`). -/
  movabs : Bool := false
  oracle : Bool := true
  /-- How to spell the instance for GNU `as`, where Kraken's printer doesn't say which encoding
  is meant (`movabsq`, the 10- and 11-byte `nop`s). -/
  spelling : Option String := none
  /-- Require GNU `as`'s bytes exactly, with no decoded-equal fallback (set by the fixture, not
  derived from the encoder's own form selection). -/
  exact : Bool := false

/-- A deterministic pseudo-random generator (a 64-bit linear congruential generator). -/
abbrev G := StateM Nat

/-- The high 32 bits of the next state (the generator's low bits are weak). -/
def rand32 : G Nat := do
  let s ← get
  let s' := (6364136223846793005 * s + 1442695040888963407) % 2 ^ 64
  set s'
  return s' / 2 ^ 32

/-- A value in `[lo, hi]`, from 64 random bits (so ranges up to `2^64` wide are covered). -/
def rand (lo hi : Int) : G Int := do
  let a ← rand32
  let b ← rand32
  return lo + ((a * 2 ^ 32 + b : Nat) : Int) % (hi - lo + 1)

def rands (n : Nat) (lo hi : Int) : G (List Int) := (List.range n).mapM fun _ => rand lo hi

def i64 (v : Int) : ConstExpr := .int64 (Int64.ofInt v)

def ins (w : Width) (op : Operation w) (aw : Width := .W64) (lock := false) : Instr :=
  .regular aw w op lock

def sse (op : AvxOperation .W128) (aw : Width := .W64) : Instr := .avx aw .W128 op

def regsOf : (w : Width) → List (Reg w)
  | .W8 => Reg64.all.map (Reg.low · .W8) ++ [.ah, .ch, .dh, .bh]
  | w => Reg64.all.map (Reg.low · w)

def widths : List Width := [.W8, .W16, .W32, .W64]

/-- A stride for walking a list of length `n` that visits every index: the first of a few
primes coprime to `n`. -/
def strideFor (n : Nat) : Nat :=
  ([7, 11, 13, 17, 19, 23, 29].find? fun p => Nat.gcd p n = 1).getD 1

/-- Pairs covering every `x` and every `y` (in `quick` mode), or all pairs (`large`). In `quick`
mode the `y`s are visited with a stride coprime to their number, so all of them occur. -/
def pairs {α β : Type} (m : Mode) (xs : List α) (ys : List β) : List (α × β) :=
  match m with
  | .large => xs.flatMap fun x => ys.map (x, ·)
  | .quick =>
    if xs.isEmpty || ys.isEmpty then [] else
    let n := max xs.length ys.length
    let s := strideFor ys.length
    (List.range n).filterMap fun i => do
      let x ← xs[i % xs.length]?
      let y ← ys[(i * s + 3) % ys.length]?
      return (x, y)

def regOfs {w} (rs : List (Reg w)) : List (RegOrMem w) := rs.map .reg

def sym : ConstExpr := .label "sym"
def symPlus (k : Int) : ConstExpr := .add (.label "sym") (i64 k)
def ripRel (e : ConstExpr) : ConstExpr := .sub e .after_current_instruction

def scaleOf : Nat → Width
  | 0 => .W8 | 1 => .W16 | 2 => .W32 | _ => .W64

/-- Boundary and random displacements. -/
def dispSamples (m : Mode) : G (List Int) := do
  let r ← rands (if m = .large then 24 else 4) (-2 ^ 31) (2 ^ 31 - 1)
  let r8 ← rands (if m = .large then 8 else 2) (-128) 127
  return [0, 1, -1, 127, -128, 128, -129, 255, 256, 32767, -32768, 2 ^ 31 - 1, -2 ^ 31] ++ r ++ r8

/-- Memory operands: every base, every index and scale, displacement sweeps, `%rip`, absolute
and index-only forms, symbolic displacements and segment overrides. -/
def memSamples (m : Mode) (aw : Width) : G (List AddrExpr) := do
  let ds ← dispSamples m
  let bases := Reg64.all.map fun b => ({ base := some (.reg b), idx := none } : AddrExpr)
  let idxs := (Reg64.all.filter (· ≠ .rsp)).zipIdx.map fun (r, i) =>
    ({ base := some (.reg (Reg64.ofNum (i * 5))), idx := some ⟨r, scaleOf (i % 4)⟩,
       disp := i64 (if i % 3 = 0 then 0 else if i % 3 = 1 then 8 else 4096) } : AddrExpr)
  let scales := [Width.W8, .W16, .W32, .W64].map fun s =>
    ({ base := some (.reg .rbx), idx := some ⟨.r12, s⟩ } : AddrExpr)
  let dispsBase := ds.map fun d => ({ base := some (.reg .rax), idx := none, disp := i64 d } : AddrExpr)
  let dispsEdge := [Reg64.rbp, .r13, .rsp, .r12].flatMap fun b =>
    [0, 1, -200].map fun d => ({ base := some (.reg b), idx := none, disp := i64 d } : AddrExpr)
  let noBase := [({ base := none, idx := some ⟨.rcx, .W64⟩, disp := i64 0 } : AddrExpr),
    { base := none, idx := some ⟨.r9, .W16⟩, disp := i64 (-8) },
    { base := none, idx := some ⟨.rbp, .W32⟩, disp := i64 100000 },
    { base := none, idx := none, disp := i64 0x1234 },
    { base := none, idx := none, disp := i64 (-4) },
    { base := none, idx := none, disp := i64 (2 ^ 31 - 1) },
    { base := none, idx := none, disp := i64 (-2 ^ 31) }]
  let rip := if aw = .W64 then
      ([0, 16, -16, 2 ^ 31 - 1, -2 ^ 31].map fun d =>
        ({ base := some .rip, idx := none, disp := i64 d } : AddrExpr)) ++
      [{ base := some .rip, idx := none, disp := ripRel sym },
       { base := some .rip, idx := none, disp := ripRel (symPlus 8) },
       { base := some .rip, idx := none, disp := ripRel (symPlus (-100)) }]
    else []
  let syms := [({ base := some (.reg .rax), idx := none, disp := sym } : AddrExpr),
    { base := some (.reg .rbx), idx := some ⟨.rcx, .W16⟩, disp := symPlus 8 },
    { base := none, idx := none, disp := sym },
    { base := none, idx := some ⟨.rdx, .W64⟩, disp := symPlus 16 }]
  let segs := [({ base := some (.reg .rax), idx := none, seg := some .fs } : AddrExpr),
    { base := none, idx := none, disp := i64 0x28, seg := some .fs },
    { base := some (.reg .r8), idx := some ⟨.r9, .W64⟩, disp := i64 (-8), seg := some .gs },
    { base := none, idx := none, disp := sym, seg := some .fs }]
  -- At a 32-bit address size, also displacements in [2^31, 2^32).
  let unsigned := if aw = .W32 then
      [({ base := some (.reg .rax), idx := none, disp := i64 0xFFFFFFFF } : AddrExpr),
       { base := some (.reg .rcx), idx := none, disp := i64 0x80000000 },
       { base := some (.reg .rdx), idx := none, disp := i64 (-0x80000001) },
       { base := some (.reg .rbx), idx := none, disp := i64 (1 - 2 ^ 32) },
       { base := some (.reg .rsi), idx := none, disp := .add (i64 0x7FFFFFFF) (i64 0x80000000) }]
    else []
  let all := bases ++ idxs ++ scales ++ dispsBase ++ dispsEdge ++ noBase ++ rip ++ syms ++ segs ++
    unsigned
  return match m with
    | .large => all
    | .quick => all

/-- A short list of memory operands, for families where the full list would be redundant. -/
def fewMems : List AddrExpr :=
  [{ base := some (.reg .rax), idx := none }, { base := some (.reg .r13), idx := none },
   { base := some (.reg .rsp), idx := none, disp := i64 8 },
   { base := some (.reg .rbx), idx := some ⟨.r12, .W32⟩, disp := i64 (-1000) },
   { base := some .rip, idx := none, disp := ripRel sym },
   { base := none, idx := none, disp := i64 64, seg := some .fs }]

/-- Immediates of operand width `w` accepted by the encoder: boundaries and random values. -/
def immSamples (m : Mode) (w : Width) : G (List Int) := do
  let n := if m = .large then 16 else 3
  match w with
  | .W64 =>
    let r ← rands n (-2 ^ 31) (2 ^ 31 - 1)
    return [0, 1, -1, 127, -128, 128, -129, 2 ^ 31 - 1, -2 ^ 31] ++ r
  | w =>
    let b := w.bits
    let r ← rands n (-2 ^ (b - 1)) (2 ^ b - 1)
    -- Every signed or unsigned `b`-bit value (`Encode.fitsImm`).
    return ([0, 1, -1, 127, -128, 128, -129, 255, 2 ^ (b - 1) - 1, -2 ^ (b - 1),
      2 ^ b - 1] ++ r).filter fun v => -2 ^ (b - 1) ≤ v ∧ v ≤ 2 ^ b - 1

/-- 64-bit `mov` immediates, including those that need `movabs`. -/
def movabsSamples (m : Mode) : G (List Int) := do
  let r ← rands (if m = .large then 16 else 3) (-2 ^ 63) (2 ^ 63 - 1)
  return [2 ^ 31, 2 ^ 32, -2 ^ 31 - 1, 2 ^ 63 - 1, -2 ^ 63, 0xFFFFFFFF] ++ r

def u8Samples (m : Mode) : G (List Int) := do
  let r ← rands (if m = .large then 8 else 2) 0 255
  return [0, 1, 2, 7, 31, 63, 127, 128, 255] ++ r

def symImms (w : Width) : List ConstExpr :=
  if w = .W8 then [sym] else [sym, symPlus 8, symPlus (-4)]

def ccs : List CondCode := [.o, .no, .c, .nc, .z, .nz, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g]

/-- Register/memory operands of width `w`: every register and the memory samples. -/
def rmsOf (w : Width) (mems : List AddrExpr) : List (RegOrMem w) :=
  regOfs (regsOf w) ++ mems.map .mem

/-- The binary-operation shapes `op rm, reg`, `op reg, mem`, `op rm, imm`. -/
def binary (m : Mode) (w : Width) (mems : List AddrExpr) (mk : Dst w → Operand w → Operation w) :
    G (List Instr) := do
  let imms ← immSamples m w
  let rr := pairs m (regsOf w) (regsOf w)
  let rm := pairs m mems (regsOf w)
  let mr := pairs m (regsOf w) mems
  let ri := pairs m (regsOf w) imms
  let mi := pairs m mems imms
  let symI := pairs m (regsOf w) (symImms w)
  return (rr.map fun (d, s) => ins w (mk (.reg d) (.reg s))) ++
    (rm.map fun (a, s) => ins w (mk (.mem a) (.reg s))) ++
    (mr.map fun (d, a) => ins w (mk (.reg d) (.mem a))) ++
    (ri.map fun (d, v) => ins w (mk (.reg d) (.imm (i64 v)))) ++
    (mi.map fun (a, v) => ins w (mk (.mem a) (.imm (i64 v)))) ++
    (symI.map fun (d, e) => ins w (mk (.reg d) (.imm e))) ++
    (fewMems.flatMap fun a => (symImms w).map fun e => ins w (mk (.mem a) (.imm e)))

def aluMks (w : Width) : List (Dst w → Operand w → Operation w) :=
  [.add, .or, .adc, .sbb, .and, .sub, .xor, .cmp]

/-- `op rm` for a unary operation. -/
def unaryCases (m : Mode) (w : Width) (mems : List AddrExpr) (mk : RegOrMem w → Operation w) :
    List Instr :=
  (rmsOf w (match m with | .large => mems | .quick => fewMems)).map fun x => ins w (mk x)

/-- `op reg, rm` for a two-operand form with a register destination. -/
def regRm (m : Mode) (w : Width) (mems : List AddrExpr) (mk : Reg w → RegOrMem w → Operation w) :
    List Instr :=
  (pairs m (regsOf w) (regOfs (regsOf w))).map (fun (d, s) => ins w (mk d s)) ++
    (pairs m (regsOf w) mems).map fun (d, a) => ins w (mk d (.mem a))

def r32 (r : Reg64) : Reg .W32 := .low r .W32
def r64 (r : Reg64) : Reg .W64 := .low r .W64
def r8 (r : Reg64) : Reg .W8 := .low r .W8

def btMks (w : Width) : List (Dst w → Operand w → Operation w) := [.bt, .bts, .btr, .btc]

def memR (b : Reg64) : AddrExpr := { base := some (.reg b), idx := none }

/-- The modifier of a `%rip`-relative displacement `sym@MOD + k - .`, if any. -/
def ripModifier : ConstExpr → Option SymModifier
  | .sub (.sym m _) _ | .sub (.add (.sym m _) _) _ => some m
  | _ => none

/-- Instructions with the memory operand `a` (`a` names a symbol), in every role a GOT or PLT
reference takes: loads and stores of every width (with and without REX), ALU loads and stores,
`test`, `lea`, `push` (but not a 64-bit `push` of a GOT slot, which `as` 2.41 and 2.46 relocate
differently: unsupported), `pop`, indirect branches, `imul`, extensions, SSE, bit tests, ADX,
BMI2 and FMA3. A PC-relative TLS reference (`@gottpoff`, `@tlsgd`, `@tlsld`) takes only its psABI forms,
the only ones GNU `as` 2.46 accepts (`Encode.tlsForm`; the others are in `unencodable246`):
`movq`/`addq sym@gottpoff(%rip), %r64` and `leaq sym@tlsgd(%rip), %rdi`. -/
def memUses (a : AddrExpr) (aw : Width := .W64) : List Instr :=
  let r (w : Width) (n : Reg64) : Reg w := .low n w
  match ripModifier a.disp with
  | some .gottpoff =>
    if aw = .W64 ∧ a.base = some .rip ∧ a.seg.isNone then
      [Reg64.rax, .r9, .rsp, .rdi, .r15].map (fun n => ins .W64 (.mov (.reg (r .W64 n)) (.regOrMem (.mem a)))) ++
      [Reg64.rax, .r12, .rsp].map (fun n => ins .W64 (.add (.reg (r .W64 n)) (.regOrMem (.mem a))))
    else []
  | some .tlsgd | some .tlsld =>
    if aw = .W64 ∧ a.base = some .rip ∧ a.seg.isNone then [ins .W64 (.lea (r .W64 .rdi) a)] else []
  | md =>
    let ld (w : Width) (n : Reg64) := ins w (.mov (.reg (r w n)) (.regOrMem (.mem a))) (aw := aw)
    (widths.flatMap fun w => [ld w .rax, ld w .r9, ld w .rsp,
        ins w (.mov (.mem a) (.reg (r w .rcx))) (aw := aw)]) ++
    ([Width.W16, .W32, .W64].flatMap fun w => (aluMks w).flatMap fun mk =>
      [ins w (mk (.reg (r w .rdx)) (.regOrMem (.mem a))) (aw := aw),
       ins w (mk (.reg (r w .r12)) (.regOrMem (.mem a))) (aw := aw),
       ins w (mk (.mem a) (.reg (r w .rbx))) (aw := aw)]) ++
    ([Width.W8, .W32, .W64].flatMap fun w =>
      [ins w (.test (.mem a) (.reg (r w .rsi))) (aw := aw), ins w (.test (.reg (r w .r10)) (.regOrMem (.mem a))) (aw := aw),
       ins w (.add (.mem a) (.imm (i64 1))) (aw := aw), ins w (.inc (.mem a)) (aw := aw)]) ++
    ([Width.W16, .W32, .W64].flatMap fun w =>
      (if a.seg.isNone then [ins w (.lea (r w .rdi) a) (aw := aw)] else []) ++
      [ins w (.imul none (.reg (r w .rax)) (.regOrMem (.mem a))) (aw := aw),
       ins w (.bt (.mem a) (.imm (i64 3))) (aw := aw)]) ++
    (if md = some .got then [ins .W16 (.push (.regOrMem (.mem a))) (aw := aw)]
     else [ins .W64 (.push (.regOrMem (.mem a))) (aw := aw)]) ++
    [ins .W64 (.pop (.mem a)) (aw := aw),
     ins .W64 (.jmp (.mem a) false) (aw := aw), ins .W64 (.call (.mem a) false) (aw := aw),
     ins .W64 (.movsx (.reg (r .W64 .rax)) (.mem a) (w' := .W32)) (aw := aw),
     ins .W32 (.movzx (.reg (r .W32 .r8)) (.mem a) (w' := .W8)) (aw := aw),
     ins .W64 (.cmpxchg (.mem a) (r .W64 .rcx)) (aw := aw) (lock := true),
     ins .W64 (.prefetch .t0 a) (aw := aw)] ++
    [sse (.movdqu (.avx (.xmm .mm1)) (.mem a)) (aw := aw), sse (.movIn .W64 (.xmm .mm9) (.mem a)) (aw := aw),
     sse (.movOut .W32 (.mem a) (.xmm .mm2)) (aw := aw),
     sse (.vfmadd231sd (.xmm .mm1) (.xmm .mm10) (.mem a)) (aw := aw),
     sse (.vfnmsub132ss (.xmm .mm12) (.xmm .mm3) (.mem a)) (aw := aw)] ++
    (if a.seg.isNone then [ins .W64 (.jmp (.mem a) true) (aw := aw), ins .W64 (.call (.mem a) true) (aw := aw)]
     else []) ++
    [ins .W64 (.adcx (r .W64 .r11) (.mem a)) (aw := aw), ins .W32 (.adox (r .W32 .rax) (.mem a)) (aw := aw),
     ins .W64 (.mulx (r .W64 .rax) (r .W64 .r9) (.mem a)) (aw := aw),
     ins .W32 (.rorx (r .W32 .rcx) (.mem a) (i64 5)) (aw := aw),
     ins .W64 (.shlx (r .W64 .rdx) (.mem a) (r .W64 .r14)) (aw := aw)]

/-- Symbol references with relocation modifiers: `@GOTPCREL` (in every role, so that the
relaxable `GOTPCRELX`/`REX_GOTPCRELX` forms and the plain one all occur), `@PLT` `%rip`-relative
operands and branch targets, `@gottpoff`, `@tlsgd` and `@tlsld` in their psABI forms (see
`memUses`), and `@tpoff`/`@dtpoff` displacements and immediates. -/
def modifierCases (m : Mode) : G (List Instr) := do
  let rip (e : ConstExpr) : AddrExpr := { base := some .rip, idx := none, disp := ripRel e }
  let k ← rand (-2 ^ 20) (2 ^ 20)
  let got := [.sym .got "ext", .add (.sym .got "ext") (i64 4), .add (.sym .got "sym") (i64 (-8))]
  let others := [SymModifier.gottpoff, .tlsgd, .tlsld, .plt].map fun md => ConstExpr.sym md "tls"
  let ripMems := (got ++ others).map rip ++
    [rip (.add (.sym .gottpoff "tls") (i64 k)), rip (.add (.sym .tlsgd "tls") (i64 k)),
     rip (.add (.sym .tlsld "tls") (i64 (-k)))]
  -- (No `@GOTPCREL` with a segment override: the encoder refuses it; see `unsupported`.)
  -- A GOT reference to a symbol the file defines (the first instance's label): `as` keeps the
  -- relocation.
  let gotLocal := rip (.add (.sym .got "i_0") (i64 8))
  let uses := ripMems.flatMap memUses ++
    [ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem gotLocal))),
     ins .W32 (.add (.reg (r32 .rdx)) (.regOrMem (.mem gotLocal))),
     ins .W64 (.mov (.mem gotLocal) (.reg (r64 .rcx))), ins .W64 (.call (.mem gotLocal) false),
     -- `@PLT` of a label in the same section: `as` resolves it, with no relocation.
     -- The instance's own label (`SELF`, renamed `i_k` by the oracle): nonzero, different in
     -- `as`'s layout and ours, and within rel8 reach, so that `as` relaxes the `jmp` to `EB`
     -- (our near `E9` is then an alternative encoding).
     ins .W64 (.call (.rel (ripRel (.sym .plt "SELF"))) false),
     ins .W64 (.lea (r64 .rax) (rip (.sym .plt "SELF"))),
     ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (rip (.add (.sym .plt "SELF") (i64 8)))))),
     ins .W64 (.jmp (.rel (ripRel (.add (.sym .plt "SELF") (i64 4)))) false),
     ins .W64 (.jmp (.rel (ripRel (.add (.sym .plt "SELF") (i64 (-100))))) false),
     -- The label of the instance before (`PREV`, renamed `i_{k-1}`): a different label, also
     -- nonzero, different in the two layouts and within rel8 reach.
     ins .W64 (.call (.rel (ripRel (.sym .plt "PREV"))) false),
     ins .W64 (.lea (r64 .rcx) (rip (.add (.sym .plt "PREV") (i64 4)))),
     ins .W64 (.jmp (.rel (ripRel (.sym .plt "PREV"))) false),
     -- Two modifier fixups in one instruction: a GOT displacement and a TLS immediate.
     ins .W64 (.mov (.mem (rip (.sym .got "slot"))) (.imm (.sym .tpoff "tls"))),
     ins .W64 (.add (.mem (rip (.add (.sym .got "ext") (i64 (-4))))) (.imm (.add (.sym .dtpoff "tls") (i64 k))))] ++
    -- (At a 32-bit address size, `(%eip)`: no TLS form, which needs `%rip`.)
    (match m with | .large => [rip (.sym .got "ext"), rip (.sym .plt "ext")] | .quick => [rip (.sym .got "ext")]).flatMap
      (memUses · (aw := .W32))
  -- Branches through the PLT.
  -- (`far` with `-2^63`: the addend wraps to `2^63 - 4` after the PC adjustment; the oracle and
  -- the round trip place `far@PLT` `2^63` bytes from the instance, where the field reaches.)
  let plt := [ConstExpr.sym .plt "ext", .add (.sym .plt "ext") (i64 4), .add (.sym .plt "sym") (i64 k),
    .add (.sym .plt "far") (i64 (-2 ^ 63))]
  let branches := plt.flatMap fun e =>
    [ins .W64 (.jmp (.rel (ripRel e)) false), ins .W64 (.call (.rel (ripRel e)) false)]
  -- `@tpoff`/`@dtpoff`: sign-extended 32-bit displacements and immediates.
  let tls := [ConstExpr.sym .tpoff "tls", .add (.sym .tpoff "tls") (i64 (-4)), .sym .dtpoff "tls",
    .add (.sym .dtpoff "tls") (i64 k)]
  let tlsMems := tls.flatMap fun e =>
    [({ base := none, idx := none, disp := e, seg := some .fs } : AddrExpr),
     { base := some (.reg .rax), idx := none, disp := e },
     { base := some (.reg .r13), idx := some ⟨.rcx, .W64⟩, disp := e, seg := some .fs },
     { base := none, idx := some ⟨.rdx, .W32⟩, disp := e }]
  let tlsUses := tlsMems.flatMap fun a =>
    [ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem a))), ins .W32 (.mov (.mem a) (.reg (r32 .r9))),
     ins .W8 (.add (.mem a) (.imm (i64 1)))] ++
    (if a.seg.isNone then [ins .W64 (.lea (r64 .rdx) a)] else [])
  let tlsImms := tls.flatMap fun e =>
    [ins .W64 (.mov (.reg (r64 .rax)) (.imm e)), ins .W64 (.mov (.reg (r64 .r11)) (.imm e)),
     ins .W64 (.add (.reg (r64 .rax)) (.imm e)), ins .W64 (.sub (.reg (r64 .r8)) (.imm e)),
     ins .W64 (.mov (.mem (memR .rbx)) (.imm e)), ins .W64 (.push (.imm e)),
     ins .W64 (.imul (some (.reg (r64 .rcx))) (.reg (r64 .rdx)) (.imm e)),
     ins .W64 (.test (.reg (r64 .rsi)) (.imm e))]
  return uses ++ branches ++ tlsUses ++ tlsImms

/-- The accepted instances of every supported form. -/
def accepted (m : Mode) : G (List Case) := do
  let mems ← memSamples m .W64
  let mems32 ← memSamples m .W32
  let few := match m with | .large => mems | .quick => fewMems
  let mut out : Array Case := #[]
  let add (xs : List Instr) (out : Array Case) : Array Case := out ++ xs.map fun i => ({ instr := i } : Case)
  -- Binary ALU, test, mov.
  for w in widths do
    for (mk, k) in (aluMks w).zipIdx do
      out := add (← binary m w (if k = 0 then mems else few) mk) out
    out := add ((← binary m w few fun d x => .test d x)) out
    -- `test reg, mem` (the alias of `test mem, reg`).
    out := add ((pairs m (regsOf w) fewMems).map fun (r, a) => ins w (.test (.reg r) (.mem a))) out
    let movs ← binary m w mems .mov
    out := add (movs.filter fun i => match i with
      | .regular _ _ (.mov (.mem _) (.regOrMem (.mem _))) _ => false | _ => true) out
  out := add ((← movabsSamples m).flatMap fun v =>
    (regsOf .W64).map fun r => ins .W64 (.mov (.reg r) (.imm (i64 v)))) out
  -- `movabs` on request, for symbols and constants.
  for e in [sym, symPlus 8, symPlus (-4), i64 1, i64 (-1), i64 (2 ^ 40), .sym .tpoff "tls",
      .add (.sym .dtpoff "tls") (i64 8)] do
    out := out ++ (regsOf .W64).map fun r =>
      let i := ins .W64 (.mov (.reg r) (.imm e))
      let att := Kraken.X64.ATT.instr i
      ({ instr := i, movabs := true,
         spelling := some ("movabsq" ++ (att.drop "movq".length).toString) } : Case)
  -- The accumulator and a 64-bit absolute address (`moffs`).
  let far ← rands (if m = .large then 8 else 2) (-2 ^ 63) (2 ^ 63 - 1)
  let farAddrs := ([2 ^ 31, 2 ^ 32, -2 ^ 31 - 1, 2 ^ 63 - 1, -2 ^ 63] ++
      far.filter (fun v => v < -2 ^ 31 ∨ 2 ^ 31 ≤ v)).flatMap fun v =>
    [({ base := none, idx := none, disp := i64 v } : AddrExpr),
     { base := none, idx := none, disp := i64 v, seg := some .fs }]
  for w in widths do
    out := add (farAddrs.flatMap fun a =>
      [ins w (.mov (.reg (.low .rax w)) (.regOrMem (.mem a))), ins w (.mov (.mem a) (.reg (.low .rax w)))]) out
  -- 32-bit address size (Kraken's printer adds `addr32` where no register shows it).
  out := add ((pairs m mems32 (regsOf .W32)).map fun (a, r) =>
    ins .W32 (.mov (.reg r) (.regOrMem (.mem a))) (aw := .W32)) out
  out := add ((mems32.filter (·.seg.isNone)).map fun a => ins .W64 (.lea (.low .rax .W64) a) (aw := .W32)) out
  out := add (mems32.map fun a => ins .W8 (.add (.mem a) (.imm (i64 1))) (aw := .W32)) out
  -- The accumulator and an absolute address at a 32-bit address size: `moffs32` (`67 A0`–`A3`),
  -- byte for byte as GNU `as` writes it (issue #57), with and without a segment override. The
  -- fixtures are `exact`, so the oracle requires `as`'s bytes whatever the encoder selects.
  -- `sym - .` is PC-relative (`R_X86_64_PC32`, addend the field's offset, which the segment,
  -- `66` and `REX.W` prefixes move).
  let abs32 := ([sym, symPlus 8, symPlus (-4), .sub sym .before_current_instruction,
      .sub (symPlus 8) .before_current_instruction, i64 0, i64 0x12, i64 0x1234, i64 (-16),
      i64 (2 ^ 31 - 1), i64 (-2 ^ 31), i64 0x80000000, i64 0xFFFFFFFF].flatMap fun d =>
    [none, some Segment.fs, some .gs].map fun s =>
      ({ base := none, idx := none, disp := d, seg := s } : AddrExpr))
  for w in widths do
    out := out ++ (abs32.flatMap fun a =>
      [ins w (.mov (.reg (.low .rax w)) (.regOrMem (.mem a))) (aw := .W32),
       ins w (.mov (.mem a) (.reg (.low .rax w))) (aw := .W32)]).map
      fun i => ({ instr := i, exact := true } : Case)
  -- Extensions.
  for (sw, dw, sx) in [(Width.W8, Width.W16, true), (.W8, .W32, true), (.W8, .W64, true),
      (.W16, .W32, true), (.W16, .W64, true), (.W32, .W64, true), (.W8, .W16, false),
      (.W8, .W32, false), (.W8, .W64, false), (.W16, .W32, false), (.W16, .W64, false)] do
    let srcs := rmsOf sw few
    out := add ((pairs m (regsOf dw) srcs).map fun (d, s) =>
      ins dw (if sx then Operation.movsx (.reg d) s else .movzx (.reg d) s)) out
  -- lea.
  for w in [Width.W16, .W32, .W64] do
    out := add ((pairs m (regsOf w) (mems.filter (·.seg.isNone))).map fun (d, a) => ins w (.lea d a)) out
  -- A 16- or 32-bit lea with a displacement of magnitude below 2^32 (as given or as a sum).
  for w in [Width.W16, .W32] do
    let ds : List ConstExpr := ([0x80000000, 0xFFFFFFFF, 0xFFFFFF80, 0xFFFFFF7F, -0x80000001,
      1 - 2 ^ 32].map i64) ++ [.add (i64 0x7FFFFFFF) (i64 0x80000000), .sub (i64 (-0x7FFFFFFF)) (i64 2)]
    out := add (ds.flatMap fun d =>
      [ins w (.lea (.low .rcx w) { base := some (.reg .rax), idx := none, disp := d }),
       ins w (.lea (.low .r9 w) { base := some (.reg .rbx), idx := some ⟨.r12, .W32⟩, disp := d })]) out
  -- xchg, xadd, cmpxchg.
  for w in widths do
    for mk in [Operation.xchg (w := w), .xadd, .cmpxchg] do
      out := add ((pairs m (regsOf w) (regsOf w)).map fun (d, s) => ins w (mk (.reg d) s)) out
      out := add ((pairs m few (regsOf w)).map fun (a, s) => ins w (mk (.mem a) s)) out
    -- The accumulator forms of xchg, both ways round.
    out := add ((regsOf w).flatMap fun r =>
      [ins w (.xchg (.reg r) (.low .rax w)), ins w (.xchg (.reg (.low .rax w)) r)]) out
  out := add (few.map fun a => ins .W64 (.cmpxchg16b a)) out
  -- Unary.
  for w in widths do
    for mk in [Operation.inc (w := w), .dec, .neg, .not, .mul, .imul1, .div, .idiv] do
      out := add (unaryCases m w mems mk) out
  -- imul.
  for w in [Width.W16, .W32, .W64] do
    out := add (regRm m w few fun d s => .imul none (.reg d) (.regOrMem s)) out
    let imms ← immSamples m w
    out := add ((pairs m (regsOf w) imms).map fun (d, v) =>
      ins w (.imul none (.reg d) (.imm (i64 v)))) out
    out := add ((pairs m (pairs m (regsOf w) (rmsOf w few)) imms).map fun ((d, s), v) =>
      ins w (.imul (some (.reg d)) s (.imm (i64 v)))) out
  -- Shifts and rotates.
  for w in widths do
    let counts := ShiftCountExpr.cl :: (← u8Samples m).map (.imm8 ∘ i64)
    for mk in [Operation.shl (w := w), .shr, .sar, .rol, .ror, .rcl, .rcr] do
      out := add ((pairs m (rmsOf w few) counts).map fun (d, c) => ins w (mk d c)) out
  for w in [Width.W16, .W32, .W64] do
    let counts := ShiftCountExpr.cl :: (← u8Samples m).map (.imm8 ∘ i64)
    for mk in [Operation.shld (w := w), .shrd] do
      out := add ((pairs m (pairs m (rmsOf w few) (regsOf w)) counts).map fun ((d, s), c) =>
        ins w (mk d s c)) out
    -- Bit tests.
    for mk in btMks w do
      out := add ((pairs m (rmsOf w few) (regsOf w)).map fun (d, s) => ins w (mk d (.reg s))) out
      out := add ((pairs m (rmsOf w few) (← u8Samples m)).map fun (d, v) =>
        ins w (mk d (.imm (i64 v)))) out
    -- Bit scans and counts.
    for mk in [Operation.bsf (w := w), .bsr, .popcnt, .lzcnt, .tzcnt] do
      out := add (regRm m w few mk) out
    -- cmov
    for cc in ccs do
      out := add (regRm m w (match m with | .large => few | .quick => fewMems.take 1) (.cmovcc cc)) out
  for w in [Width.W32, .W64] do
    out := add ((regsOf w).map fun r => ins w (.bswap r)) out
  for cc in ccs do
    out := add ((rmsOf .W8 (match m with | .large => few | .quick => (fewMems.drop 1).take 1)).map fun d =>
      ins .W8 (.setcc cc d)) out
  -- Branches.
  let rels := [ripRel sym, ripRel (symPlus 4), ripRel (.label "ext2")]
  for cc in ccs do
    out := out.push { instr := ins .W64 (.jcc cc "sym") }
    out := out.push { instr := ins .W64 (.jcc cc "SELF"), bs := .short }
    out := out.push { instr := ins .W64 (.jcc cc "SELF"), bs := .near }
  for e in rels do
    out := out.push { instr := ins .W64 (.jmp (.rel e) false) }
    out := out.push { instr := ins .W64 (.call (.rel e) false) }
  out := out.push { instr := ins .W64 (.jmp (.rel (ripRel (.label "SELF"))) false), bs := .short }
  out := out.push { instr := ins .W64 (.jmp (.rel (ripRel (.label "SELF"))) false), bs := .near }
  -- Branches to known distances from the instance: `jmp SELF+k`, forward and backward, at the
  -- rel8 limits (where GNU `as` switches to the near form) and beyond, and random distances.
  -- The branch form is the one `as` chooses: short when `k - 2` fits rel8.
  let far ← rands (if m = .large then 32 else 4) (-2 ^ 20) (2 ^ 20)
  let near ← rands (if m = .large then 16 else 4) (-130) 133
  for k in [-126, -127, -128, -129, -1, 0, 1, 2, 128, 129, 130, 131] ++ near ++ far do
    let e := ripRel (.add (.label "SELF") (i64 k))
    let bs : BranchSize := if -128 ≤ k - 2 ∧ k - 2 ≤ 127 then .short else .near
    out := out.push { instr := ins .W64 (.jmp (.rel e) false), bs }
    out := out.push { instr := ins .W64 (.call (.rel e) false) }
  -- A displacement given as an unanchored symbol (Kraken's printer shows it as a target, so
  -- the oracle can't check these).
  for e in [sym, symPlus 4, .label "ext2"] do
    out := out.push { instr := ins .W64 (.jmp (.rel e) false), oracle := false }
    out := out.push { instr := ins .W64 (.call (.rel e) false), oracle := false }
  out := out.push { instr := ins .W64 (.jrcxz "sym"), bs := .short }
  out := out.push { instr := ins .W64 (.jrcxz "SELF"), bs := .short }
  out := out.push { instr := ins .W64 (.jrcxz "sym") (aw := .W32), bs := .short }
  -- Constant displacements (Kraken prints `.`-relative targets, short for a `jmp` that fits).
  let ks ← rands (if m = .large then 16 else 4) (-2 ^ 31) (2 ^ 31 - 6)
  for k in [0, 1, -1, 127, -128, 128, -129, 2 ^ 31 - 6, -2 ^ 31] ++ ks do
    let bs : BranchSize := if -128 ≤ k ∧ k < 128 then .short else .near
    out := out.push { instr := ins .W64 (.jmp (.rel (i64 k)) false), bs }
    out := out.push { instr := ins .W64 (.call (.rel (i64 k)) false) }
  -- Indirect branches, with and without `notrack`.
  for nt in [false, true] do
    out := add ((regsOf .W64).flatMap fun r => [ins .W64 (.jmp (.reg r) nt), ins .W64 (.call (.reg r) nt)]) out
    out := add ((if nt then fewMems.filter (·.seg.isNone) else few).flatMap fun a =>
      [ins .W64 (.jmp (.mem a) nt), ins .W64 (.call (.mem a) nt)]) out
  out := add ([true, false].flatMap fun nt => [ins .W64 (.jmp (.mem (memR .rbx)) nt) (aw := .W32),
    ins .W64 (.call (.mem { base := some (.reg .r9), idx := some ⟨.rax, .W64⟩, disp := i64 8 }) nt) (aw := .W32)]) out
  -- Stack.
  for w in [Width.W16, .W64] do
    out := add ((regsOf w).flatMap fun r => [ins w (.push (.reg r)), ins w (.pop (.reg r))]) out
    out := add (few.flatMap fun a => [ins w (.push (.mem a)), ins w (.pop (.mem a))]) out
    out := add ((← immSamples m w).map fun v => ins w (.push (.imm (i64 v)))) out
    out := add ([sym, symPlus 8].map fun e => ins w (.push (.imm e))) out
  -- Nullary.
  out := add [ins .W16 .leave, ins .W64 .ret, ins .W64 .leave, ins .W64 .ud2, ins .W64 .hlt, ins .W64 .endbr64,
    ins .W64 .mfence, ins .W64 .cld, ins .W64 .std] out
  -- Multi-byte nops: Kraken prints the SDM's forms up to 9 bytes. GNU `as` has no spelling for
  -- its own 10- and 11-byte padding `nop`s (`66 2E 0F 1F …`, `66 66 2E 0F 1F …`): spelled, it
  -- orders the prefixes `2E 66`, and refuses a second `66`, which is given as a `.byte`. Both are
  -- then alternatives, checked by decoding and with objdump.
  out := add ((List.range 9).map fun n => ins .W64 (.nop (n + 1))) out
  out := out.push { instr := ins .W64 (.nop 10), spelling := some "{disp32} cs nopw 0(%rax,%rax,1)" }
  out := out.push { instr := ins .W64 (.nop 11),
                    spelling := some ".byte 0x66\n\t{disp32} cs nopw 0(%rax,%rax,1)" }
  for w in [Width.W16, .W32, .W64] do
    out := add [ins w .cbw, ins w .cwd] out
  for w in widths do
    for aw in [Width.W64, .W32] do
      for rep in [false, true] do
        out := add [ins w (.movs rep) (aw := aw), ins w (.stos rep) (aw := aw)] out
  for h in [PrefetchLevel.t0, .t1, .t2, .nta] do
    out := add (few.map fun a => ins .W64 (.prefetch h a)) out
  -- lock.
  for w in widths do
    for mk in [Operation.add (w := w), .or, .adc, .sbb, .and, .sub, .xor] do
      out := add (few.flatMap fun a =>
        [ins w (mk (.mem a) (.reg (.low .rcx w))) (lock := true),
         ins w (mk (.mem a) (.imm (i64 1))) (lock := true)]) out
    for mk in [Operation.inc (w := w), .dec, .neg, .not] do
      out := add (few.map fun a => ins w (mk (.mem a)) (lock := true)) out
    for mk in [Operation.xchg (w := w), .xadd, .cmpxchg] do
      out := add (few.map fun a => ins w (mk (.mem a) (.low .rdx w)) (lock := true)) out
  for w in [Width.W16, .W32, .W64] do
    for mk in (btMks w).drop 1 do
      out := add (few.flatMap fun a =>
        [ins w (mk (.mem a) (.reg (.low .rsi w))) (lock := true),
         ins w (mk (.mem a) (.imm (i64 5))) (lock := true)]) out
  out := add (few.map fun a => ins .W64 (.cmpxchg16b a) (lock := true)) out
  -- Legacy SSE.
  let xmms : List (AvxReg .W128) := (List.range 16).map fun n => .xmm (RegMm.ofNum n)
  let xs : List (AvxRegOrMem .W128) := xmms.map .avx
  let xpairs := pairs m xmms xmms
  let xmemPairs := pairs m xmms few
  let movOps : List (AvxRegOrMem .W128 → AvxRegOrMem .W128 → AvxOperation .W128) :=
    [.movups, .movaps, .movapd, .movdqa, .movdqu, .movss, .movsd]
  for mk in movOps do
    out := add (xpairs.map fun (d, s) => sse (mk (.avx d) (.avx s))) out
    out := add (xmemPairs.flatMap fun (x, a) => [sse (mk (.avx x) (.mem a)), sse (mk (.mem a) (.avx x))]) out
  for mk in [AvxOperation.addps (w := .W128), .subps, .paddd, .andps, .andpd, .andnps, .andnpd,
      .orps, .orpd, .xorps, .xorpd, .pand, .pandn, .por, .pxor] do
    out := add (xpairs.map fun (d, s) => sse (mk (.avx d) (.avx s))) out
    out := add (xmemPairs.map fun (x, a) => sse (mk (.avx x) (.mem a))) out
  out := add ((pairs m (pairs m xmms (xs ++ few.map .mem)) ((← u8Samples m) ++ [-1, -128])).map
    fun ((d, s), v) => sse (.pshufd (.avx d) s (i64 v))) out
  -- Scalar floating point: an xmm destination and an xmm or memory source; every pair of xmm
  -- registers (sampled in `quick` mode), and every memory operand of `memSamples` at both
  -- address sizes, each with every xmm register at least once.
  let scalarOps : List (AvxReg .W128 → AvxRegOrMem .W128 → AvxOperation .W128) :=
    [.addss, .addsd, .subss, .subsd, .mulss, .mulsd, .divss, .divsd, .sqrtss, .sqrtsd, .minss,
     .minsd, .maxss, .maxsd, .cvtss2sd, .cvtsd2ss, .ucomiss, .ucomisd, .comiss, .comisd]
  for mk in scalarOps do
    out := add (xpairs.map fun (d, s) => sse (mk d (.avx s))) out
    out := add ((pairs .quick xmms mems).map fun (x, a) => sse (mk x (.mem a))) out
    out := add ((pairs .quick xmms mems32).map fun (x, a) => sse (mk x (.mem a)) (aw := .W32)) out
  -- Conversions between 32- and 64-bit integers and scalars: every xmm register with every
  -- general-purpose register (every pair in `large` mode), and every memory operand.
  for n in [Width.W32, .W64] do
    let rs := regsOf n
    out := add ((pairs m xmms (regOfs rs)).flatMap fun (x, r) =>
      [sse (.cvtsi2ss n x r), sse (.cvtsi2sd n x r)]) out
    out := add ((pairs m rs xs).flatMap fun (r, x) =>
      [sse (.cvttss2si n r x), sse (.cvttsd2si n r x)]) out
    for (ms, aw) in [(mems, Width.W64), (mems32, .W32)] do
      out := add ((pairs .quick xmms ms).flatMap fun (x, a) =>
        [sse (.cvtsi2ss n x (.mem a)) (aw := aw), sse (.cvtsi2sd n x (.mem a)) (aw := aw)]) out
      out := add ((pairs .quick rs ms).flatMap fun (r, a) =>
        [sse (.cvttss2si n r (.mem a)) (aw := aw), sse (.cvttsd2si n r (.mem a)) (aw := aw)]) out
  for n in [Width.W32, .W64] do
    out := add ((pairs m xmms (rmsOf n few)).flatMap fun (x, r) =>
      [sse (.movIn n x r), sse (.movOut n r x)]) out
  out := add (xpairs.map fun (d, s) => sse (.movq d s)) out
  -- ADX and BMI2, 32 and 64 bits: every register in each position (every combination in `large`
  -- mode), and every memory operand of `memSamples` (each with every register combination at
  -- least once), at both address sizes.
  for w in [Width.W32, .W64] do
    let rs := regsOf w
    let rpairs := pairs m rs rs
    let memArgs (ms : List AddrExpr) : List (RegOrMem w) := ms.map .mem
    let rorxImms := (← u8Samples m) ++ [-1, -128]
    for mk in [Operation.adcx (w := w), .adox] do
      out := add (regRm m w mems mk) out
      out := add ((pairs .quick rs mems32).map fun (d, a) => ins w (mk d (.mem a)) (aw := .W32)) out
    -- `mulx hi, lo, src`, `shlx`/`shrx`/`sarx d, src, count`, `rorx d, src, imm`.
    out := add ((pairs m rpairs (regOfs rs)).map fun ((h, l), x) => ins w (.mulx h l x)) out
    out := add ((pairs .quick rpairs (memArgs mems)).map fun ((h, l), x) => ins w (.mulx h l x)) out
    out := add ((pairs .quick rpairs (memArgs mems32)).map fun ((h, l), x) =>
      ins w (.mulx h l x) (aw := .W32)) out
    for mk in [Operation.shlx (w := w), .shrx, .sarx] do
      out := add ((pairs m rpairs (regOfs rs)).map fun ((d, c), x) => ins w (mk d x c)) out
      out := add ((pairs .quick rpairs (memArgs mems)).map fun ((d, c), x) => ins w (mk d x c)) out
      out := add ((pairs .quick rpairs (memArgs mems32)).map fun ((d, c), x) =>
        ins w (mk d x c) (aw := .W32)) out
    out := add ((pairs m (pairs m rs (rmsOf w few)) rorxImms).map fun ((d, x), v) =>
      ins w (.rorx d x (i64 v))) out
    out := add ((pairs .quick (pairs m rs (memArgs mems)) rorxImms).map fun ((d, x), v) =>
      ins w (.rorx d x (i64 v))) out
    out := add ((pairs .quick rs mems32).map fun (d, a) => ins w (.rorx d (.mem a) (i64 7)) (aw := .W32)) out
    out := add ((symImms .W8 ++ [symPlus 3]).map fun e => ins w (.rorx (.low .r10 w) (.reg (.low .rbx w)) e)) out
  -- FMA3 scalar, the 24 forms: every xmm register in each position (every combination in
  -- `large` mode); the eight combinations of a low (`%xmm0`–`%xmm7`) and a high (`%xmm8`–`%xmm15`)
  -- register in the three positions (`VEX.R`, bit 3 of `VEX.vvvv`, `VEX.B`); and every memory
  -- operand of `memSamples` at both address sizes, each with every register pair at least once.
  let fmaOps : List (AvxReg .W128 → AvxReg .W128 → AvxRegOrMem .W128 → AvxOperation .W128) :=
    [.vfmadd132ss, .vfmadd132sd, .vfmadd213ss, .vfmadd213sd, .vfmadd231ss, .vfmadd231sd,
     .vfmsub132ss, .vfmsub132sd, .vfmsub213ss, .vfmsub213sd, .vfmsub231ss, .vfmsub231sd,
     .vfnmadd132ss, .vfnmadd132sd, .vfnmadd213ss, .vfnmadd213sd, .vfnmadd231ss,
     .vfnmadd231sd, .vfnmsub132ss, .vfnmsub132sd, .vfnmsub213ss, .vfnmsub213sd,
     .vfnmsub231ss, .vfnmsub231sd]
  let lohi : List (AvxReg .W128) := [.xmm .mm3, .xmm .mm11]
  let classes := lohi.flatMap fun a => lohi.flatMap fun b => lohi.map fun c => (a, b, c)
  for mk in fmaOps do
    out := add ((pairs m xpairs xmms).map fun ((d, s2), s3) => sse (mk d s2 (.avx s3))) out
    out := add (classes.map fun (d, s2, s3) => sse (mk d s2 (.avx s3))) out
    out := add ((pairs .quick xpairs mems).map fun ((d, s2), a) => sse (mk d s2 (.mem a))) out
    out := add ((pairs .quick xpairs mems32).map fun ((d, s2), a) =>
      sse (mk d s2 (.mem a)) (aw := .W32)) out
  -- `%rip` at a 32-bit address size is `%eip`.
  for d in [16, -16, 2 ^ 31 - 1, -2 ^ 31] do
    out := add [ins .W32 (.mov (.reg (.low .rax .W32)) (.regOrMem (.mem
      { base := some .rip, idx := none, disp := i64 d }))) (aw := .W32)] out
  -- `movabs` on request for the accumulator and an absolute address.
  for w in widths do
    for a in ([sym, symPlus 8, i64 0x10, i64 (2 ^ 40), .sym .tpoff "tls"].map fun e =>
        ({ base := none, idx := none, disp := e } : AddrExpr)) ++
        [{ base := none, idx := none, disp := sym, seg := some .fs }] do
      for i in [ins w (.mov (.reg (.low .rax w)) (.regOrMem (.mem a))), ins w (.mov (.mem a) (.reg (.low .rax w)))] do
        let sp := "movabs" ++ ((Kraken.X64.ATT.instr i).drop 3).toString
        out := out.push { instr := i, movabs := true, spelling := some sp }
  out := add (← modifierCases m) out
  return out.toList

def mentions (s : String) (subs : List String) : Bool :=
  subs.any fun t => (s.splitOn t).length > 1

/-- Whether an instruction names `%ah`/`%bh`/`%ch`/`%dh` and also needs a REX prefix (SDM
Vol. 2A, §2.2.1.2): a 64-bit operand size, or a register only REX can name (`r8`–`r15` in any
width, `spl`/`bpl`/`sil`/`dil`). Decided from the instruction's AT&T spelling, independently of
the encoder. -/
def highByteConflict (i : Instr) : Bool :=
  let att := Kraken.X64.ATT.instr i
  let w64 := match i with | .regular _ .W64 _ _ => true | _ => false
  mentions att ["%ah", "%bh", "%ch", "%dh"] &&
    (w64 || mentions att ["%r8", "%r9", "%r10", "%r11", "%r12", "%r13", "%r14", "%r15",
      "%spl", "%bpl", "%sil", "%dil"])

/-- Every valid instance, with `seed`. The generator's candidates are all valid except those
with a high-byte/REX conflict, which `highByteConflict` decides without the encoder; the tests
treat an encoder error on any instance here as a failure. -/
def acceptedCases (m : Mode) (seed : Nat) : List Case :=
  ((accepted m).run' seed).filter fun c => !highByteConflict c.instr

/-- The candidates with a high-byte/REX conflict: unencodable, and rejected by GNU `as` too. -/
def highByteCases (m : Mode) (seed : Nat) : List Instr :=
  ((accepted m).run' seed).filterMap fun c => if highByteConflict c.instr then some c.instr else none


/-- A displacement `d` from base register `b`. -/
def memE' (b : Reg64) (d : ConstExpr) : AddrExpr := { base := some (.reg b), idx := none, disp := d }

/-- `sym@MOD + k(%rip)`, on the symbol `tls`. -/
def tlsRip (m : SymModifier) (k : Int := 0) : AddrExpr :=
  { base := some .rip, idx := none, disp := ripRel (.add (.sym m "tls") (i64 k)) }

/-- Unencodable forms, each rejected by GNU `as` too, with a description. -/
def unencodable : List (String × Instr) := [
  ("%ah with REX (spl)", ins .W8 (.mov (.reg .ah) (.reg (r8 .rsp)))),
  ("%bh with REX.B memory", ins .W8 (.mov (.mem (memR .r8)) (.reg .bh))),
  ("%ch with r9b", ins .W8 (.add (.reg (r8 .r9)) (.reg .ch))),
  ("%rsp as index", ins .W32 (.mov (.reg (r32 .rax)) (.regOrMem (.mem
    { base := some (.reg .rax), idx := some ⟨.rsp, .W16⟩ })))),
  ("%rsp as index, no base", ins .W32 (.mov (.reg (r32 .rax)) (.regOrMem (.mem
    { base := none, idx := some ⟨.rsp, .W8⟩ })))),
  ("8-bit lea", ins .W8 (.lea (r8 .rax) (memR .rbx))),
  ("8-bit cmov", ins .W8 (.cmovcc .z (r8 .rax) (.reg (r8 .rbx)))),
  ("memory-to-memory mov", ins .W32 (.mov (.mem (memR .rax)) (.regOrMem (.mem (memR .rbx))))),
  ("memory-to-memory add", ins .W64 (.add (.mem (memR .rax)) (.regOrMem (.mem (memR .rbx))))),
  ("lock on a register destination", ins .W32 (.add (.reg (r32 .rax)) (.reg (r32 .rbx))) (lock := true)),
  ("lock on cmp", ins .W32 (.cmp (.mem (memR .rax)) (.reg (r32 .rbx))) (lock := true)),
  ("lock on mov", ins .W32 (.mov (.mem (memR .rax)) (.reg (r32 .rbx))) (lock := true)),
  ("lock on test", ins .W32 (.test (.mem (memR .rax)) (.reg (r32 .rbx))) (lock := true)),
  ("lock on lea", ins .W64 (.lea (r64 .rax) (memR .rbx)) (lock := true)),
  ("lock on xadd to a register", ins .W64 (.xadd (.reg (r64 .rax)) (r64 .rbx)) (lock := true)),
  ("8-bit immediate out of range", ins .W8 (.mov (.reg (r8 .rax)) (.imm (i64 256)))),
  ("8-bit immediate -256", ins .W8 (.mov (.reg (r8 .rax)) (.imm (i64 (-256))))),
  ("16-bit immediate -65536", ins .W16 (.add (.reg (.low .rax .W16)) (.imm (i64 (-65536))))),
  ("32-bit immediate -2^32", ins .W32 (.mov (.reg (r32 .rax)) (.imm (i64 (-2 ^ 32))))),
  ("pshufd selector -129", sse (.pshufd (.avx (.xmm .mm0)) (.avx (.xmm .mm1)) (i64 (-129)))),
  ("32-bit lea displacement 2^32", ins .W32 (.lea (r32 .rcx)
    { base := some (.reg .rax), idx := none, disp := i64 (2 ^ 32) })),
  ("16-bit lea displacement -2^32", ins .W16 (.lea (.low .rcx .W16)
    { base := some (.reg .rax), idx := none, disp := i64 (-2 ^ 32) })),
  ("32-bit address displacement -2^32", ins .W32 (.mov (.reg (r32 .rbx)) (.regOrMem (.mem
    { base := some (.reg .rax), idx := none, disp := i64 (-2 ^ 32) }))) (aw := .W32)),
  ("16-bit immediate out of range", ins .W16 (.add (.reg (.low .rax .W16)) (.imm (i64 65536)))),
  ("32-bit immediate out of range", ins .W32 (.mov (.reg (r32 .rax)) (.imm (i64 (2 ^ 32))))),
  ("64-bit add immediate beyond imm32", ins .W64 (.add (.reg (r64 .rax)) (.imm (i64 (2 ^ 31))))),
  ("64-bit store immediate beyond imm32", ins .W64 (.mov (.mem (memR .rax)) (.imm (i64 (2 ^ 31))))),
  ("64-bit push immediate beyond imm32", ins .W64 (.push (.imm (i64 (-2 ^ 31 - 1))))),
  -- `Int64` min and max outside `movabs` (issue #39: the boundary values at every width).
  ("64-bit add immediate -2^31 - 1", ins .W64 (.add (.reg (r64 .rax)) (.imm (i64 (-2 ^ 31 - 1))))),
  ("64-bit add immediate -2^63", ins .W64 (.add (.reg (r64 .rax)) (.imm (i64 (-2 ^ 63))))),
  ("64-bit add immediate 2^63 - 1", ins .W64 (.add (.reg (r64 .rax)) (.imm (i64 (2 ^ 63 - 1))))),
  ("64-bit store immediate -2^63", ins .W64 (.mov (.mem (memR .rbx)) (.imm (i64 (-2 ^ 63))))),
  ("64-bit store immediate 2^63 - 1", ins .W64 (.mov (.mem (memR .rbx)) (.imm (i64 (2 ^ 63 - 1))))),
  ("64-bit push immediate -2^63", ins .W64 (.push (.imm (i64 (-2 ^ 63))))),
  ("64-bit imul immediate 2^63 - 1", ins .W64 (.imul (some (.reg (r64 .rcx))) (.reg (r64 .rdx)) (.imm (i64 (2 ^ 63 - 1))))),
  ("64-bit test immediate -2^63", ins .W64 (.test (.reg (r64 .rsi)) (.imm (i64 (-2 ^ 63))))),
  ("32-bit mov immediate -2^63", ins .W32 (.mov (.reg (r32 .rax)) (.imm (i64 (-2 ^ 63))))),
  ("32-bit mov immediate 2^63 - 1", ins .W32 (.mov (.reg (r32 .rax)) (.imm (i64 (2 ^ 63 - 1))))),
  ("16-bit mov immediate -2^63", ins .W16 (.mov (.reg (.low .rax .W16)) (.imm (i64 (-2 ^ 63))))),
  ("8-bit mov immediate 2^63 - 1", ins .W8 (.mov (.reg (r8 .rax)) (.imm (i64 (2 ^ 63 - 1))))),
  ("8-bit mov immediate -2^63", ins .W8 (.mov (.reg (r8 .rax)) (.imm (i64 (-2 ^ 63))))),
  ("shift count out of range", ins .W32 (.shl (.reg (r32 .rax)) (.imm8 (i64 256)))),
  ("negative shift count", ins .W32 (.shl (.reg (r32 .rax)) (.imm8 (i64 (-1))))),
  ("64-bit lea with an unsigned 32-bit displacement", ins .W64 (.lea (r64 .rcx)
    { base := some (.reg .rax), idx := none, disp := i64 0xFFFFFFFF })),
  ("displacement beyond 32 bits", ins .W32 (.mov (.reg (r32 .rax)) (.regOrMem (.mem
    { base := some (.reg .rax), idx := none, disp := i64 (2 ^ 31) })))),
  ("lea with a segment override", ins .W64 (.lea (r64 .rax) { base := some (.reg .rbx), idx := none, seg := some .fs })),
  ("16-bit address size", ins .W32 (.mov (.reg (r32 .rax)) (.regOrMem (.mem (memR .rbx)))) (aw := .W16)),
  ("%rip with an index", ins .W32 (.mov (.reg (r32 .rax)) (.regOrMem (.mem
    { base := some .rip, idx := some ⟨.rbx, .W8⟩ })))),
  ("8-bit imul", ins .W8 (.imul none (.reg (r8 .rax)) (.regOrMem (.reg (r8 .rbx))))),
  ("8-bit popcnt", ins .W8 (.popcnt (r8 .rax) (.reg (r8 .rbx)))),
  ("8-bit bsf", ins .W8 (.bsf (r8 .rax) (.reg (r8 .rbx)))),
  ("16-bit bswap", ins .W16 (.bswap (.low .rax .W16))),
  ("32-bit push", ins .W32 (.push (.reg (r32 .rax)))),
  ("32-bit pop", ins .W32 (.pop (.reg (r32 .rax)))),
  ("movzx from 32 bits", ins .W64 (.movzx (.reg (r64 .rax)) (.reg (r32 .rbx)))),
  ("16-bit setcc", ins .W16 (.setcc .z (.reg (.low .rax .W16)))),
  ("8-bit shld", ins .W8 (.shld (.reg (r8 .rax)) (r8 .rbx) .cl)),
  ("8-bit btc", ins .W8 (.btc (.reg (r8 .rax)) (.reg (r8 .rbx)))),
  ("8-bit bt", ins .W8 (.bt (.reg (r8 .rax)) (.reg (r8 .rbx)))),
  ("lock bt", ins .W32 (.bt (.mem (memR .rax)) (.reg (r32 .rbx))) (lock := true)),
  ("lock bt with an immediate", ins .W32 (.bt (.mem (memR .rax)) (.imm (i64 1))) (lock := true)),
  ("lock bts to a register", ins .W32 (.bts (.reg (r32 .rax)) (.reg (r32 .rbx))) (lock := true)),
  ("bt offset 256", ins .W32 (.bt (.reg (r32 .rax)) (.imm (i64 256)))),
  ("negative btr offset", ins .W64 (.btr (.reg (r64 .rax)) (.imm (i64 (-1))))),
  ("notrack on a direct jmp", ins .W64 (.jmp (.rel (ripRel sym)) true)),
  ("notrack on a direct call", ins .W64 (.call (.rel (ripRel sym)) true)),
  ("notrack with a segment override", ins .W64 (.jmp (.mem { memR .rax with seg := some .fs }) true)),
  ("notrack call with a segment override", ins .W64 (.call (.mem { memR .r8 with seg := some .gs, disp := i64 8 }) true)),
  ("@tpoff in a zero-extended 32-bit immediate", ins .W32 (.mov (.reg (r32 .rax)) (.imm (.sym .tpoff "tls")))),
  ("@dtpoff in a zero-extended 32-bit immediate", ins .W32 (.add (.reg (r32 .rbx)) (.imm (.sym .dtpoff "tls")))),
  ("@tpoff in a 16-bit immediate", ins .W16 (.mov (.reg (.low .rax .W16)) (.imm (.sym .tpoff "tls")))),
  ("@tpoff in an 8-bit immediate", ins .W8 (.add (.reg (r8 .rax)) (.imm (.sym .tpoff "tls")))),
  ("@tpoff in a 16-bit push", ins .W16 (.push (.imm (.sym .tpoff "tls")))),
  ("@tpoff as a bit offset", ins .W32 (.bt (.reg (r32 .rax)) (.imm (.sym .tpoff "tls")))),
  ("@tpoff as a shift count", ins .W64 (.shl (.reg (r64 .rax)) (.imm8 (.sym .tpoff "tls")))),
  ("@tpoff in a 32-bit lea", ins .W32 (.lea (r32 .rcx) { base := some (.reg .rax), idx := none, disp := .sym .tpoff "tls" })),
  ("@tpoff at a 32-bit address size", ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem
    { base := none, idx := none, disp := .sym .tpoff "tls", seg := some .fs }))) (aw := .W32)),
  ("@dtpoff with a 32-bit base", ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem
    { base := some (.reg .rax), idx := none, disp := .sym .dtpoff "tls" }))) (aw := .W32)),
  ("@tpoff relative to %rip", ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := .sym .tpoff "tls" })))),
  ("@gottpoff in an SSE instruction", sse (.movdqu (.avx (.xmm .mm1)) (.mem
    { base := some .rip, idx := none, disp := ripRel (.sym .gottpoff "tls") }))),
  ("@tlsld in an SSE instruction", sse (.movIn .W64 (.xmm .mm9) (.mem
    { base := some .rip, idx := none, disp := ripRel (.sym .tlsld "tls") }))),
  ("jmp to @GOTPCREL", ins .W64 (.jmp (.rel (ripRel (.sym .got "ext"))) false)),
  ("jmp to @GOTPCREL with an addend", ins .W64 (.jmp (.rel (ripRel (.add (.sym .got "ext") (i64 4)))) false)),
  ("cbw at 8 bits", ins .W8 .cbw),
  ("cwd at 8 bits", ins .W8 .cwd),
  ("leave at 32 bits", ins .W32 .leave),
  ("movaps with ymm registers", .avx .W64 .W256 (.movaps (.avx (.ymm .mm0)) (.avx (.ymm .mm1)))),
  ("movaps with xmm16", sse (.movaps (.avx (.xmm .mm16)) (.avx (.xmm .mm1)))),
  ("movaps memory to memory", sse (.movaps (.mem (memR .rax)) (.mem (memR .rbx)))),
  ("movd with a 16-bit register", .avx .W64 .W128 (.movIn .W16 (.xmm .mm0) (.reg (.low .rax .W16)))),
  ("addps to memory", sse (.addps (.mem (memR .rax)) (.avx (.xmm .mm0)))),
  ("addsd with xmm16", sse (.addsd (.xmm .mm16) (.avx (.xmm .mm1)))),
  ("ucomisd with xmm17 as the source", sse (.ucomisd (.xmm .mm0) (.avx (.xmm .mm17)))),
  ("cvtsi2sd with xmm16", sse (.cvtsi2sd .W32 (.xmm .mm16) (.reg (r32 .rax)))),
  ("cvttss2si from xmm31", sse (.cvttss2si .W64 (r64 .rax) (.avx (.xmm .mm31)))),
  ("cvtsi2sd from a 16-bit register", sse (.cvtsi2sd .W16 (.xmm .mm0) (.reg (.low .rax .W16)))),
  ("cvtsi2ss from an 8-bit register", sse (.cvtsi2ss .W8 (.xmm .mm0) (.reg (.low .rax .W8)))),
  ("cvttsd2si to a 16-bit register", sse (.cvttsd2si .W16 (.low .rax .W16) (.avx (.xmm .mm0)))),
  ("cvttss2si to an 8-bit register", sse (.cvttss2si .W8 (.low .rax .W8) (.avx (.xmm .mm0)))),
  ("@gottpoff in cvtsi2sd", sse (.cvtsi2sd .W64 (.xmm .mm0) (.mem
    { base := some .rip, idx := none, disp := ripRel (.sym .gottpoff "tls") }))),
  ("@tlsld in ucomisd", sse (.ucomisd (.xmm .mm3) (.mem
    { base := some .rip, idx := none, disp := ripRel (.sym .tlsld "tls") }))),
  ("@gottpoff in cvttsd2si", sse (.cvttsd2si .W32 (r32 .rax) (.mem
    { base := some .rip, idx := none, disp := ripRel (.sym .gottpoff "tls") }))),
  ("16-bit adcx", ins .W16 (.adcx (.low .rax .W16) (.reg (.low .rbx .W16)))),
  ("8-bit adox", ins .W8 (.adox (r8 .rax) (.reg (r8 .rbx)))),
  ("lock adcx", ins .W32 (.adcx (r32 .rax) (.mem (memR .rbx))) (lock := true)),
  ("16-bit mulx", ins .W16 (.mulx (.low .rax .W16) (.low .rbx .W16) (.reg (.low .rcx .W16)))),
  ("16-bit shlx", ins .W16 (.shlx (.low .rax .W16) (.reg (.low .rbx .W16)) (.low .rcx .W16))),
  ("8-bit sarx", ins .W8 (.sarx (r8 .rax) (.reg (r8 .rbx)) (r8 .rcx))),
  ("16-bit rorx", ins .W16 (.rorx (.low .rax .W16) (.reg (.low .rbx .W16)) (i64 1))),
  ("rorx selector 256", ins .W32 (.rorx (r32 .rax) (.reg (r32 .rbx)) (i64 256))),
  ("rorx selector -129", ins .W64 (.rorx (r64 .rax) (.reg (r64 .rbx)) (i64 (-129)))),
  ("lock shrx", ins .W64 (.shrx (r64 .rax) (.mem (memR .rbx)) (r64 .rcx)) (lock := true)),
  ("@gottpoff in mulx", ins .W64 (.mulx (r64 .rax) (r64 .rbx) (.mem
    { base := some .rip, idx := none, disp := ripRel (.sym .gottpoff "tls") }))),
  ("@tlsld in shlx", ins .W64 (.shlx (r64 .rdi) (.mem
    { base := some .rip, idx := none, disp := ripRel (.sym .tlsld "tls") }) (r64 .rcx))),
  ("@gottpoff in rorx", ins .W32 (.rorx (r32 .rax) (.mem
    { base := some .rip, idx := none, disp := ripRel (.sym .gottpoff "tls") }) (i64 1))),
  ("@gottpoff in vfmadd231sd", sse (.vfmadd231sd (.xmm .mm0) (.xmm .mm1) (.mem (tlsRip .gottpoff)))),
  ("@tlsld in vfnmsub213ss", sse (.vfnmsub213ss (.xmm .mm9) (.xmm .mm2) (.mem (tlsRip .tlsld 4)))),
  -- 2.41 rejects these too (TLS relocations in SSE instructions).
  ("@gottpoff in movdqu", sse (.movdqu (.avx (.xmm .mm1)) (.mem (tlsRip .gottpoff)))),
  ("@tlsld in movdqu", sse (.movdqu (.avx (.xmm .mm1)) (.mem (tlsRip .tlsld)))),
  ("@tpoff as the rorx selector", ins .W64 (.rorx (r64 .rax) (.reg (r64 .rbx)) (.sym .tpoff "tls")))
]

/-- Unencodable forms that GNU `as` 2.46 rejects and 2.41 accepts: the PC-relative TLS modifiers
outside their psABI forms (`Encode.tlsForm`). The runner's `as`, 2.46, is the authority, and the
encoder refuses what either version rejects; the encoding oracle checks that `as` rejects these
from 2.46 on. (2.41 already rejected `@gottpoff` and `@tlsld` in SSE and VEX instructions: those
are in `unencodable`.) -/
def unencodable246 : List (String × Instr) := [
  ("@gottpoff in adcx", ins .W64 (.adcx (r64 .r11) (.mem (tlsRip .gottpoff)))),
  ("@gottpoff in adox", ins .W32 (.adox (r32 .rax) (.mem (tlsRip .gottpoff 8)))),
  ("@gottpoff in a 32-bit lea", ins .W32 (.lea (r32 .rdi) (tlsRip .gottpoff))),
  ("@gottpoff in a 64-bit lea", ins .W64 (.lea (r64 .rax) (tlsRip .gottpoff))),
  ("@gottpoff in a 32-bit load", ins .W32 (.mov (.reg (r32 .rax)) (.regOrMem (.mem (tlsRip .gottpoff))))),
  ("@gottpoff in an 8-bit load", ins .W8 (.mov (.reg (r8 .r9)) (.regOrMem (.mem (tlsRip .gottpoff))))),
  ("@gottpoff in a store", ins .W64 (.mov (.mem (tlsRip .gottpoff)) (.reg (r64 .rcx)))),
  ("@gottpoff in an add to memory", ins .W64 (.add (.mem (tlsRip .gottpoff)) (.reg (r64 .rbx)))),
  ("@gottpoff in a 16-bit add", ins .W16 (.add (.reg (.low .rdx .W16)) (.regOrMem (.mem (tlsRip .gottpoff))))),
  ("@gottpoff in cmp", ins .W64 (.cmp (.reg (r64 .rax)) (.regOrMem (.mem (tlsRip .gottpoff))))),
  ("@gottpoff in xor", ins .W64 (.xor (.reg (r64 .r12)) (.regOrMem (.mem (tlsRip .gottpoff 4))))),
  ("@gottpoff in test", ins .W64 (.test (.mem (tlsRip .gottpoff)) (.reg (r64 .rsi)))),
  ("@gottpoff in imul", ins .W64 (.imul none (.reg (r64 .rax)) (.regOrMem (.mem (tlsRip .gottpoff))))),
  ("@gottpoff in movsx", ins .W64 (.movsx (.reg (r64 .rax)) (.mem (tlsRip .gottpoff)) (w' := .W32))),
  ("@gottpoff in push", ins .W64 (.push (.regOrMem (.mem (tlsRip .gottpoff))))),
  ("@gottpoff in an indirect call", ins .W64 (.call (.mem (tlsRip .gottpoff)) false)),
  ("@gottpoff in lock cmpxchg", ins .W64 (.cmpxchg (.mem (tlsRip .gottpoff)) (r64 .rcx)) (lock := true)),
  ("@gottpoff in prefetch", ins .W64 (.prefetch .t0 (tlsRip .gottpoff))),
  ("@gottpoff relative to %eip", ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (tlsRip .gottpoff)))) (aw := .W32)),
  ("@gottpoff in an add relative to %eip", ins .W64 (.add (.reg (r64 .rax)) (.regOrMem (.mem (tlsRip .gottpoff)))) (aw := .W32)),
  ("jmp to @gottpoff", ins .W64 (.jmp (.rel (ripRel (.sym .gottpoff "tls"))) false)),
  ("call to @gottpoff", ins .W64 (.call (.rel (ripRel (.sym .gottpoff "tls"))) false)),
  ("@tlsgd into %rax", ins .W64 (.lea (r64 .rax) (tlsRip .tlsgd))),
  ("@tlsgd into %edi", ins .W32 (.lea (r32 .rdi) (tlsRip .tlsgd))),
  ("@tlsgd in a 16-bit lea", ins .W16 (.lea (.low .rdi .W16) (tlsRip .tlsgd))),
  ("@tlsgd relative to %eip", ins .W64 (.lea (r64 .rdi) (tlsRip .tlsgd)) (aw := .W32)),
  ("@tlsgd in a load", ins .W64 (.mov (.reg (r64 .rdi)) (.regOrMem (.mem (tlsRip .tlsgd))))),
  ("@tlsgd in a store", ins .W32 (.mov (.mem (tlsRip .tlsgd)) (.reg (r32 .rcx)))),
  ("@tlsgd in movdqu", sse (.movdqu (.avx (.xmm .mm1)) (.mem (tlsRip .tlsgd)))),
  ("@tlsgd in addsd", sse (.addsd (.xmm .mm0) (.mem (tlsRip .tlsgd 8)))),
  ("@tlsgd in cvtsi2ss", sse (.cvtsi2ss .W64 (.xmm .mm2) (.mem (tlsRip .tlsgd)))),
  ("@tlsgd in rorx", ins .W64 (.rorx (r64 .rax) (.mem (tlsRip .tlsgd)) (i64 3))),
  ("@tlsgd in vfmsub132sd", sse (.vfmsub132sd (.xmm .mm0) (.xmm .mm1) (.mem (tlsRip .tlsgd)))),
  ("@tlsgd in an indirect jmp", ins .W64 (.jmp (.mem (tlsRip .tlsgd)) false)),
  ("call to @tlsgd", ins .W64 (.call (.rel (ripRel (.sym .tlsgd "tls"))) false)),
  ("@tlsld into %rsi", ins .W64 (.lea (r64 .rsi) (tlsRip .tlsld))),
  ("@tlsld relative to %eip", ins .W64 (.lea (r64 .rdi) (tlsRip .tlsld 4)) (aw := .W32)),
  ("@tlsld in a load", ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (tlsRip .tlsld))))),
  ("@tlsld in an add", ins .W64 (.add (.reg (r64 .rdi)) (.regOrMem (.mem (tlsRip .tlsld))))),
  ("@tlsld in adcx", ins .W64 (.adcx (r64 .rax) (.mem (tlsRip .tlsld)))),
  ("jmp to @tlsld", ins .W64 (.jmp (.rel (ripRel (.sym .tlsld "tls"))) false)),
  -- Outside a `%rip`-relative displacement (which `lower` refuses before `modifierCheck`).
  ("@gottpoff as an immediate", ins .W64 (.mov (.reg (r64 .rax)) (.imm (.sym .gottpoff "tls")))),
  ("@gottpoff+8 as an add immediate", ins .W64 (.add (.reg (r64 .rax)) (.imm (.add (.sym .gottpoff "tls") (i64 8))))),
  ("@tlsgd as a push immediate", ins .W64 (.push (.imm (.sym .tlsgd "tls")))),
  ("@tlsld+4 as an immediate", ins .W64 (.mov (.reg (r64 .rdi)) (.imm (.add (.sym .tlsld "tls") (i64 4))))),
  ("@gottpoff with a base register", ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (memE' .rax (.sym .gottpoff "tls")))))),
  ("@gottpoff with a base and an index", ins .W64 (.add (.reg (r64 .rax)) (.regOrMem (.mem
    { base := some (.reg .rax), idx := some ⟨.rcx, .W8⟩, disp := .add (.sym .gottpoff "tls") (i64 8) })))),
  ("@tlsgd with a base register", ins .W64 (.lea (r64 .rdi) (memE' .rbx (.sym .tlsgd "tls")))),
  ("@tlsld as an absolute address", ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem
    { base := none, idx := none, disp := .sym .tlsld "tls" }))))

]

/-- Forms GNU `as` accepts but the encoder refuses as unencodable: negated operand-size
immediates, which `as` truncates silently but encodes with a field wider than their value needs
(`Encode.fitsImm`). -/
def refused : List (String × Instr) := [
  ("8-bit immediate -129 (negated)", ins .W8 (.mov (.reg (r8 .rax)) (.imm (i64 (-129))))),
  ("16-bit immediate -65535 (negated)", ins .W16 (.add (.reg (.low .rax .W16)) (.imm (i64 (-65535))))),
  ("16-bit immediate -32769 (negated)", ins .W16 (.mov (.reg (.low .rax .W16)) (.imm (i64 (-32769))))),
  ("32-bit immediate -2^31 - 1 (negated)", ins .W32 (.add (.reg (r32 .r15)) (.imm (i64 (-2 ^ 31 - 1))))),
  ("32-bit immediate -4294967295 (negated)", ins .W32 (.add (.reg (r32 .r15)) (.imm (i64 (-4294967295)))))
]

/-- Forms that need a CPU feature, as `(feature, instruction)`. -/
def featureGated : List (Feature × Instr) := [
  (.popcnt, ins .W32 (.popcnt (r32 .rax) (.reg (r32 .rbx)))),
  (.popcnt, ins .W16 (.popcnt (.low .rax .W16) (.mem (memR .rbx)))),
  (.lzcnt, ins .W64 (.lzcnt (r64 .rax) (.reg (r64 .r9)))),
  (.bmi1, ins .W64 (.tzcnt (r64 .rax) (.reg (r64 .rbx)))),
  (.cx16, ins .W64 (.cmpxchg16b (memR .rdi)) (lock := true)),
  (.adx, ins .W64 (.adcx (r64 .rax) (.reg (r64 .rbx)))),
  (.adx, ins .W32 (.adox (r32 .rax) (.mem (memR .r9)))),
  (.bmi2, ins .W64 (.mulx (r64 .rax) (r64 .rbx) (.reg (r64 .rcx)))),
  (.bmi2, ins .W32 (.rorx (r32 .rax) (.reg (r32 .rbx)) (i64 3))),
  (.bmi2, ins .W64 (.shlx (r64 .rax) (.reg (r64 .rbx)) (r64 .rcx))),
  (.bmi2, ins .W32 (.sarx (r32 .r8) (.mem (memR .rsp)) (r32 .r15))),
  (.bmi2, ins .W64 (.shrx (r64 .rax) (.reg (r64 .r12)) (r64 .rcx))),
  (.fma, sse (.vfmadd132ss (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2)))),
  (.fma, sse (.vfmsub213sd (.xmm .mm8) (.xmm .mm15) (.mem (memR .r13)))),
  (.fma, sse (.vfnmadd231sd (.xmm .mm4) (.xmm .mm5) (.avx (.xmm .mm14)))),
  (.fma, sse (.vfnmsub231ss (.xmm .mm7) (.xmm .mm6) (.mem (memR .rsp))))
]

/-- Forms outside the supported set (GNU `as` accepts them). -/
def unsupported : List (String × Instr) := [
  ("vmovdqu (AVX)", .avx .W64 .W256 (.vmovdqu (.avx (.ymm .mm0)) (.avx (.ymm .mm1)))),
  ("vzeroupper (AVX)", .avx .W64 .W128 .vzeroupper),
  ("vfmadd231ss with xmm16 (EVEX, AVX-512)", sse (.vfmadd231ss (.xmm .mm16) (.xmm .mm1) (.avx (.xmm .mm2)))),
  ("vfmsub132sd with xmm31 as src2 (EVEX, AVX-512)", sse (.vfmsub132sd (.xmm .mm0) (.xmm .mm31) (.avx (.xmm .mm2)))),
  ("vfnmadd213ss with xmm17 as src3 (EVEX, AVX-512)", sse (.vfnmadd213ss (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm17)))),
  ("vpaddd (AVX-512)", .avx .W64 .W512 (.vpaddd (.avx (.zmm .mm0)) (.avx (.zmm .mm1)) (.avx (.zmm .mm2)))),
  ("pshufb (SSSE3)", sse (.pshufb (.avx (.xmm .mm0)) (.avx (.xmm .mm1)))),
  ("pblendw (SSE4.1)", sse (.pblendw (.avx (.xmm .mm0)) (.avx (.xmm .mm1)) (i64 3))),
  ("sha256msg1 (SHA)", sse (.sha256msg1 (.avx (.xmm .mm0)) (.avx (.xmm .mm1)))),
  (".align padding", ins .W64 (.nopalign 16 none)),
  ("a label difference as an immediate", ins .W64 (.mov (.reg (r64 .rax)) (.imm (.sub (.label "a") (.label "b"))))),
  ("movsx to the same width", ins .W32 (.movsx (.reg (r32 .rax)) (.reg (r32 .rbx)))),
  ("movzx to the same width", ins .W16 (.movzx (.reg (.low .rax .W16)) (.reg (.low .rbx .W16)))),
  ("a @GOTPCREL load with %fs", ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := ripRel (.sym .got "ext"), seg := some .fs })))),
  ("a 16-bit @GOTPCREL load with %fs", ins .W16 (.mov (.reg (.low .rax .W16)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := ripRel (.sym .got "ext"), seg := some .fs })))),
  ("a @GOTPCREL+8 load with %gs", ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := ripRel (.add (.sym .got "ext") (i64 8)), seg := some .gs })))),
  ("a @GOTPCREL store with %fs", ins .W32 (.mov (.mem
    { base := some .rip, idx := none, disp := ripRel (.sym .got "ext"), seg := some .fs }) (.reg (r32 .rcx)))),
  ("a @GOTPCREL indirect call with %gs", ins .W64 (.call (.mem
    { base := some .rip, idx := none, disp := ripRel (.sym .got "ext"), seg := some .gs }) false)),
  -- `as` 2.41 gives it `R_X86_64_GOTPCREL`, 2.46 `R_X86_64_GOTPCRELX`.
  ("a 64-bit push of a GOT slot", ins .W64 (.push (.regOrMem (.mem
    { base := some .rip, idx := none, disp := ripRel (.sym .got "ext") })))),
  ("a 64-bit push of a GOT slot, %eip-relative", ins .W64 (.push (.regOrMem (.mem
    { base := some .rip, idx := none, disp := ripRel (.add (.sym .got "ext") (i64 8)) }))) (aw := .W32)),
  ("a @gottpoff load with %fs", ins .W64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem { tlsRip .gottpoff with seg := some .fs })))),
  ("a @gottpoff add with %gs", ins .W64 (.add (.reg (r64 .r9)) (.regOrMem (.mem { tlsRip .gottpoff 8 with seg := some .gs }))))
]

end Encoding
