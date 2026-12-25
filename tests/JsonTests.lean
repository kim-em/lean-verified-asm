/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm
import AArch64Asm.Driver
import Encoding.Cases
import JumpSample
import ProgramTests
import JsonProbes

/-!
# JSON format and phase-safe API tests

* `allInstrs`: one instance of every constructor of Kraken's `Operation` and `AvxOperation`
  (every operand kind in some position), so the generated programs cover the whole instruction
  encoding; `tests/json/run.py` validates their JSON against the schema.
* `samples`: generated programs (instruction coverage, the encoding oracle's instances, the
  checker's sample program, jump tables and constant pools in every code model and CET mode),
  each with the CLI flags for its target and whether it should pass `check`.
* `failures`: the text-level round trip (`Program.fromJsonString ∘ Program.toJsonString`) on
  every sample (the `Json`-level round trip is the theorem `JsonFmt.fromJson_toJson`; with it,
  equal re-encodings mean equal programs), that checkable samples pass `check` for their target
  and the others are refused, version refusal, and determinism: the same program built twice
  (constant-pool interning included) prints byte-identical text, and pool labels follow first
  use, duplicates sharing the first label.
-/

open X86Asm VerifiedAsm X86Asm.Const JumpSample

namespace JsonTests

/-! ## The x86-64 functions' names

With `X86Asm` and `VerifiedAsm` both open (above), `Program.toJson` and the rest name only the
x86-64 functions: the core's generic ones are `Program.encodeJson`, `decodeJson`, … . These
elaborate only while that stays so. -/

example (p : X86Asm.Program) : Lean.Json := Program.toJson p
example (p : X86Asm.Program) : Except String String := Program.toJsonString p
example (j : Lean.Json) : Except String X86Asm.Program := Program.fromJsonRaw j
example (j : Lean.Json) : Except String X86Asm.Program := Program.fromJson j
example (s : String) : Except String X86Asm.Program := Program.fromJsonString s
example (p : X86Asm.Program) : Program.fromJson (Program.toJson p) = .ok p :=
  JsonFmt.fromJson_toJson p

-- The x86-64 functions unfold as they did before the format moved to the core: `fromJson` to
-- `fromJsonRaw`, and the text functions to `toJson`/`fromJson`. They agree with the core's.
example (j : Lean.Json) (p : X86Asm.Program) (h : Program.fromJsonRaw j = .ok p) :
    Program.fromJson j = .ok p := by
  unfold Program.fromJson
  rw [h]
  rfl
example (p q : X86Asm.Program) (h : p.toJson = q.toJson) : p.toJsonString = q.toJsonString := by
  unfold Program.toJsonString
  rw [h]
example (s : String) (j : Lean.Json) (hs : Lean.Json.parse s = .ok j)
    (p : X86Asm.Program) (h : Program.fromJson j = .ok p) : Program.fromJsonString s = .ok p := by
  unfold Program.fromJsonString
  rw [hs]
  exact h
-- `toJson` and `fromJsonRaw` unfold to the core's functions; their bodies over x86-64 are the
-- equations `Program.toJson_eq` and `Program.fromJsonRaw_eq`.
example (p q : X86Asm.Program) (hf : p.files = q.files) (hy : p.symbols = q.symbols)
    (hs : p.sections = q.sections) : p.toJson = q.toJson := by
  rw [Program.toJson_eq, Program.toJson_eq, hf, hy, hs]
example (j : Lean.Json) (e : String) (h : JsonFmt.checkVersion j = .error e) :
    Program.fromJsonRaw j = .error e := by
  rw [Program.fromJsonRaw_eq, h]
  rfl
example (p : X86Asm.Program) : p.toJsonString = VerifiedAsm.Program.encodeJsonString p := rfl
example (s : String) :
    Program.fromJsonString s = VerifiedAsm.Program.decodeJsonString x86_64 s := rfl
example (j : Lean.Json) : Program.fromJson j = VerifiedAsm.Program.decodeJson x86_64 j := rfl

/-! ## Every instruction constructor -/

def mem : AddrExpr := { base := some (.reg .rbx), idx := some ⟨.rcx, .W32⟩, disp := .int64 (-8) }
def ripMem : AddrExpr :=
  { base := some .rip, idx := none, disp := .sub (.add (.label "data") (.int64 4)) .after_current_instruction }
def fsMem : AddrExpr := { base := none, idx := none, disp := .sym .tpoff "tls", seg := some .fs }
def gsMem : AddrExpr := { base := some (.reg .rax), idx := none, seg := some .gs }

def r (x : Reg64) (w : Width := .W64) : Reg w := .low x w
def rm (x : Reg64) (w : Width := .W64) : RegOrMem w := .reg (.low x w)
def m {w} (a : AddrExpr := mem) : RegOrMem w := .mem a
def imm {w} (v : Int) : Operand w := .imm (.int64 (Int64.ofInt v))
def x (n : RegMm) : AvxReg .W128 := .xmm n
def vx (n : RegMm) : AvxRegOrMem .W128 := .avx (.xmm n)
def vy (n : RegMm) : AvxRegOrMem .W256 := .avx (.ymm n)
def vm {w} : AvxRegOrMem w := .mem mem

def reg (w : Width) (op : Operation w) (aw : Width := .W64) (lock := false) : Instr :=
  .regular aw w op lock

def vec (w : AvxWidth) (op : AvxOperation w) (aw : Width := .W64) : Instr := .avx aw w op

def allRegular : List Instr := [
  reg .W64 (.mov (rm .rax) (imm (-5))), reg .W32 (.mov (m ripMem) (.reg (r .r9 .W32))),
  reg .W64 (.movsx (rm .rax) (rm .rcx .W8)), reg .W32 (.movzx (rm .rdx .W32) (m (w := .W16))),
  reg .W64 (.push (imm 1)), reg .W64 (.pop (rm .r12)), reg .W64 .leave,
  reg .W8 (.setcc .ge (.reg .ah)), reg .W32 (.cmovcc .nz (r .rax .W32) (m fsMem)),
  reg .W16 .cbw, reg .W64 .cwd, reg .W64 (.movs true), reg .W8 (.stos false),
  reg .W64 (.lea (r .rax) gsMem), reg .W64 (.add (m) (imm 7)) (lock := true),
  reg .W64 (.adc (rm .rax) (.mem mem)), reg .W64 (.adcx (r .rax) (rm .rbx)),
  reg .W32 (.adox (r .rax .W32) (m)), reg .W16 (.inc (rm .rax .W16)), reg .W64 (.dec m),
  reg .W8 (.neg (rm .rsi .W8)), reg .W64 (.sub (rm .rsp) (imm 16)),
  reg .W64 (.sbb (rm .rax) (.reg (r .r15))), reg .W64 (.cmp (rm .rax) (imm 0)),
  reg .W64 (.mul (rm .rcx)), reg .W64 (.mulx (r .rax) (r .rdx) (rm .rcx)),
  reg .W64 (.imul1 m), reg .W64 (.imul (some (rm .rax)) (rm .rbx) (imm 3)),
  reg .W64 (.imul none (rm .rbx) (.reg (r .rcx))), reg .W32 (.div (rm .rcx .W32)),
  reg .W64 (.idiv m), reg .W64 (.test (rm .rax) (imm 255)), reg .W64 (.and (rm .rax) (imm 1)),
  reg .W64 (.not (rm .rax)), reg .W64 (.or (rm .rax) (.mem ripMem)),
  reg .W64 (.xor (rm .rax .W64) (.reg (r .rax))), reg .W64 (.shl (rm .rax) .cl),
  reg .W64 (.shr (rm .rax) (.imm8 (.int64 3))), reg .W64 (.sar m .cl),
  reg .W64 (.shld (rm .rax) (r .rbx) .cl), reg .W32 (.shrd (rm .rax .W32) (r .rbx .W32) (.imm8 (.int64 4))),
  reg .W64 (.rol (rm .rax) .cl), reg .W64 (.ror (rm .rax) (.imm8 (.int64 1))),
  reg .W64 (.rcl (rm .rax) .cl), reg .W64 (.rcr (rm .rax) .cl), reg .W64 (.bswap (r .rax)),
  reg .W64 (.tzcnt (r .rax) (rm .rbx)), reg .W64 (.lzcnt (r .rax) (rm .rbx)),
  reg .W64 (.bsf (r .rax) (rm .rbx)), reg .W64 (.bsr (r .rax) m), reg .W64 (.popcnt (r .rax) (rm .rbx)),
  reg .W64 (.bt (rm .rax) (imm 3)), reg .W64 (.bts m (imm 63)) (lock := true),
  reg .W64 (.btr (rm .rax) (.reg (r .rcx))), reg .W64 (.btc (rm .rax) (imm 2)),
  reg .W64 (.xchg m (r .rax)), reg .W64 (.xadd m (r .rax)) (lock := true),
  reg .W32 (.cmpxchg m (r .rcx .W32)), reg .W64 (.cmpxchg16b mem) (lock := true),
  reg .W64 (.rorx (r .rax) (rm .rbx) (.int64 7)), reg .W64 (.shlx (r .rax) (rm .rbx) (r .rcx)),
  reg .W64 (.shrx (r .rax) m (r .rcx)), reg .W32 (.sarx (r .rax .W32) (rm .rbx .W32) (r .rcx .W32)),
  reg .W64 .cld, reg .W64 .std, reg .W64 (.jcc .be ".Ltarget"), reg .W64 (.jrcxz ".Ltarget") (aw := .W32),
  reg .W64 (.jmp (.rel (.sub (.label ".Ltarget") .after_current_instruction)) false),
  reg .W64 (.jmp (.reg (r .rax)) true), reg .W64 (.jmp (.mem mem) false),
  reg .W64 (.call (.rel (.sub (.sym .plt "puts") .after_current_instruction)) false),
  reg .W64 (.call (.mem ripMem) true), reg .W64 (.call (.rel (.int64 0)) false),
  reg .W64 .ret, reg .W64 .ud2, reg .W64 .hlt, reg .W64 .endbr64, reg .W64 (.nop 7),
  reg .W64 (.nopalign 16 (some 7)), reg .W64 (.nopalign 8 none), reg .W64 (.prefetch .nta mem),
  reg .W64 .mfence,
  reg .W64 (.mov (rm .rax) (.imm (.sub (.label "a") (.label "b")))),
  reg .W64 (.mov (rm .rax) (.imm (.add (.label "a") (.sub (.int64 9223372036854775807) .before_current_instruction))))]

def allAvx : List Instr := [
  vec .W128 (.movups (vx .mm1) vm), vec .W256 (.vmovups (vy .mm2) vm), vec .W128 (.movaps vm (vx .mm15)),
  vec .W256 (.vmovaps (vy .mm0) (vy .mm1)), vec .W128 (.movapd (vx .mm1) (vx .mm2)),
  vec .W256 (.vmovdqa (vy .mm3) vm), vec .W128 (.subps (vx .mm1) (vx .mm2)),
  vec .W128 (.addps (vx .mm1) vm), vec .W128 (.andps (vx .mm1) (vx .mm2)),
  vec .W128 (.andpd (vx .mm1) (vx .mm2)), vec .W128 (.andnps (vx .mm1) (vx .mm2)),
  vec .W128 (.andnpd (vx .mm1) vm), vec .W128 (.orps (vx .mm1) (vx .mm2)),
  vec .W128 (.orpd (vx .mm1) (vx .mm2)), vec .W128 (.xorps (vx .mm3) (vx .mm3)),
  vec .W128 (.xorpd (vx .mm1) (vx .mm2)), vec .W128 (.movdqu (vx .mm1) vm),
  vec .W128 (.movdqa vm (vx .mm1)), vec .W128 (.paddd (vx .mm1) (vx .mm2)),
  vec .W128 (.pand (vx .mm1) (vx .mm2)), vec .W128 (.pandn (vx .mm1) (vx .mm2)),
  vec .W128 (.por (vx .mm1) (vx .mm2)), vec .W128 (.pxor (vx .mm1) (vx .mm2)),
  vec .W128 (.pshufb (vx .mm1) (vx .mm2)), vec .W128 (.pshufd (vx .mm1) (vx .mm2) (.int64 27)),
  vec .W128 (.palignr (vx .mm1) vm (.int64 4)), vec .W128 (.pblendw (vx .mm1) (vx .mm2) (.int64 15)),
  vec .W128 (.movIn .W32 (x .mm1) (rm .rax .W32)), vec .W128 (.movIn .W64 (x .mm1) m),
  vec .W128 (.movOut .W64 (rm .rax) (x .mm2)), vec .W128 (.movq (x .mm1) (x .mm2)),
  vec .W128 (.movss (vx .mm1) vm), vec .W128 (.movsd vm (vx .mm1)),
  vec .W256 (.vmovdqu (vy .mm1) vm), vec .W128 (.vmovIn .W64 (x .mm1) (rm .rax)),
  vec .W128 (.vmovOut .W32 (rm .rax .W32) (x .mm1)), vec .W128 (.vmovq (x .mm1) (x .mm2)),
  vec .W256 .vzeroupper, vec .W128 (.sha256rnds2 (vx .mm1) (vx .mm2)),
  vec .W128 (.sha256msg1 (vx .mm1) vm), vec .W128 (.sha256msg2 (vx .mm1) (vx .mm2)),
  vec .W512 (.vmovdqu32 (.avx (.zmm .mm31)) vm), vec .W512 (.vmovdqa32 vm (.avx (.zmm .mm16))),
  vec .W256 (.vpaddd (vy .mm1) (vy .mm2) vm), vec .W512 (.vprord (.avx (.zmm .mm1)) (.avx (.zmm .mm2)) (.int64 7)),
  vec .W256 (.vpsrld (vy .mm1) (vy .mm2) (.int64 3)),
  vec .W512 (.vpternlogd (.avx (.zmm .mm1)) (.avx (.zmm .mm2)) vm (.int64 0x96)),
  vec .W256 (.vpshufb (vy .mm1) (vy .mm2) (vy .mm3)),
  vec .W256 (.vshufps (vy .mm1) (vy .mm2) vm (.int64 0x44)),
  vec .W512 (.vpermi2q (.avx (.zmm .mm1)) (.avx (.zmm .mm2)) vm),
  vec .W512 (.vpermi2d (.avx (.zmm .mm1)) (.avx (.zmm .mm2)) (.avx (.zmm .mm3))),
  vec .W512 (.vinserti64x4 (.avx (.zmm .mm1)) (.avx (.zmm .mm2)) (vy .mm3) (.int64 1)),
  vec .W256 (.movss (vx .mm1) (vx .mm2)) (aw := .W32),
  vec .W128 (.addss (x .mm1) (vx .mm2)), vec .W128 (.addsd (x .mm1) vm),
  vec .W128 (.subss (x .mm1) (vx .mm2)), vec .W128 (.subsd (x .mm15) (vx .mm8)),
  vec .W128 (.mulss (x .mm1) vm), vec .W128 (.mulsd (x .mm1) (vx .mm2)),
  vec .W128 (.divss (x .mm1) (vx .mm2)), vec .W128 (.divsd (x .mm1) vm),
  vec .W128 (.sqrtss (x .mm1) (vx .mm2)), vec .W128 (.sqrtsd (x .mm1) (vx .mm2)),
  vec .W128 (.minss (x .mm1) (vx .mm2)), vec .W128 (.minsd (x .mm1) vm),
  vec .W128 (.maxss (x .mm1) (vx .mm2)), vec .W128 (.maxsd (x .mm1) (vx .mm2)),
  vec .W128 (.cvtss2sd (x .mm1) (vx .mm2)), vec .W128 (.cvtsd2ss (x .mm1) vm),
  vec .W128 (.ucomiss (x .mm1) (vx .mm2)), vec .W128 (.ucomisd (x .mm1) vm),
  vec .W128 (.comiss (x .mm1) (vx .mm2)), vec .W128 (.comisd (x .mm1) (vx .mm2)),
  vec .W128 (.cvtsi2ss .W32 (x .mm1) (rm .rax .W32)), vec .W128 (.cvtsi2sd .W64 (x .mm1) m),
  vec .W128 (.cvttss2si .W64 (r .rax) (vx .mm2)), vec .W128 (.cvttsd2si .W32 (r .rax .W32) vm),
  vec .W128 (.vfmadd132ss (x .mm0) (x .mm5) (vx .mm2)), vec .W128 (.vfmadd132sd (x .mm1) (x .mm6) vm),
  vec .W128 (.vfmadd213ss (x .mm2) (x .mm7) (vx .mm2)), vec .W128 (.vfmadd213sd (x .mm3) (x .mm8) vm),
  vec .W128 (.vfmadd231ss (x .mm4) (x .mm9) (vx .mm2)), vec .W128 (.vfmadd231sd (x .mm5) (x .mm10) vm),
  vec .W128 (.vfmsub132ss (x .mm6) (x .mm11) (vx .mm2)), vec .W128 (.vfmsub132sd (x .mm7) (x .mm12) vm),
  vec .W128 (.vfmsub213ss (x .mm8) (x .mm13) (vx .mm2)), vec .W128 (.vfmsub213sd (x .mm9) (x .mm14) vm),
  vec .W128 (.vfmsub231ss (x .mm10) (x .mm15) (vx .mm2)), vec .W128 (.vfmsub231sd (x .mm11) (x .mm0) vm),
  vec .W128 (.vfnmadd132ss (x .mm12) (x .mm1) (vx .mm2)), vec .W128 (.vfnmadd132sd (x .mm13) (x .mm2) vm),
  vec .W128 (.vfnmadd213ss (x .mm14) (x .mm3) (vx .mm2)), vec .W128 (.vfnmadd213sd (x .mm15) (x .mm4) vm),
  vec .W128 (.vfnmadd231ss (x .mm0) (x .mm5) (vx .mm2)), vec .W128 (.vfnmadd231sd (x .mm1) (x .mm6) vm),
  vec .W128 (.vfnmsub132ss (x .mm2) (x .mm7) (vx .mm2)), vec .W128 (.vfnmsub132sd (x .mm3) (x .mm8) vm),
  vec .W128 (.vfnmsub213ss (x .mm4) (x .mm9) (vx .mm2)), vec .W128 (.vfnmsub213sd (x .mm5) (x .mm10) vm),
  vec .W128 (.vfnmsub231ss (x .mm6) (x .mm11) (vx .mm2)), vec .W128 (.vfnmsub231sd (x .mm7) (x .mm12) vm)]

def allInstrs : List Instr := allRegular ++ allAvx

/-! ## Register probes

The schema's `x86_64` branch must refuse exactly the register names the decoder refuses, in
every register position: a general-purpose register of the instruction's `size`, of a
`srcSize` or `dstSize`, or of 64 bits; a vector register of its `vsize` or of a fixed width; a
memory base or index register. `registerProbes` (`JsonProbes.probesOf`) changes one register
name of a seed, at any depth, to one of `probeNames`, or one width field to another value, each
with whether `decInstr` decodes it. `json-gen` writes them as `x86-register-probes.json`, and
`tests/json/run.py` checks that the schema accepts exactly the probes that decode. -/

section Probes
open JsonFmt.X64

/-- The width of a general-purpose (8 to 64) or vector (128 to 512) register name. -/
def regWidth (s : String) : Option Nat :=
  [(8, Width.W8), (16, .W16), (32, .W32), (64, .W64)].findSome? (fun (n, w) =>
    if (regOf w s).isSome then some n else none) <|>
  [(128, AvxWidth.W128), (256, .W256), (512, .W512)].findSome? (fun (n, w) =>
    if (avxRegOf w s).isSome then some n else none)

/-- Whether `s` names a register in some position: a general-purpose or vector register of any
width, or `rip` (a memory base). -/
def isRegName (s : String) : Bool := (regWidth s).isSome || s == "rip"

/-- The same register as `s` at width `n` (`rewidths`): `ah` … `dh` are at 8 bits only. -/
def renameReg (s : String) (n : Nat) : Option String :=
  let low := [lowOfW64 s, lowOfW32 s, lowOfW16 s, lowOfW8 s].findSome? id
  let mm := [xmmOf s, ymmOf s, zmmOf s].findSome? id
  match low, mm, n with
  | some r, _, 64 => some (lowNameW64 r)
  | some r, _, 32 => some (lowNameW32 r)
  | some r, _, 16 => some (lowNameW16 r)
  | some r, _, 8 => some (lowNameW8 r)
  | _, some r, 128 => some ("xmm" ++ mmName r)
  | _, some r, 256 => some ("ymm" ++ mmName r)
  | _, some r, 512 => some ("zmm" ++ mmName r)
  | _, _, _ => none

/-- A register name's class: its width, with `ah` … `dh` apart (no REX-prefixed instruction
takes them, though the decoder's types do), and `rip`. -/
def regClass (s : String) : String :=
  if ["ah", "bh", "ch", "dh"].contains s then "high8" else
  match regWidth s with
  | some n => toString n
  | none => s

/-- The names a probe writes into a register position: each general-purpose width's first and
last register, `ah` and `spl`, each vector width's first and last, `rip`, and `r16`, which is no
register. -/
def probeNames : List String :=
  ["rax", "r15", "eax", "r15d", "ax", "r15w", "al", "r15b", "ah", "spl",
   "xmm0", "xmm31", "ymm0", "ymm31", "zmm0", "zmm31", "rip", "r16"]

/-- Every register name the decoder accepts: each general-purpose register at each width,
`ah` … `dh`, each vector register at each width, and `rip`. -/
def regNames : List String :=
  (Reg64.all.flatMap fun r => [lowNameW64 r, lowNameW32 r, lowNameW16 r, lowNameW8 r]) ++
    ["ah", "bh", "ch", "dh"] ++
    ((List.range 32).flatMap fun i => ["xmm", "ymm", "zmm"].map (· ++ toString i)) ++ ["rip"]

/-- The values of the decoder's enumerations (its tables), by the key it reads them at. -/
def members : List (String × List Lean.Json) :=
  let strs {α} (t : List (String × α)) : List Lean.Json := t.map (.str ·.1)
  [("cc", strs condTable), ("seg", .null :: strs segTable), ("hint", strs hintTable),
   ("modifier", strs modTable)]

/-- The register probes' view of the x86-64 decoder. -/
def spec : JsonProbes.Spec where
  decodes j := (decInstr j).toBool
  isRegName := isRegName
  regClass := regClass
  probeNames := probeNames
  fixedKeys := ["op", "size", "vsize", "srcSize", "dstSize"]
  widths := [("size", [8, 16, 32, 64]), ("vsize", [128, 256, 512]),
             ("srcSize", [8, 16, 32, 64]), ("dstSize", [8, 16, 32, 64])]
  rename := renameReg
  members := members
  regNames := regNames

/-- The instructions the register probes start from (`JsonProbes.seedsOf`): `allInstrs`, each at
every other combination of widths, each of those with keys the decoder defaults left out (an address's `base`,
`index`, `disp` and `seg`, `addrSize`, `lock`, `notrack`, `imul`'s `dst`, …), and every operand
form the decoder accepts in each field (`allInstrs` has one or two per operation). -/
def seeds : List Lean.Json := JsonProbes.seedsOf spec (allInstrs.map encInstr)

/-- The operand forms the decoder accepts that `seeds` lack (`JsonProbes.missingFormsOf`). It is
empty (`failures` checks it): one round of `missingFormsOf` in `seedsOf` reaches every form, so
the register probes reach every register position the decoder reads. -/
def missingForms : List Lean.Json := JsonProbes.missingFormsOf spec seeds

/-- The register probes (`JsonProbes.probesOf` of `seeds`), with whether each decodes. -/
def registerProbes : List (Lean.Json × Bool) := JsonProbes.probesOf spec seeds

/-- The probes as `json-gen` writes them: `[{"instr": …, "decodes": …}, …]`. -/
def registerProbesJson : Lean.Json := JsonProbes.probesJson registerProbes

end Probes

/-- A program holding every item kind and the given instructions (not meant to pass `check`). -/
def coverage (is : List Instr) : X86Asm.Program where
  sections := [
    { name := .text, items := [Item.align 4 .explicit, .label "f", .loc 1 3 7, .cfi .startproc,
        .cfi (.defCfa 7 8), .cfi (.defCfaRegister 6), .cfi (.defCfaOffset (-16)),
        .cfi (.offset 3 (-24)), .cfi (.restore 3), .cfi .rememberState, .cfi .restoreState] ++
        is.map Item.instr ++
        -- After the instructions, so that the earlier items keep their positions.
        [.cfi (.adjustCfaOffset (-8)), .cfi (.relOffset 12 8), .comment "a comment: é \"q\" \\",
         .comment "", .comment "not\nchecked here\x00", .cfi .endproc, .label ".Lend"] },
    { name := .custom "my sec" { write := true, exec := true },
      items := [Item.zero 0, Item.align 0 .explicit, Item.align 3 .assembler, Item.comm "c"] },
    { name := .rodata, items := [.label "data", Item.bytes ⟨#[0, 1, 127, 128, 255]⟩,
        .kraken (.word 8 (.add (.label "f") (.int64 (-1)))),
        Item.symModified 4 .got "ext" 4, Item.symModified 8 .dtpoff "tls" 0,
        Item.symPcRel32 "f" 0, Item.cstring "é\"\\\n"] },
    { name := .rodataCst16, items := [Item.bytes ⟨(List.replicate 16 (0xab : UInt8)).toArray⟩] } ]
  symbols := [
    { name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Lend") 4) },
    { name := "data", binding := .local, type := .object, definition := some (.atLabel (.bytes 33)) },
    { name := "c", binding := .weak, visibility := .internal, definition := some (.common 3 1) },
    { name := "tls", type := .tlsObject }, { name := "ext", visibility := .protected } ]
  files := ["a.c", "dir/b \"q\".h"]

/-- Alignments with the assembler's fill (`Item.align k .assembler`) in code, after an
instruction and after data, and in data and `.bss`. The code paddings are at most 11 bytes
(and 12 after data), where GNU `as` 2.41 chooses the same no-ops as 2.46, whose fill the object
writer follows, so the CLI fixtures can compare the direct object with either. -/
def alignFillProgram : X86Asm.Program where
  sections := [
    { name := .text, items := [Item.align 4 .assembler, .label "f", Item.instr (reg .W64 .ret),
        .label ".Lend_f", Item.align 3 .assembler, .label "g", Item.instr (reg .W64 .ret),
        .label ".Lend_g", Item.zero 2, Item.align 4 .assembler, .label "h",
        Item.instr (reg .W64 .ret), Item.align 0 .assembler, .label ".Lend_h"] },
    { name := .data, items := [Item.zero 1, Item.align 3 .assembler, .label "d",
        Item.bytes ⟨#[1, 2, 3, 4, 5, 6, 7, 8]⟩] },
    { name := .bss, items := [Item.zero 1, Item.align 4 .assembler, .label "b", Item.zero 16] } ]
  symbols := [
    { name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Lend_f") 4) },
    { name := "g", type := .function, definition := some (.atLabel (.untilLabel ".Lend_g") 3) },
    { name := "h", binding := .local, type := .function,
      definition := some (.atLabel (.untilLabel ".Lend_h") 4) },
    { name := "d", type := .object, definition := some (.atLabel (.bytes 8) 3) },
    { name := "b", type := .object, definition := some (.atLabel (.bytes 16) 4) } ]

/-! ## Samples -/

/-- A generated program: its name, the CLI flags of its target, and whether it passes `check`. -/
structure Sample where
  name : String
  program : X86Asm.Program
  flags : List String := []
  checks : Bool

def switches : List Switch :=
  [{ idx := .rdi, tmp := .rcx, cases := [some 10, none, some (-3), some 7, some 10], dflt := 9 },
   { idx := .rax, tmp := .r11, cases := [some 1], dflt := -1 }]

/-- Constant loads with repeated constants (deduplicated by the pool). -/
def loads : List Load :=
  [⟨.f64 0x400921fb54442d18, "3.141592653589793", 1⟩, ⟨.f32 0x3f800000, "1.0f", 2⟩,
   ⟨.f64 0x400921fb54442d18, "3.141592653589793", 3⟩, ⟨.f64 0x8000000000000000, "-0.0", 4⟩,
   ⟨.f32 0x3f800000, "1.0f", 5⟩, ⟨.f64 0, "0.0", 6⟩]

def cmName : CodeModel → String
  | .nonPic => "nonpic" | .pie => "pie" | .pic => "pic"

def cmFlag : CodeModel → List String
  | .nonPic => [] | .pie => ["--pie"] | .pic => ["--pic"]

def cetName : Jump.Cet → String
  | .off => "off" | .notrack => "notrack" | .endbr => "endbr"

/-- The document probes (`JsonProbes.documentProbes`) of `coverage` with one instruction (every
item kind the encoder writes, several section kinds, every symbol field) and the items only the
decoder reads (`JsonProbes.withDecoderItems`), with whether `Program.fromJson` decodes each. -/
def documentProbes : List (Lean.Json × Bool) :=
  JsonProbes.documentProbes (fun j => (X86Asm.Program.fromJson j).toBool) JsonProbes.docMembers
    (JsonProbes.withDecoderItems (coverage (allInstrs.take 1)).toJson)

/-- The document probes as `json-gen` writes them: `[{"doc": …, "decodes": …}, …]`. -/
def documentProbesJson : Lean.Json := JsonProbes.probesJson documentProbes "doc"

def samples : List Sample :=
  [{ name := "all-instrs", program := coverage allInstrs, checks := false },
   { name := "oracle-cases", program := coverage ((Encoding.acceptedCases .quick 7).map (·.instr) ++
       Encoding.unencodable.map (·.2) ++ Encoding.featureGated.map (·.2) ++
       Encoding.unsupported.map (·.2) ++ Encoding.refused.map (·.2)), checks := false },
   { name := "program-sample", program := _root_.sample, checks := true }] ++
  ([CodeModel.nonPic, .pie, .pic].flatMap fun cm =>
    [Jump.Cet.off, .notrack, .endbr].flatMap fun cet =>
      let form : Jump.Form := if cm == .nonPic then .abs else .rel
      let cetFlag := if cet == .off then [] else ["--cet"]
      -- Under `--cet` every address-taken code label must be a landing pad, so the cases of a
      -- `notrack` table (without `endbr64`) are refused; without `--cet` they are fine.
      [{ name := s!"switch-{cmName cm}-{cetName cet}", program := switchProgram form cet switches,
         flags := cmFlag cm ++ cetFlag, checks := cet != .notrack },
       { name := s!"switch-{cmName cm}-{cetName cet}-nocet", program := switchProgram form cet switches,
         flags := cmFlag cm, checks := true },
       { name := s!"pool-{cmName cm}-{cetName cet}", program := poolProgram (cet != .off) loads,
         flags := cmFlag cm ++ cetFlag, checks := true }]) ++
  [{ name := "align-fill", program := alignFillProgram, checks := true }]

/-- The target a sample's flags describe. -/
def targetOf (flags : List String) : Target :=
  { codeModel := if flags.contains "--pic" then .pic else if flags.contains "--pie" then .pie else .nonPic,
    cet := flags.contains "--cet" }

/-! ## Tests -/

/-- The text round trip: decoding the printed JSON gives a program with the same encoding
(hence, by `JsonFmt.fromJson_toJson`, the same program). -/
def roundTrips (p : X86Asm.Program) : Bool :=
  match p.toJsonString with
  | .error _ => false
  | .ok text => match Program.fromJsonString text with
    | .ok q => q.toJson.compress == p.toJson.compress && q.toJsonString.toOption == some text
    | .error _ => false

def decodeError (s : String) : Option String :=
  match Program.fromJsonString s with
  | .ok _ => none
  | .error e => some e

def header (v : String) : String :=
  "{\"format\": \"lean-verified-asm\", \"version\": " ++ v ++ ", \"target\": \"x86_64\"}"

/-- A program with one data word whose expression is `n` nested additions. -/
def deepWord (n : Nat) : X86Asm.Program :=
  { symbols := [], sections := [{ name := .rodata, items := [.kraken (.word 8 (chain n))] }] }
where chain : Nat → ConstExpr
  | 0 => .int64 0
  | n + 1 => .add (chain n) (.int64 1)

/-- `getInt` on a JSON number written as `s`. -/
def intOf (s : String) : Option Int :=
  match Lean.Json.parse s with
  | .ok j => (JsonFmt.getInt j).toOption
  | .error _ => none

def nested (n : Nat) : String :=
  String.join (List.replicate n "[") ++ String.join (List.replicate n "]")

/-- `jrcxz .Lt` in one `.text` entry, `.Lt` defined in a second one. -/
def splitJrcxz : X86Asm.Program :=
  { symbols := [],
    sections := [{ name := .text, items := [.kraken (.instr (reg .W64 (.jrcxz ".Lt"))),
                                             .kraken (.instr (reg .W64 .ret))] },
                 { name := .text, items := [.kraken (.label ".Lt"), .kraken (.instr (reg .W64 .ret))] }] }

def failures : List String := Id.run do
  let mut out := []
  -- Diagnostics drop namespace qualifiers, but not inside the program's names: names starting
  -- with the namespace prefix `VerifiedAsm.` (the one `describe` drops), the x86-64 library's
  -- `X86Asm.`, and the prefix before milestone 13's rename.
  for (k, want) in [(ErrorKind.undefinedReference "VerifiedAsm.there",
                     "undefinedReference \"VerifiedAsm.there\""),
                    (.missingLandingPad "a\"VerifiedAsm.b",
                     "missingLandingPad \"a\\\"VerifiedAsm.b\""),
                    (.undefinedReference "VerifiedAsm.ErrorKind.there",
                     "undefinedReference \"VerifiedAsm.ErrorKind.there\""),
                    (.undefinedReference "X86Asm.there",
                     "undefinedReference \"X86Asm.there\""),
                    (.missingLandingPad "a\"X86Asm.b", "missingLandingPad \"a\\\"X86Asm.b\""),
                    (.undefinedReference "LeanX86Asm.there",
                     "undefinedReference \"LeanX86Asm.there\""),
                    (.missingLandingPad "a\"LeanX86Asm.b",
                     "missingLandingPad \"a\\\"LeanX86Asm.b\""),
                    -- An architecture's own error and form issue (`ErrorKind.arch`, `FormIssue.arch`).
                    (.arch "VerifiedAsm.x: X86Asm.y", "arch \"VerifiedAsm.x: X86Asm.y\""),
                    (.form (.arch "VerifiedAsm.FormIssue.z"),
                     "form (FormIssue.arch \"VerifiedAsm.FormIssue.z\")")] do
    unless k.describe == want do out := out ++ [s!"describe: {k.describe}"]
  -- Line breaks as before the move to `VerifiedAsm` (laid out with `X86Asm.ErrorKind.`): a
  -- label of up to 82 characters stays on the constructor's line, a longer one goes on the next.
  let a82 := String.ofList (List.replicate 82 'a')
  for (k, want) in [(ErrorKind.undefinedReference (String.ofList (List.replicate 78 'a')),
                     s!"undefinedReference \"{String.ofList (List.replicate 78 'a')}\""),
                    (.undefinedReference a82, s!"undefinedReference \"{a82}\""),
                    (.undefinedReference (a82.push 'a'),
                     s!"undefinedReference\n  \"{a82.push 'a'}\"")] do
    unless k.describe == want do out := out ++ [s!"describe: {k.describe}"]
  -- Names in short-branch diagnostics are quoted and escaped.
  let msg := toString (Error.branchRange (.item 0 0) "a\"b\nc" none)
  unless msg.contains '\n' == false && (msg.splitOn "jrcxz to \"a\\\"b\\nc\"").length == 2 do
    out := out ++ [s!"branchRange message: {msg}"]
  -- An oversized alignment inside a `jrcxz` span counts as `2 ^ maxLog2Align`, not `2 ^ k`.
  unless Interface.maxSize (Item.align 10000001 .explicit) == 2 ^ maxLog2Align do
    out := out ++ ["maxSize of an oversized alignment is not capped"]
  let hugeAlign : X86Asm.Program :=
    { symbols := [], sections := [{ name := .text, items := [.kraken (.instr (reg .W64 (.jrcxz ".Lb"))),
        Item.align 10000001 .explicit, .kraken (.label ".Lb"), .kraken (.instr (reg .W64 .ret))] }] }
  unless Interface.branchRangeErrors hugeAlign matches [.branchRange _ ".Lb" (some 65536)] do
    out := out ++ [s!"oversized alignment in a jrcxz span: {(Interface.branchRangeErrors hugeAlign).map toString}"]
  -- The backward bound counts the branch at its own length: `.zero 126` back is -128.
  let back (n : Nat) (aw : Width) : X86Asm.Program :=
    { symbols := [], sections := [{ name := .text, items := [.kraken (.label ".La"), .zero n,
        .kraken (.instr (reg .W64 (.jrcxz ".La") (aw := aw)))] }] }
  unless (Interface.branchRangeErrors (back 126 .W64)).isEmpty &&
      Interface.branchRangeErrors (back 127 .W64) matches [.branchRange _ _ (some 129)] &&
      (Interface.branchRangeErrors (back 125 .W32)).isEmpty &&
      Interface.branchRangeErrors (back 126 .W32) matches [.branchRange _ _ (some 129)] do
    out := out ++ ["backward jrcxz bound"]
  -- `check` and the link checker share the sizes (`instrMaxSize`): a `jrcxz` over 124 zero bytes
  -- and a `jecxz` (3 bytes) reaches 127 bytes ahead, which `as` accepts.
  let overJecxz : X86Asm.Program :=
    { symbols := [], sections := [{ name := .text, items := [.kraken (.instr (reg .W64 (.jrcxz ".Lt"))),
        .zero 124, .kraken (.instr (reg .W64 (.jrcxz ".Lt") (aw := .W32))), .kraken (.label ".Lt"),
        .kraken (.instr (reg .W64 .ret))] }] }
  unless check {} overJecxz matches .ok _ do
    out := out ++ [s!"jrcxz over a jecxz refused"]
  -- Explicit landing pads are always required, defined in code or not.
  let dataOnly : X86Asm.Program :=
    { symbols := [], sections := [{ name := .rodata, items := [.kraken (.label ".Ld"), .zero 1] }] }
  unless (check { cet := true, landingPads := [".Lnowhere", ".Ld"] } dataOnly) matches
      .error #[.program ⟨_, .missingLandingPad ".Lnowhere"⟩, .program ⟨_, .missingLandingPad ".Ld"⟩] do
    out := out ++ ["explicit landing pads"]
  -- A `jrcxz` to another entry of the same section has no distance bound; the link checker
  -- also refuses its 8-bit field (`narrowInRange` needs the target in the same list of items).
  match check {} splitJrcxz with
  | .error #[.branchRange _ ".Lt" none, .program ⟨_, .narrowReference ".Lt"⟩] => pure ()
  | .ok _ => out := out ++ ["split jrcxz accepted"]
  | .error es => out := out ++ [s!"split jrcxz: {es.map toString}"]
  -- Integers: exact, and no `10 ^ e` for a huge negative exponent.
  for (t, v) in [("0e-999999999999", some 0), ("1e-999999999999", none), ("30e-1", some 3),
      ("-0.0", some 0), ("1.0000000000000001", none), ("18446744073709551615.0", some (2 ^ 64 - 1)),
      ("-12300e-2", some (-123)), ("12301e-2", none)] do
    unless intOf t == v do out := out ++ [s!"getInt {t}: {intOf t}"]
  -- Nesting: `maxNesting` is the parser's limit, and `toJsonString` refuses deeper programs.
  unless (Lean.Json.parse (nested JsonFmt.maxNesting)).isOk &&
      !(Lean.Json.parse (nested (JsonFmt.maxNesting + 1))).isOk do
    out := out ++ ["maxNesting is not the parser's limit"]
  let base := JsonFmt.textDepth (deepWord 0).toJson.compress
  let atLimit := deepWord (JsonFmt.maxNesting - base)
  unless JsonFmt.textDepth atLimit.toJson.compress == JsonFmt.maxNesting &&
      ((atLimit.toJsonString.toOption.bind (Program.fromJsonString · |>.toOption)).map
        (·.toJson.compress)) == some atLimit.toJson.compress do
    out := out ++ ["a program nested to the limit does not round trip"]
  unless (deepWord (JsonFmt.maxNesting - base + 1)).toJsonString matches .error _ do
    out := out ++ ["a program nested past the limit is printed"]
  for s in samples do
    unless roundTrips s.program do out := out ++ [s!"{s.name}: text round trip"]
    let ok := (check (targetOf s.flags) s.program).toBool
    if ok != s.checks then out := out ++ [s!"{s.name}: check gave {ok}, expected {s.checks}"]
  -- Every constructor of `Operation` (75) and `AvxOperation` (99) is covered.
  let regNames := allRegular.filterMap fun
    | .regular _ _ op _ => some (JsonFmt.X64.encOperation op).1 | _ => none
  let avxNames := allAvx.filterMap fun
    | .avx _ _ op => some (JsonFmt.X64.encAvxOperation op).1 | _ => none
  unless regNames.eraseDups.length == 75 && avxNames.eraseDups.length == 99 do
    out := out ++ [s!"allInstrs: {regNames.eraseDups.length} regular, {avxNames.eraseDups.length} vector"]
  for m in missingForms do
    out := out ++ [s!"allInstrs has no operand of the form of {m.compress}, which decodes"]
  -- Versions: 1 is read; other numbers are refused as unsupported versions, and non-integers as
  -- invalid.
  unless (decodeError (header "1")).isNone do out := out ++ ["version 1 refused"]
  for v in ["0", "2", "3", "100"] do
    unless (decodeError (header v)).any (·.startsWith s!"unsupported format version {v}") do
      out := out ++ [s!"version {v}: {decodeError (header v)}"]
  for v in ["1.5", "\"1\"", "null"] do
    unless (decodeError (header v)).any (·.startsWith "version: ") do
      out := out ++ [s!"version {v}: {decodeError (header v)}"]
  unless (decodeError "{\"format\": \"lean-verified-asm\", \"target\": \"x86_64\"}").any
      (·.startsWith "missing field \"version\"") do
    out := out ++ ["missing version"]
  -- The target is required, and must be x86-64's.
  unless decodeError "{\"format\": \"lean-verified-asm\", \"version\": 1}" ==
      some "missing field \"target\"" do
    out := out ++ [s!"missing target: {decodeError "{\"format\": \"lean-verified-asm\", \"version\": 1}"}"]
  for (t, e) in [("\"aarch64\"", "target: expected \"x86_64\", got \"aarch64\""),
      ("\"toy\"", "target: expected \"x86_64\", got \"toy\""),
      ("1", "target: expected a string")] do
    let j := "{\"format\": \"lean-verified-asm\", \"version\": 1, \"target\": " ++ t ++ "}"
    unless decodeError j == some e do out := out ++ [s!"target {t}: {decodeError j}"]
  -- The header alone (the driver's dispatch): the target, or the decoder's error for these
  -- fields; and an `"arch"` field is unknown.
  for (j, r) in [(header "1", Except.ok "x86_64"),
      ("{\"format\": \"lean-verified-asm\", \"version\": 1, \"target\": \"toy\", \"sections\": 7}",
        .ok "toy"),
      ("{\"format\": \"lean-verified-asm\", \"version\": 1}", .error "missing field \"target\""),
      (header "3", .error "unsupported format version 3: this decoder reads version 1 only")] do
    let got := match Lean.Json.parse j with
      | .ok v => JsonFmt.header v
      | .error e => .error e
    unless got.toOption == r.toOption && (match got, r with
        | .error a, .error b => a == b | _, _ => true) do
      out := out ++ [s!"header {j}: {repr got}"]
  unless decodeError "{\"format\": \"lean-verified-asm\", \"version\": 1, \"target\": \"x86_64\", \"arch\": \"x86_64\"}" ==
      some "unknown field \"arch\"" do
    out := out ++ ["arch field accepted"]
  -- Equivalent programs built by different paths give the same assembly, and an independently
  -- written expected text. (Determinism across processes is `tests/json/run.py`'s, which runs
  -- the CLI twice per case and compares the outputs byte for byte.)
  -- 1. A program and its text round trip (`toJsonString`, then `fromJsonString`: Lean core's
  --    printer and parser, outside `fromJson_toJson`) emit the same, non-empty assembly.
  for (name, a) in [("pool", poolProgram true loads), ("switch", switchProgram .rel .endbr switches)] do
    match emit {} a, a.toJsonString.toOption.bind (Program.fromJsonString · |>.toOption) with
    | .ok t, some b =>
      unless !t.isEmpty && (emit {} b).toOption == some t do
        out := out ++ [s!"{name}: the text round trip emits different assembly"]
    | _, _ => out := out ++ [s!"{name}: emit or the text round trip failed"]
  -- 2. The same small function written two ways (fields in another order, `1.0` for `1`,
  --    whitespace) emits exactly the expected text.
  let tinyA := "{\"format\": \"lean-verified-asm\", \"version\": 1, \"target\": \"x86_64\", " ++
    "\"symbols\": [{\"name\": \"f\", \"binding\": \"global\", \"type\": \"function\", " ++
    "\"definition\": {\"atLabel\": {\"size\": {\"untilLabel\": \".Lend\"}}}}], " ++
    "\"sections\": [{\"name\": \".text\", \"items\": [{\"label\": \"f\"}, " ++
    "{\"instr\": {\"op\": \"mov\", \"size\": 64, \"dst\": \"rax\", \"src\": {\"imm\": 1}}}, " ++
    "{\"instr\": {\"op\": \"ret\", \"size\": 64}}, {\"label\": \".Lend\"}]}]}"
  let tinyB := "{ \"sections\": [ { \"items\": [ {\"label\":\"f\"},\n" ++
    "{\"instr\":{\"src\":{\"imm\":1.0},\"dst\":\"rax\",\"size\":64,\"op\":\"mov\"}},\n" ++
    "{\"instr\":{\"size\":64.0,\"op\":\"ret\"}}, {\"label\":\".Lend\"} ], \"name\": \".text\" } ],\n" ++
    "\"symbols\": [ {\"definition\": {\"atLabel\": {\"size\": {\"untilLabel\": \".Lend\"}}}, " ++
    "\"type\": \"function\", \"binding\": \"global\", \"name\": \"f\"} ],\n" ++
    "\"target\": \"x86_64\", \"version\": 1.0, \"format\": \"lean-verified-asm\" }"
  let tinyExpected := "\t.globl f\n\t.type f, @function\n\t.section .text,\"ax\",@progbits\nf:\n" ++
    "\tmovq $1, %rax\n\tret\n.Lend:\n\t.size f, .Lend-f\n\t.section .note.GNU-stack,\"\",@progbits\n"
  for (name, src) in [("tinyA", tinyA), ("tinyB", tinyB)] do
    unless (emitJson {} src).toOption == some tinyExpected do
      out := out ++ [s!"{name}: {emitJson {} src |>.toOption}"]
  -- Pool labels follow first use; duplicates share the first label; the pool's entries are in
  -- interning order.
  let (labels, pool) := Pool.internAll {} (loads.map (·.c))
  unless labels == [".LCP0", ".LCP1", ".LCP0", ".LCP2", ".LCP1", ".LCP3"] do
    out := out ++ [s!"pool labels {labels}"]
  unless pool.consts == [.f64 0x400921fb54442d18, .f32 0x3f800000, .f64 0x8000000000000000, .f64 0] do
    out := out ++ ["pool order"]
  let text := (poolProgram false loads).print
  -- `+0.0` is loaded by `xorps`, so only the other three constants are in the pool.
  unless [".LCP0:", ".LCP1:", ".LCP2:"].all (text.contains ·) && !text.contains ".LCP3" do
    out := out ++ ["pool sections"]
  return out

/-! ## The driver's targets

The command-line driver (`VerifiedAsm.Driver.run`) over the x86-64 backend, and over it and a
second, toy backend `toy` (which writes its program's JSON back), so that a program whose target
is another backend's (a mismatch) is tested with a backend that writes its input back; then over
the tool's own table (`Main.lean`: `X86Asm.backend` and `AArch64Asm.backend`, nothing reserved).
Run from the package root, as `lake test` does. -/

/-- A second backend: it accepts any program for `"toy"` and writes its JSON back; it does not
support `--emit=obj` yet (`Refusal.unsupported`, exit 2). -/
def toyBackend : Driver.Backend :=
  { name := "toy",
    run := fun o j =>
      if o.emit == .obj then .error (.unsupported "--emit=obj for --target=toy")
      else .ok { write := fun _ => .ok (.text j.compress) } }

/-- The driver on `args`, with the targets `reserved` reserved (by default `aarch64`, to test
reservation): its exit code and what it printed. -/
def runDriver (backends : List Driver.Backend) (args : List String)
    (reserved : List String := ["aarch64"]) : IO (UInt32 × String) := do
  let (out, code) ← IO.FS.withIsolatedStreams (Driver.run backends reserved args)
  return (code.toUInt32, out)

def driverFailures : IO (List String) := do
  let dir : System.FilePath := "tests" / "json"
  let out : System.FilePath := ".lake" / "build" / "json-tests-driver.out"
  let both := [X86Asm.backend, toyBackend]
  let mismatch := (dir / "invalid" / "target_mismatch.json").toString
  let hello := (dir / "valid" / "hello.json").toString
  let mut fails := []
  for (backends, args, code, msg) in [
      -- The program's target is the other backend's: exit 3, either way round.
      (both, [mismatch, "-o", out.toString, "--target=x86_64"], (3 : UInt32),
        s!"lean-verified-asm: {mismatch}: target: the program is for \"toy\", not --target=x86_64"),
      (both, [hello, "-o", out.toString, "--target=toy"], 3,
        s!"lean-verified-asm: {hello}: target: the program is for \"x86_64\", not --target=toy"),
      -- With one backend, `toy` is a target the tool does not have.
      ([X86Asm.backend], [mismatch, "-o", out.toString, "--target=x86_64"], 3,
        s!"lean-verified-asm: {mismatch}: target: unknown target \"toy\" (targets: x86_64; not yet supported: aarch64)"),
      ([X86Asm.backend], [mismatch, "-o", out.toString, "--target=toy"], 1,
        "lean-verified-asm: unknown target 'toy' (targets: x86_64; not yet supported: aarch64)"),
      -- A target's own option belongs to it; `inline-asm` is the backend's.
      (both, [mismatch, "-o", out.toString, "--target=toy", "--cet"], 1,
        "lean-verified-asm: --cet applies only to --target=x86_64, not --target=toy"),
      (both, ["inline-asm", "--target=toy", "nop"], 2,
        "lean-verified-asm: not yet supported: inline-asm for --target=toy"),
      -- `--target=` as the operand of `--output` or `--clobbers` is not a target.
      ([X86Asm.backend], ["inline-asm", "--output", "--target=x86_64", "rax", "nop"], 1,
        "lean-verified-asm: inline-asm: no target: give --target=TARGET"),
      ([X86Asm.backend], ["inline-asm", "--clobbers", "--target=x86_64", "nop"], 1,
        "lean-verified-asm: inline-asm: no target: give --target=TARGET"),
      ([X86Asm.backend], ["inline-asm", "--output", "rax", "--target=x86_64", "nop"], 0,
        "\"ok\":true"),
      -- `--implicit-cc`: the flags count as clobbered (GCC on x86); strict without it.
      ([X86Asm.backend], ["inline-asm", "--target=x86_64", "--output", "eax", "--implicit-cc",
        "addl %ecx, %eax"], 0, "\"ok\":true"),
      ([X86Asm.backend], ["inline-asm", "--target=x86_64", "--output", "eax", "addl %ecx, %eax"], 4,
        "without the \\\"cc\\\" clobber"),
      ([X86Asm.backend], ["inline-asm", "--target=x86_64", "--implicit-cc", "adcl %ecx, %eax"], 4,
        "reads CF without setting it first"),
      -- An instruction Kraken lacks is printed as its bytes.
      ([X86Asm.backend], ["inline-asm", "--target=x86_64", "pause"], 0,
        "\"printed\":[\".byte 0xf3, 0x90\"]"),
      -- A backend's refusal of an option it does not support yet: exit 2.
      (both, [mismatch, "-o", out.toString, "--target=toy", "--emit=obj"], 2,
        "lean-verified-asm: not yet supported: --emit=obj for --target=toy"),
      -- Reserved: on the command line, and as the program's target with either backend.
      (both, [hello, "-o", out.toString, "--target=aarch64"], 2,
        "lean-verified-asm: not yet supported: --target=aarch64"),
      (both, [(dir / "invalid" / "target_aarch64.json").toString, "-o", out.toString, "--target=toy"], 2,
        "not yet supported: the program's target \"aarch64\""),
      (both, [hello, "-o", out.toString], 1, "lean-verified-asm: no target: give --target=TARGET (targets: x86_64, toy; not yet supported: aarch64)")] do
    let (got, text) ← runDriver backends args
    unless got == code && (text.splitOn msg).length > 1 do
      fails := fails ++ [s!"driver {args}: exit {got} (want {code}): {text.take 300}"]
  -- Each backend runs on its own programs: the toy writes its program back.
  if ← out.pathExists then IO.FS.removeFile out
  let (got, text) ← runDriver both [mismatch, "-o", out.toString, "--target=toy"]
  let written ← if ← out.pathExists then IO.FS.readFile out else pure ""
  unless got == 0 && text.isEmpty && (written.splitOn "\"target\":\"toy\"").length == 2 do
    fails := fails ++ [s!"driver: the toy backend: exit {got}: {text.take 300} {written.take 200}"]
  if ← out.pathExists then IO.FS.removeFile out
  let (got, text) ← runDriver both [hello, "-o", out.toString, "--target=x86_64"]
  let written ← if ← out.pathExists then IO.FS.readFile out else pure ""
  unless got == 0 && text.isEmpty && (written.splitOn "main:").length > 1 do
    fails := fails ++ [s!"driver: the x86-64 backend: exit {got}: {text.take 300}"]
  if ← out.pathExists then IO.FS.removeFile out
  -- A backend's `Refusal.unsupported` writes nothing.
  let (got, _) ← runDriver both [mismatch, "-o", out.toString, "--target=toy", "--emit=obj"]
  if got != 2 || (← out.pathExists) then
    fails := fails ++ [s!"driver: the toy backend's unsupported --emit=obj: exit {got}, output written: {← out.pathExists}"]
  if ← out.pathExists then IO.FS.removeFile out
  -- A backend's notes (`Accepted.notes`): printed on stderr after the program name, one line
  -- each, once the output is written, with exit 0; none when its writer refuses.
  let noting (w : Except Driver.Refusal Driver.Output) : Driver.Backend :=
    { toyBackend with run := fun _ _ => .ok { write := fun _ => w, notes := ["note: one", "note:   two"] } }
  let (got, text) ← runDriver [X86Asm.backend, noting (.ok (.text "written"))]
    [mismatch, "-o", out.toString, "--target=toy"]
  let written ← if ← out.pathExists then IO.FS.readFile out else pure ""
  unless got == 0 && written == "written" &&
      text == "lean-verified-asm: note: one\nlean-verified-asm: note:   two\n" do
    fails := fails ++ [s!"driver: a backend's notes: exit {got}: {text.take 300} {written.take 100}"]
  if ← out.pathExists then IO.FS.removeFile out
  -- A note that cannot be printed (stderr full) does not change the exit code of a written output.
  let full : IO.FS.Stream :=
    { flush := pure (), read := fun _ => pure .empty, write := fun _ => throw (.userError "full"),
      getLine := pure "", putStr := fun _ => throw (.userError "full"), isTty := pure false }
  let old ← IO.setStderr full
  let code ← (Driver.run [X86Asm.backend, noting (.ok (.text "written"))] ["aarch64"]
    [mismatch, "-o", out.toString, "--target=toy"]).toBaseIO
  let _ ← IO.setStderr old
  let written ← if ← out.pathExists then IO.FS.readFile out else pure ""
  unless (code.toOption.map (·.toUInt32)) == some 0 && written == "written" do
    fails := fails ++ [s!"driver: notes to a full stderr: {(code.toOption.map (·.toUInt32))}"]
  if ← out.pathExists then IO.FS.removeFile out
  let (got, text) ← runDriver [X86Asm.backend, noting (.error { code := .rejected, messages := ["no"] })]
    [mismatch, "-o", out.toString, "--target=toy"]
  unless got == 4 && text == "lean-verified-asm: no\n" && !(← out.pathExists) do
    fails := fails ++ [s!"driver: a refused write's notes: exit {got}: {text.take 300}"]
  if ← out.pathExists then IO.FS.removeFile out
  -- The tool's own table (`Main.lean`): both targets, none reserved.
  let tool := [X86Asm.backend, AArch64Asm.backend]
  let a64 := (dir / "aarch64" / "valid" / "hello.json").toString
  for (args, code, msg) in [
      ([hello, "-o", out.toString, "--target=aarch64"], (3 : UInt32),
        s!"lean-verified-asm: {hello}: target: the program is for \"x86_64\", not --target=aarch64"),
      ([a64, "-o", out.toString, "--target=x86_64"], 3,
        s!"lean-verified-asm: {a64}: target: the program is for \"aarch64\", not --target=x86_64"),
      ([a64, "-o", out.toString, "--target=aarch64", "--emit=obj"], 2,
        "lean-verified-asm: not yet supported: --emit=obj for --target=aarch64"),
      ([a64, "-o", out.toString, "--target=aarch64", "--cet"], 1,
        "lean-verified-asm: --cet applies only to --target=x86_64, not --target=aarch64"),
      (["inline-asm", "--target=aarch64", "nop"], 2,
        "lean-verified-asm: not yet supported: inline-asm for --target=aarch64"),
      ([a64, "-o", out.toString], 1, "no target: give --target=TARGET (targets: x86_64, aarch64)"),
      (["--help"], 0, "  --target=aarch64\n    features: pauth, lse, rcpc\n    not yet supported: --emit=obj, \
        --peephole, --stack-protector, inline-asm")] do
    if ← out.pathExists then IO.FS.removeFile out
    let (got, text) ← runDriver tool args []
    unless got == code && (text.splitOn msg).length > 1 do
      fails := fails ++ [s!"driver (both targets) {args}: exit {got} (want {code}): {text.take 300}"]
    if code != 0 && (← out.pathExists) then
      fails := fails ++ [s!"driver (both targets) {args}: output written despite exit {got}"]
  -- Through the Lean API, `emit := .obj` without `emitObjGiven` is refused too.
  match Lean.Json.parse (← IO.FS.readFile a64) with
  | .error e => fails := fails ++ [s!"driver: {a64} does not parse: {e}"]
  | .ok j =>
    let o : VerifiedAsm.Cli.Options :=
      { target := "aarch64", input := a64, output := out.toString, emit := .obj }
    match AArch64Asm.runProgram o j with
    | .error r =>
      unless r.code == .unsupported &&
          r.messages == ["not yet supported: --emit=obj for --target=aarch64"] do
        fails := fails ++ [s!"AArch64Asm.runProgram with emit := .obj: {repr r.code} {r.messages}"]
    | .ok _ => fails := fails ++ ["AArch64Asm.runProgram with emit := .obj: not refused"]
  -- The AArch64 backend writes the checked program's source.
  if ← out.pathExists then IO.FS.removeFile out
  let (got, text) ← runDriver tool [a64, "-o", out.toString, "--target=aarch64", "--pie"] []
  let written ← if ← out.pathExists then IO.FS.readFile out else pure ""
  unless got == 0 && text.isEmpty && (written.splitOn "\tbl puts\n").length == 2 do
    fails := fails ++ [s!"driver: the AArch64 backend: exit {got}: {text.take 300} {written.take 200}"]
  if ← out.pathExists then IO.FS.removeFile out
  return fails

end JsonTests
