/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Kraken

/-!
# The footprint of an instruction: what it may write

One write set for every instruction Kraken has, used by the inline-asm clobber check
(`InlineAsm.checkClobbers`) and by the hardening scan (`Hardening.writes`, the general-purpose
registers of it).

**The write set** (`effects`) is syntactic: for each instruction, the general-purpose registers
it may write (an 8-, 16- or 32-bit destination names its whole register, Kraken's `Reg.base`:
`%ah`–`%dh` name `%rax`–`%rdx`), the vector registers, whether it may write the status flags,
what it does to the direction flag, its memory writes (an explicit memory destination, with its
address size and its size in bytes; a dynamically addressed one, the memory forms of
`bts`/`btr`/`btc` with a register bit index, which may write any word; or an implicit store:
`push`, `call`, `movs`, `stos`) and whether it branches. The implicit registers are Kraken's:
`cmpxchg` writes `%rax` (and its destination), not `%rdx`; `cwd` (`cwtd`, `cltd`, `cqto`) writes
`%rdx` only; `movs` and `stos` write `%rcx` only with `rep`; the byte forms of `mul`, one-operand
`imul`, `div` and `idiv` write `%ax` only. It over-approximates (a shift by zero is taken to
write the flags; `bsf` of zero its destination).

**Soundness.** For the general-purpose registers it is proved (`X86Asm.Program.FootprintSound`,
`effects_gprs`): every state Kraken's semantics of an instruction passes on, to the next
instruction or to a jump target, agrees with the state before it on every general-purpose
register outside `(effects i).gprs`, on every path (each resolution of a choice, each value a
load outside memory returns, each iteration of a `rep` loop). The rest (vector registers,
flags, the direction flag, memory, branching) is validated by `lake test`
(`tests/InlineAsmTests.lean`): every instruction of the inline-asm corpus, and more, is run
under Kraken's executable semantics (`Executable.step`) from random states, and everything that
changes must be in its write set. The same runs check that the general-purpose registers are
not wider than the semantics: each one listed must change in some run.
-/

@[expose] public section

namespace X86Asm.Footprint

open Kraken.X64

/-! ## Register numbers -/

def mmIndex : RegMm → Nat
  | .mm0 => 0 | .mm1 => 1 | .mm2 => 2 | .mm3 => 3 | .mm4 => 4 | .mm5 => 5 | .mm6 => 6
  | .mm7 => 7 | .mm8 => 8 | .mm9 => 9 | .mm10 => 10 | .mm11 => 11 | .mm12 => 12
  | .mm13 => 13 | .mm14 => 14 | .mm15 => 15 | .mm16 => 16 | .mm17 => 17 | .mm18 => 18
  | .mm19 => 19 | .mm20 => 20 | .mm21 => 21 | .mm22 => 22 | .mm23 => 23 | .mm24 => 24
  | .mm25 => 25 | .mm26 => 26 | .mm27 => 27 | .mm28 => 28 | .mm29 => 29 | .mm30 => 30
  | .mm31 => 31

/-- The vector register number of an `xmm`/`ymm`/`zmm` register. -/
def avxIndex {w : AvxWidth} : AvxReg w → Nat
  | .xmm r | .ymm r | .zmm r => mmIndex r

def allReg64 : List Reg64 :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-! ## The write set -/

/-- A memory write: an explicit destination at an address size, with its size in bytes; a
dynamically addressed one (its operand names only a base); or an implicit store. -/
inductive MemWrite where
  | addr (aw : Width) (a : AddrExpr) (size : Nat)
  | dynamic (aw : Width) (a : AddrExpr) (what : String)
  | implicit (what : String)
  deriving DecidableEq, Repr

/-- A memory write, for a diagnostic. -/
def MemWrite.describe : MemWrite → String
  | .addr aw a n => s!"{n} bytes at {Kraken.X64.ATT.addr aw a}"
  | .dynamic aw a w => s!"memory near {Kraken.X64.ATT.addr aw a} ({w})"
  | .implicit w => s!"memory ({w})"

/-- What an instruction may write (see the module documentation). -/
structure Effects where
  gprs : List Reg64 := []
  vecs : List Nat := []
  flags : Bool := false
  /-- `some b`: sets the direction flag to `b`. -/
  df : Option Bool := none
  mems : List MemWrite := []
  branch : Bool := false
  deriving DecidableEq, Repr, Inhabited

instance : Append Effects where
  append a b := { gprs := a.gprs ++ b.gprs, vecs := a.vecs ++ b.vecs, flags := a.flags || b.flags,
                  df := b.df <|> a.df, mems := a.mems ++ b.mems, branch := a.branch || b.branch }

namespace Effects

def gpr (r : Reg64) : Effects := { gprs := [r] }
def reg {w : Width} (r : Reg w) : Effects := gpr r.base
def fl : Effects := { flags := true }
def mem (aw : Width) (a : AddrExpr) (n : Nat) : Effects := { mems := [.addr aw a n] }
def stack (what : String) : Effects := { gprs := [.rsp], mems := [.implicit what] }
def br : Effects := { branch := true }

/-- A destination operand of width `w`, at address size `aw`. -/
def dst {w : Width} (aw : Width) : RegOrMem w → Effects
  | .reg r => reg r
  | .mem a => mem aw a w.bytes

/-- The destination of `bts`/`btr`/`btc`: with a register bit index, the word written is the
index's, anywhere relative to the operand's address (Intel SDM, BTS). -/
def bitDst {w : Width} (aw : Width) : RegOrMem w → Operand w → Effects
  | .mem a, .regOrMem (.reg _) => { mems := [.dynamic aw a "bit string with a register index"] }
  | d, _ => dst aw d

/-- The destination of `pop`: its address is computed after `%rsp` is incremented (Intel SDM,
POP), so an address from `%rsp` is not the one the operand shows, and the write is dynamic. -/
def popDst {w : Width} (aw : Width) : RegOrMem w → Effects
  | .mem a =>
    if a.base == some (.reg .rsp) || (a.idx.map (·.reg)) == some .rsp then
      { mems := [.dynamic aw a "pop to an address from %rsp (computed after the increment)"] }
    else mem aw a w.bytes
  | d => dst aw d

/-- A vector destination of width `w` (memory: `n` bytes). -/
def avxDst {w : AvxWidth} (aw : Width) (n : Nat) : AvxRegOrMem w → Effects
  | .avx r => { vecs := [avxIndex r] }
  | .mem a => mem aw a n

def vec {w : AvxWidth} (r : AvxReg w) : Effects := { vecs := [avxIndex r] }

end Effects

open _root_.X86Asm.Footprint.Effects in
/-- The write set of an operation of width `w` at address size `aw`. Exhaustive (no
wildcard), so that a new Kraken operation must be classified here. -/
def opEffects {w : Width} (aw : Width) : Operation w → Effects
  | .mov d _ | .movsx d _ | .movzx d _ | .setcc _ d | .not d => dst aw d
  | .push _ => stack "push"
  | .pop d => popDst aw d ++ gpr .rsp
  | .leave => gpr .rsp ++ gpr .rbp
  | .cmovcc _ r _ | .lea r _ | .bswap r | .rorx r _ _ | .shlx r _ _ | .shrx r _ _
  | .sarx r _ _ => reg r
  | .cbw => gpr .rax
  | .cwd => gpr .rdx
  | .movs rep => { gprs := [.rsi, .rdi] ++ (if rep then [.rcx] else []),
                   mems := [.implicit "string store through %rdi"] }
  | .stos rep => { gprs := [.rdi] ++ (if rep then [.rcx] else []),
                   mems := [.implicit "string store through %rdi"] }
  | .add d _ | .adc d _ | .sub d _ | .sbb d _ | .and d _ | .or d _ | .xor d _
  | .inc d | .dec d | .neg d | .shl d _ | .shr d _ | .sar d _ | .rol d _ | .ror d _
  | .rcl d _ | .rcr d _ | .shld d _ _ | .shrd d _ _ => dst aw d ++ fl
  | .bts d x | .btr d x | .btc d x => bitDst aw d x ++ fl
  | .adcx r _ | .adox r _ | .tzcnt r _ | .lzcnt r _ | .bsf r _ | .bsr r _ | .popcnt r _ =>
    reg r ++ fl
  | .cmp .. | .test .. | .bt .. => fl
  | .mul _ | .imul1 _ | .div _ | .idiv _ =>
    gpr .rax ++ (if w == .W8 then {} else gpr .rdx) ++ fl
  | .mulx hi lo _ => reg hi ++ reg lo
  | .imul (some d) _ _ => dst aw d ++ fl
  | .imul none s _ => dst aw s ++ fl
  | .xchg d s => dst aw d ++ reg s
  | .xadd d s => dst aw d ++ reg s ++ fl
  | .cmpxchg d _ => dst aw d ++ gpr .rax ++ fl
  | .cmpxchg16b a => gpr .rax ++ gpr .rdx ++ mem aw a 16 ++ fl
  | .cld => { df := some false }
  | .std => { df := some true }
  | .jcc .. | .jrcxz _ | .jmp .. => br
  | .call .. => stack "call" ++ br
  | .ret => gpr .rsp ++ br
  | .ud2 | .hlt | .endbr64 | .nop _ | .nopalign .. | .prefetch .. | .mfence => {}

open _root_.X86Asm.Footprint.Effects in
/-- The write set of a vector operation of width `w`. Exhaustive, as `opEffects`. -/
def avxEffects {w : AvxWidth} (aw : Width) : AvxOperation w → Effects
  | .movups d _ | .vmovups d _ | .movaps d _ | .vmovaps d _ | .movapd d _ | .vmovdqa d _
  | .subps d _ | .addps d _ | .andps d _ | .andpd d _ | .andnps d _ | .andnpd d _
  | .orps d _ | .orpd d _ | .xorps d _ | .xorpd d _ | .movdqu d _ | .movdqa d _
  | .paddd d _ | .pand d _ | .pandn d _ | .por d _ | .pxor d _ | .pshufb d _
  | .pshufd d _ _ | .palignr d _ _ | .pblendw d _ _ | .vmovdqu d _ | .vmovdqu32 d _
  | .vmovdqa32 d _ | .vpaddd d _ _ | .vprord d _ _ | .vpsrld d _ _ | .vpternlogd d _ _ _
  | .vpshufb d _ _ | .vshufps d _ _ _ | .vpermi2q d _ _ | .vpermi2d d _ _
  | .vinserti64x4 d _ _ _ => avxDst aw w.bytes d
  | .movIn _ r _ | .vmovIn _ r _ | .movq r _ | .vmovq r _ => vec r
  | .movOut _ d _ | .vmovOut _ d _ => dst aw d
  | .movss d _ => avxDst aw 4 d
  | .movsd d _ => avxDst aw 8 d
  | .sha256rnds2 d _ | .sha256msg1 d _ | .sha256msg2 d _ => avxDst aw 16 d
  | .addss r _ | .addsd r _ | .subss r _ | .subsd r _ | .mulss r _ | .mulsd r _
  | .divss r _ | .divsd r _ | .sqrtss r _ | .sqrtsd r _ | .minss r _ | .minsd r _
  | .maxss r _ | .maxsd r _ | .cvtss2sd r _ | .cvtsd2ss r _ | .cvtsi2ss _ r _
  | .cvtsi2sd _ r _ => vec r
  | .vfmadd132ss r _ _ | .vfmadd132sd r _ _ | .vfmadd213ss r _ _ | .vfmadd213sd r _ _
  | .vfmadd231ss r _ _ | .vfmadd231sd r _ _ | .vfmsub132ss r _ _ | .vfmsub132sd r _ _
  | .vfmsub213ss r _ _ | .vfmsub213sd r _ _ | .vfmsub231ss r _ _ | .vfmsub231sd r _ _
  | .vfnmadd132ss r _ _ | .vfnmadd132sd r _ _ | .vfnmadd213ss r _ _ | .vfnmadd213sd r _ _
  | .vfnmadd231ss r _ _ | .vfnmadd231sd r _ _ | .vfnmsub132ss r _ _ | .vfnmsub132sd r _ _
  | .vfnmsub213ss r _ _ | .vfnmsub213sd r _ _ | .vfnmsub231ss r _ _
  | .vfnmsub231sd r _ _ => vec r
  | .ucomiss .. | .ucomisd .. | .comiss .. | .comisd .. => fl
  | .cvttss2si _ r _ | .cvttsd2si _ r _ => reg r
  | .vzeroupper => { vecs := List.range 16 }

/-- What an instruction may write. -/
def effects : Instr → Effects
  | .regular aw _ op _ => opEffects aw op
  | .avx aw _ op => avxEffects aw op

end X86Asm.Footprint
