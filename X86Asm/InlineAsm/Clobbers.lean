/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Program.X86
public import X86Asm.Att.Lex
public import X86Asm.Feature

/-!
# Inline-asm clobbers: the instructions' writes against the declared outputs and clobbers

PLAN.md, "Inline assembly blocks": an inline-asm block carries a *trusted* contract, taken from
its declared outputs and clobbers (GCC manual, "Extended Asm", "Clobbers and Scratch
Registers"), and a checked test that the parsed instructions' syntactic footprint lies within
it. `checkClobbers` is that test.

**Clobber names.** A register name, with or without a leading `%`, names the whole register:
`rax`, `eax`, `ax`, `al` and `ah` all name `%rax` (likewise `rbx`…`rdx`; `rsi`/`esi`/`si`/`sil`,
`rdi`, `rbp`, `rsp`; `r8`/`r8d`/`r8w`/`r8b` … `r15`), and `xmmN`, `ymmN`, `zmmN` (`N` < 32) name
vector register `N`. The special clobbers are `"cc"` (the flags register; GCC's alias
`"flags"` too), `"memory"` (memory other than the operands) and `"redzone"` (the stack red
zone, the 128 bytes below `%rsp`). The x87 (`st`,
`st(N)`), MMX (`mmN`) and mask (`kN`) registers are accepted names too: no instruction Kraken
has writes them, so declaring them changes nothing. Any other name is refused (`isClobberName`),
as GCC refuses unknown register names.

**The write set** (`effects`) is syntactic: for each instruction, the general-purpose registers
it may write (an 8-, 16- or 32-bit destination names its whole register; `%ah`–`%dh` name
`%rax`–`%rdx`), the vector registers, whether it may write the status flags, what it does to
the direction flag, its memory writes (an explicit memory destination, with its address size
and its size in bytes; a dynamically addressed one, the memory forms of `bts`/`btr`/`btc` with
a register bit index, which may write any word; or an implicit store: `push`, `call`, `movs`,
`stos`) and whether it branches. It over-approximates
(a shift by zero is taken to write the flags; `bsf` of zero its destination). It is not proved
against Kraken's semantics: Kraken has no lemma describing an instruction's footprint, and a
proof over every `Operation`/`AvxOperation` case is far beyond this check. It is validated by
`lake test` (`tests/InlineAsmTests.lean`): every instruction of the inline-asm corpus, and more,
is run under Kraken's executable semantics (`Executable.step`) from random states, and every
general-purpose register, vector register, status flag, the direction flag, the segment bases
and memory that changes must be in its write set.

**The check** (`checkClobbers`), per instruction:

* every general-purpose and vector register written is a declared output or clobber;
* a status-flag write needs `"cc"`, unless `implicitCc`: GCC treats every asm statement on x86
  as clobbering the flags (GCC manual, "Extended Asm", "Clobbers and Scratch Registers"). The
  default is the strict reading, as a block it accepts is correct for any compiler, while
  `implicitCc` is correct only for one that, like GCC, keeps no flags live across the block;
* in either mode, a status flag read must have been set by an earlier instruction of the block
  (`flagUse`; after the first branch, which may jump forward over a setting, no later setting
  counts): GCC has no flags input operand, so the flags on entry are the compiler's leftovers;
* a memory write needs `"memory"`, with one exception: an explicit store that lies wholly in
  the red zone `[%rsp-128, %rsp)`, written with 64-bit addressing as `d(%rsp)` with a literal
  `d`, no index and no segment, needs only `"redzone"`. There is no exemption for memory output
  operands (`=m`): a store to one needs `"memory"` too, which is sound whatever the operand's
  size and however its address registers change in the block; GCC users routinely declare
  `"memory"` for an asm that stores;
* **the red-zone rule**, for the whole block and independent of instruction order: if any
  instruction names the stack or frame pointer (`%rsp`, `%esp`, `%sp`, `%spl`, `%rbp`, `%ebp`,
  `%bp` or `%bpl`) in any operand, or writes `%rsp` (`push`, `call`, …; refused anyway, below),
  then every memory write of the block (explicit, implicit as for `stos` and `movs`, or a
  bit-string write) needs `"redzone"` too (`namesStack`). Any register may then hold an
  address computed from the stack pointer, whatever path (a backward branch included) it took;
  `%rbp` may be a frame pointer equal to it. Without such a name, a store through a register
  is taken not to reach the red zone: what the compiler passes in through the operands is
  outside this check (an operand that points into the red zone is the compiler's choice, and
  its red-zone data is not addressable from C);
* `%rsp` is never written (GCC: the stack pointer must be the same after the `asm` as on entry,
  and may not be clobbered), so `push`, `pop`, `call`, `ret` and `leave` are refused;
* the direction flag is clear at function boundaries (System V ABI, 3.2.1), and compiled code
  relies on it: `cld` is always allowed, but after a `std` the block must execute `cld` before
  its end and before any branch (which may leave the block);
* the instructions Kraken lacks (`opaques`), which `parseTemplate` gives as their bytes, write
  the registers the Intel SDM gives them; other bytes, data words and zeros are refused.

**The flags read and set** (`flagUse`) are the Intel SDM's "Flags Affected" (a flag it calls
undefined is not set), validated like the write set: under Kraken's semantics, changing the
flags an instruction does not read changes nothing else, nor the flags it sets, and those do
not vary with the resolution of Kraken's nondeterminism.

Branches out of the block (`asm goto`) are not followed: the code they reach is the compiler's.
-/

@[expose] public section

namespace X86Asm.InlineAsm

open Kraken.X64

/-! ## Names -/

/-- The 64-bit register a register operand belongs to. -/
def reg64Of {w : Width} : Reg w → Reg64
  | .low r _ => r
  | .ah => .rax
  | .bh => .rbx
  | .ch => .rcx
  | .dh => .rdx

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

/-- The GCC names of a general-purpose register at every width. -/
def reg64Names : Reg64 → List String
  | .rax => ["rax", "eax", "ax", "al", "ah"]
  | .rbx => ["rbx", "ebx", "bx", "bl", "bh"]
  | .rcx => ["rcx", "ecx", "cx", "cl", "ch"]
  | .rdx => ["rdx", "edx", "dx", "dl", "dh"]
  | .rsi => ["rsi", "esi", "si", "sil"]
  | .rdi => ["rdi", "edi", "di", "dil"]
  | .rsp => ["rsp", "esp", "sp", "spl"]
  | .rbp => ["rbp", "ebp", "bp", "bpl"]
  | .r8 => ["r8", "r8d", "r8w", "r8b"]
  | .r9 => ["r9", "r9d", "r9w", "r9b"]
  | .r10 => ["r10", "r10d", "r10w", "r10b"]
  | .r11 => ["r11", "r11d", "r11w", "r11b"]
  | .r12 => ["r12", "r12d", "r12w", "r12b"]
  | .r13 => ["r13", "r13d", "r13w", "r13b"]
  | .r14 => ["r14", "r14d", "r14w", "r14b"]
  | .r15 => ["r15", "r15d", "r15w", "r15b"]

/-- What a clobber name names. -/
inductive Clobber where
  | gpr (r : Reg64)
  | vec (n : Nat)
  | cc
  | memory
  | redzone
  /-- A register no Kraken instruction writes (x87, MMX, mask registers). -/
  | other (name : String)
  deriving DecidableEq, Repr

/-- `N` for `pfx ++ N` with `N < bound` written in decimal without leading zeros. -/
def numbered (pfx s : String) (bound : Nat) : Option Nat :=
  if s.startsWith pfx then
    let d := (s.drop pfx.length).copy
    match d.toNat? with
    | some n => if n < bound && toString n == d then some n else none
    | none => none
  else none

/-- Read a clobber name (see the module documentation). -/
def Clobber.ofName? (name : String) : Option Clobber :=
  let n := if name.startsWith "%" then (name.drop 1).copy else name
  match n with
  | "cc" | "flags" => some .cc
  | "memory" => some .memory
  | "redzone" => some .redzone
  | "st" => some (.other n)
  | _ =>
    match allReg64.find? (fun r => (reg64Names r).contains n) with
    | some r => some (.gpr r)
    | none =>
      match numbered "xmm" n 32 <|> numbered "ymm" n 32 <|> numbered "zmm" n 32 with
      | some k => some (.vec k)
      | none =>
        if (numbered "st(" (n.dropEnd 1).copy 8).isSome && n.endsWith ")" ||
            (numbered "mm" n 8).isSome || (numbered "k" n 8).isSome then some (.other n)
        else none

def isClobberName (name : String) : Bool := (Clobber.ofName? name).isSome

/-! ## The write set -/

/-- A memory write: an explicit destination at an address size, with its size in bytes; a
dynamically addressed one (its operand names only a base); or an implicit store. -/
inductive MemWrite where
  | addr (aw : Width) (a : AddrExpr) (size : Nat)
  | dynamic (aw : Width) (a : AddrExpr) (what : String)
  | implicit (what : String)
  deriving DecidableEq, Repr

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
def reg {w : Width} (r : Reg w) : Effects := gpr (reg64Of r)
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

open Effects in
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

open Effects in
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

/-! ## The status flags an instruction reads and sets -/

/-- A status flag (Intel SDM, Vol. 1, 3.4.3.1). -/
inductive Flag where
  | cf | pf | af | zf | sf | of
  deriving DecidableEq, Repr

def Flag.name : Flag → String
  | .cf => "CF" | .pf => "PF" | .af => "AF" | .zf => "ZF" | .sf => "SF" | .of => "OF"

def allFlags : List Flag := [.cf, .pf, .af, .zf, .sf, .of]

/-- The flags a condition tests (Intel SDM, Jcc, "Jump if Condition Is Met"). -/
def condFlags : CondCode → List Flag
  | .o | .no => [.of]
  | .c | .nc => [.cf]
  | .z | .nz => [.zf]
  | .be | .a => [.cf, .zf]
  | .s | .ns => [.sf]
  | .p | .np => [.pf]
  | .l | .ge => [.sf, .of]
  | .le | .g => [.zf, .sf, .of]

/-- The status flags an instruction reads, and those it always sets: to a value that does not
depend on the flags before it other than those it reads (Intel SDM, "Flags Affected" of each
instruction; a flag the SDM calls undefined, or that a count of zero leaves unchanged, is not
set). -/
structure FlagUse where
  reads : List Flag := []
  sets : List Flag := []
  deriving DecidableEq, Repr, Inhabited

/-- The flags a shift sets with a count `c` (already masked, Intel SDM, SAL/SAR/SHL/SHR): none
for `0`; `CF` below the width (it is undefined from the width on), `OF` for `1`, and `SF`,
`ZF`, `PF`. -/
def shiftSets (bits c : Nat) : List Flag :=
  if c == 0 then [] else
  (if c < bits then [.cf] else []) ++ (if c == 1 then [.of] else []) ++ [.sf, .zf, .pf]

/-- The flags a rotate sets with a masked count `c` (Intel SDM, RCL/RCR/ROL/ROR): `CF` for a
non-zero count, and `OF` for `1`. -/
def rotateSets (c : Nat) : List Flag :=
  if c == 0 then [] else [.cf] ++ (if c == 1 then [.of] else [])

/-- A literal shift count, masked as the hardware masks it (to 5 bits, 6 for 64-bit operands);
`none` for `%cl` or a symbolic count. -/
def maskedCount (w : Width) : ShiftCountExpr → Option Nat
  | .imm8 (.int64 v) => some ((v.toInt % 256).toNat &&& (if w == .W64 then 0x3f else 0x1f))
  | _ => none

/-- The flags an operation of width `w` reads and sets (see `FlagUse`). Exhaustive, as
`opEffects`. -/
def opFlagUse {w : Width} : Operation w → FlagUse
  | .add .. | .sub .. | .cmp .. | .neg _ | .xadd .. | .cmpxchg .. | .popcnt .. =>
    { sets := allFlags }
  | .adc .. | .sbb .. => { reads := [.cf], sets := allFlags }
  | .and .. | .or .. | .xor .. | .test .. => { sets := [.cf, .of, .sf, .zf, .pf] }
  | .inc _ | .dec _ => { sets := [.of, .sf, .zf, .af, .pf] }
  | .mul _ | .imul1 _ | .imul .. => { sets := [.cf, .of] }
  | .bt .. | .bts .. | .btr .. | .btc .. => { sets := [.cf] }
  | .bsf .. | .bsr .. | .cmpxchg16b _ => { sets := [.zf] }
  | .tzcnt .. | .lzcnt .. => { sets := [.cf, .zf] }
  | .adcx .. => { reads := [.cf], sets := [.cf] }
  | .adox .. => { reads := [.of], sets := [.of] }
  | .shl _ c | .shr _ c | .sar _ c => { sets := ((maskedCount w c).map (shiftSets w.bits)).getD [] }
  | .rol _ c | .ror _ c => { sets := ((maskedCount w c).map rotateSets).getD [] }
  | .rcl _ c | .rcr _ c => { reads := [.cf], sets := ((maskedCount w c).map rotateSets).getD [] }
  | .shld _ _ c | .shrd _ _ c =>
    -- Intel SDM, SHLD/SHRD: a count above the width leaves every flag undefined.
    { sets := ((maskedCount w c).map fun n => if n ≤ w.bits then shiftSets (w.bits + 1) n
        else []).getD [] }
  | .setcc cc _ | .cmovcc cc .. | .jcc cc _ => { reads := condFlags cc }
  | .div _ | .idiv _ => {}
  | .mov .. | .movsx .. | .movzx .. | .push _ | .pop _ | .leave | .cbw | .cwd | .movs _
  | .stos _ | .lea .. | .mulx .. | .not _ | .bswap _ | .xchg .. | .rorx .. | .shlx ..
  | .shrx .. | .sarx .. | .cld | .std | .jrcxz _ | .jmp .. | .call .. | .ret | .ud2 | .hlt
  | .endbr64 | .nop _ | .nopalign .. | .prefetch .. | .mfence => {}

/-- The flags a vector operation reads and sets: `comis*`/`ucomis*` set them all (Intel SDM,
COMISS: `ZF`, `PF`, `CF` from the comparison, `OF`, `SF`, `AF` cleared); no other one touches
them (`AvxOperation` is matched exhaustively by `avxEffects`, which says which write flags). -/
def avxFlagUse {w : AvxWidth} (op : AvxOperation w) : FlagUse :=
  match op with
  | .ucomiss .. | .ucomisd .. | .comiss .. | .comisd .. => { sets := allFlags }
  | _ => {}

def flagUse : Instr → FlagUse
  | .regular _ _ op _ => opFlagUse op
  | .avx _ _ op => avxFlagUse op

/-! ## Instructions Kraken lacks

Common inline-asm instructions that Kraken's AST does not have (`docs/KRAKEN.md`, IA1). A
template may contain them: `parseTemplate` gives each as its bytes (`Item.kraken (.byteArray
…)`, so printing and the object writer emit them as data), and `checkClobbers` reads such an
item back by its bytes, with the registers it writes from the Intel SDM. Nothing else is
claimed: they have no Kraken semantics (a program check that interprets code, as
`--stack-protector`'s, refuses to run through them), and their write sets are the SDM's, not
validated against Kraken. None of them reads or writes the status flags or memory (SDM, "Flags
Affected: None"); the fences order memory accesses without writing any. -/

/-- An instruction Kraken lacks: its mnemonic (no operands), its bytes (Intel SDM opcode
tables), the general-purpose registers it reads and writes (32-bit results zero-extend, so the
whole register is written), and the CPU feature it needs, if any. -/
structure Opaque where
  mnemonic : String
  bytes : List UInt8
  reads : List Reg64 := []
  writes : List Reg64 := []
  feature : Option Feature := none
  deriving Repr

/-- `pause` (`F3 90`), `lfence` (`0F AE E8`), `sfence` (`0F AE F8`); `rdtsc` (`0F 31`: the
time-stamp counter into `EDX:EAX`); `rdtscp` (`0F 01 F9`: likewise, and `IA32_TSC_AUX` into
`ECX`; CPUID `RDTSCP`, which not every x86-64 processor has); `cpuid` (`0F A2`: reads the leaf
in `EAX` and the subleaf in `ECX`, writes `EAX`, `EBX`, `ECX` and `EDX`). -/
def opaques : List Opaque :=
  [ { mnemonic := "pause", bytes := [0xf3, 0x90] },
    { mnemonic := "lfence", bytes := [0x0f, 0xae, 0xe8] },
    { mnemonic := "sfence", bytes := [0x0f, 0xae, 0xf8] },
    { mnemonic := "rdtsc", bytes := [0x0f, 0x31], writes := [.rax, .rdx] },
    { mnemonic := "rdtscp", bytes := [0x0f, 0x01, 0xf9], writes := [.rax, .rdx, .rcx],
      feature := some .rdtscp },
    { mnemonic := "cpuid", bytes := [0x0f, 0xa2], reads := [.rax, .rcx],
      writes := [.rax, .rbx, .rcx, .rdx] } ]

/-- The instruction named `m` (lowercase). -/
def Opaque.named? (m : String) : Option Opaque := opaques.find? (·.mnemonic == m)

/-- The instruction whose bytes are `b`. -/
def Opaque.ofBytes? (b : ByteArray) : Option Opaque := opaques.find? (·.bytes == b.toList)

/-- The item of the instruction: its bytes. -/
def Opaque.item (o : Opaque) : Item := .kraken (.byteArray ⟨o.bytes.toArray⟩)

/-! ## The check -/

/-- A declared register output operand, as the compiler substituted it (`=r`, `+r`, `=x`).
Memory outputs (`=m`) grant nothing: a store to one needs `"memory"`. -/
inductive Output where
  | gpr (r : Reg64)
  | vec (n : Nat)
  deriving DecidableEq, Repr

/-- The output for a register operand of any width. -/
def Output.ofReg {w : Width} (r : Reg w) : Output := .gpr (reg64Of r)

/-- What an instruction writes that the outputs and clobbers do not allow. -/
inductive ClobberIssue where
  | gpr (r : Reg64)
  | vec (n : Nat)
  | flags
  | memory (w : MemWrite)
  | redzone (w : MemWrite)
  | stackPointer
  /-- A branch while the direction flag may be set (after `std`). -/
  | directionFlagAtBranch
  /-- The block ends with the direction flag set. -/
  | directionFlagLeftSet
  /-- Reads status flags that no earlier instruction of the block set: flags are never an input
  of an asm statement. -/
  | flagsInput (flags : List Flag)
  /-- Executes data (bytes other than an instruction of `opaques`, a data word, zeros). -/
  | uninterpreted
  deriving DecidableEq, Repr

/-- An issue, at the index of its item (the last item's for `directionFlagLeftSet`). -/
structure ClobberError where
  index : Nat
  issue : ClobberIssue
  deriving DecidableEq, Repr

/-- A memory write, for a diagnostic. -/
def MemWrite.describe : MemWrite → String
  | .addr aw a n => s!"{n} bytes at {Kraken.X64.ATT.addr aw a}"
  | .dynamic aw a w => s!"memory near {Kraken.X64.ATT.addr aw a} ({w})"
  | .implicit w => s!"memory ({w})"

def ClobberIssue.describe : ClobberIssue → String
  | .gpr r => s!"writes %{(reg64Names r).head!}, which is neither an output nor a clobber"
  | .vec n => s!"writes %xmm{n}, which is neither an output nor a clobber"
  | .flags => "writes the flags without the \"cc\" clobber"
  | .memory w => s!"writes {w.describe} without the \"memory\" clobber"
  | .redzone w => s!"writes {w.describe}, in the red zone, without the \"redzone\" clobber"
  | .stackPointer => "writes %rsp (the stack pointer must be unchanged by an asm block)"
  | .directionFlagAtBranch => "branches while the direction flag may be set (after std)"
  | .directionFlagLeftSet => "leaves the direction flag set (std without a later cld)"
  | .flagsInput fs =>
    s!"reads {", ".intercalate (fs.map Flag.name)} before the block sets {if fs.length == 1 then "it" else "them"} (the flags are never an input of an asm statement)"
  | .uninterpreted => "executes data the check cannot interpret"

instance : ToString ClobberError where
  toString e := s!"inline asm, instruction {e.index}: {e.issue.describe}"

/-- Why `checkClobbers` fails: an unknown clobber name, or the issues found. -/
inductive ClobberCheckError where
  | unknownClobber (name : String)
  | issues (errs : Array ClobberError)
  deriving Repr

instance : ToString ClobberCheckError where
  toString
    | .unknownClobber n => s!"inline asm: unknown clobber `{n}`"
    | .issues es => "\n".intercalate (es.toList.map toString)

/-- The red zone's size below `%rsp` (System V AMD64 ABI, 3.2.2). -/
def redZoneSize : Int := 128

/-- The stack and frame pointer registers, at every width (the red-zone rule). -/
def stackRegNames : List String := ["rsp", "esp", "sp", "spl", "rbp", "ebp", "bp", "bpl"]

/-- Whether an instruction names the stack or frame pointer in an operand (as a register or in
an address), read from its printing (`x86_64.printInstr`, lexed by `Att.lex`; an instruction
whose printing does not lex counts as naming it), or writes `%rsp`. -/
def namesStack (i : Instr) : Bool :=
  (effects i).gprs.contains .rsp ||
  match Att.lex (x86_64.printInstr i) with
  | .ok ts => ts.any fun
    | (.reg r, _) => stackRegNames.contains r.toLower
    | _ => false
  | .error _ => true

/-- What a memory write needs (see the module documentation): `"memory"`, `"redzone"`, or
both. `stack`: the block names the stack or frame pointer (`namesStack`). -/
def MemWrite.needs (stack : Bool) : MemWrite → Bool × Bool
  | .addr .W64 { base := some (.reg .rsp), idx := none, disp := .int64 d, seg := none } n =>
    let lo := d.toInt
    (lo < -redZoneSize || lo + n > 0, true)
  | .addr .. | .dynamic .. | .implicit _ => (true, stack)

/-- The issues of one instruction's write set. -/
def effectIssues (e : Effects) (outputs : List Output) (cl : List Clobber)
    (stack : Bool := false) : List ClobberIssue :=
  let gprOk (r : Reg64) := outputs.contains (.gpr r) || cl.contains (.gpr r)
  let vecOk (n : Nat) := outputs.contains (.vec n) || cl.contains (.vec n)
  (if e.gprs.contains .rsp then [.stackPointer] else []) ++
  (e.gprs.eraseDups.filter (fun r => r != .rsp && !gprOk r)).map .gpr ++
  (e.vecs.eraseDups.filter (!vecOk ·)).map .vec ++
  (if e.flags && !cl.contains .cc then [.flags] else []) ++
  e.mems.flatMap fun m =>
    let (mem, rz) := m.needs stack
    (if mem && !cl.contains .memory then [.memory m] else []) ++
      (if rz && !cl.contains .redzone then [.redzone m] else [])

/-- Check the instructions' writes against the declared outputs and clobbers (see the module
documentation); every issue is reported. The instructions of `opaques`, given as their bytes,
write their SDM registers; other bytes, data words and zeros are refused (`uninterpreted`);
the other items write nothing. An unknown clobber name is refused first, as `parseTemplate`
refuses it. With `implicitCc`, the flags count as clobbered whether or not `"cc"` is declared,
as GCC treats every asm statement on x86 (GCC manual, "Extended Asm", "Clobbers and Scratch
Registers"); the default is the strict reading, under which a flag write needs `"cc"`. Either
way a status flag read before the block sets it is refused (`flagsInput`). -/
def checkClobbers (items : Array Item) (outputs : List Output) (clobbers : List String)
    (implicitCc : Bool := false) : Except ClobberCheckError Unit := do
  let cl ← clobbers.mapM fun c => match Clobber.ofName? c with
    | some k => .ok k
    | none => .error (.unknownClobber c)
  let cl := if implicitCc then .cc :: cl else cl
  let mut errs : Array ClobberError := #[]
  let mut dfSet := false
  -- The flags every path to the current item has set: after the first branch (which may jump
  -- forward over later settings) the set no longer grows.
  let mut flagsSet : List Flag := []
  let mut branched := false
  let stack := items.any fun | .kraken (.instr i) => namesStack i | _ => false
  for h : k in [0:items.size] do
    match items[k] with
    | .kraken (.instr i) =>
      let e := effects i
      let fu := flagUse i
      let unset := fu.reads.filter (!flagsSet.contains ·)
      unless unset.isEmpty do errs := errs.push { index := k, issue := .flagsInput unset }
      for issue in effectIssues e outputs cl stack do errs := errs.push { index := k, issue }
      if let some b := e.df then dfSet := b
      if e.branch && dfSet then errs := errs.push { index := k, issue := .directionFlagAtBranch }
      unless branched do flagsSet := flagsSet ++ fu.sets.filter (!flagsSet.contains ·)
      if e.branch then branched := true
    | .kraken (.byteArray b) =>
      if b.size == 0 then continue
      match Opaque.ofBytes? b with
      | some o =>
        for issue in effectIssues { gprs := o.writes } outputs cl stack do
          errs := errs.push { index := k, issue }
      | none => errs := errs.push { index := k, issue := .uninterpreted }
    | .kraken (.word ..) => errs := errs.push { index := k, issue := .uninterpreted }
    | .zero n => if n != 0 then errs := errs.push { index := k, issue := .uninterpreted }
    | _ => pure ()
  if dfSet then errs := errs.push { index := items.size - 1, issue := .directionFlagLeftSet }
  if errs.isEmpty then return () else throw (.issues errs)

end X86Asm.InlineAsm
