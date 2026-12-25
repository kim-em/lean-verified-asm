/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Program.X86
public import X86Asm.Att.Parse
public import X86Asm.Feature
public import X86Asm.Elf.Object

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
* in either mode, a status flag read must be set on every path to the instruction
  (`flagsBefore`: set by an earlier instruction and not made undefined since, along every path
  through the block's control flow, `flowItems`: a jump to a constant displacement in a block
  whose layout is fixed and known to be `as`'s goes to its target, and any other branch may
  jump to any item; `flagsBefore_sound` proves the analysis sound over those edges): GCC has no flags input
  operand, so the flags on entry are the compiler's leftovers;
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
  the registers the Intel SDM gives them; other bytes, data words and zeros are refused;
* a jump to a constant displacement (`jmp .+k`) that lands inside the block must land at the
  start of an item (`jumpTargetIssues`), so that every item runs from its first byte; and a
  block with an integer `%rip` displacement has no indirect jump or call
  (`indirectBranchIssues`, conservatively: the block could jump to an address inside itself).

**The block contract.** The flag analysis and the jump targets (`flagsBefore`,
`jumpTargetIssues`) rest on two assumptions about how the block is assembled and entered, part
of the check's contract since the check sees neither:

* *single entry*: control from outside the block enters it only at its first item, never in
  its interior, including through code that the block's own jumps out of it reach. This was
  already the analysis's assumption before jump targets were followed (the block is entered at
  its first item with no flag set; branches out of it are not followed). GCC meets it: an asm
  statement's template has no labels (`parseTemplate` refuses them), so compiled code can only
  fall into it or leave it, and `asm goto` labels are the compiler's, outside it. A caller
  that passes `Item` arrays to `checkClobbers` directly must meet it too;
* *the layout*: the block's items are laid out with nothing between them, each at the length
  the encoder gives it (`itemSize?`, for the context-free items of `lengthContextFree`).

The object
writer lays blocks out so. GNU `as` does when it runs with its default options and reaches the
block in its default state; anything that makes it pad or re-encode is outside the contract,
whether an option or earlier source. Examples (not a complete list): the options `-O*` (`-O1`
shortens `movq $0, %rax` from seven bytes to five), `-malign-branch*` and
`-mbranches-within-32B-boundaries` (padding that depends on the block's offset in its
section) and `-mlfence-*` (inserted instructions); and directives before the block such as
`.bundle_align_mode` (bundle padding: `tests/inline-asm/corpus.json`'s
`outside-contract-bundle-align`) or `.code16`/`.code32`. GCC passes `as` only `--64`, and
`--gdwarf-5` for `-g`, never `-O`, and emits none of those directives in 64-bit code. Inside
a template nothing else can add padding: `parseTemplate` refuses every directive (`.align`,
`.p2align`, `.nops`, `.fill`, …) and label; among items given directly, an alignment leaves the
layout unknown (`itemSize?`), as does Kraken's `nopalign` pseudo-instruction (which the encoder
refuses), and data words and zeros take their sizes as written (and are refused anyway,
`uninterpreted`).

**The flags read, set, preserved and kept defined** (`flagUse`) are the Intel SDM's "Flags
Affected" (a flag it calls undefined is in none of the last three, so it is no longer set after
the instruction), validated like the write set: under Kraken's semantics, changing the flags an
instruction does not read changes nothing else, nor the flags it sets, nor a flag that stays
defined when that flag itself is kept; neither the flags it sets nor those that stay defined
vary with the resolution of Kraken's nondeterminism; and the flags it preserves are unchanged.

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

open _root_.X86Asm.InlineAsm.Effects in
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

open _root_.X86Asm.InlineAsm.Effects in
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

/-- The status flags an instruction reads, those it always sets (to a value that does not
depend on the flags before it other than those it reads), those it leaves unchanged, and those
that stay defined (Intel SDM, "Flags Affected" of each instruction). A flag that *stays defined*
may change, but to a value that depends on no flag before it other than itself and those it
reads, as a shift by `%cl` keeps `ZF` for a zero count and sets it otherwise: it is set after the
instruction if it was set before. The last three are disjoint. A flag in none of them may become
undefined (the SDM's "undefined", or a value that depends on a flag it does not read): after the
instruction it is no longer set. -/
structure FlagUse where
  reads : List Flag := []
  sets : List Flag := []
  preserves : List Flag := allFlags
  staysDefined : List Flag := []
  deriving DecidableEq, Repr, Inhabited

/-- Sets `sets`, leaves `preserves`, keeps `staysDefined` defined, makes the rest undefined. -/
def FlagUse.mk' (sets preserves : List Flag) (reads : List Flag := [])
    (staysDefined : List Flag := []) : FlagUse :=
  { reads, sets, preserves, staysDefined }

/-- The flags set after an instruction with flag use `u`, given those set before it: those it
sets, and those set before that it preserves or that stay defined. -/
def FlagUse.after (u : FlagUse) (before : List Flag) : List Flag :=
  allFlags.filter fun f =>
    u.sets.contains f || (before.contains f && (u.preserves.contains f || u.staysDefined.contains f))

/-- The flags other than `fs`. -/
def allBut (fs : List Flag) : List Flag := allFlags.filter (!fs.contains ·)

/-- A literal shift count, masked as the hardware masks it (to 5 bits, 6 for 64-bit operands);
`none` for `%cl` or a symbolic count. -/
def maskedCount (w : Width) : ShiftCountExpr → Option Nat
  | .imm8 (.int64 v) => some ((v.toInt % 256).toNat &&& (if w == .W64 then 0x3f else 0x1f))
  | _ => none

/-- A shift (Intel SDM, SAL/SAR/SHL/SHR) by a masked count `c`: none changes for `0`;
otherwise `SF`, `ZF` and `PF` are set, `OF` for a count of `1` (undefined otherwise), `AF` is
undefined, and `CF` is the last bit shifted out, except that for `shl`/`shr` it is undefined
from the operand's width on (`sar`: `arith`). By `%cl`, which may be zero (keeping every flag),
`SF`, `ZF` and `PF` stay defined, and so does `CF` for `sar` and for 32- and 64-bit operands,
whose masked count (at most 31 or 63) is below the width; `OF` and `AF` may become undefined. -/
def shiftUse (bits : Nat) (arith : Bool) : Option Nat → FlagUse
  | some 0 => {}
  | some c =>
    .mk' ((if arith || c < bits then [.cf] else []) ++ (if c == 1 then [.of] else []) ++
      [.sf, .zf, .pf]) []
  | none => .mk' [] [] (staysDefined := (if arith || bits ≥ 32 then [.cf] else []) ++ [.sf, .zf, .pf])

/-- `rol`/`ror` (Intel SDM, ROL/ROR) by a masked count `c`: none changes for `0`; otherwise
`CF` is set, `OF` for `1` (undefined otherwise), and `SF`, `ZF`, `AF`, `PF` are unchanged. By
`%cl`, `CF` stays defined (unchanged for a zero count, set otherwise) and `OF` may become
undefined. -/
def rotateUse : Option Nat → FlagUse
  | some 0 => {}
  | some c => .mk' ([.cf] ++ (if c == 1 then [.of] else [])) [.pf, .af, .zf, .sf]
  | none => .mk' [] [.pf, .af, .zf, .sf] (staysDefined := [.cf])

/-- `rcl`/`rcr` (Intel SDM, RCL/RCR) of width `w` by a masked count `c`, whose rotation count
is `c` mod 9 for bytes and mod 17 for words: none changes for `c = 0`; for a rotation count of
`0` otherwise, `CF` is unchanged and not read, and `OF` undefined; otherwise `CF` is read and
set, `OF` set for `c = 1` (undefined otherwise), and `SF`, `ZF`, `AF`, `PF` are unchanged. By
`%cl`, `CF` is read and set (unchanged for a zero rotation count) and `OF` may change. -/
def rotateCarryUse (w : Width) : Option Nat → FlagUse
  | some 0 => {}
  | some c =>
    let t := match w with | .W8 => c % 9 | .W16 => c % 17 | _ => c
    if t == 0 then .mk' [] (allBut [.of])
    else .mk' ([.cf] ++ (if c == 1 then [.of] else [])) [.pf, .af, .zf, .sf] [.cf]
  | none => .mk' [.cf] [.pf, .af, .zf, .sf] [.cf]

/-- `shld`/`shrd` (Intel SDM, SHLD/SHRD) by a masked count `c`: none changes for `0`; above the
width every flag is undefined; otherwise `CF`, `SF`, `ZF`, `PF` are set, `OF` for `1`, `AF` is
undefined. By `%cl`, for 32- and 64-bit operands (whose masked count never exceeds the width)
`CF`, `SF`, `ZF` and `PF` stay defined; for 16-bit ones, whose count may, no flag does. -/
def doubleShiftUse (bits : Nat) : Option Nat → FlagUse
  | some 0 => {}
  | some c =>
    if c > bits then .mk' [] [] else .mk' ([.cf, .sf, .zf, .pf] ++ (if c == 1 then [.of] else [])) []
  | none => .mk' [] [] (staysDefined := if bits ≥ 32 then [.cf, .sf, .zf, .pf] else [])

/-- The flags an operation of width `w` reads, sets and leaves unchanged (see `FlagUse`).
Exhaustive, as `opEffects`. -/
def opFlagUse {w : Width} : Operation w → FlagUse
  | .add .. | .sub .. | .cmp .. | .neg _ | .xadd .. | .cmpxchg .. | .popcnt .. =>
    .mk' allFlags []
  | .adc .. | .sbb .. => .mk' allFlags [] [.cf]
  -- `AF` undefined.
  | .and .. | .or .. | .xor .. | .test .. => .mk' [.cf, .of, .sf, .zf, .pf] []
  | .inc _ | .dec _ => .mk' [.of, .sf, .zf, .af, .pf] [.cf]
  -- `SF`, `ZF`, `AF`, `PF` undefined.
  | .mul _ | .imul1 _ | .imul .. => .mk' [.cf, .of] []
  -- `ZF` unchanged; `OF`, `SF`, `AF`, `PF` undefined.
  | .bt .. | .bts .. | .btr .. | .btc .. => .mk' [.cf] [.zf]
  -- The others undefined.
  | .bsf .. | .bsr .. => .mk' [.zf] []
  | .cmpxchg16b _ => .mk' [.zf] (allBut [.zf])
  | .tzcnt .. | .lzcnt .. => .mk' [.cf, .zf] []
  | .adcx .. => .mk' [.cf] (allBut [.cf]) [.cf]
  | .adox .. => .mk' [.of] (allBut [.of]) [.of]
  | .shl _ c | .shr _ c => shiftUse w.bits false (maskedCount w c)
  | .sar _ c => shiftUse w.bits true (maskedCount w c)
  | .rol _ c | .ror _ c => rotateUse (maskedCount w c)
  | .rcl _ c | .rcr _ c => rotateCarryUse w (maskedCount w c)
  | .shld _ _ c | .shrd _ _ c => doubleShiftUse w.bits (maskedCount w c)
  | .setcc cc _ | .cmovcc cc .. | .jcc cc _ => { reads := condFlags cc }
  | .div _ | .idiv _ => .mk' [] []
  | .mov .. | .movsx .. | .movzx .. | .push _ | .pop _ | .leave | .cbw | .cwd | .movs _
  | .stos _ | .lea .. | .mulx .. | .not _ | .bswap _ | .xchg .. | .rorx .. | .shlx ..
  | .shrx .. | .sarx .. | .cld | .std | .jrcxz _ | .jmp .. | .call .. | .ret | .ud2 | .hlt
  | .endbr64 | .nop _ | .nopalign .. | .prefetch .. | .mfence => {}

/-- The flags a vector operation reads, sets and leaves unchanged: `comis*`/`ucomis*` set them
all (Intel SDM, COMISS: `ZF`, `PF`, `CF` from the comparison, `OF`, `SF`, `AF` cleared); no
other one touches them (`AvxOperation` is matched exhaustively by `avxEffects`, which says
which write flags). -/
def avxFlagUse {w : AvxWidth} (op : AvxOperation w) : FlagUse :=
  match op with
  | .ucomiss .. | .ucomisd .. | .comiss .. | .comisd .. => .mk' allFlags []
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
  /-- Reads status flags that are not set on every path to it (`flagsBefore`): flags are never
  an input of an asm statement. -/
  | flagsInput (flags : List Flag)
  /-- Executes data (bytes other than an instruction of `opaques`, a data word, zeros). -/
  | uninterpreted
  /-- A jump to a constant displacement (`jmp .+k`) whose target is inside the block but not at
  the start of an item, or cannot be placed (`jumpTargetIssues`). -/
  | branchIntoInstruction
  /-- An indirect jump or call in a block that has an integer `%rip` displacement
  (`indirectBranchIssues`). -/
  | indirectBranchWithRipOffset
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
    s!"reads {", ".intercalate (fs.map Flag.name)} without setting {if fs.length == 1 then "it" else "them"} first on every path (the flags are never an input of an asm statement)"
  | .uninterpreted => "executes data the check cannot interpret"
  | .branchIntoInstruction =>
    "jumps into the block other than to the start of an instruction (or to an offset the check cannot place)"
  | .indirectBranchWithRipOffset =>
    "branches indirectly in a block with an integer %rip displacement (an address that may be inside the block)"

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

/-- Whether an instruction's length is context-free: it names no symbol or label anywhere (no
`jcc`/`jrcxz` label, and every constant of its operands, branch target, immediate and
displacement alike, an integer literal, `X86.instrConsts`), and GNU `as` does not encode it
with another length than the encoder (`Elf.asLengthDiffers`). `as` then picks each field's
width from the literal as written and from the instruction alone, with nothing to resolve
later: no symbol whose value, section, binding or visibility another part of the file
decides (`jmp f@PLT` shrinks to two bytes next to a hidden definition of `f`, `addl $c, %eax`
to an 8-bit immediate after `.equ c, 1`), and no relaxation, since a jump to a literal
displacement (`jmp .+k`) has its size from `k` alone (`Elf.fixedBranchSize`). -/
def lengthContextFree (i : Instr) : Bool :=
  (X86.branchLabels i).isEmpty &&
    (X86.instrConsts i).all (fun | (_, .int64 _) => true | _ => false) &&
    (Elf.asLengthDiffers i).isNone

/-- The size of an item in the block as GNU `as` and the object writer lay it out
(`Elf.encodeAs`, with `Elf.fixedBranchSize`), or `none` when it may depend on the code around
the block or is not `as`'s: an instruction whose length is not context-free
(`lengthContextFree`: one naming a symbol, which includes every branch the layout may relax,
or one `as` encodes with another length, such as `xchgq %rax, %rax`, `as`'s one-byte `nop`), an
alignment, or an instruction the encoder refuses. Otherwise the encoder's length is `as`'s, the
claim the object writer rests on too (validated against `as` by the encoding oracle, the
displacement sweep, the direct ELF comparison, and for templates by `tests/inline-asm/run.py`,
which compares each fixed layout with `as`'s, alone and among definitions of the symbols the
template names). -/
def itemSize? : Item → Option Nat
  | .kraken (.instr i) =>
    if !lengthContextFree i then none
    else (Elf.encodeAs i (Elf.fixedBranchSize i)).toOption.map (·.bytes.length)
  | .kraken (.byteArray b) => some b.size
  | .kraken (.word n _) => some n
  | .zero n => some n
  | .align .. => none
  | .kraken (.label _) | .loc .. | .cfi _ | .comment _ | .comm _ => some 0

/-- The offset of each item in the block as the object writer lays it out, and the block's size
(`starts[items.size]`), when every item's size is fixed (`itemSize?`). -/
def itemStarts? (items : Array Item) : Option (Array Nat) := do
  let sizes ← items.toList.mapM itemSize?
  return sizes.foldl (fun (acc : Array Nat) n => acc.push (acc.back! + n)) #[0]

/-- Where a jump to a constant displacement lands. -/
inductive Landing where
  /-- At the start of item `j` (the first of the items that start there). -/
  | item (j : Nat)
  /-- Outside the block: before it, or from its end on. -/
  | outside
  /-- Inside the block, but not at the start of an item. -/
  | inside
  /-- Unknown: the block's layout is not fixed (`itemStarts?`). -/
  | unknown
  deriving DecidableEq, Repr

/-- The displacement of a jump or call to a constant displacement (`jmp .+k`, `call .+k`:
`.rel (.int64 k)`, from the end of the instruction). -/
def relJump? : Instr → Option Int
  | .regular _ _ (.jmp (.rel (.int64 d)) _) _ | .regular _ _ (.call (.rel (.int64 d)) _) _ =>
    some d.toInt
  | _ => none

/-- Where each item's jump to a constant displacement (`relJump?`, from the end of the
instruction) lands (`none`: the item is not such a jump), from one layout (`itemStarts?`) and
one index from each offset to the first item starting there, shared by `jumpTargetIssues` and
`flowItems`. Linear in the items. -/
def jumpLandings (items : Array Item) : Array (Option Landing) :=
  let disps := items.map fun | .kraken (.instr i) => relJump? i | _ => none
  if disps.all (·.isNone) then disps.map fun _ => none else
  match itemStarts? items with
  | none => disps.map (·.map fun _ => .unknown)
  | some starts =>
    let index : Std.HashMap Nat Nat := (List.range items.size).foldr
      (fun j (m : Std.HashMap Nat Nat) => m.insert starts[j]! j) {}
    let total := starts.back!
    (List.range items.size).toArray.map fun k => (disps[k]?.join).map fun d =>
      let t : Int := ((starts[k + 1]! : Nat) : Int) + d
      if t < 0 || t ≥ (total : Int) then .outside
      else match index[t.toNat]? with
        | some j => .item j
        | none => .inside

/-- The items whose jump to a constant displacement (`relJump?`) may land inside the block other
than at the start of an item (`jumpLandings`): the write sets of the items are what the block
executes only if every path runs them from their first byte (a jump into the middle of `sfence`,
`0f ae f8`, would run `f8`, `clc`, and what follows). A target before the block or from its
end on leaves it. When the layout is not fixed (`itemStarts?`), every such jump is refused. -/
def jumpTargetIssues (landings : Array (Option Landing)) : List Nat :=
  (List.range landings.size).filter fun k =>
    match (landings[k]?.join : Option Landing) with
    | some .inside | some .unknown => true
    | _ => false

/-- An item's place in the block's control flow, for `flagsBefore`. -/
structure FlowItem where
  use : FlagUse := {}
  /-- Whether it may continue with the next item (all but an unconditional `jmp`). -/
  next : Bool := true
  /-- The items it may jump to: `none` for every item (an unknown target), `some js` for those
  in `js` (`[]`: it does not jump, or only out of the block). -/
  jumps : Option (List Nat) := some []
  deriving Repr, Inhabited

/-- The control flow of the block's items (`checkClobbers`), given where their jumps land
(`jumpLandings`). A jump to a constant displacement (`relJump?`) in a block whose layout is
fixed (`itemStarts?`) goes to the item at its target,
or leaves the block; any other branch (`jmp *%rax`, `jne foo`, and every branch when the layout
is not fixed) may jump to any item. Only an unconditional `jmp` does not continue with the next
item. A `call` may return to the next item after the callee has run, so it is taken to make
every flag undefined (`call` is refused anyway: it writes `%rsp`). Items other than
instructions use no flag and fall through. -/
def flowItems (items : Array Item) (landings : Array (Option Landing)) : Array FlowItem :=
  (List.range items.size).toArray.map fun k => match (items[k]? : Option Item) with
    | some (.kraken (.instr i)) =>
      let next := !(i matches .regular _ _ (.jmp ..) _)
      let jumps : Option (List Nat) :=
        if !(effects i).branch then some []
        else match (landings[k]?.join : Option Landing) with
          | some (.item j) => some [j]
          | some .outside => some []
          | _ => none
      let use := if i matches .regular _ _ (.call ..) _ then .mk' [] [] else flagUse i
      { use, next, jumps }
    | _ => {}

/-- Whether item `k` of `fs` may be followed by item `j`. -/
def FlowItem.edge (fs : Array FlowItem) (k j : Nat) : Bool :=
  match fs[k]? with
  | some f => (f.next && j == k + 1) || (match f.jumps with | none => true | some js => js.contains j)
  | none => false

/-- The items that item `k` of `fs` may be followed by through its known edges (`FlowItem.edge`
below `fs.size`): the next item, and the known targets of a jump. A jump to an unknown target
(`jumps = none`) may reach every item; `flagsWork` and `flowConsistent` treat those together
(`unknownJump`), with one meet shared by every such jump. -/
def FlowItem.succs (fs : Array FlowItem) (k : Nat) : List Nat :=
  match fs[k]? with
  | some f =>
    (if f.next && k + 1 < fs.size then [k + 1] else []) ++
      (match f.jumps with
        | none => []
        | some js => js.filter (· < fs.size))
  | none => []

/-- Whether item `k` of `fs` jumps to an unknown target (any item). -/
def FlowItem.unknownJump (fs : Array FlowItem) (k : Nat) : Bool :=
  match fs[k]? with
  | some f => f.jumps.isNone
  | none => false

/-- The meet of the entry flags `old` of an item (`none`: not reached yet) with flags `new`
arriving along an edge. -/
def meetFlags (old : Option (List Flag)) (new : List Flag) : List Flag :=
  match old with
  | none => new
  | some o => o.filter new.contains

/-- Meet `new` into item `j`'s entry flags, adding `j` to the worklist when they change. -/
def flagsPush (j : Nat) (new : List Flag) (st : Array (Option (List Flag)) × List Nat) :
    Array (Option (List Flag)) × List Nat :=
  let (ins, work) := st
  let old := ins[j]?.join
  let nw := meetFlags old new
  if j < ins.size && old != some nw then (ins.set! j (some nw), j :: work) else (ins, work)

/-- The flags each item is entered with (`none`: no path reaches it), by a worklist from the
first item, entered with no flag set: an item whose entry flags change is propagated again,
along its known edges (`FlowItem.succs`), and, for a jump to an unknown target, into `any`,
the meet of the flags after every such jump reached so far, which enters every item (each
time `any` changes, at most seven times). Each item's entry is reached once and then only
loses flags, so with `fuel` at least `7 * n + 1` the worklist empties; with too little, `none`. -/
def flagsWork (fs : Array FlowItem) :
    Nat → List Nat → Array (Option (List Flag)) → Option (List Flag) →
      Option (Array (Option (List Flag)))
  | _, [], ins, _ => some ins
  | 0, _ :: _, _, _ => none
  | fuel + 1, k :: work, ins, any =>
    match ins[k]?.join with
    | none => flagsWork fs fuel work ins any
    | some cur =>
      let out := (fs[k]!.use).after cur
      let st := (FlowItem.succs fs k).foldl (fun st j => flagsPush j out st) (ins, work)
      if FlowItem.unknownJump fs k then
        let any' := meetFlags any out
        if any != some any' then
          let st := (List.range fs.size).foldl (fun st j => flagsPush j any' st) st
          flagsWork fs fuel st.2 st.1 (some any')
        else flagsWork fs fuel st.2 st.1 any
      else flagsWork fs fuel st.2 st.1 any

/-- The meet of the flags set after every jump to an unknown target that `R` reaches: the flags
an item may be entered with through such a jump. -/
def unknownMeet (fs : Array FlowItem) (R : Array (Option (List Flag))) : List Flag :=
  allFlags.filter fun f => (List.range fs.size).all fun k =>
    !FlowItem.unknownJump fs k || match R[k]?.join with
      | some S => ((fs[k]!.use).after S).contains f
      | none => true

/-- Whether `R` reaches a jump to an unknown target. -/
def reachesUnknown (fs : Array FlowItem) (R : Array (Option (List Flag))) : Bool :=
  (List.range fs.size).any fun k => FlowItem.unknownJump fs k && (R[k]?.join).isSome

/-- Whether `R` is consistent with the control flow `fs`: one entry per item, the first entered
with no flag set; along every known edge from an item `R` reaches, the target reached with at
most the flags set after the item (`FlagUse.after`); and, when `R` reaches a jump to an unknown
target, every item reached with at most `unknownMeet`. Linear in the number of known edges plus
the items. `flagsBefore` checks its result with this, so that its soundness
(`flagsBefore_sound`) does not depend on the worklist. -/
def flowConsistent (fs : Array FlowItem) (R : Array (Option (List Flag))) : Bool :=
  let any := unknownMeet fs R
  let hasAny := reachesUnknown fs R
  R.size == fs.size && (fs.size == 0 || R[0]? == some (some [])) &&
  ((List.range fs.size).all fun k => match R[k]?.join with
    | none => true
    | some S => (FlowItem.succs fs k).all fun j => match R[j]?.join with
      | some T => T.all ((fs[k]!.use).after S).contains
      | none => false) &&
  ((List.range fs.size).all fun j => match R[j]?.join with
    | some T => T.all any.contains
    | none => !hasAny)

/-- The flags set on entry to each item, on every path (`checkClobbers`), given the block's
control flow (`flowItems`): the worklist's result (`flagsWork`), when it is consistent
(`flowConsistent`), with every flag for an item that no path reaches (it never runs); otherwise
(which does not happen) no flag anywhere. Linear in the number of known edges plus the items. -/
def flagsBefore (fs : Array FlowItem) : Array (List Flag) :=
  let init := (List.range fs.size).toArray.map fun j => if j == 0 then some [] else none
  match flagsWork fs (7 * fs.size + 2) (if fs.size == 0 then [] else [0]) init none with
  | some R => if flowConsistent fs R then R.map (·.getD allFlags) else fs.map fun _ => []
  | none => fs.map fun _ => []

/-- The paths through the block's control flow `fs`, with the flags set along them: the block is
entered at its first item with no flag set, and an edge (`FlowItem.edge`) from item `k`, entered
with the flags `D` set, enters its target with the flags set after `k` (`FlagUse.after`). -/
inductive FlowPath (fs : Array FlowItem) : Nat → List Flag → Prop
  | entry : 0 < fs.size → FlowPath fs 0 []
  | step {k j : Nat} {D : List Flag} : FlowPath fs k D → FlowItem.edge fs k j = true →
      j < fs.size → FlowPath fs j ((fs[k]!.use).after D)

theorem FlagUse.after_mono (u : FlagUse) {S D : List Flag} (h : ∀ f ∈ S, f ∈ D) {f : Flag}
    (hf : f ∈ u.after S) : f ∈ u.after D := by
  simp only [FlagUse.after, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true,
    List.contains_iff_mem] at hf ⊢
  rcases hf with ⟨ha, hs | ⟨hS, hp⟩⟩
  · exact ⟨ha, .inl hs⟩
  · exact ⟨ha, .inr ⟨h f hS, hp⟩⟩

/-- An edge in the block is a known one (`FlowItem.succs`) or from a jump to an unknown
target. -/
theorem FlowItem.edge_cases {fs : Array FlowItem} {k j : Nat} (he : FlowItem.edge fs k j = true)
    (hj : j < fs.size) : j ∈ FlowItem.succs fs k ∨ FlowItem.unknownJump fs k = true := by
  unfold FlowItem.edge at he
  unfold FlowItem.succs FlowItem.unknownJump
  cases hk : fs[k]? with
  | none => simp [hk] at he
  | some f =>
    simp only [hk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
    simp only [List.mem_append]
    rcases he with ⟨hn, rfl⟩ | hjs
    · exact .inl (.inl (by simp [hn, hj]))
    · cases hJ : f.jumps with
      | none => exact .inr (by simp)
      | some js =>
        simp only [hJ, List.contains_iff_mem] at hjs
        exact .inl (.inr (by simp [List.mem_filter, hjs, hj]))

/-- Under a consistent `R`, every item a path reaches is entered with at most the flags set along
that path. -/
theorem flowConsistent_sound (fs : Array FlowItem) (R : Array (Option (List Flag)))
    (hR : flowConsistent fs R = true) {j : Nat} {D : List Flag} (hp : FlowPath fs j D) :
    ∃ S, R[j]? = some (some S) ∧ ∀ f ∈ S, f ∈ D := by
  simp only [flowConsistent, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hR
  obtain ⟨⟨⟨_, h0⟩, hall⟩, hany⟩ := hR
  induction hp with
  | entry hpos =>
    refine ⟨[], ?_, by simp⟩
    rcases h0 with h | h
    · omega
    · exact h
  | @step k j D _ hedge hj ih =>
    obtain ⟨S, hk, hS⟩ := ih
    have hkn : k < fs.size := by
      have := (Array.getElem?_eq_some_iff.mp hk).1
      omega
    rcases FlowItem.edge_cases hedge hj with hsucc | hunk
    · have hk' := hall k hkn
      simp only [hk, Option.join_some, List.all_eq_true] at hk'
      have := hk' j hsucc
      cases hRj : R[j]? with
      | none => simp [hRj] at this
      | some o =>
        cases o with
        | none => simp [hRj] at this
        | some T =>
          simp only [hRj, Option.join_some, List.all_eq_true, List.contains_iff_mem] at this
          exact ⟨T, rfl, fun f hf => FlagUse.after_mono _ hS (this f hf)⟩
    · have hreach : reachesUnknown fs R = true := by
        simp only [reachesUnknown, List.any_eq_true, List.mem_range, Bool.and_eq_true]
        exact ⟨k, hkn, hunk, by simp [hk]⟩
      have hj' := hany j hj
      cases hRj : R[j]? with
      | none => simp [hRj, hreach] at hj'
      | some o =>
        cases o with
        | none => simp [hRj, hreach] at hj'
        | some T =>
          simp only [hRj, Option.join_some, List.all_eq_true, List.contains_iff_mem] at hj'
          refine ⟨T, rfl, fun f hf => ?_⟩
          have hA := hj' f hf
          simp only [unknownMeet, List.mem_filter, List.all_eq_true, List.mem_range,
            Bool.or_eq_true, Bool.not_eq_true'] at hA
          have := hA.2 k hkn
          simp only [hunk, hk, Option.join_some, List.contains_iff_mem] at this
          rcases this with h | h
          · exact absurd h (by simp)
          · exact FlagUse.after_mono _ hS h

/-- **Soundness of `flagsBefore`** over the block's control flow: a flag it gives as set on
entry to item `j` is set along every path to `j`. (That the edges cover the block's real control
flow, and that `flagUse` describes each instruction, are `flowItems`' and `flagUse`'s claims,
validated by `lake test`.) -/
theorem flagsBefore_sound (fs : Array FlowItem) {j : Nat} {D : List Flag} (hp : FlowPath fs j D)
    {S : List Flag} (hS : (flagsBefore fs)[j]? = some S) : ∀ f ∈ S, f ∈ D := by
  have hj : j < fs.size := by cases hp <;> assumption
  simp only [flagsBefore] at hS
  split at hS
  · next R _ =>
    split at hS
    · next hc =>
      obtain ⟨S', h1, h2⟩ := flowConsistent_sound fs R hc hp
      simp only [Array.getElem?_map, h1, Option.map_some, Option.getD_some,
        Option.some.injEq] at hS
      subst hS
      exact h2
    · simp [hj] at hS
      subst hS
      simp
  · simp [hj] at hS
    subst hS
    simp

/-- Whether an instruction has a `%rip`-relative operand with an integer displacement (`5(%rip)`,
`(%rip)`), read from its printing as `namesStack` reads it (an operand naming `%rip` with no
symbol; a printing that does not lex or split counts as having one). Such an address is
relative to the block, so it may be inside it. -/
def hasIntegerRip (i : Instr) : Bool :=
  let text := x86_64.printInstr i
  match Att.lex text with
  | .error _ => true
  | .ok ts =>
    match Att.split ts.toList text.length with
    | .error _ => true
    | .ok sp => sp.ops.any fun o =>
      o.any (fun | (.reg r, _) => r.toLower == "rip" | _ => false) &&
      !o.any fun | (.word _, _) | (.quoted _, _) | (.modifier _, _) => true | _ => false

/-- An indirect `jmp` or `call` (through a register or memory). -/
def isIndirectBranch : Instr → Bool
  | .regular _ _ (.jmp (.reg _) _) _ | .regular _ _ (.jmp (.mem _) _) _
  | .regular _ _ (.call (.reg _) _) _ | .regular _ _ (.call (.mem _) _) _ => true
  | _ => false

/-- The items that are indirect branches, when the block also has an integer `%rip`
displacement (`hasIntegerRip`): the block can then compute an address inside itself and jump
to it, possibly into the middle of an item, which `jumpTargetIssues` cannot see. This is
conservative: the address need not be the branch's target. Without such a displacement an
indirect branch's target comes from the compiler (an operand), and is taken to be outside the
block. -/
def indirectBranchIssues (items : Array Item) : List Nat :=
  let instrs := items.toList.filterMap fun | .kraken (.instr i) => some i | _ => none
  if !instrs.any hasIntegerRip then []
  else (List.range items.size).filter fun k =>
    match (items[k]? : Option Item) with
    | some (.kraken (.instr i)) => isIndirectBranch i
    | _ => false

/-- Check the instructions' writes against the declared outputs and clobbers (see the module
documentation); every issue is reported. The instructions of `opaques`, given as their bytes,
write their SDM registers; other bytes, data words and zeros are refused (`uninterpreted`);
the other items write nothing. An unknown clobber name is refused first, as `parseTemplate`
refuses it. With `implicitCc`, the flags count as clobbered whether or not `"cc"` is declared,
as GCC treats every asm statement on x86 (GCC manual, "Extended Asm", "Clobbers and Scratch
Registers"); the default is the strict reading, under which a flag write needs `"cc"`. Either
way a status flag read that is not set on every path to it is refused (`flagsInput`). The jump
targets and the flag analysis assume that control from outside enters the block only at its
first item, and that its items are laid out with nothing between them, each at the length the
encoder gives it: the object writer's layout, and GNU `as`'s with its default options and
default state at the block (see "The block contract" in the module documentation). -/
def checkClobbers (items : Array Item) (outputs : List Output) (clobbers : List String)
    (implicitCc : Bool := false) : Except ClobberCheckError Unit := do
  let cl ← clobbers.mapM fun c => match Clobber.ofName? c with
    | some k => .ok k
    | none => .error (.unknownClobber c)
  let cl := if implicitCc then .cc :: cl else cl
  let mut errs : Array ClobberError := #[]
  let mut dfSet := false
  let landings := jumpLandings items
  let fset := flagsBefore (flowItems items landings)
  let stack := items.any fun | .kraken (.instr i) => namesStack i | _ => false
  for h : k in [0:items.size] do
    match items[k] with
    | .kraken (.instr i) =>
      let e := effects i
      let fu := flagUse i
      let unset := fu.reads.filter (!(fset[k]?.getD []).contains ·)
      unless unset.isEmpty do errs := errs.push { index := k, issue := .flagsInput unset }
      for issue in effectIssues e outputs cl stack do errs := errs.push { index := k, issue }
      if let some b := e.df then dfSet := b
      if e.branch && dfSet then errs := errs.push { index := k, issue := .directionFlagAtBranch }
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
  for k in jumpTargetIssues landings do errs := errs.push { index := k, issue := .branchIntoInstruction }
  for k in indirectBranchIssues items do
    errs := errs.push { index := k, issue := .indirectBranchWithRipOffset }
  if dfSet then errs := errs.push { index := items.size - 1, issue := .directionFlagLeftSet }
  if errs.isEmpty then return () else throw (.issues errs)

end X86Asm.InlineAsm
