/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Program.X86
public import X86Asm.Att.Lex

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
* a status-flag write needs `"cc"`;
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
  its end and before any branch (which may leave the block).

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
documentation); every issue is reported. Items other than instructions write nothing. An
unknown clobber name is refused first, as `parseTemplate` refuses it. -/
def checkClobbers (items : Array Item) (outputs : List Output) (clobbers : List String) :
    Except ClobberCheckError Unit := do
  let cl ← clobbers.mapM fun c => match Clobber.ofName? c with
    | some k => .ok k
    | none => .error (.unknownClobber c)
  let mut errs : Array ClobberError := #[]
  let mut dfSet := false
  let stack := items.any fun | .kraken (.instr i) => namesStack i | _ => false
  for h : k in [0:items.size] do
    match items[k] with
    | .kraken (.instr i) =>
      let e := effects i
      for issue in effectIssues e outputs cl stack do errs := errs.push { index := k, issue }
      if let some b := e.df then dfSet := b
      if e.branch && dfSet then errs := errs.push { index := k, issue := .directionFlagAtBranch }
    | _ => pure ()
  if dfSet then errs := errs.push { index := items.size - 1, issue := .directionFlagLeftSet }
  if errs.isEmpty then return () else throw (.issues errs)

end X86Asm.InlineAsm
