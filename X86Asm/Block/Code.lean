/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Verified

/-!
# Block copy and block set: the code

`Block.copy` copies `n` bytes from `src` to `dst`, `Block.set` fills `n` bytes at `dst` with one
byte. Both operands are memory operands `disp(%base)` (`Addr`). The size `n` is known; so is the
common alignment `align` of the two addresses (only used when misaligned accesses are not
allowed, see `moves`).

Two expansions, chosen by size (`n < repThreshold`, default 128, gives the unrolled form):

* **unrolled**: the move list `moves n align misaligned` (offsets and widths, tiling `[0, n)`
  in increasing order, `moves_tiles`) becomes, per move `(o, w)`,

      mov{b,w,l,q} sd+o(%src), %scratch_w        (copy)
      mov{b,w,l,q} %scratch_w, dd+o(%dst)

  or, for a set, just the store of the fill register's low `w` bytes (`%fill` holds the byte
  replicated eight times; for an immediate fill byte the block first loads it into the scratch
  register with `movabsq $(0x0101010101010101 * b), %scratch`). `n = 0` gives no code at all.
* **rep**: `leaq sd(%src), %rsi` (omitted when `src` is `0(%rsi)`), `leaq dd(%dst), %rdi`
  (omitted when `dst` is `0(%rdi)`), then `movl $(n / 8), %ecx; rep movsq` and
  `movl $(n % 8), %ecx; rep movsb` (each pair omitted when its count is 0). A set loads the
  replicated fill into `%rax` (`movq %fill, %rax` unless the fill is in `%rax`, or `movabsq` for
  an immediate) and uses `rep stosq`/`rep stosb`.

No form touches the status flags or the direction flag; the rep forms need DF clear (a
precondition: the System V ABI guarantees DF clear at calls and returns).

The checked constructors (`Block.copy` and `Block.set`, in `Block/Spec.lean`; the reasons are
`CopyArgs.errors` and `SetArgs.errors`) reject register aliasing that would break the code; see
`docs/ASM-x86_64.md`, "Block.copy and Block.set".
-/

@[expose] public section

open VerifiedAsm
namespace X86Asm.Block

/-! ## Operands -/

/-- A memory operand `disp(%base)`. -/
structure Addr where
  base : Reg64
  disp : Int := 0
  deriving DecidableEq, Repr

instance : Inhabited Addr := ⟨⟨.rax, 0⟩⟩

/-- The operand `disp + o(%base)`. -/
def Addr.at (a : Addr) (o : Nat) : AddrExpr :=
  { base := some (.reg a.base), idx := none, disp := .int64 (Int64.ofInt (a.disp + o)) }

/-- The address `a` denotes in state `s`: `%base + disp`, modulo `2 ^ 64`. -/
def Addr.val (a : Addr) (s : MachineData) : BitVec 64 :=
  s.regs.get64 a.base + BitVec.ofInt 64 a.disp

/-- Every displacement `disp + o`, `o ≤ n`, fits the signed 32-bit displacement field. -/
def Addr.dispOk (a : Addr) (n : Nat) : Bool :=
  decide (-2 ^ 31 ≤ a.disp) && decide (a.disp + n < 2 ^ 31)

/-! ## The move list -/

/-- The width moved at offset `o` with `rem` bytes left: the widest of 8, 4, 2, 1 bytes that
fits in `rem` and, unless misaligned accesses are allowed, divides both the alignment `align`
and the offset (so every access is naturally aligned when the block's addresses are multiples
of `align`). -/
def pickWidth (align : Nat) (misaligned : Bool) (o rem : Nat) : Width :=
  let ok (k : Nat) : Bool := k ≤ rem && (misaligned || (align % k == 0 && o % k == 0))
  if ok 8 then .W64 else if ok 4 then .W32 else if ok 2 then .W16 else .W8

/-- The moves for `rem` bytes from offset `o` (`fuel` bounds the recursion; `rem ≤ fuel`). -/
def movesAux (align : Nat) (misaligned : Bool) : (fuel o rem : Nat) → List (Nat × Width)
  | 0, _, _ => []
  | fuel + 1, o, rem =>
    if rem = 0 then [] else
      let w := pickWidth align misaligned o rem
      (o, w) :: movesAux align misaligned fuel (o + w.bytes) (rem - w.bytes)

/-- **The move list** for `n` bytes at alignment `align`: offsets and widths in increasing order,
tiling `[0, n)` (`moves_tiles`). With `misaligned` (the default: x86-64 allows misaligned
integer accesses), the widths are 8 bytes and then a 4/2/1-byte tail; without, each access is
naturally aligned given `align`-aligned addresses. -/
def moves (n : Nat) (align : Nat := 1) (misaligned : Bool := true) : List (Nat × Width) :=
  movesAux align misaligned n 0 n

/-- `ms` covers `[o, e)` exactly, move after move: each move starts where the previous ended. -/
def Tiles : Nat → List (Nat × Width) → Nat → Prop
  | o, [], e => o = e
  | o, (p, w) :: ms, e => p = o ∧ Tiles (o + w.bytes) ms e

/-! ## Instructions -/

/-- `mov{w} disp+o(%a), %r_w`. -/
def loadInstr (w : Width) (a : Addr) (o : Nat) (r : Reg64) : Directive :=
  .instr (.regular .W64 w (.mov (.reg (.low r w)) (.regOrMem (.mem (a.at o)))) false)

/-- `mov{w} %r_w, disp+o(%a)`. -/
def storeInstr (w : Width) (r : Reg64) (a : Addr) (o : Nat) : Directive :=
  .instr (.regular .W64 w (.mov (.mem (a.at o)) (.regOrMem (.reg (.low r w)))) false)

/-- `movq %r, %t` (`movabsq $v, %t` is `movImm`). -/
def movReg (r t : Reg64) : Directive :=
  .instr (.regular .W64 .W64 (.mov (.reg (.low t .W64)) (.regOrMem (.reg (.low r .W64)))) false)

/-- `movabsq $v, %t` (GNU `as` picks the short form when `v` fits). -/
def movImm (v : Int64) (t : Reg64) : Directive :=
  .instr (.regular .W64 .W64 (.mov (.reg (.low t .W64)) (.imm (.int64 v))) false)

/-- `leaq disp(%a), %t`. -/
def leaInstr (a : Addr) (t : Reg64) : Directive :=
  .instr (.regular .W64 .W64 (.lea (.low t .W64) (a.at 0)) false)

/-- `movl $c, %ecx`. -/
def countInstr (c : Nat) : Directive :=
  .instr (.regular .W64 .W32 (.mov (.reg (.low .rcx .W32)) (.imm (.int64 (Int64.ofNat c)))) false)

/-- `rep movs{w}`. -/
def repMovs (w : Width) : Directive := .instr (.regular .W64 w (.movs true) false)

/-- `rep stos{w}`. -/
def repStos (w : Width) : Directive := .instr (.regular .W64 w (.stos true) false)

/-! ## Programs -/

/-- The unrolled copy of the moves `ms` through `%scratch`. -/
def copyProg (src dst : Addr) (sc : Reg64) : List (Nat × Width) → _root_.Program
  | [] => []
  | (o, w) :: ms => [loadInstr w src o sc, storeInstr w sc dst o] ++ copyProg src dst sc ms

/-- The unrolled stores of the moves `ms` from `%r`. -/
def setProg (r : Reg64) (dst : Addr) : List (Nat × Width) → _root_.Program
  | [] => []
  | (o, w) :: ms => storeInstr w r dst o :: setProg r dst ms

/-- Point `%t` at `a`, unless it already does (`a` is `0(%t)`). -/
def leaPart (a : Addr) (t : Reg64) : _root_.Program :=
  if a.base = t ∧ a.disp = 0 then [] else [leaInstr a t]

/-- `movl $c, %ecx; rep movs{w}`, or nothing for `c = 0`. -/
def movsPart (w : Width) (c : Nat) : _root_.Program :=
  if c = 0 then [] else [countInstr c, repMovs w]

/-- `movl $c, %ecx; rep stos{w}`, or nothing for `c = 0`. -/
def stosPart (w : Width) (c : Nat) : _root_.Program :=
  if c = 0 then [] else [countInstr c, repStos w]

/-- The rep copy: `%rsi` first, then `%rdi`, then the counts. -/
def repCopyProg (src dst : Addr) (n : Nat) : _root_.Program :=
  leaPart src .rsi ++ (leaPart dst .rdi ++ (movsPart .W64 (n / 8) ++ movsPart .W8 (n % 8)))

/-- The byte `b` replicated into all eight bytes of a 64-bit value: `0x0101010101010101 * b`
(`rep8_eq`). -/
def rep8 (b : UInt8) : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes (List.replicate 8 b))

/-- Where the fill byte comes from: an immediate, or a register holding `rep8 b` (the caller
replicates the byte, e.g. `movzbl %al, %eax; movabsq $0x0101010101010101, %rdx;
imulq %rdx, %rax`). -/
inductive Fill where
  | imm (b : UInt8)
  | reg (r : Reg64)
  deriving DecidableEq, Repr

instance : Inhabited Fill := ⟨.imm 0⟩

/-- Load the fill pattern into `%t` (nothing if it is already there). -/
def fillPart (f : Fill) (t : Reg64) : _root_.Program :=
  match f with
  | .imm b => [movImm (Int64.ofBitVec (rep8 b)) t]
  | .reg r => if r = t then [] else [movReg r t]

/-- The rep set: `%rdi` first, then `%rax`, then the counts. -/
def repSetProg (dst : Addr) (f : Fill) (n : Nat) : _root_.Program :=
  leaPart dst .rdi ++ (fillPart f .rax ++ (stosPart .W64 (n / 8) ++ stosPart .W8 (n % 8)))

/-- The register the unrolled set stores from: the fill register, or the scratch register
(loaded with the immediate). -/
def Fill.srcReg (f : Fill) (scratch : Reg64) : Reg64 :=
  match f with
  | .imm _ => scratch
  | .reg r => r

/-- The clobbers of the unrolled set: the scratch register for an immediate fill. -/
def Fill.unrolledClobbers (f : Fill) (scratch : Reg64) : Clobbers :=
  match f with
  | .imm _ => { gprs := [scratch] }
  | .reg _ => {}

/-- The unrolled set: the fill (for an immediate), then the stores. Nothing at all for no
moves. -/
def unrolledSetProg (dst : Addr) (f : Fill) (scratch : Reg64) (ms : List (Nat × Width)) :
    _root_.Program :=
  if ms = [] then [] else
    (match f with | .imm _ => fillPart f scratch | .reg _ => []) ++
      setProg (f.srcReg scratch) dst ms

/-! ## Arguments and their checks -/

/-- The largest size the checked constructors accept for the unrolled form: 4096 bytes (at most
4096 moves, one per byte when misaligned accesses are not allowed). The move list and the
instruction list are built by non-tail recursion, one stack frame per move, so a much larger
unrolled request (`repThreshold` raised above `n`) could exhaust the stack while the program is
materialised. The limit does not switch forms (`useRep` depends only on `repThreshold`): a
larger request is accepted only when its threshold already selects the rep form. -/
def maxUnrolled : Nat := 4096

/-- A block copy request. -/
structure CopyArgs where
  /-- Bytes to copy. -/
  n : Nat
  /-- The known common alignment of the source and destination addresses (bytes, positive). -/
  align : Nat := 1
  src : Addr
  dst : Addr
  /-- The scratch register of the unrolled form (unused by the rep form). -/
  scratch : Reg64 := .rax
  /-- Sizes from this up use `rep movs`. -/
  repThreshold : Nat := 128
  /-- Whether the unrolled form may use misaligned accesses (see `moves`). -/
  misaligned : Bool := true
  deriving DecidableEq, Repr

/-- A block set request. -/
structure SetArgs where
  n : Nat
  align : Nat := 1
  dst : Addr
  fill : Fill
  /-- The scratch register of the unrolled form with an immediate fill. -/
  scratch : Reg64 := .rax
  repThreshold : Nat := 128
  misaligned : Bool := true
  deriving DecidableEq, Repr

namespace CopyArgs
variable (a : CopyArgs)

/-- Whether this request uses the rep form. -/
def useRep : Bool := decide (a.repThreshold ≤ a.n)

/-- The move list of the unrolled form. -/
def moveList : List (Nat × Width) := moves a.n a.align a.misaligned

/-- Whether the rep form emits the `%rsi` setup. -/
def srcLea : Bool := !(decide (a.src.base = .rsi) && decide (a.src.disp = 0))

/-- The reasons the request is rejected (none: accepted). -/
def errors : List String :=
  (if a.align = 0 then ["alignment 0"] else []) ++
  (if a.n < 2 ^ 31 then [] else ["size of 2 GiB or more"]) ++
  (if a.src.dispOk a.n then [] else ["source displacement out of 32-bit range"]) ++
  (if a.dst.dispOk a.n then [] else ["destination displacement out of 32-bit range"]) ++
  (if a.useRep then
    (if a.srcLea && decide (a.dst.base = .rsi) then
      ["rep form: the destination register %rsi is overwritten by the source setup"] else [])
  else
    (if decide (a.scratch = .rsp) then ["scratch register %rsp"] else []) ++
    (if decide (a.scratch = a.src.base) then ["scratch register is the source register"] else []) ++
    (if decide (a.scratch = a.dst.base) then ["scratch register is the destination register"] else [])) ++
  (if !a.useRep && decide (maxUnrolled < a.n) then
    ["unrolled form of more than 4096 bytes (maxUnrolled): lower repThreshold"] else [])

def ok : Bool := a.errors.isEmpty

/-- The code. -/
def prog : _root_.Program :=
  if a.useRep then repCopyProg a.src a.dst a.n else copyProg a.src a.dst a.scratch a.moveList

/-- The clobbers: the scratch register (unrolled), or `%rsi`, `%rdi`, `%rcx` (rep). Neither
form touches the flags. -/
def clobbers : Clobbers :=
  if a.useRep then { gprs := [.rsi, .rdi, .rcx] } else { gprs := [a.scratch] }

end CopyArgs

namespace SetArgs
variable (a : SetArgs)

def useRep : Bool := decide (a.repThreshold ≤ a.n)

def moveList : List (Nat × Width) := moves a.n a.align a.misaligned

def dstLea : Bool := !(decide (a.dst.base = .rdi) && decide (a.dst.disp = 0))

def errors : List String :=
  (if a.align = 0 then ["alignment 0"] else []) ++
  (if a.n < 2 ^ 31 then [] else ["size of 2 GiB or more"]) ++
  (if a.dst.dispOk a.n then [] else ["destination displacement out of 32-bit range"]) ++
  (if a.useRep then
    (match a.fill with
     | .reg r => if a.dstLea && decide (r = .rdi) then
         ["rep form: the fill register %rdi is overwritten by the destination setup"] else []
     | .imm _ => [])
  else
    match a.fill with
    | .reg _ => []
    | .imm _ =>
      (if decide (a.scratch = .rsp) then ["scratch register %rsp"] else []) ++
      (if decide (a.scratch = a.dst.base) then ["scratch register is the destination register"]
       else [])) ++
  (if !a.useRep && decide (maxUnrolled < a.n) then
    ["unrolled form of more than 4096 bytes (maxUnrolled): lower repThreshold"] else [])

def ok : Bool := a.errors.isEmpty

def prog : _root_.Program :=
  if a.useRep then repSetProg a.dst a.fill a.n
  else unrolledSetProg a.dst a.fill a.scratch a.moveList

/-- The clobbers: the scratch register for an immediate fill (unrolled, `n > 0`), nothing for a
register fill (unrolled); `%rdi`, `%rcx`, `%rax` (rep). No flags. -/
def clobbers : Clobbers :=
  if a.useRep then { gprs := [.rdi, .rcx, .rax] }
  else a.fill.unrolledClobbers a.scratch

end SetArgs

end X86Asm.Block
