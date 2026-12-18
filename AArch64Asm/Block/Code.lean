/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Code
public import AArch64Asm.Encode.BitMask

/-!
# AArch64 block copy and block set: the code

`Block.copy` copies `n` bytes from `src` to `dst`, `Block.set` fills `n` bytes at `dst` with one
byte. Both operands are `[base, #disp]` (`Addr`), with a general-purpose register or `sp` as the
base. The size `n` is known, and so is the common alignment `align` of the addresses (used only
when misaligned accesses are not allowed, see `moves`). This is x86-64's `X86Asm.Block` with the
AArch64 expansion of PLAN's *Block operations*: unrolled `ldp`/`stp` of X registers and a counted
loop for large sizes. Copies through `q` registers wait for milestone 18.

**Preconditions** (`ok` does not check them, since they are about the run-time addresses; the
contracts of step 19.5, `CopyArgs.pre` and `SetArgs.pre`, state those Kraken models, see
below): a copy reads `[src, src + n)` and writes `[dst, dst + n)`,
which must be readable and writable respectively and must **not overlap** (the code copies
forwards in chunks of up to 16 bytes, so an overlapping destination can overwrite source bytes
before they are read); a set writes `[dst, dst + n)`, which must be writable. Without
`misaligned`, the addresses must be multiples of `align`; with it (the default), the accesses
may be unaligned, which needs an environment that allows unaligned accesses to normal memory
(Linux user space: `SCTLR_EL1.A = 0`). An `sp` base is either used as the base of the loads and
stores (`[sp, #k]`) or copied into a scratch register first (`add t, sp, …`, for a set-up base).
SP alignment checking applies only to a load or store whose base register is `sp`, so only the
first form needs `sp` 16-byte aligned, which frame bodies keep; the `add` and the accesses
through `t` are not checked. `n = 0` is allowed and emits nothing.
The contracts are about Kraken's model (`docs/KRAKEN.md`), which has no access permissions and
no data-alignment faults: `Owned` and the source's bytes say only that the bytes exist. So three
obligations stay the caller's on hardware, outside the Kraken theorem: the source readable and
the destination writable (page permissions); with `misaligned = false`, the effective addresses
multiples of `align`; and with `misaligned`, an environment that supports unaligned accesses.
The contracts state the `sp` condition only for a load or store that runs with `sp` as its
base.

**The move list.** `moves n align misaligned` is a list of offsets and sizes (`Size`: 16 bytes,
a pair of X registers, then 8, 4, 2 and 1) tiling `[0, n)` in increasing order (`moves_tiles`).
Every move's offset is a multiple of its natural alignment (`moves_dvd`: 8 for a pair, the size
otherwise), and without `misaligned` the alignment divides `align` too (`moves_aligned`), so
every access is naturally aligned when the block's addresses are multiples of `align`.

**Two expansions**, chosen by size (`n < loopThreshold`, default 256, gives the unrolled form):

* **unrolled**: per move `(o, s)`, a load and a store (a copy) or a store (a set) at `disp + o`
  from the operand's base:

      ldp x_d1, x_d2, [src, #k] / stp x_d1, x_d2, [dst, #k]     (16 bytes)
      ldr{,h,b} / str{,h,b}, or ldur{,h,b} / stur{,h,b}          (8, 4, 2, 1 bytes)

  The single accesses use the scaled unsigned offset when it reaches (`scaledOk`) and the
  unscaled `ldur`/`stur` otherwise (`unscaledOk`); a pair needs `pairOk`. When some move of an
  operand reaches no form (`Addr.fitsAll`), that operand's address is first put in its `addr`
  scratch register (`setup`: `add`/`sub` of a 12-bit immediate, or `movz`/`movk` and a register
  `add`, `Frame.movInto`), and its accesses then use offset `o` from it, which always fits
  (`fits_rel`, for `n ≤ maxUnrolled`). So every emitted offset fits its form
  (`access_encodable`). `n = 0` gives no code at all.
* **loop** (`n ≥ w`, so at least one iteration): both addresses into the `addr` pair, `N = n / w` into `count`, where
  `w` is the loop's size (`loopSize`: 16, a pair of X registers, unless misaligned accesses are
  off and `align` is not a multiple of 8; then the widest of 4, 2 and 1 dividing `align`, so
  every access stays naturally aligned, `loopSize_aligned`), then

      L: ldp x_d1, x_d2, [x_s], #16        (a set: stp x_f, x_f, [x_d], #16)
         stp x_d1, x_d2, [x_d], #16        (narrower: ldr/str w, ldrh/strh or ldrb/strb
         sub x_c, x_c, #1                   of x_d1, post-indexed by w)
         cbnz x_c, L

  then the unrolled tail of `n % w` bytes (`moves (n % w) (gcd align w)`) at offsets below `w`
  from the advanced pointers (`loop_count`; every tail offset fits, `tail_encodable`).

  *Loop invariant* (for step 19.5): at `L`, after `k` iterations (`0 ≤ k < N`, `N ≥ 1`),
  `x_s = S + w·k`, `x_d = D + w·k`, `x_c = N − k`, and bytes `[0, w·k)` of the destination
  hold the source's (a set: the fill's), the rest of the destination is unchanged. The body
  copies bytes `[w·k, w·k + w)` and advances both pointers; `sub` makes `x_c = N − k − 1`, and
  `cbnz` branches back exactly when `k + 1 < N`. On exit `k = N`, `x_c = 0` and the pointers
  are at `S + w·N` and `D + w·N`, where the tail starts.

**A set** stores the fill register: `xzr` for `Fill.zero` and `Fill.imm 0`; the given register
for `Fill.reg r` (which must hold the byte replicated eight times, `rep8`); for `Fill.imm b`, the
`data` scratch register, loaded first with `orr x_t, xzr, #rep8 b` when `rep8 b` is a logical
immediate, and by `movz`/`movk` otherwise.

**Registers.** The scratch registers a request uses (`usedScratch`) are its clobbers, and every
other register is left as it is: nothing at all for `n = 0`; otherwise `data.1` for a copy,
`data.2` only when a pair is moved (an unrolled 16-byte move, or the 16-byte loop), `addr` when
an operand is set up or for the loop, `count` for the loop, and a set's `data` only for an
immediate fill other than 0 (`Fill.zero` and `Fill.imm 0` store `xzr`, `Fill.reg` its
register). An absent `addr` or `count` the form needs is refused, and is not listed. No form writes `sp` or NZCV
(`sub`, not `subs`, and `cbnz`); `sp` is only ever a base, with no writeback. The checked
constructors (`copy`, `set`; the reasons are `CopyArgs.errors` and `SetArgs.errors`) refuse a
used scratch register twice or equal to a base, a set's fill register among the used scratch,
and the other cases of `errors`. Scratch registers are `XReg`s, so `xzr` and `sp` cannot be
one.
-/

@[expose] public section

open Kraken.AArch64
open VerifiedAsm

namespace AArch64Asm.Block

open Emit (ins)
open Frame (xs xz subImm addImm movInto)

/-! ## Operands -/

/-- A memory operand `[base, #disp]`: a general-purpose register or `sp`, and a displacement. -/
structure Addr where
  base : XRegOrSp
  disp : Int := 0
  deriving DecidableEq, Repr

instance : Inhabited Addr := ⟨⟨.SP, 0⟩⟩

/-- The base as a register-or-`sp` operand. -/
def Addr.baseOp (a : Addr) : RegOrSp .W64 := .low a.base .W64

/-- The address `a` denotes in state `s`: `base + disp`, modulo `2 ^ 64`. -/
def Addr.val (a : Addr) (s : MachineData) : BitVec 64 :=
  s.regs.getRegOrSp64 a.base + BitVec.ofInt 64 a.disp

/-- The displacement is a signed 64-bit number. -/
def Addr.dispOk (a : Addr) : Bool := decide (-2 ^ 63 ≤ a.disp ∧ a.disp < 2 ^ 63)

/-- The register `r` is the base of `a`. -/
def Addr.usesReg (a : Addr) (r : XReg) : Bool := decide (a.base = .reg r)

/-! ## The move list -/

/-- The size of one move: a pair of X registers, or one X, W, halfword or byte access. -/
inductive Size where
  | b16 | b8 | b4 | b2 | b1
  deriving DecidableEq, Repr, Inhabited

/-- The bytes a move of this size covers. -/
def Size.bytes : Size → Nat
  | .b16 => 16 | .b8 => 8 | .b4 => 4 | .b2 => 2 | .b1 => 1

/-- The natural alignment of a move's accesses: 8 for a pair (two 8-byte accesses), the size
otherwise. -/
def Size.align : Size → Nat
  | .b16 => 8 | .b8 => 8 | .b4 => 4 | .b2 => 2 | .b1 => 1

/-- A move of size `k` at offset `o` with `rem` bytes left is allowed: it fits in `rem`, its
natural alignment divides `o`, and, unless misaligned accesses are allowed, `align`. -/
def pickOk (align : Nat) (misaligned : Bool) (o rem : Nat) (k : Size) : Bool :=
  k.bytes ≤ rem && o % k.align == 0 && (misaligned || align % k.align == 0)

/-- The size moved at offset `o` with `rem` bytes left: the largest of 16, 8, 4, 2, 1 bytes that
fits in `rem`, whose natural alignment divides `o` and, unless misaligned accesses are allowed,
`align`. With `misaligned` the alignment condition on `o` always holds for the greedy choice
(each offset is a sum of larger powers of two), so it costs nothing and makes `moves_dvd`
immediate. -/
def pickSize (align : Nat) (misaligned : Bool) (o rem : Nat) : Size :=
  let ok := pickOk align misaligned o rem
  if ok .b16 then .b16 else if ok .b8 then .b8 else if ok .b4 then .b4
  else if ok .b2 then .b2 else .b1

/-- The moves for `rem` bytes from offset `o` (`fuel` bounds the recursion; `rem ≤ fuel`). -/
def movesAux (align : Nat) (misaligned : Bool) : (fuel o rem : Nat) → List (Nat × Size)
  | 0, _, _ => []
  | fuel + 1, o, rem =>
    if rem = 0 then [] else
      let s := pickSize align misaligned o rem
      (o, s) :: movesAux align misaligned fuel (o + s.bytes) (rem - s.bytes)

/-- **The move list** for `n` bytes at alignment `align`: offsets and sizes in increasing order,
tiling `[0, n)` (`moves_tiles`). With `misaligned` (the default: Linux runs user code with
alignment checking off, and normal memory allows misaligned accesses) the sizes are 16-byte
pairs and then an 8/4/2/1-byte tail; without, each access is naturally aligned given
`align`-aligned addresses. -/
def moves (n : Nat) (align : Nat := 1) (misaligned : Bool := true) : List (Nat × Size) :=
  movesAux align misaligned n 0 n

/-- `ms` covers `[o, e)` exactly, move after move: each move starts where the previous ended. -/
def Tiles : Nat → List (Nat × Size) → Nat → Prop
  | o, [], e => o = e
  | o, (p, s) :: ms, e => p = o ∧ Tiles (o + s.bytes) ms e

/-! ## Addressing forms -/

/-- A pair's offset `k` fits `ldp`/`stp` of X registers: a multiple of 8 in `[-512, 504]`. -/
def pairOk (k : Int) : Bool := decide (k % 8 = 0 ∧ -512 ≤ k ∧ k ≤ 504)

/-- A single access's offset `k` fits the scaled unsigned form (`ldr`, `ldrh`, `ldrb`, …): a
multiple of the size in `[0, 4095 × size]`. -/
def scaledOk (s : Size) (k : Int) : Bool :=
  decide (0 ≤ k ∧ k % (s.bytes : Int) = 0 ∧ k < 4096 * (s.bytes : Int))

/-- A single access's offset `k` fits the unscaled form (`ldur`, `stur`, …): `[-256, 255]`. -/
def unscaledOk (k : Int) : Bool := decide (-256 ≤ k ∧ k ≤ 255)

/-- A move of size `s` at offset `k` from its base has an addressing form. -/
def fits (s : Size) (k : Int) : Bool :=
  match s with
  | .b16 => pairOk k
  | s => scaledOk s k || unscaledOk k

/-- Every move of `ms` has an addressing form at `disp + o` from `a`'s base. -/
def Addr.fitsAll (a : Addr) (ms : List (Nat × Size)) : Bool :=
  ms.all fun (o, s) => fits s (a.disp + o)

/-- The operand the accesses go through: `a` itself when every move fits from its base, and
otherwise `[t, #0]`, after `setup a t`. -/
def Addr.via (a : Addr) (ms : List (Nat × Size)) (t : XReg) : Addr :=
  if a.fitsAll ms then a else ⟨.reg t, 0⟩

/-- The `movz`/`movk` value of a displacement: `disp` modulo `2 ^ 64`. -/
def dispBits (d : Int) : Nat := (d % 2 ^ 64).toNat

/-- `t := base + disp` (modulo `2 ^ 64`): `add t, base, #disp` or `sub t, base, #-disp` for a
displacement within 12 bits, otherwise `movz`/`movk t` of the displacement and
`add t, base, t, uxtx`. `t` must not be the base. -/
def setup (a : Addr) (t : XReg) : Code :=
  if 0 ≤ a.disp ∧ a.disp < 4096 then [addImm (xs t) a.baseOp a.disp.toNat]
  else if -4096 < a.disp ∧ a.disp < 0 then [subImm (xs t) a.baseOp (-a.disp).toNat]
  else
    movInto t (dispBits a.disp) ++
      [ins (.ADD_e (xs t) a.baseOp
        (.ext { reg := ⟨.W64, xz t⟩, ext := { type := .UXTX, amount := .E0 } }))]

/-! ## Instructions -/

/-- `Xn|XZR` as a 32-bit register-or-zero operand. -/
def wz (r : XRegOrXzr) : RegOrZr .W32 := .low r .W32

/-- `Xn|XZR` as a 64-bit register-or-zero operand. -/
def xzr' (r : XRegOrXzr) : RegOrZr .W64 := .low r .W64

/-- `[base, #k]`, without writeback. -/
def mem (a : Addr) (k : Int) : AddrExpr :=
  { base := a.baseOp, off := .imm { imm := .int64 (.ofInt k), index := none } }

/-- `[base, #k]` for `ldur`/`stur`. -/
def umem (a : Addr) (k : Int) : UnscaledAddrExpr :=
  { base := a.baseOp, imm := .int64 (.ofInt k) }

/-- The load of a move of size `s` at offset `o` from `a` (at `a.disp + o` from its base) into
`d1` (and `d2` for a pair). -/
def load (s : Size) (a : Addr) (o : Nat) (d1 d2 : XReg) : Directive :=
  let k := a.disp + o
  let r1 : XRegOrXzr := .reg d1
  let sc := scaledOk s k
  match s with
  | .b16 => ins (.LDP (xzr' r1) (xzr' (.reg d2)) (mem a k))
  | .b8 => if sc then ins (.LDR (xzr' r1) (.addr (mem a k))) else ins (.LDUR (xzr' r1) (umem a k))
  | .b4 => if sc then ins (.LDR (wz r1) (.addr (mem a k))) else ins (.LDUR (wz r1) (umem a k))
  | .b2 => if sc then ins (.LDRH (wz r1) (mem a k)) else ins (.LDURH (wz r1) (umem a k))
  | .b1 => if sc then ins (.LDRB (wz r1) (mem a k)) else ins (.LDURB (wz r1) (umem a k))

/-- The store of a move of size `s` at offset `o` from `a`, of `r1` (and `r2` for a pair). -/
def store (s : Size) (a : Addr) (o : Nat) (r1 r2 : XRegOrXzr) : Directive :=
  let k := a.disp + o
  let sc := scaledOk s k
  match s with
  | .b16 => ins (.STP (xzr' r1) (xzr' r2) (mem a k))
  | .b8 => if sc then ins (.STR (xzr' r1) (mem a k)) else ins (.STUR (xzr' r1) (umem a k))
  | .b4 => if sc then ins (.STR (wz r1) (mem a k)) else ins (.STUR (wz r1) (umem a k))
  | .b2 => if sc then ins (.STRH (wz r1) (mem a k)) else ins (.STURH (wz r1) (umem a k))
  | .b1 => if sc then ins (.STRB (wz r1) (mem a k)) else ins (.STURB (wz r1) (umem a k))

/-- `[t], #k`: post-indexed by `k`. -/
def postMem (t : XReg) (k : Nat) : AddrExpr :=
  { base := xs t, off := .imm { imm := .int64 (.ofNat k), index := some .Post } }

/-- The load of one loop iteration of size `s` into `d1` (and `d2` for a pair), advancing `t` by
`s.bytes`: `ldp d1, d2, [t], #16`, `ldr x/w`, `ldrh` or `ldrb … [t], #s`. -/
def postLoad (s : Size) (t d1 d2 : XReg) : Directive :=
  let a := postMem t s.bytes
  match s with
  | .b16 => ins (.LDP (xz d1) (xz d2) a)
  | .b8 => ins (.LDR (xz d1) (.addr a))
  | .b4 => ins (.LDR (wz (.reg d1)) (.addr a))
  | .b2 => ins (.LDRH (wz (.reg d1)) a)
  | .b1 => ins (.LDRB (wz (.reg d1)) a)

/-- The store of one loop iteration of size `s` from `r1` (and `r2` for a pair), advancing `t`
by `s.bytes`. -/
def postStore (s : Size) (t : XReg) (r1 r2 : XRegOrXzr) : Directive :=
  let a := postMem t s.bytes
  match s with
  | .b16 => ins (.STP (xzr' r1) (xzr' r2) a)
  | .b8 => ins (.STR (xzr' r1) a)
  | .b4 => ins (.STR (wz r1) a)
  | .b2 => ins (.STRH (wz r1) a)
  | .b1 => ins (.STRB (wz r1) a)

/-- The size the loop moves per iteration: a pair of X registers (16 bytes), unless misaligned
accesses are off and `align` is not a multiple of 8; then the widest of 4, 2 and 1 bytes that
divides `align`, so that every access of the loop is naturally aligned. -/
def loopSize (align : Nat) (misaligned : Bool) : Size :=
  if misaligned || align % 8 == 0 then .b16
  else if align % 4 == 0 then .b4 else if align % 2 == 0 then .b2 else .b1

/-! ## Programs -/

/-- The unrolled copy of the moves `ms` from `src` to `dst` through `d1` (and `d2` for pairs):
two instructions per move, the load and the store. -/
def copyMoves (src dst : Addr) (d1 d2 : XReg) : List (Nat × Size) → Code
  | [] => []
  | (o, s) :: ms => load s src o d1 d2 :: store s dst o (.reg d1) (.reg d2) ::
      copyMoves src dst d1 d2 ms

/-- The unrolled stores of the moves `ms` at `dst`, from `f`: one instruction per move. -/
def setMoves (dst : Addr) (f : XRegOrXzr) : List (Nat × Size) → Code
  | [] => []
  | (o, s) :: ms => store s dst o f f :: setMoves dst f ms

/-- The counted loop's control: `sub c, c, #1; cbnz c, L`. -/
def loopTail (c : XReg) (l : Kraken.Label) : Code :=
  [subImm (xs c) (xs c) 1, ins (.CBNZ (xz c) (.label l))]

/-- The copy loop moving `w = sz.bytes` bytes per iteration:
`L: ldp d1, d2, [s], #16; stp d1, d2, [d], #16; sub c, c, #1; cbnz c, L` for a pair, and
`ldr`/`str` (or `ldrh`/`strh`, `ldrb`/`strb`) of `d1` post-indexed by `w` otherwise.

Invariant at `L`, after `k < N` iterations from `s = S`, `d = D`, `c = N ≥ 1`: `s = S + w·k`,
`d = D + w·k`, `c = N − k`, and `[D, D + w·k)` holds `[S, S + w·k)`. One iteration copies
`[S + w·k, S + w·k + w)` and leaves `c = N − (k + 1)`; `cbnz` falls through exactly when
`k + 1 = N`. Nothing else is written: no flags, no `sp`, only `d1` (and `d2` for a pair), `s`,
`d` and `c`. -/
def copyLoop (sz : Size) (s d c d1 d2 : XReg) (l : Kraken.Label) : Code :=
  [.label l, postLoad sz s d1 d2, postStore sz d (.reg d1) (.reg d2)] ++ loopTail c l

/-- The set loop: `L: stp f, f, [d], #16` (or the store of `sz` post-indexed by its size);
`sub c, c, #1; cbnz c, L`. Invariant at `L`, after `k < N` iterations from `d = D`,
`c = N ≥ 1`: `d = D + w·k`, `c = N − k`, and `[D, D + w·k)` holds the fill; `f` is not
written. -/
def setLoop (sz : Size) (d c : XReg) (f : XRegOrXzr) (l : Kraken.Label) : Code :=
  [.label l, postStore sz d f f] ++ loopTail c l

/-- The byte `b` replicated into all eight bytes of a 64-bit value: `0x0101010101010101 * b`. -/
def rep8 (b : UInt8) : BitVec 64 := BitVec.ofNat 64 (b.toNat * 0x0101010101010101)

/-- Where the fill byte comes from: zero (`xzr`), an immediate, or a register holding `rep8 b`
(the caller replicates the byte). -/
inductive Fill where
  | zero
  | imm (b : UInt8)
  | reg (r : XReg)
  deriving DecidableEq, Repr

instance : Inhabited Fill := ⟨.zero⟩

/-- The fill needs the `data` scratch register: an immediate other than 0. -/
def Fill.needsData : Fill → Bool
  | .imm b => b != 0
  | _ => false

/-- The register the set stores: `xzr`, the scratch register `t` (an immediate other than 0), or
the fill register. -/
def Fill.src (f : Fill) (t : XReg) : XRegOrXzr :=
  match f with
  | .zero => .XZR
  | .imm b => if b = 0 then .XZR else .reg t
  | .reg r => .reg r

/-- `rep8 b` is a logical immediate: one `orr` loads it. -/
def orrOk (b : UInt8) : Bool := (Encode.encodeBitMask .W64 (rep8 b).toNat).isSome

/-- Load the fill pattern into `t` (an immediate other than 0): `orr t, xzr, #rep8 b` when that
is a logical immediate, else `movz`/`movk`. Nothing for the other fills. -/
def fillCode (f : Fill) (t : XReg) : Code :=
  match f with
  | .imm b =>
    if b = 0 then []
    else if orrOk b then [ins (.ORR_i (xs t) (xzr' .XZR) (.int64 (Int64.ofBitVec (rep8 b))))]
    else movInto t (rep8 b).toNat
  | _ => []

/-! ## Arguments and their checks -/

/-- The largest size the unrolled form accepts: 512 bytes. Every move of a set-up operand is
then at an offset of at most 511 from its scratch register, which every form reaches (a pair's
at most 496, `fits_rel`); and the move list and the code are built by non-tail recursion, one
frame per move. The limit does not switch forms (`useLoop` depends only on `loopThreshold`): a
larger request is accepted only when its threshold selects the loop. -/
def maxUnrolled : Nat := 512

/-- A block copy request. -/
structure CopyArgs where
  /-- Bytes to copy. -/
  n : Nat
  /-- The known common alignment of the source and destination addresses (bytes, positive). -/
  align : Nat := 1
  src : Addr
  dst : Addr
  /-- The data registers: the first for every move, the second for pairs. They may be equal only
  when no pair is moved. -/
  data : XReg × XReg := (.X9, .X10)
  /-- The address scratch registers (source, destination): needed by the loop, and by the
  unrolled form when a displacement reaches no addressing form. -/
  addr : Option (XReg × XReg) := none
  /-- The loop counter, needed by the loop. -/
  count : Option XReg := none
  /-- Sizes from this up use the loop. -/
  loopThreshold : Nat := 256
  /-- Whether accesses may be misaligned (see `moves`). -/
  misaligned : Bool := true
  /-- The loop's label, a plain `.L` local label (`Names.isPlain`) unique in the program; needed
  by the loop. -/
  loopLabel : Kraken.Label := ""
  deriving DecidableEq, Repr

/-- A block set request. -/
structure SetArgs where
  n : Nat
  align : Nat := 1
  dst : Addr
  fill : Fill
  /-- The register an immediate fill (other than 0) is loaded into. -/
  data : XReg := .X9
  /-- The address scratch register: needed by the loop, and by the unrolled form when the
  displacement reaches no addressing form. -/
  addr : Option XReg := none
  count : Option XReg := none
  loopThreshold : Nat := 256
  misaligned : Bool := true
  loopLabel : Kraken.Label := ""
  deriving DecidableEq, Repr

/-- The reasons shared by copy and set: size, alignment and the loop's needs. -/
def commonErrors (n align w : Nat) (useLoop : Bool) (hasAddr hasCount : Bool)
    (label : Kraken.Label) : List String :=
  (if align = 0 then ["alignment 0"] else []) ++
  (if n < 2 ^ 31 then [] else ["size of 2 GiB or more"]) ++
  (if useLoop then
    (if n < w then [s!"loop form for fewer than {w} bytes (one iteration): raise loopThreshold"]
     else []) ++
    (if hasAddr then [] else ["loop form without the address scratch registers (addr)"]) ++
    (if hasCount then [] else ["loop form without the count register (count)"]) ++
    (if Names.isLocalLabel label && Names.isPlain label then [] else
      ["loop form without a plain .L local loopLabel"])
  else
    if maxUnrolled < n then
      ["unrolled form of more than 512 bytes (maxUnrolled): lower loopThreshold"] else [])

/-- The reasons the scratch registers `used` are refused: one used twice, or one equal to a base
of `bases`. -/
def scratchErrors (used : List XReg) (bases : List (String × Addr)) : List String :=
  (if used.Nodup then [] else
    [s!"a scratch register is used twice ({", ".intercalate (used.map (Print.xreg .W64))})"]) ++
  bases.flatMap fun (what, a) =>
    if used.any a.usesReg then [s!"a scratch register is the {what} base"] else []

namespace CopyArgs
variable (a : CopyArgs)

/-- Whether this request uses the loop (never for `n = 0`, which has no code). -/
def useLoop : Bool := a.n != 0 && decide (a.loopThreshold ≤ a.n)

/-- The unrolled form is over its limit: the request is refused without building its move list
(`moves n` is built by non-tail recursion). -/
def tooBig : Bool := !a.useLoop && decide (maxUnrolled < a.n)

/-- The size the loop moves per iteration (`loopSize`). -/
def loopSz : Size := loopSize a.align a.misaligned

/-- The move list of the unrolled form. -/
def moveList : List (Nat × Size) := moves a.n a.align a.misaligned

/-- The move list of the loop's tail: the last `n % w` bytes (`w` the loop's size), from
pointers advanced by multiples of `w`, so aligned to `gcd align w`. -/
def tailList : List (Nat × Size) :=
  moves (a.n % a.loopSz.bytes) (Nat.gcd a.align a.loopSz.bytes) a.misaligned

/-- The address scratch registers (a placeholder when absent: the request is then refused
whenever they are needed, and `usedScratch` lists only the supplied ones). -/
def addrRegs : XReg × XReg := a.addr.getD a.data

/-- The count register (likewise). -/
def countReg : XReg := a.count.getD a.data.1

/-- The unrolled form sets up the source (some source move reaches no form from its base). -/
def srcVia : Bool := !a.src.fitsAll a.moveList

/-- The unrolled form sets up the destination. -/
def dstVia : Bool := !a.dst.fitsAll a.moveList

/-- The unrolled form moves a pair. -/
def hasPair : Bool := a.moveList.any (·.2 == .b16)

/-- The scratch registers the code writes, of those supplied (an absent one is refused by
another reason). -/
def usedScratch : List XReg :=
  if a.n = 0 then []
  else if a.useLoop then
    [a.data.1] ++ (if a.loopSz = .b16 then [a.data.2] else []) ++
      a.addr.toList.flatMap (fun p => [p.1, p.2]) ++ a.count.toList
  else [a.data.1] ++ (if a.hasPair then [a.data.2] else []) ++
    (if a.srcVia then a.addr.toList.map (·.1) else []) ++
    (if a.dstVia then a.addr.toList.map (·.2) else [])

/-- The reasons the request is refused (none: accepted). -/
def errors : List String :=
  commonErrors a.n a.align a.loopSz.bytes a.useLoop a.addr.isSome a.count.isSome a.loopLabel ++
  (if a.src.dispOk then [] else ["source displacement out of the signed 64-bit range"]) ++
  (if a.dst.dispOk then [] else ["destination displacement out of the signed 64-bit range"]) ++
  (if a.tooBig then [] else
    (if !a.useLoop && (a.srcVia || a.dstVia) && a.addr.isNone then
      ["a displacement no addressing form reaches needs the address scratch registers (addr)"]
     else []) ++
    scratchErrors a.usedScratch [("source", a.src), ("destination", a.dst)])

def ok : Bool := a.errors.isEmpty

/-- The unrolled copy: the operands' setup, if any, then the moves. -/
def unrolledProg : Code :=
  let ms := a.moveList
  let (t1, t2) := a.addrRegs
  (if a.srcVia then setup a.src t1 else []) ++ (if a.dstVia then setup a.dst t2 else []) ++
    copyMoves (a.src.via ms t1) (a.dst.via ms t2) a.data.1 a.data.2 ms

/-- The loop copy: both addresses, the count, the loop, the tail. -/
def loopProg : Code :=
  let (t1, t2) := a.addrRegs
  setup a.src t1 ++ setup a.dst t2 ++ movInto a.countReg (a.n / a.loopSz.bytes) ++
    copyLoop a.loopSz t1 t2 a.countReg a.data.1 a.data.2 a.loopLabel ++
    copyMoves ⟨.reg t1, 0⟩ ⟨.reg t2, 0⟩ a.data.1 a.data.2 a.tailList

/-- The code (nothing for `n = 0`). -/
def prog : Code :=
  if a.n = 0 then [] else if a.useLoop then a.loopProg else a.unrolledProg

/-- The clobbers: the scratch registers used. Never `sp` or NZCV. -/
def clobbers : Clobbers := { xregs := a.usedScratch }

/-- The code as a fragment. -/
def frag : Fragment := { prog := a.prog, clobbers := a.clobbers }

end CopyArgs

namespace SetArgs
variable (a : SetArgs)

def useLoop : Bool := a.n != 0 && decide (a.loopThreshold ≤ a.n)

def tooBig : Bool := !a.useLoop && decide (maxUnrolled < a.n)

def loopSz : Size := loopSize a.align a.misaligned

def moveList : List (Nat × Size) := moves a.n a.align a.misaligned

def tailList : List (Nat × Size) :=
  moves (a.n % a.loopSz.bytes) (Nat.gcd a.align a.loopSz.bytes) a.misaligned

def addrReg : XReg := a.addr.getD a.data

def countReg : XReg := a.count.getD a.data

/-- The unrolled form sets up the destination. -/
def dstVia : Bool := !a.dst.fitsAll a.moveList

/-- The register the stores read. -/
def fillSrc : XRegOrXzr := a.fill.src a.data

/-- The scratch registers the code writes, of those supplied (see `CopyArgs.usedScratch`). -/
def usedScratch : List XReg :=
  if a.n = 0 then []
  else (if a.fill.needsData then [a.data] else []) ++
    (if a.useLoop then a.addr.toList ++ a.count.toList
     else if a.dstVia then a.addr.toList else [])

def errors : List String :=
  commonErrors a.n a.align a.loopSz.bytes a.useLoop a.addr.isSome a.count.isSome a.loopLabel ++
  (if a.dst.dispOk then [] else ["destination displacement out of the signed 64-bit range"]) ++
  (if a.tooBig then [] else
    (if !a.useLoop && a.dstVia && a.addr.isNone then
      ["a displacement no addressing form reaches needs the address scratch register (addr)"]
     else []) ++
    scratchErrors a.usedScratch [("destination", a.dst)] ++
    (match a.fill with
     | .reg r =>
       if a.usedScratch.any (decide <| · = r) then ["the fill register is a scratch register"]
       else []
     | _ => []))

def ok : Bool := a.errors.isEmpty

/-- The unrolled set: the fill, the destination's setup, if any, then the stores. -/
def unrolledProg : Code :=
  let ms := a.moveList
  fillCode a.fill a.data ++ (if a.dstVia then setup a.dst a.addrReg else []) ++
    setMoves (a.dst.via ms a.addrReg) a.fillSrc ms

/-- The loop set: the fill, the address, the count, the loop, the tail. -/
def loopProg : Code :=
  fillCode a.fill a.data ++ setup a.dst a.addrReg ++ movInto a.countReg (a.n / a.loopSz.bytes) ++
    setLoop a.loopSz a.addrReg a.countReg a.fillSrc a.loopLabel ++
    setMoves ⟨.reg a.addrReg, 0⟩ a.fillSrc a.tailList

def prog : Code :=
  if a.n = 0 then [] else if a.useLoop then a.loopProg else a.unrolledProg

/-- The clobbers: the scratch registers used. Never `sp` or NZCV. -/
def clobbers : Clobbers := { xregs := a.usedScratch }

def frag : Fragment := { prog := a.prog, clobbers := a.clobbers }

end SetArgs

/-- **`Block.copy`**: the checked constructor. Refuses (with the reasons) requests the code
cannot serve (see `CopyArgs.errors`). Step 19.5 adds `copyVerified`, the fragment with its
contract. -/
def copy (a : CopyArgs) : Except String Fragment :=
  if a.ok then .ok a.frag else .error ("; ".intercalate a.errors)

/-- **`Block.set`**: the checked constructor (see `SetArgs.errors`). -/
def set (a : SetArgs) : Except String Fragment :=
  if a.ok then .ok a.frag else .error ("; ".intercalate a.errors)

/-! ## Pure properties

What the proofs of step 19.5 build on: the tiling, the alignment of each move, that every
emitted offset fits its addressing form, the loop's count, and what `ok` gives. -/

theorem Size.bytes_pos (s : Size) : 0 < s.bytes := by cases s <;> decide

theorem pickSize_le (align : Nat) (mis : Bool) (o rem : Nat) (h : 0 < rem) :
    (pickSize align mis o rem).bytes ≤ rem := by
  unfold pickSize
  dsimp only
  split
  · rename_i h; simp only [pickOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
  · split
    · rename_i h; simp only [pickOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
    · split
      · rename_i h; simp only [pickOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
      · split
        · rename_i h; simp only [pickOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
        · simp only [Size.bytes]; omega

/-- The size picked at `o` is naturally aligned there, and (without `misaligned`) for `align`. -/
theorem pickSize_dvd (align : Nat) (mis : Bool) (o rem : Nat) :
    o % (pickSize align mis o rem).align = 0 ∧
      (mis = false → align % (pickSize align mis o rem).align = 0) := by
  unfold pickSize
  dsimp only
  repeat' split
  all_goals first
    | (rename_i h; simp only [pickOk, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
       exact ⟨h.1.2, fun hm => by simpa [hm] using h.2⟩)
    | exact ⟨Nat.mod_one _, fun _ => Nat.mod_one _⟩

theorem movesAux_tiles (align : Nat) (mis : Bool) :
    ∀ (fuel o rem : Nat), rem ≤ fuel → Tiles o (movesAux align mis fuel o rem) (o + rem)
  | 0, o, rem, h => by
    simp only [movesAux, Tiles]; omega
  | fuel + 1, o, rem, h => by
    simp only [movesAux]
    split
    · simp only [Tiles]; omega
    · rename_i h0
      have hle := pickSize_le align mis o rem (by omega)
      have hpos := Size.bytes_pos (pickSize align mis o rem)
      refine ⟨rfl, ?_⟩
      have := movesAux_tiles align mis fuel (o + (pickSize align mis o rem).bytes)
        (rem - (pickSize align mis o rem).bytes) (by omega)
      rwa [show o + (pickSize align mis o rem).bytes + (rem - (pickSize align mis o rem).bytes)
        = o + rem by omega] at this

/-- **The move list tiles `[0, n)`.** -/
theorem moves_tiles (n align : Nat) (mis : Bool) : Tiles 0 (moves n align mis) n := by
  have := movesAux_tiles align mis n 0 n (Nat.le_refl _)
  rwa [Nat.zero_add] at this

/-- Every move of a tiling of `[o, e)` lies inside it. -/
theorem Tiles.bound : ∀ {o e : Nat} {ms : List (Nat × Size)}, Tiles o ms e →
    ∀ m ∈ ms, o ≤ m.1 ∧ m.1 + m.2.bytes ≤ e
  | o, e, [], _, m, hm => by simp at hm
  | o, e, (p, s) :: ms, ⟨hp, ht⟩, m, hm => by
    have hle : ∀ {o' e'} {ms' : List (Nat × Size)}, Tiles o' ms' e' → o' ≤ e' := by
      intro o' e' ms' h'
      induction ms' generalizing o' with
      | nil => exact Nat.le_of_eq h'
      | cons q qs ih =>
        obtain ⟨_, h''⟩ := h'
        have := ih h''
        omega
    rcases List.mem_cons.mp hm with rfl | hm
    · have := hle ht; simp only; omega
    · have := Tiles.bound ht m hm; omega

/-- Every move is at a multiple of its natural alignment (relative to the block). -/
theorem moves_dvd (n align : Nat) (mis : Bool) :
    ∀ m ∈ moves n align mis, m.1 % m.2.align = 0 := by
  suffices ∀ fuel o rem, ∀ m ∈ movesAux align mis fuel o rem, m.1 % m.2.align = 0 from
    this n 0 n
  intro fuel
  induction fuel with
  | zero => intro o rem m hm; simp [movesAux] at hm
  | succ fuel ih =>
    intro o rem m hm
    simp only [movesAux] at hm
    split at hm
    · simp at hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact (pickSize_dvd align mis o rem).1
      · exact ih _ _ m hm

/-- **Without misaligned accesses, every move is naturally aligned** relative to the block, and
its alignment divides `align` (so it is aligned absolutely, for `align`-aligned addresses). -/
theorem moves_aligned (n align : Nat) :
    ∀ m ∈ moves n align false, align % m.2.align = 0 ∧ m.1 % m.2.align = 0 := by
  suffices ∀ fuel o rem, ∀ m ∈ movesAux align false fuel o rem,
      align % m.2.align = 0 ∧ m.1 % m.2.align = 0 from this n 0 n
  intro fuel
  induction fuel with
  | zero => intro o rem m hm; simp [movesAux] at hm
  | succ fuel ih =>
    intro o rem m hm
    simp only [movesAux] at hm
    split at hm
    · simp at hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · have := pickSize_dvd align false o rem
        exact ⟨this.2 rfl, this.1⟩
      · exact ih _ _ m hm

/-- A move inside `[0, 512)` at a multiple of its natural alignment fits from offset 0. -/
theorem fits_of_dvd (s : Size) (o : Nat) (hd : o % s.align = 0) (hb : o + s.bytes ≤ 512) :
    fits s (o : Int) = true := by
  cases s <;> simp only [Size.align, Size.bytes] at hd hb <;>
    simp [fits, pairOk, scaledOk, unscaledOk, Size.bytes] <;> omega

/-- **The moves fit from a set-up base**: for a block of at most `maxUnrolled` bytes, every move
at offset `o` has an addressing form at `o` from its scratch register. -/
theorem fits_rel {n align : Nat} {mis : Bool} (hn : n ≤ maxUnrolled) :
    ∀ m ∈ moves n align mis, fits m.2 (m.1 : Int) = true := by
  intro m hm
  have hb := (moves_tiles n align mis).bound m hm
  exact fits_of_dvd m.2 m.1 (moves_dvd n align mis m hm) (by simp only [maxUnrolled] at hn; omega)

/-- **Every emitted offset fits its addressing form** (the unrolled form): each move of `ms` fits
at `disp + o` from the base of the operand it goes through, `a` or the set-up scratch register. -/
theorem access_encodable {n align : Nat} {mis : Bool} (hn : n ≤ maxUnrolled) (a : Addr)
    (t : XReg) : ∀ m ∈ moves n align mis,
      fits m.2 ((a.via (moves n align mis) t).disp + m.1) = true := by
  intro m hm
  unfold Addr.via
  split
  · rename_i h
    simp only [Addr.fitsAll, List.all_eq_true] at h
    exact h m hm
  · simpa using fits_rel hn m hm

/-- The loop's tail fits from the advanced pointers: it is shorter than the loop's size. -/
theorem tail_encodable (n align : Nat) (mis : Bool) (sz : Size) :
    ∀ m ∈ moves (n % sz.bytes) align mis, fits m.2 ((0 : Int) + m.1) = true := by
  intro m hm
  have : n % sz.bytes < sz.bytes := Nat.mod_lt _ sz.bytes_pos
  have h16 : sz.bytes ≤ 16 := by cases sz <;> decide
  simpa using fits_rel (n := n % sz.bytes) (by simp only [maxUnrolled]; omega) m hm

/-- **The loop and its tail tile `[0, n)`**: `n / w` iterations of `w = sz.bytes` bytes, then
the tail's moves from `w * (n / w)`. -/
theorem loop_count (n align : Nat) (mis : Bool) (sz : Size) :
    sz.bytes * (n / sz.bytes) + n % sz.bytes = n ∧
      Tiles 0 (moves (n % sz.bytes) align mis) (n % sz.bytes) :=
  ⟨Nat.div_add_mod n sz.bytes, moves_tiles _ _ _⟩

/-- **The loop's accesses are naturally aligned** without misaligned accesses: the loop's size
has a natural alignment dividing `align` (so `align`-aligned pointers stay aligned as they
advance by its size), and so does the tail's alignment `gcd align w`. -/
theorem loopSize_aligned (align : Nat) :
    align % (loopSize align false).align = 0 ∧
      (loopSize align false).align ∣ (loopSize align false).bytes := by
  unfold loopSize
  simp only [Bool.false_or, beq_iff_eq]
  repeat' split
  all_goals simp only [Size.align, Size.bytes] <;> first | omega | decide

/-- The loop moves at most 16 bytes per iteration. -/
theorem loopSize_le (align : Nat) (mis : Bool) : (loopSize align mis).bytes ≤ 16 := by
  unfold loopSize; repeat' split
  all_goals decide

/-! ### What `ok` gives -/

theorem commonErrors_nil {n align w : Nat} {useLoop hasAddr hasCount : Bool} {l : Kraken.Label}
    (h : commonErrors n align w useLoop hasAddr hasCount l = []) :
    0 < align ∧ n < 2 ^ 31 ∧
      (useLoop = true → w ≤ n ∧ hasAddr = true ∧ hasCount = true ∧
        Names.isLocalLabel l = true ∧ Names.isPlain l = true) ∧
      (useLoop = false → n ≤ maxUnrolled) := by
  unfold commonErrors at h
  simp only [List.append_eq_nil_iff, ite_eq_right_iff, ite_eq_left_iff, reduceCtorEq, imp_false,
    Decidable.not_not] at h
  obtain ⟨⟨ha, hn⟩, hl⟩ := h
  refine ⟨by omega, by omega, fun hu => ?_, fun hu => ?_⟩
  · simp only [hu, ↓reduceIte, List.append_eq_nil_iff, ite_eq_right_iff, reduceCtorEq,
      imp_false] at hl
    obtain ⟨⟨⟨h16, hA⟩, hC⟩, hL⟩ := hl
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · cases hasAddr <;> simp_all
    · cases hasCount <;> simp_all
    · cases h' : Names.isLocalLabel l <;> simp_all
    · cases h' : Names.isPlain l <;> simp_all
  · simp only [hu, Bool.false_eq_true, ↓reduceIte, ite_eq_right_iff, reduceCtorEq,
      imp_false, Nat.not_lt] at hl
    exact hl

theorem scratchErrors_nil {used : List XReg} {bases : List (String × Addr)}
    (h : scratchErrors used bases = []) :
    used.Nodup ∧ ∀ b ∈ bases, ∀ r ∈ used, b.2.base ≠ .reg r := by
  unfold scratchErrors at h
  simp only [List.append_eq_nil_iff, ite_eq_right_iff, ite_eq_left_iff, reduceCtorEq, imp_false,
    Decidable.not_not, List.flatMap_eq_nil_iff, List.any_eq_true, Addr.usesReg,
    not_exists, not_and] at h
  refine ⟨h.1, fun b hb r hr hbr => ?_⟩
  exact h.2 b hb r hr (by simp [hbr])

namespace CopyArgs
variable {a : CopyArgs}

/-- What an accepted copy request satisfies (for step 19.5). -/
theorem ok_spec (h : a.ok = true) :
    0 < a.align ∧ a.n < 2 ^ 31 ∧
      (a.useLoop = true → a.loopSz.bytes ≤ a.n ∧ a.addr.isSome ∧ a.count.isSome ∧
        Names.isLocalLabel a.loopLabel = true ∧ Names.isPlain a.loopLabel = true) ∧
      (a.useLoop = false → a.n ≤ maxUnrolled ∧
        ((a.srcVia || a.dstVia) = true → a.addr.isSome)) ∧
      a.src.dispOk ∧ a.dst.dispOk ∧
      a.usedScratch.Nodup ∧
      (∀ r ∈ a.usedScratch, a.src.base ≠ .reg r ∧ a.dst.base ≠ .reg r) := by
  simp only [ok, errors, List.isEmpty_iff, List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨hc, hs⟩, hd⟩, hr⟩ := h
  obtain ⟨ha, hn, hl, hu⟩ := commonErrors_nil hc
  have ht : a.tooBig = false := by
    unfold tooBig
    cases hL : a.useLoop <;> simp_all
  simp only [ht, Bool.false_eq_true, ↓reduceIte, List.append_eq_nil_iff] at hr
  obtain ⟨hv, hx⟩ := hr
  obtain ⟨hnd, hb⟩ := scratchErrors_nil hx
  refine ⟨ha, hn, hl, fun hu' => ⟨hu hu', fun hvia => ?_⟩, ?_, ?_, hnd, fun r hr =>
    ⟨hb ("source", a.src) (by simp) r hr, hb ("destination", a.dst) (by simp) r hr⟩⟩
  · simp only [hu', Bool.not_false, Bool.true_and, hvia, ite_eq_right_iff, reduceCtorEq,
      imp_false, Option.isNone_iff_eq_none] at hv
    cases ha' : a.addr <;> simp_all
  · cases h' : a.src.dispOk <;> simp_all
  · cases h' : a.dst.dispOk <;> simp_all

end CopyArgs

namespace SetArgs
variable {a : SetArgs}

/-- What an accepted set request satisfies (for step 19.5). -/
theorem ok_spec (h : a.ok = true) :
    0 < a.align ∧ a.n < 2 ^ 31 ∧
      (a.useLoop = true → a.loopSz.bytes ≤ a.n ∧ a.addr.isSome ∧ a.count.isSome ∧
        Names.isLocalLabel a.loopLabel = true ∧ Names.isPlain a.loopLabel = true) ∧
      (a.useLoop = false → a.n ≤ maxUnrolled ∧ (a.dstVia = true → a.addr.isSome)) ∧
      a.dst.dispOk ∧
      a.usedScratch.Nodup ∧ (∀ r ∈ a.usedScratch, a.dst.base ≠ .reg r) ∧
      (∀ r, a.fill = .reg r → r ∉ a.usedScratch) := by
  simp only [ok, errors, List.isEmpty_iff, List.append_eq_nil_iff] at h
  obtain ⟨⟨hc, hd⟩, hr⟩ := h
  obtain ⟨ha, hn, hl, hu⟩ := commonErrors_nil hc
  have ht : a.tooBig = false := by
    unfold tooBig
    cases hL : a.useLoop <;> simp_all
  simp only [ht, Bool.false_eq_true, ↓reduceIte, List.append_eq_nil_iff] at hr
  obtain ⟨⟨hv, hx⟩, hf⟩ := hr
  obtain ⟨hnd, hb⟩ := scratchErrors_nil hx
  refine ⟨ha, hn, hl, fun hu' => ⟨hu hu', fun hvia => ?_⟩, ?_, hnd,
    fun r hr => hb ("destination", a.dst) (by simp) r hr, fun r hr hm => ?_⟩
  · simp only [hu', Bool.not_false, Bool.true_and, hvia, ite_eq_right_iff, reduceCtorEq,
      imp_false, Option.isNone_iff_eq_none] at hv
    cases ha' : a.addr <;> simp_all
  · cases h' : a.dst.dispOk <;> simp_all
  · simp only [hr] at hf
    simp_all

end SetArgs

end AArch64Asm.Block
