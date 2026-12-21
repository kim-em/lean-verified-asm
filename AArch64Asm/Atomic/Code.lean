/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.Vocab
public import AArch64Asm.Clobbers
public import AArch64Asm.Linked
public import AArch64Asm.Feature
public import AArch64Asm.Program.CodeModel
public import VerifiedAsm.Program.Names

/-!
# Atomics on AArch64: the inline blocks' code

The C11 atomic operations on AArch64 at 1, 2, 4 and 8 bytes (`Width`) and at 16 bytes, inline,
on an object whose address is in a general-purpose register (never `sp`): the programs, the
order and path selection, and the checked constructor `inlineBlock` with its refusals. The
sequential contracts are steps 20.16 (the premise-free blocks), 20.17 (the exclusive retry
loops) and 20.18 (16 bytes); objects of other sizes go through libatomic
(`AArch64Asm.Atomic.Lib`).

**The path** (`Path`) is the set of optional features the code may use: `lse` (FEAT_LSE: `swp`,
`ld<op>`, `cas`, `casp`) and `rcpc` (FEAT_LRCPC: `ldapr`). Each operation reads only the feature
it can use, so the four combinations are the baseline (GCC's `-march=armv8-a`), `lse`
(`armv8.1-a`), `lse` with `rcpc` (`armv8.3-a`), and `rcpc` alone.

**The orders.** `acq o` holds for consume, acquire, acq_rel and seq_cst, and `rel o` for release,
acq_rel and seq_cst. An exclusive pair is `ld{a}xr`/`st{l}xr`, an LSE suffix `a`, `l` or `al`
(`lseOrder`). A compare-exchange takes both bits from its success order (`casOk` keeps the
failure order's load rank no higher). A load has no release half: a seq_cst load is `ldar`, and
a 16-byte load's store-exclusive is `stxp` and its `casp` at most `caspa`.

**The narrow mapping** (`b`/`h` suffixes by width; `cmp` zero-extends below 4 bytes):

| operation | orders | baseline | with `lse` (or `rcpc` for loads) |
|---|---|---|---|
| load | relaxed | `ldr{b,h}` | the same |
| load | consume, acquire | `ldar{b,h}` | `ldapr{b,h}` (`rcpc`) |
| load | seq_cst | `ldar{b,h}` | the same |
| store | relaxed | `str{b,h}` | the same |
| store | release, seq_cst | `stlr{b,h}` | the same |
| exchange | all | `swapLoop` | `swp` |
| fetch_add, fetch_or, fetch_xor | all | `rmwLoop` | `ldadd`, `ldset`, `ldeor` |
| fetch_sub, fetch_and | all | `rmwLoop` | `neg` or `mvn` into `tmp`, then `ldadd` or `ldclr` |
| fetch_nand | all | `rmwLoop` | `rmwLoop` |
| compare_exchange | `casOk` pairs | `casLoop` (weak: a failed store exits) | `casLse` (strong and weak) |
| fence | relaxed | nothing | the same |
| fence | consume, acquire | `dmb ishld` | the same |
| fence | release, acq_rel, seq_cst | `dmb ish` | the same |

A read-modify-write whose result is unused is a `fetch_op` into a scratch `res`: an LSE
destination is always a real register (with `wzr`/`xzr` some forms lose their acquire semantics).

The exclusive loops (`retry`, `fail` and `done` fresh local labels):

    swapLoop:  retry: ld{a}xr res, [a]; st{l}xr st, src, [a]; cbnz st, retry
    rmwLoop:   retry: ld{a}xr res, [a]; <op> tmp, res, src (nand: and; mvn tmp, tmp)
                      st{l}xr st, tmp, [a]; cbnz st, retry
    casLoop:          ldr{b,h} exp, [e]
               retry: ld{a}xr obs, [a]
                      cmp obs, exp (uxtb/uxth below 4 bytes)
                      b.ne fail
                      st{l}xr st, des, [a]
                      cbnz st, retry          (weak: cbnz st, fail)
                      mov res, #1
                      b done
               fail:  str{b,h} obs, [e]
                      mov res, #0
               done:

and the LSE compare-exchange, on a copy of the expected value:

    casLse:    ldr{b,h} exp, [e]; mov obs, exp; cas{sfx}{b,h} obs, des, [a]
               cmp obs, exp (uxtb/uxth below 4 bytes); cset res, eq; b.eq done
               str{b,h} obs, [e]
               done:

The compare-mismatch path of `casLoop` abandons the reservation with no `clrex`, as GCC and
atomicsabi64 do: the monitor is among the clobbers, and every store-exclusive follows its own
load-exclusive. The flag `res` is a full 0 or 1.

**16 bytes** follow atomicsabi64's 128-bit table, the values in register pairs (`Pair`, low
half first), with the row derivations of `m20-plan.md` (consume as acquire, `fetch_sub`,
`fetch_xor`, `fetch_nand`, `fetch_and`, `fetch_or` as `fetch_add`'s pattern, every `casOk` pair
from its success order, weak as strong):

| operation | baseline | `lse` |
|---|---|---|
| load | `load16Loop`: `ld{a}xp dst, [a]; stxp st, dst, [a]; cbnz` | `load16Casp`: `casp{a} dst, dst, [a]` |
| store | `store16Loop`: `ld{a}xp xzr, t, [a]; st{l}xp st, src, [a]; cbnz` (`t` is `obs.hi`, the table's `x1`) | `swap16Casp` into `obs`, discarded |
| exchange | `swap16Loop`: `ld{a}xp res, [a]; st{l}xp st, src, [a]; cbnz` | `swap16Casp`: `ldp` guess, then a `casp` loop |
| fetch_op | `rmw16Loop` | `rmw16Casp` |
| compare_exchange | `cas16Loop` | `cas16Casp` |

    swap16Casp:       ldp res, [a]
               retry: mov cpy, res; casp{sfx} res, src, [a]
                      cmp res.lo, cpy.lo; ccmp res.hi, cpy.hi, #0, eq; b.ne retry
    cas16Loop:        ldp exp, [e]
               retry: ld{a}xp obs, [a]
                      cmp obs.lo, exp.lo; ccmp obs.hi, exp.hi, #0, eq
                      csel new.lo, des.lo, obs.lo, eq; csel new.hi, des.hi, obs.hi, eq
                      st{l}xp st, new, [a]; cbnz st, retry
                      cset res, eq; b.eq done
                      stp obs, [e]
               done:

`rmw16Loop` and `rmw16Casp` compute `tmp := res op src` between the load and the store
(`adds`/`adc`, `subs`/`sbc`, two `and`/`orr`/`eor`, nand as `and` then `mvn`), and `cas16Casp`
is one `casp{sfx} obs, des, [a]` on a copy `obs` of the expected pair, reported as `cas16Loop`
does. The expected buffer `e` gets the observed pair (`stp`) on a mismatch. A 16-byte object
must be 16-byte aligned and writable: every row may write it, the loads included.

**The role registers** (P2-2) of a block are the registers its code names (`InlineSpec.roles`):
the bases, the operands, the scratch registers and the result, both halves of every pair. They
must be pairwise distinct (`atomicRegs`). The one alias is the `casp` load's, whose compare and
replacement pairs are the same pair `dst`, as atomicsabi64 writes it. A register a request
names but its path's code does not use (the status register of an LSE block, say) is neither
checked nor touched. Every `casp` pair must be an even register and the next one.

**What `inlineBlock` refuses**, first reason first (`InlineSpec.reason?`, characterised by
`inlineBlock_isOk_iff`): orders C11 does not allow for the operation (`ordersOk`); role
registers that are not pairwise distinct (`atomicRegs`); labels the code defines that are not
distinct plain `.L` local labels (that they are fresh in the enclosing program is the caller's,
as for every block); on the `lse` path, a `casp` pair that is not an even register and its
successor. Every block is resolver-free (`InlineSpec.resolverFreeB_prog`).
-/

@[expose] public section

open Kraken.AArch64
open VerifiedAsm

namespace AArch64Asm.Atomic

open Emit (ins)

/-! ## Sizes, paths and orders -/

/-- The narrow sizes: 1, 2, 4 and 8 bytes. -/
inductive Width where
  | b1 | b2 | b4 | b8
  deriving DecidableEq, Repr, Inhabited

namespace Width

def all : List Width := [.b1, .b2, .b4, .b8]

/-- The size in bytes. -/
def bytes : Width → Nat
  | .b1 => 1 | .b2 => 2 | .b4 => 4 | .b8 => 8

/-- The register width the value is held at: `w` registers below 8 bytes. -/
def reg : Width → RegWidth
  | .b8 => .W64
  | _ => .W32

end Width

/-- The optional features the code may use. -/
structure Path where
  /-- FEAT_LSE: `swp`, `ld<op>`, `cas` and `casp`. -/
  lse : Bool := false
  /-- FEAT_LRCPC: `ldapr`. -/
  rcpc : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace Path

/-- No optional feature (Armv8.0-A). -/
def baseline : Path := {}

/-- Every combination. -/
def all : List Path :=
  [{}, { lse := true }, { rcpc := true }, { lse := true, rcpc := true }]

/-- The path a feature set allows. -/
def ofFeatures (fs : List Feature) : Path := { lse := fs.contains .lse, rcpc := fs.contains .rcpc }

/-- The features the path's code may need (and the checker must allow). -/
def features (p : Path) : List Feature :=
  (if p.lse then [.lse] else []) ++ (if p.rcpc then [.rcpc] else [])

/-- The spelling in test names and messages. -/
def name (p : Path) : String :=
  match p.lse, p.rcpc with
  | false, false => "baseline" | true, false => "lse" | false, true => "rcpc"
  | true, true => "lse+rcpc"

end Path

/-- The order has an acquire half: consume, acquire, acq_rel, seq_cst. -/
def acq : Order → Bool
  | .consume | .acquire | .acqRel | .seqCst => true
  | .relaxed | .release => false

/-- The order has a release half: release, acq_rel, seq_cst. -/
def rel : Order → Bool
  | .release | .acqRel | .seqCst => true
  | .relaxed | .consume | .acquire => false

/-- The LSE ordering suffix with these halves: none, `a`, `l`, `al`. -/
def lseOrder : Bool → Bool → AtomicOrder
  | false, false => .plain
  | true, false => .acquire
  | false, true => .release
  | true, true => .acquireRelease

/-! ## Operands -/

/-- `r` at register width `w`. -/
def reg (w : RegWidth) (r : XReg) : RegOrZr w := .low (.reg r) w

/-- The zero register at width `w`. -/
def zr (w : RegWidth) : RegOrZr w := .low .XZR w

/-- `[a]`, for the ordered, exclusive and atomic accesses. -/
def baseOf (a : XReg) : BaseAddrExpr := ⟨.low (.reg a) .W64⟩

/-- `[a]`, for the plain loads and stores (`[a, #0]`). -/
def at0 (a : XReg) : AddrExpr :=
  { base := .low (.reg a) .W64, off := .imm { imm := .int64 0, index := none } }

/-- `r` as a shifted-register operand, unshifted. -/
def sh {w : RegWidth} (r : XReg) : ShiftRegExpr w := ⟨reg w r, 0, .LSL⟩

/-- A pair of X registers holding a 16-byte value, the low half first. -/
structure Pair where
  lo : XReg
  hi : XReg
  deriving DecidableEq, Repr

instance : Inhabited Pair := ⟨⟨.X0, .X1⟩⟩

namespace Pair

/-- Both halves. -/
def regs (p : Pair) : List XReg := [p.lo, p.hi]

/-- An even-numbered register and the next one, as `casp` needs. -/
def even (p : Pair) : Bool :=
  Encode.xregNum p.lo % 2 == 0 && Encode.xregNum p.hi == Encode.xregNum p.lo + 1

end Pair

/-! ## Instructions at a narrow width -/

/-- `ldr{b,h} d, [a]` (width-matched: `ldrb`, `ldrh`, `ldr w`, `ldr x`). -/
def ldrW : Width → XReg → XReg → Directive
  | .b1, d, a => ins (.LDRB (reg .W32 d) (at0 a))
  | .b2, d, a => ins (.LDRH (reg .W32 d) (at0 a))
  | .b4, d, a => ins (.LDR (reg .W32 d) (.addr (at0 a)))
  | .b8, d, a => ins (.LDR (reg .W64 d) (.addr (at0 a)))

/-- `str{b,h} s, [a]`. -/
def strW : Width → XReg → XReg → Directive
  | .b1, s, a => ins (.STRB (reg .W32 s) (at0 a))
  | .b2, s, a => ins (.STRH (reg .W32 s) (at0 a))
  | .b4, s, a => ins (.STR (reg .W32 s) (at0 a))
  | .b8, s, a => ins (.STR (reg .W64 s) (at0 a))

/-- `ldar{b,h} d, [a]`. -/
def ldarW : Width → XReg → XReg → Directive
  | .b1, d, a => ins (.LDARB (reg .W32 d) (baseOf a))
  | .b2, d, a => ins (.LDARH (reg .W32 d) (baseOf a))
  | .b4, d, a => ins (.LDAR (reg .W32 d) (baseOf a))
  | .b8, d, a => ins (.LDAR (reg .W64 d) (baseOf a))

/-- `ldapr{b,h} d, [a]` (FEAT_LRCPC). -/
def ldaprW : Width → XReg → XReg → Directive
  | .b1, d, a => ins (.LDAPRB (reg .W32 d) (baseOf a))
  | .b2, d, a => ins (.LDAPRH (reg .W32 d) (baseOf a))
  | .b4, d, a => ins (.LDAPR (reg .W32 d) (baseOf a))
  | .b8, d, a => ins (.LDAPR (reg .W64 d) (baseOf a))

/-- `stlr{b,h} s, [a]`. -/
def stlrW : Width → XReg → XReg → Directive
  | .b1, s, a => ins (.STLRB (reg .W32 s) (baseOf a))
  | .b2, s, a => ins (.STLRH (reg .W32 s) (baseOf a))
  | .b4, s, a => ins (.STLR (reg .W32 s) (baseOf a))
  | .b8, s, a => ins (.STLR (reg .W64 s) (baseOf a))

/-- The load-exclusive `ld{a}xr{b,h} d, [a]`, acquiring when `acq`. -/
def ldxW : Width → Bool → XReg → XReg → Directive
  | .b1, false, d, a => ins (.LDXRB (reg .W32 d) (baseOf a))
  | .b1, true, d, a => ins (.LDAXRB (reg .W32 d) (baseOf a))
  | .b2, false, d, a => ins (.LDXRH (reg .W32 d) (baseOf a))
  | .b2, true, d, a => ins (.LDAXRH (reg .W32 d) (baseOf a))
  | .b4, false, d, a => ins (.LDXR (reg .W32 d) (baseOf a))
  | .b4, true, d, a => ins (.LDAXR (reg .W32 d) (baseOf a))
  | .b8, false, d, a => ins (.LDXR (reg .W64 d) (baseOf a))
  | .b8, true, d, a => ins (.LDAXR (reg .W64 d) (baseOf a))

/-- The store-exclusive `st{l}xr{b,h} st, s, [a]`, releasing when `rel`. -/
def stxW : Width → Bool → XReg → XReg → XReg → Directive
  | .b1, false, st, s, a => ins (.STXRB (reg .W32 st) (reg .W32 s) (baseOf a))
  | .b1, true, st, s, a => ins (.STLXRB (reg .W32 st) (reg .W32 s) (baseOf a))
  | .b2, false, st, s, a => ins (.STXRH (reg .W32 st) (reg .W32 s) (baseOf a))
  | .b2, true, st, s, a => ins (.STLXRH (reg .W32 st) (reg .W32 s) (baseOf a))
  | .b4, false, st, s, a => ins (.STXR (reg .W32 st) (reg .W32 s) (baseOf a))
  | .b4, true, st, s, a => ins (.STLXR (reg .W32 st) (reg .W32 s) (baseOf a))
  | .b8, false, st, s, a => ins (.STXR (reg .W32 st) (reg .W64 s) (baseOf a))
  | .b8, true, st, s, a => ins (.STLXR (reg .W32 st) (reg .W64 s) (baseOf a))

/-- The atomic memory operation `<op>{sfx}{b,h} s, d, [a]` (`ldadd`, `ldclr`, `ldeor`, `ldset`,
`swp`): `d` gets the old value. -/
def lseW : Width → AtomicOp → AtomicOrder → XReg → XReg → XReg → Directive
  | .b1, op, o, s, d, a => ins (.ATOMICB op o (reg .W32 s) (reg .W32 d) (baseOf a))
  | .b2, op, o, s, d, a => ins (.ATOMICH op o (reg .W32 s) (reg .W32 d) (baseOf a))
  | .b4, op, o, s, d, a => ins (.ATOMIC op o (reg .W32 s) (reg .W32 d) (baseOf a))
  | .b8, op, o, s, d, a => ins (.ATOMIC op o (reg .W64 s) (reg .W64 d) (baseOf a))

/-- `cas{sfx}{b,h} c, n, [a]`: `c` holds the compare value and gets the observed one. -/
def casW : Width → AtomicOrder → XReg → XReg → XReg → Directive
  | .b1, o, c, n, a => ins (.CASB o (reg .W32 c) (reg .W32 n) (baseOf a))
  | .b2, o, c, n, a => ins (.CASH o (reg .W32 c) (reg .W32 n) (baseOf a))
  | .b4, o, c, n, a => ins (.CAS o (reg .W32 c) (reg .W32 n) (baseOf a))
  | .b8, o, c, n, a => ins (.CAS o (reg .W64 c) (reg .W64 n) (baseOf a))

/-- `cmp x, y`, zero-extending `y` below 4 bytes (`cmp x, y, uxtb|uxth`). -/
def cmpW : Width → XReg → XReg → Directive
  | .b1, x, y => ins (.SUBS_e (zr .W32) (.low (.reg x) .W32)
      (.ext { reg := ⟨.W32, reg .W32 y⟩, ext := { type := .UXTB, amount := .E0 } }))
  | .b2, x, y => ins (.SUBS_e (zr .W32) (.low (.reg x) .W32)
      (.ext { reg := ⟨.W32, reg .W32 y⟩, ext := { type := .UXTH, amount := .E0 } }))
  | .b4, x, y => ins (.SUBS_s (zr .W32) (reg .W32 x) (sh y))
  | .b8, x, y => ins (.SUBS_s (zr .W64) (reg .W64 x) (sh y))

/-- `mov d, s` (`orr d, zr, s`) at width `w`. -/
def movR (w : RegWidth) (d s : XReg) : Directive := ins (.ORR_s (reg w d) (zr w) (sh (w := w) s))

/-- `mvn d, s` (`orn d, zr, s`) at width `w`. -/
def mvnR (w : RegWidth) (d s : XReg) : Directive := ins (.ORN_s (reg w d) (zr w) (sh (w := w) s))

/-- `neg d, s` (`sub d, zr, s`) at width `w`. -/
def negR (w : RegWidth) (d s : XReg) : Directive := ins (.SUB_s (reg w d) (zr w) (sh (w := w) s))

/-- `mov wd, #k` (`movz`): the full 64-bit register gets `k`. -/
def movImm (d : XReg) (k : Nat) : Directive := ins (.MOVZ (reg .W32 d) (.int64 (.ofNat k)) .LSL0)

/-- `cset wd, eq` (`csinc wd, wzr, wzr, ne`): 1 if Z, else 0, in the full register. -/
def csetEq (d : XReg) : Directive := ins (.CSINC (reg .W32 d) (zr .W32) (zr .W32) .NE)

/-- `cbnz ws, l`. -/
def cbnzW (st : XReg) (l : Kraken.Label) : Directive := ins (.CBNZ (reg .W32 st) (.label l))

/-- `b.cond l`. -/
def bcond (c : CondCode) (l : Kraken.Label) : Directive := ins (.B_cond c (.label l))

/-- `b l`. -/
def bAlways (l : Kraken.Label) : Directive := ins (.B (.label l))

/-! ## The narrow programs -/

/-- `atomic_load`: `ldr{b,h}` for relaxed; `ldapr{b,h}` for consume and acquire on a path with
`rcpc`; otherwise `ldar{b,h}`. One instruction. -/
def loadProg (p : Path) (w : Width) (o : Order) (a dst : XReg) : Code :=
  [if !acq o then ldrW w dst a
   else if p.rcpc && o != .seqCst then ldaprW w dst a
   else ldarW w dst a]

/-- `atomic_store`: `str{b,h}` for relaxed, otherwise `stlr{b,h}`. One instruction. -/
def storeProg (w : Width) (o : Order) (a src : XReg) : Code :=
  [if rel o then stlrW w src a else strW w src a]

/-- The exclusive `atomic_exchange` loop: `res` gets the old value. -/
def swapLoop (w : Width) (o : Order) (a src res st : XReg) (retry : Kraken.Label) : Code :=
  [.label retry, ldxW w (acq o) res a, stxW w (rel o) st src a, cbnzW st retry]

/-- The LSE `atomic_exchange`: `swp{sfx}{b,h} src, res, [a]`. -/
def swpProg (w : Width) (o : Order) (a src res : XReg) : Code :=
  [lseW w .SWP (lseOrder (acq o) (rel o)) src res a]

/-- `tmp := res op src`, at width `w` (nand: `and`, then `mvn`). -/
def opIns (w : Width) (op : RmwOp) (tmp res src : XReg) : Code :=
  match op with
  | .add => [ins (.ADD_s (reg w.reg tmp) (reg w.reg res) (sh src))]
  | .sub => [ins (.SUB_s (reg w.reg tmp) (reg w.reg res) (sh src))]
  | .and => [ins (.AND_s (reg w.reg tmp) (reg w.reg res) (sh src))]
  | .or => [ins (.ORR_s (reg w.reg tmp) (reg w.reg res) (sh src))]
  | .xor => [ins (.EOR_s (reg w.reg tmp) (reg w.reg res) (sh src))]
  | .nand => [ins (.AND_s (reg w.reg tmp) (reg w.reg res) (sh src)), mvnR w.reg tmp tmp]

/-- The exclusive `atomic_fetch_op` loop: `res` gets the old value, `tmp` the new one. -/
def rmwLoop (w : Width) (op : RmwOp) (o : Order) (a src res tmp st : XReg)
    (retry : Kraken.Label) : Code :=
  [.label retry, ldxW w (acq o) res a] ++ opIns w op tmp res src ++
    [stxW w (rel o) st tmp a, cbnzW st retry]

/-- The read-modify-writes with an LSE form (all but nand). -/
inductive LseOp where
  | add | sub | and | or | xor
  deriving DecidableEq, Repr, Inhabited

/-- The LSE form of an operation, if it has one. -/
def LseOp.of? : RmwOp → Option LseOp
  | .add => some .add | .sub => some .sub | .and => some .and | .or => some .or
  | .xor => some .xor | .nand => none

/-- The form prepares its operand in `tmp` first (`neg` for sub, `mvn` for and). -/
def LseOp.prep : LseOp → Bool
  | .sub | .and => true
  | _ => false

/-- The LSE `atomic_fetch_op`: `ldadd`, `ldset` or `ldeor` of `src`; `neg tmp, src` then
`ldadd`, or `mvn tmp, src` then `ldclr`, of `tmp`. `res` gets the old value. -/
def lseRmw (w : Width) (op : LseOp) (o : Order) (a src res tmp : XReg) : Code :=
  let sfx := lseOrder (acq o) (rel o)
  match op with
  | .add => [lseW w .ADD sfx src res a]
  | .sub => [negR w.reg tmp src, lseW w .ADD sfx tmp res a]
  | .and => [mvnR w.reg tmp src, lseW w .CLR sfx tmp res a]
  | .or => [lseW w .SET sfx src res a]
  | .xor => [lseW w .EOR sfx src res a]

/-- The exclusive `atomic_compare_exchange` (see the module documentation), with the halves of
the success order `s`. A failed store-exclusive retries (strong) or exits through `fail`
(weak). -/
def casLoop (w : Width) (weak : Bool) (s : Order) (a e des exp obs st res : XReg)
    (retry fail done : Kraken.Label) : Code :=
  [ldrW w exp e, .label retry, ldxW w (acq s) obs a, cmpW w obs exp, bcond .NE fail,
    stxW w (rel s) st des a, cbnzW st (if weak then fail else retry), movImm res 1, bAlways done,
    .label fail, strW w obs e, movImm res 0, .label done]

/-- The LSE `atomic_compare_exchange` (strong and weak; see the module documentation). -/
def casLse (w : Width) (s : Order) (a e des exp obs res : XReg) (done : Kraken.Label) : Code :=
  [ldrW w exp e, movR w.reg obs exp, casW w (lseOrder (acq s) (rel s)) obs des a,
    cmpW w obs exp, csetEq res, bcond .EQ done, strW w obs e, .label done]

/-- `atomic_thread_fence`: nothing for relaxed, `dmb ishld` for consume and acquire, `dmb ish`
otherwise. -/
def fenceProg (o : Order) : Code :=
  match o with
  | .relaxed => []
  | .consume | .acquire => [ins (.DMB .ISHLD)]
  | .release | .acqRel | .seqCst => [ins (.DMB .ISH)]

/-! ## Instructions on pairs -/

/-- `ld{a}xp lo, hi, [a]` (a zero `lo` discards the low half). -/
def ldxp (acq : Bool) (lo : RegOrZr .W64) (hi : XReg) (a : XReg) : Directive :=
  if acq then ins (.LDAXP lo (reg .W64 hi) (baseOf a)) else ins (.LDXP lo (reg .W64 hi) (baseOf a))

/-- `st{l}xp ws, p.lo, p.hi, [a]`. -/
def stxp (rel : Bool) (st : XReg) (p : Pair) (a : XReg) : Directive :=
  if rel then ins (.STLXP (reg .W32 st) (reg .W64 p.lo) (reg .W64 p.hi) (baseOf a))
  else ins (.STXP (reg .W32 st) (reg .W64 p.lo) (reg .W64 p.hi) (baseOf a))

/-- `casp{sfx} c, n, [a]`. -/
def caspIns (o : AtomicOrder) (c n : Pair) (a : XReg) : Directive :=
  ins (.CASP o (reg .W64 c.lo) (reg .W64 c.hi) (reg .W64 n.lo) (reg .W64 n.hi) (baseOf a))

/-- `ldp p.lo, p.hi, [a]`. -/
def ldpP (p : Pair) (a : XReg) : Directive := ins (.LDP (reg .W64 p.lo) (reg .W64 p.hi) (at0 a))

/-- `stp p.lo, p.hi, [a]`. -/
def stpP (p : Pair) (a : XReg) : Directive := ins (.STP (reg .W64 p.lo) (reg .W64 p.hi) (at0 a))

/-- `mov d, s` on both halves. -/
def movP (d s : Pair) : Code := [movR .W64 d.lo s.lo, movR .W64 d.hi s.hi]

/-- `cmp x.lo, y.lo; ccmp x.hi, y.hi, #0, eq`: Z exactly when the pairs are equal. -/
def cmpP (x y : Pair) : Code :=
  [ins (.SUBS_s (zr .W64) (reg .W64 x.lo) (sh y.lo)),
    ins (.CCMP_reg (reg .W64 x.hi) (reg .W64 y.hi) 0 .EQ)]

/-- `tmp := res op src` on 128-bit values (`adds`/`adc`, `subs`/`sbc`, two `and`/`orr`/`eor`;
nand: two `and`, then two `mvn`). -/
def op16 (op : RmwOp) (tmp res src : Pair) : Code :=
  let two (f : RegOrZr .W64 → RegOrZr .W64 → ShiftRegExpr .W64 → Operation .W64) : Code :=
    [ins (f (reg .W64 tmp.lo) (reg .W64 res.lo) (sh src.lo)),
      ins (f (reg .W64 tmp.hi) (reg .W64 res.hi) (sh src.hi))]
  match op with
  | .add => [ins (.ADDS_s (reg .W64 tmp.lo) (reg .W64 res.lo) (sh src.lo)),
      ins (.ADC (reg .W64 tmp.hi) (reg .W64 res.hi) (reg .W64 src.hi))]
  | .sub => [ins (.SUBS_s (reg .W64 tmp.lo) (reg .W64 res.lo) (sh src.lo)),
      ins (.SBC (reg .W64 tmp.hi) (reg .W64 res.hi) (reg .W64 src.hi))]
  | .and => two .AND_s
  | .or => two .ORR_s
  | .xor => two .EOR_s
  | .nand => two .AND_s ++ [mvnR .W64 tmp.lo tmp.lo, mvnR .W64 tmp.hi tmp.hi]

/-! ## The 16-byte programs -/

/-- The exclusive 16-byte `atomic_load`: `ld{a}xp`, then `stxp` of the same pair (a pair load
alone can be torn), retried until the store succeeds. -/
def load16Loop (o : Order) (a : XReg) (dst : Pair) (st : XReg) (retry : Kraken.Label) : Code :=
  [.label retry, ldxp (acq o) (reg .W64 dst.lo) dst.hi a, stxp false st dst a, cbnzW st retry]

/-- The LSE 16-byte `atomic_load`: `casp{a} dst, dst, [a]`, whatever `dst` holds. -/
def load16Casp (o : Order) (a : XReg) (dst : Pair) : Code :=
  [caspIns (lseOrder (acq o) false) dst dst a]

/-- The exclusive 16-byte `atomic_store`: `ld{a}xp xzr, t, [a]; st{l}xp st, src, [a]`, retried
(atomicsabi64's row, with `t` a scratch register). -/
def store16Loop (o : Order) (a : XReg) (src : Pair) (t st : XReg) (retry : Kraken.Label) : Code :=
  [.label retry, ldxp (acq o) (zr .W64) t a, stxp (rel o) st src a, cbnzW st retry]

/-- The exclusive 16-byte `atomic_exchange`: `res` gets the old value. -/
def swap16Loop (o : Order) (a : XReg) (src res : Pair) (st : XReg) (retry : Kraken.Label) :
    Code :=
  [.label retry, ldxp (acq o) (reg .W64 res.lo) res.hi a, stxp (rel o) st src a, cbnzW st retry]

/-- The LSE 16-byte `atomic_exchange` (and `atomic_store`, discarding `res`): an `ldp` guess,
then `casp` until the guess was current. `res` gets the old value. -/
def swap16Casp (o : Order) (a : XReg) (src res cpy : Pair) (retry : Kraken.Label) : Code :=
  [ldpP res a, .label retry] ++ movP cpy res ++
    [caspIns (lseOrder (acq o) (rel o)) res src a] ++ cmpP res cpy ++ [bcond .NE retry]

/-- The exclusive 16-byte `atomic_fetch_op`: `res` gets the old value, `tmp` the new one. -/
def rmw16Loop (op : RmwOp) (o : Order) (a : XReg) (src res tmp : Pair) (st : XReg)
    (retry : Kraken.Label) : Code :=
  [.label retry, ldxp (acq o) (reg .W64 res.lo) res.hi a] ++ op16 op tmp res src ++
    [stxp (rel o) st tmp a, cbnzW st retry]

/-- The LSE 16-byte `atomic_fetch_op`: an `ldp` guess, then `tmp := res op src` and `casp` until
the guess was current. `res` gets the old value. -/
def rmw16Casp (op : RmwOp) (o : Order) (a : XReg) (src res tmp cpy : Pair)
    (retry : Kraken.Label) : Code :=
  [ldpP res a, .label retry] ++ movP cpy res ++ op16 op tmp res src ++
    [caspIns (lseOrder (acq o) (rel o)) res tmp a] ++ cmpP res cpy ++ [bcond .NE retry]

/-- The exclusive 16-byte `atomic_compare_exchange` (strong and weak; see the module
documentation), with the halves of the success order `s`. It stores the observed pair back on a
mismatch, so it retries whenever the store-exclusive fails. -/
def cas16Loop (s : Order) (a e : XReg) (des exp obs new : Pair) (st res : XReg)
    (retry done : Kraken.Label) : Code :=
  [ldpP exp e, .label retry, ldxp (acq s) (reg .W64 obs.lo) obs.hi a] ++ cmpP obs exp ++
    [ins (.CSEL (reg .W64 new.lo) (reg .W64 des.lo) (reg .W64 obs.lo) .EQ),
     ins (.CSEL (reg .W64 new.hi) (reg .W64 des.hi) (reg .W64 obs.hi) .EQ),
     stxp (rel s) st new a, cbnzW st retry, csetEq res, bcond .EQ done, stpP obs e, .label done]

/-- The LSE 16-byte `atomic_compare_exchange`: one `casp{sfx}` on a copy `obs` of the expected
pair, reported as `cas16Loop` does. -/
def cas16Casp (s : Order) (a e : XReg) (des exp obs : Pair) (res : XReg) (done : Kraken.Label) :
    Code :=
  [ldpP exp e] ++ movP obs exp ++ [caspIns (lseOrder (acq s) (rel s)) obs des a] ++
    cmpP obs exp ++ [csetEq res, bcond .EQ done, stpP obs e, .label done]

/-! ## Requests -/

/-- **A request for an inline atomic block**: the operation, its orders, and every register and
label any path's code for it uses. `a` is the object's base, `e` the expected slot's (a
compare-exchange's); `src` and `des` are inputs; `res` gets the old value (the flag, for a
compare-exchange); `tmp`, `st` (a store-exclusive's status), `exp`, `obs`, `new` and `cpy` are
scratch. Which of them a path uses is `roles`. -/
inductive InlineSpec where
  | load (w : Width) (o : Order) (a dst : XReg)
  | store (w : Width) (o : Order) (a src : XReg)
  | exchange (w : Width) (o : Order) (a src res st : XReg) (retry : Kraken.Label)
  | fetchOp (w : Width) (op : RmwOp) (o : Order) (a src res tmp st : XReg)
      (retry : Kraken.Label)
  | compareExchange (w : Width) (weak : Bool) (success failure : Order)
      (a e des exp obs st res : XReg) (retry fail done : Kraken.Label)
  | fence (o : Order)
  | load16 (o : Order) (a : XReg) (dst : Pair) (st : XReg) (retry : Kraken.Label)
  | store16 (o : Order) (a : XReg) (src obs cpy : Pair) (st : XReg) (retry : Kraken.Label)
  | exchange16 (o : Order) (a : XReg) (src res cpy : Pair) (st : XReg) (retry : Kraken.Label)
  | fetchOp16 (op : RmwOp) (o : Order) (a : XReg) (src res tmp cpy : Pair) (st : XReg)
      (retry : Kraken.Label)
  | compareExchange16 (weak : Bool) (success failure : Order) (a e : XReg)
      (des exp obs new : Pair) (st res : XReg) (retry done : Kraken.Label)
  deriving DecidableEq, Repr

namespace InlineSpec

/-- The operation's name, for messages. -/
def name : InlineSpec → String
  | .load .. => "atomic_load" | .store .. => "atomic_store" | .exchange .. => "atomic_exchange"
  | .fetchOp _ op .. => s!"atomic_fetch_{op.name}"
  | .compareExchange _ weak .. | .compareExchange16 weak .. =>
    if weak then "atomic_compare_exchange_weak" else "atomic_compare_exchange_strong"
  | .fence .. => "atomic_thread_fence"
  | .load16 .. => "atomic_load (16 bytes)" | .store16 .. => "atomic_store (16 bytes)"
  | .exchange16 .. => "atomic_exchange (16 bytes)"
  | .fetchOp16 op .. => s!"atomic_fetch_{op.name} (16 bytes)"

/-- **The code** on path `p`. -/
def prog (p : Path) : InlineSpec → Code
  | .load w o a dst => loadProg p w o a dst
  | .store w o a src => storeProg w o a src
  | .exchange w o a src res st retry =>
    if p.lse then swpProg w o a src res else swapLoop w o a src res st retry
  | .fetchOp w op o a src res tmp st retry =>
    match p.lse, LseOp.of? op with
    | true, some l => lseRmw w l o a src res tmp
    | _, _ => rmwLoop w op o a src res tmp st retry
  | .compareExchange w weak s _ a e des exp obs st res retry fail done =>
    if p.lse then casLse w s a e des exp obs res done
    else casLoop w weak s a e des exp obs st res retry fail done
  | .fence o => fenceProg o
  | .load16 o a dst st retry => if p.lse then load16Casp o a dst else load16Loop o a dst st retry
  | .store16 o a src obs cpy st retry =>
    if p.lse then swap16Casp o a src obs cpy retry else store16Loop o a src obs.hi st retry
  | .exchange16 o a src res cpy st retry =>
    if p.lse then swap16Casp o a src res cpy retry else swap16Loop o a src res st retry
  | .fetchOp16 op o a src res tmp cpy st retry =>
    if p.lse then rmw16Casp op o a src res tmp cpy retry else rmw16Loop op o a src res tmp st retry
  | .compareExchange16 _ s _ a e des exp obs new st res retry done =>
    if p.lse then cas16Casp s a e des exp obs res done
    else cas16Loop s a e des exp obs new st res retry done

/-- The path's code is an exclusive retry loop (or the narrow weak exclusive compare-exchange):
it uses the exclusive monitor. -/
def exclusive (p : Path) : InlineSpec → Bool
  | .load .. | .store .. | .fence .. => false
  | .exchange .. | .compareExchange .. | .load16 .. | .store16 .. | .exchange16 .. | .fetchOp16 ..
  | .compareExchange16 .. => !p.lse
  | .fetchOp _ op .. => !(p.lse && (LseOp.of? op).isSome)

/-- The registers the code reads but never writes, on every path: the bases and the inputs. -/
def inputs : InlineSpec → List XReg
  | .load _ _ a _ | .load16 _ a .. => [a]
  | .store _ _ a src | .exchange _ _ a src .. | .fetchOp _ _ _ a src .. => [a, src]
  | .compareExchange _ _ _ _ a e des .. => [a, e, des]
  | .fence _ => []
  | .store16 _ a src .. | .exchange16 _ a src .. | .fetchOp16 _ _ a src .. => a :: src.regs
  | .compareExchange16 _ _ _ a e des .. => [a, e] ++ des.regs

/-- The registers the path's code writes: the result and the scratch registers. -/
def outputs (p : Path) : InlineSpec → List XReg
  | .load _ _ _ dst => [dst]
  | .store .. | .fence _ => []
  | .exchange _ _ _ _ res st _ => if p.lse then [res] else [res, st]
  | .fetchOp _ op _ _ _ res tmp st _ =>
    match p.lse, LseOp.of? op with
    | true, some l => if l.prep then [res, tmp] else [res]
    | _, _ => [res, tmp, st]
  | .compareExchange _ _ _ _ _ _ _ exp obs st res .. =>
    if p.lse then [exp, obs, res] else [exp, obs, st, res]
  | .load16 _ _ dst st _ => if p.lse then dst.regs else dst.regs ++ [st]
  | .store16 _ _ _ obs cpy st _ => if p.lse then obs.regs ++ cpy.regs else [obs.hi, st]
  | .exchange16 _ _ _ res cpy st _ => if p.lse then res.regs ++ cpy.regs else res.regs ++ [st]
  | .fetchOp16 _ _ _ _ res tmp cpy st _ =>
    if p.lse then res.regs ++ tmp.regs ++ cpy.regs else res.regs ++ tmp.regs ++ [st]
  | .compareExchange16 _ _ _ _ _ _ exp obs new st res .. =>
    if p.lse then exp.regs ++ obs.regs ++ [res] else exp.regs ++ obs.regs ++ new.regs ++ [st, res]

/-- **The role registers**: every register the path's code names, which must be pairwise
distinct (`atomicRegs`). For the `casp` load, `dst` is both its compare and its replacement
pair, and is listed once. -/
def roles (p : Path) (s : InlineSpec) : List XReg := s.inputs ++ s.outputs p

/-- The path's code sets the condition flags (a compare, `adds` or `subs`). -/
def setsFlags (p : Path) : InlineSpec → Bool
  | .load .. | .store .. | .exchange .. | .fence _ | .load16 .. => false
  | .fetchOp .. => false
  | .compareExchange .. | .compareExchange16 .. => true
  | .store16 .. | .exchange16 .. => p.lse
  | .fetchOp16 op .. => p.lse || op == .add || op == .sub

/-- **The clobbers**: the registers the code writes, the flags if it sets them, and the exclusive
monitor if it uses it. Memory is the contracts' (the object, and a compare-exchange's expected
slot). -/
def clobbers (p : Path) (s : InlineSpec) : Clobbers :=
  { xregs := s.outputs p, nzcv := s.setsFlags p, excl := s.exclusive p }

/-- The labels the path's code defines. -/
def labels (p : Path) : InlineSpec → List Kraken.Label
  | .load .. | .store .. | .fence _ => []
  | .exchange _ _ _ _ _ _ retry => if p.lse then [] else [retry]
  | .fetchOp _ op _ _ _ _ _ _ retry =>
    match p.lse, LseOp.of? op with
    | true, some _ => []
    | _, _ => [retry]
  | .compareExchange _ _ _ _ _ _ _ _ _ _ _ retry fail done =>
    if p.lse then [done] else [retry, fail, done]
  | .load16 _ _ _ _ retry => if p.lse then [] else [retry]
  | .store16 _ _ _ _ _ _ retry | .exchange16 _ _ _ _ _ _ retry
  | .fetchOp16 _ _ _ _ _ _ _ _ retry => [retry]
  | .compareExchange16 _ _ _ _ _ _ _ _ _ _ _ retry done => if p.lse then [done] else [retry, done]

/-- The pairs the path's code passes to `casp`, which must each be an even register and the
next one: none off the `lse` path. -/
def caspPairs (p : Path) : InlineSpec → List Pair
  | .load16 _ _ dst .. => if p.lse then [dst] else []
  | .store16 _ _ src obs .. => if p.lse then [obs, src] else []
  | .exchange16 _ _ src res .. => if p.lse then [res, src] else []
  | .fetchOp16 _ _ _ _ res tmp .. => if p.lse then [res, tmp] else []
  | .compareExchange16 _ _ _ _ _ des _ obs .. => if p.lse then [obs, des] else []
  | _ => []

/-- The memory orders are ones C11 allows for the operation (`Order.loadOk`, `storeOk`,
`casOk`). -/
def ordersOk : InlineSpec → Bool
  | .load _ o .. | .load16 o .. => o.loadOk
  | .store _ o .. | .store16 o .. => o.storeOk
  | .compareExchange _ _ s f .. | .compareExchange16 _ s f .. => Order.casOk s f
  | .exchange .. | .fetchOp .. | .fence _ | .exchange16 .. | .fetchOp16 .. => true

/-- The labels the code defines are distinct plain `.L` local labels (`Names.isLocalLabel`,
`Names.isPlain`), as the program checker requires of a block's labels. That they are fresh in
the enclosing program is the caller's, as for every block. -/
def labelsOk (p : Path) (s : InlineSpec) : Prop :=
  (s.labels p).Nodup ∧ (s.labels p).all (fun l => Names.isLocalLabel l && Names.isPlain l) = true

instance (p : Path) (s : InlineSpec) : Decidable (s.labelsOk p) := by
  unfold labelsOk; infer_instance

/-- **`atomicRegs`** (P2-2): the role registers are pairwise distinct. -/
def atomicRegs (p : Path) (s : InlineSpec) : Prop := (s.roles p).Nodup

instance (p : Path) (s : InlineSpec) : Decidable (s.atomicRegs p) := by
  unfold atomicRegs; infer_instance

/-- **The conditions `inlineBlock` checks**: the orders, the role registers pairwise distinct
(`atomicRegs`), the labels distinct plain `.L` labels, and the `casp` pairs even. -/
def Valid (p : Path) (s : InlineSpec) : Prop :=
  s.ordersOk = true ∧ s.atomicRegs p ∧ s.labelsOk p ∧ (s.caspPairs p).all Pair.even = true

instance (p : Path) (s : InlineSpec) : Decidable (s.Valid p) := by
  unfold Valid; infer_instance

/-- Registers as `as` writes their X form, for messages: `x20, x2, x0`. -/
def regNames (rs : List XReg) : String := ", ".intercalate (rs.map fun r => s!"x{Encode.xregNum r}")

/-- Why `inlineBlock` refuses `s` on `p` (the first reason), or `none`. -/
def reason? (p : Path) (s : InlineSpec) : Option String :=
  if s.ordersOk = false then
    some s!"{s.name}: memory orders C11 does not allow for this operation"
  else if ¬s.atomicRegs p then
    some (s!"{s.name} ({p.name}): the role registers {regNames (s.roles p)} " ++
      "are not pairwise distinct")
  else if ¬s.labelsOk p then
    some (s!"{s.name} ({p.name}): the labels {", ".intercalate (s.labels p)} " ++
      "are not distinct plain .L local labels")
  else if (s.caspPairs p).all Pair.even = false then
    some s!"{s.name} ({p.name}): a casp pair is not an even-numbered register and the next one"
  else none

theorem reason?_eq_none_iff (p : Path) (s : InlineSpec) : s.reason? p = none ↔ s.Valid p := by
  unfold reason? Valid
  by_cases h1 : s.ordersOk = true <;> by_cases h2 : s.atomicRegs p <;>
    by_cases h3 : s.labelsOk p <;> by_cases h4 : (s.caspPairs p).all Pair.even = true <;>
    simp_all

end InlineSpec

/-! ## Resolver freedom and label closure

Every block reads no relocation (`resolverFreeB`, so it runs alike under every resolver), and
every label it branches to is one it defines (`machine.Closed`), whatever its registers and
labels: the facts `Verified.toLinked` and `Verified.toProgressing` take. -/

section Closure

variable {w : Width} {d a e s x y st : XReg} {acq rel : Bool} {op : AtomicOp} {o : AtomicOrder}

@[simp] theorem symFree_ldrW : Directive.symFree (ldrW w d a) = true := by cases w <;> rfl
@[simp] theorem symFree_strW : Directive.symFree (strW w d a) = true := by cases w <;> rfl
@[simp] theorem symFree_ldarW : Directive.symFree (ldarW w d a) = true := by cases w <;> rfl
@[simp] theorem symFree_ldaprW : Directive.symFree (ldaprW w d a) = true := by cases w <;> rfl
@[simp] theorem symFree_stlrW : Directive.symFree (stlrW w d a) = true := by cases w <;> rfl
@[simp] theorem symFree_ldxW : Directive.symFree (ldxW w acq d a) = true := by
  cases w <;> cases acq <;> rfl
@[simp] theorem symFree_stxW : Directive.symFree (stxW w rel st d a) = true := by
  cases w <;> cases rel <;> rfl
@[simp] theorem symFree_lseW : Directive.symFree (lseW w op o s d a) = true := by cases w <;> rfl
@[simp] theorem symFree_casW : Directive.symFree (casW w o x y a) = true := by cases w <;> rfl
@[simp] theorem symFree_cmpW : Directive.symFree (cmpW w x y) = true := by cases w <;> rfl

@[simp] theorem usedLabels_ldrW : Directive.usedLabels (ldrW w d a) = [] := by cases w <;> rfl
@[simp] theorem usedLabels_strW : Directive.usedLabels (strW w d a) = [] := by cases w <;> rfl
@[simp] theorem usedLabels_ldarW : Directive.usedLabels (ldarW w d a) = [] := by cases w <;> rfl
@[simp] theorem usedLabels_ldaprW : Directive.usedLabels (ldaprW w d a) = [] := by cases w <;> rfl
@[simp] theorem usedLabels_stlrW : Directive.usedLabels (stlrW w d a) = [] := by cases w <;> rfl
@[simp] theorem usedLabels_ldxW : Directive.usedLabels (ldxW w acq d a) = [] := by
  cases w <;> cases acq <;> rfl
@[simp] theorem usedLabels_stxW : Directive.usedLabels (stxW w rel st d a) = [] := by
  cases w <;> cases rel <;> rfl
@[simp] theorem usedLabels_lseW : Directive.usedLabels (lseW w op o s d a) = [] := by
  cases w <;> rfl
@[simp] theorem usedLabels_casW : Directive.usedLabels (casW w o x y a) = [] := by cases w <;> rfl
@[simp] theorem usedLabels_cmpW : Directive.usedLabels (cmpW w x y) = [] := by cases w <;> rfl

@[simp] theorem symFree_ldxp {lo : RegOrZr .W64} : Directive.symFree (ldxp acq lo d a) = true := by
  cases acq <;> rfl
@[simp] theorem symFree_stxp {q : Pair} : Directive.symFree (stxp rel st q a) = true := by
  cases rel <;> rfl
@[simp] theorem usedLabels_ldxp {lo : RegOrZr .W64} :
    Directive.usedLabels (ldxp acq lo d a) = [] := by
  cases acq <;> rfl
@[simp] theorem usedLabels_stxp {q : Pair} : Directive.usedLabels (stxp rel st q a) = [] := by
  cases rel <;> rfl

theorem symFree_opIns (op : RmwOp) : (opIns w op x y s).all Directive.symFree = true := by
  cases op <;> rfl
theorem usedLabels_opIns (op : RmwOp) : (opIns w op x y s).flatMap Directive.usedLabels = [] := by
  cases op <;> rfl
theorem symFree_op16 (op : RmwOp) (t r q : Pair) :
    (op16 op t r q).all Directive.symFree = true := by
  cases op <;> rfl
theorem usedLabels_op16 (op : RmwOp) (t r q : Pair) :
    (op16 op t r q).flatMap Directive.usedLabels = [] := by
  cases op <;> rfl
theorem symFree_lseRmw (l : LseOp) (o : Order) :
    (lseRmw w l o a s d x).all Directive.symFree = true := by
  cases l <;> simp only [lseRmw, List.all_cons, List.all_nil, symFree_lseW, Bool.and_true] <;> rfl
theorem usedLabels_lseRmw (l : LseOp) (o : Order) :
    (lseRmw w l o a s d x).flatMap Directive.usedLabels = [] := by
  cases l <;> simp only [lseRmw, List.flatMap_cons, List.flatMap_nil, usedLabels_lseW,
    List.append_nil] <;> rfl
theorem usedLabels_fenceProg (o : Order) : (fenceProg o).flatMap Directive.usedLabels = [] := by
  cases o <;> rfl
theorem symFree_fenceProg (o : Order) : (fenceProg o).all Directive.symFree = true := by
  cases o <;> rfl

@[simp] theorem symFree_label (l : Kraken.Label) : Directive.symFree (.label l) = true := rfl
@[simp] theorem symFree_movR {rw : RegWidth} : Directive.symFree (movR rw x y) = true := rfl
@[simp] theorem symFree_mvnR {rw : RegWidth} : Directive.symFree (mvnR rw x y) = true := rfl
@[simp] theorem symFree_movImm (k : Nat) : Directive.symFree (movImm x k) = true := rfl
@[simp] theorem symFree_csetEq : Directive.symFree (csetEq x) = true := rfl
@[simp] theorem symFree_cbnzW (l : Kraken.Label) : Directive.symFree (cbnzW x l) = true := rfl
@[simp] theorem symFree_bcond (c : CondCode) (l : Kraken.Label) :
    Directive.symFree (bcond c l) = true := rfl
@[simp] theorem symFree_bAlways (l : Kraken.Label) : Directive.symFree (bAlways l) = true := rfl
@[simp] theorem symFree_caspIns {c n : Pair} : Directive.symFree (caspIns o c n a) = true := rfl
@[simp] theorem symFree_ldpP {q : Pair} : Directive.symFree (ldpP q a) = true := rfl
@[simp] theorem symFree_stpP {q : Pair} : Directive.symFree (stpP q a) = true := rfl
@[simp] theorem symFree_csel {rd rs rt : XReg} :
    Directive.symFree (Emit.ins (.CSEL (reg .W64 rd) (reg .W64 rs) (reg .W64 rt) .EQ)) = true := rfl
theorem symFree_cmpP (q r : Pair) : (cmpP q r).all Directive.symFree = true := rfl
theorem symFree_movP (q r : Pair) : (movP q r).all Directive.symFree = true := rfl

end Closure

namespace InlineSpec

/-- **Every block is resolver-free**: no operand has a relocation modifier. -/
theorem resolverFreeB_prog (p : Path) (s : InlineSpec) : resolverFreeB (s.prog p) = true := by
  unfold resolverFreeB
  cases s <;> simp only [prog] <;> (repeat' split) <;>
    simp only [loadProg, storeProg, swpProg, swapLoop, rmwLoop, casLoop, casLse, load16Loop,
      load16Casp, store16Loop, swap16Loop, swap16Casp, rmw16Loop, rmw16Casp, cas16Loop, cas16Casp,
      List.all_cons, List.all_nil, List.all_append, symFree_ldrW, symFree_strW, symFree_ldarW,
      symFree_ldaprW, symFree_stlrW, symFree_ldxW, symFree_stxW, symFree_lseW, symFree_casW,
      symFree_cmpW, symFree_ldxp, symFree_stxp, symFree_opIns, symFree_op16, symFree_lseRmw,
      symFree_fenceProg, symFree_label, symFree_movR, symFree_movImm, symFree_csetEq,
      symFree_cbnzW, symFree_bcond, symFree_bAlways, symFree_caspIns, symFree_ldpP, symFree_stpP,
      symFree_csel, symFree_cmpP, symFree_movP, Bool.and_true, ite_self,
      apply_ite Directive.symFree]

end InlineSpec

/-- **An inline atomic block**: a request and a path it is valid on (`InlineSpec.Valid`). -/
structure InlineBlock where
  path : Path
  spec : InlineSpec
  valid : spec.Valid path

namespace InlineBlock

variable (b : InlineBlock)

/-- The code. -/
def prog : Code := b.spec.prog b.path

/-- The clobbers. -/
def clobbers : Clobbers := b.spec.clobbers b.path

/-- The role registers, pairwise distinct (`roles_nodup`). -/
def roles : List XReg := b.spec.roles b.path

/-- The code as program items. -/
def items : List Item := Emit.items b.prog

/-- The block as a fragment: its code and clobbers. A contract for the request on the path
(`Atomic/Spec.lean`, `Atomic/Loop.lean`) has this fragment. -/
def toFragment : VerifiedAsm.Fragment machine.A machine.Clob :=
  { prog := b.prog, clobbers := b.clobbers }

theorem ordersOk : b.spec.ordersOk = true := b.valid.1

theorem roles_nodup : b.roles.Nodup := b.valid.2.1

theorem labelsOk : b.spec.labelsOk b.path := b.valid.2.2.1

theorem caspPairs_even : ∀ q ∈ b.spec.caspPairs b.path, q.even = true :=
  List.all_eq_true.mp b.valid.2.2.2

end InlineBlock

/-- **The checked constructor**: the block for request `s` on path `p`, or the first reason it
is refused (`InlineSpec.reason?`): orders C11 does not allow; role registers that are not
pairwise distinct (`atomicRegs`); labels that are not distinct plain `.L` labels; a `casp` pair
that is not an even register and the next one. `inlineBlock_isOk_iff` characterises
acceptance. -/
def inlineBlock (p : Path) (s : InlineSpec) : Except String InlineBlock :=
  if h : s.Valid p then .ok { path := p, spec := s, valid := h }
  else .error ((s.reason? p).getD s!"{s.name}: refused")

/-! ## The refusals' characterisation -/

/-- What `inlineBlock` returns is its request on its path. -/
theorem inlineBlock_eq_ok_iff {p : Path} {s : InlineSpec} {b : InlineBlock} :
    inlineBlock p s = .ok b ↔ b.path = p ∧ b.spec = s := by
  constructor
  · intro h
    unfold inlineBlock at h
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · rintro ⟨rfl, rfl⟩
    simp [inlineBlock, b.valid]

/-- **The characterisation**: `inlineBlock` accepts exactly the valid requests. -/
theorem inlineBlock_isOk_iff (p : Path) (s : InlineSpec) :
    (∃ b, inlineBlock p s = .ok b) ↔ s.Valid p := by
  constructor
  · rintro ⟨b, h⟩
    obtain ⟨rfl, rfl⟩ := inlineBlock_eq_ok_iff.mp h
    exact b.valid
  · intro h
    exact ⟨{ path := p, spec := s, valid := h }, inlineBlock_eq_ok_iff.mpr ⟨rfl, rfl⟩⟩

/-- A refused request's message is the first reason `InlineSpec.reason?` gives. -/
theorem inlineBlock_error {p : Path} {s : InlineSpec} {e : String} (h : s.reason? p = some e) :
    inlineBlock p s = .error e := by
  have hn : ¬s.Valid p := fun hv => by
    rw [(InlineSpec.reason?_eq_none_iff p s).mpr hv] at h; cases h
  simp [inlineBlock, hn, h]

theorem inlineBlock_refused {p : Path} {s : InlineSpec} (h : ¬s.Valid p) (b : InlineBlock) :
    inlineBlock p s ≠ .ok b := fun hb => h ((inlineBlock_isOk_iff p s).mp ⟨b, hb⟩)

/-- Orders C11 does not allow are refused. -/
theorem inlineBlock_orders {p : Path} {s : InlineSpec} (h : s.ordersOk = false) (b : InlineBlock) :
    inlineBlock p s ≠ .ok b :=
  inlineBlock_refused (fun hv => by have := hv.1; rw [h] at this; exact Bool.noConfusion this) b

/-- **`atomicRegs`**: role registers that are not pairwise distinct are refused. -/
theorem inlineBlock_atomicRegs {p : Path} {s : InlineSpec} (h : ¬s.atomicRegs p)
    (b : InlineBlock) : inlineBlock p s ≠ .ok b :=
  inlineBlock_refused (fun hv => h hv.2.1) b

/-- Labels that are not distinct plain `.L` labels are refused. -/
theorem inlineBlock_labels {p : Path} {s : InlineSpec} (h : ¬s.labelsOk p)
    (b : InlineBlock) : inlineBlock p s ≠ .ok b :=
  inlineBlock_refused (fun hv => h hv.2.2.1) b

/-- A `casp` pair that is not an even register and the next one is refused. -/
theorem inlineBlock_casp {p : Path} {s : InlineSpec} {q : Pair} (hq : q ∈ s.caspPairs p)
    (h : q.even = false) (b : InlineBlock) : inlineBlock p s ≠ .ok b :=
  inlineBlock_refused (fun hv => by
    have := List.all_eq_true.mp hv.2.2.2 q hq
    rw [h] at this; exact Bool.noConfusion this) b

end AArch64Asm.Atomic
