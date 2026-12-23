#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""Check the CFI of AArch64 frame functions against their instructions.

For every selected function (by default `gen_f<N>`) of an AArch64 relocatable object, this
script interprets the disassembly (`objdump -drz`) abstractly, and checks the unwind row at
every instruction boundary against the abstract state. It is independent of the generator: it
knows only AArch64 instructions, spelled as `objdump` prints them (milestone 17, step 17.8 of
the plan; the alias table of step 17.0a, which is the same for binutils 2.41, 2.42, 2.45.1 and
2.46).

**Input.** `objdump -drz` of the object (`-z`: runs of zero words are not elided),
relocation-aware: each relocation line after an instruction belongs to it. A GOT load is
identified by its relocations (`adrp` with `R_AARCH64_ADR_GOT_PAGE`, then `ldr` with
`R_AARCH64_LD64_GOT_LO12_NC`), not by objdump's comment, and a `blr` of the loaded register
calls that symbol. Every `bl` is a call, whether or not it carries `R_AARCH64_CALL26` (GNU `as`
resolves a same-section `bl .Llocal` itself); its callee is the relocation's symbol, or for a
resolved `bl` the symbol at its target. Only a call to exactly `__stack_chk_fail` does not
return. The functions' extents come from the symbol table (`readelf -sW`); the disassembly must
cover each one exactly, one instruction word after another from its start to its end, so a
selected symbol with no size, outside the disassembled sections, or with a gap is an error. An
`:lo12:` `add`, load or store gives a global's address only from a register holding the `adrp`
page of the same symbol and addend; a GOT slot's value only a 64-bit `ldr` through the page of
the same slot (any other use of a GOT relocation gives an unknown value), and any other
relocated memory operand has an unknown address (the displacement in the unlinked object is not
the linked one). A global's address plus an offset stays off the stack only while the access
lies inside the global's object (by its size in the symbol table); a runtime index, an offset
past the end, or a global of unknown size gives an unknown address. Every word of a selected
function must be an instruction this script interprets, reachable or not. Addresses and offsets
wrap modulo 2^64, as on the machine.

**Aliases.** objdump's aliases are normalised to base forms before interpretation: `mov xD, sp`
/ `mov sp, xN` / `mov sp, sp` to `add ..., #0`; `add`/`sub` with `sp` and a register and no
extend to the `uxtx` form; `and sp, xN, #0xffff...` to its negative immediate; `mov xD, #imm`
to `movz` or `movn` (or `orr` from the zero register for a bitmask immediate); `mov xD, xN` to
`orr xD, xzr, xN`; `cmp`/`cmn`/`tst` to `subs`/`adds`/`ands` into the zero register; `neg` to
`sub` from the zero register. An instruction this script does not know, or a relocation it does
not model (on an `add` immediate, anything but `R_AARCH64_ADD_ABS_LO12_NC`), is an error, not a
skip. `b.al` and `b.nv` always branch, and a branch whose target cannot be decoded is an error.

**The abstract state.** Values are the entry `sp` `E` (the CFA) plus an offset in an interval
with a known residue (`E + x`, `lo <= x <= hi`, `x = r (mod m)`), so the realigned body `sp`
`B = alignDown(E - N, 2^k)` is `E + x` for `x` in `[-N - (2^k - 16), -N]`, a multiple of 16;
plain numbers likewise; the entry value of a register (`x19`-`x30`, `x30`'s being the return
address); a symbol's GOT page or GOT slot contents (a function address); and a global's address.
Memory holds 8-byte words at exact CFA offsets, and, for the stack arguments of a call in a
realigned frame (where `sp` is only an interval), at exact offsets from the current `sp`, with
the registers known to hold `sp` plus a constant (moved with `sp` by constant adjustments, and
forgotten when `sp` is set any other way). A store invalidates every word it may overlap
(every one, at an unknown address; none, through a global's address). Only words at or above
`sp`'s upper bound survive a step (a signal may write below `sp`), and across a call only those
above the callee's stack arguments too, outside the call's writable ranges, and below the CFA
(`frames_helper<n>` takes `n` 8-byte stack arguments and no ranges; `--callee
[FUNC:]SYM=BYTES[,OFF:LEN@LOC]...` declares a callee's stack-argument bytes and the ranges,
relative to `sp` at the call, it may write, such as an indirect result buffer or a by-reference
copy, each bound to the argument location LOC that points to it (`x0`-`x8`, or `s<k>` for the
stack-argument word at `sp+k`) and LEN the bytes the callee may write through it, in every
function or only in FUNC; any other callee forgets every word). A call clobbers
`x0`-`x18` and `x30`. `--result FUNC=BYTES`: FUNC returns indirectly, `x8` at entry pointing to
a buffer of BYTES outside its frame; a store through it at a constant offset inside the buffer
forgets only the words at or above the CFA (it may be in the caller's frame), and any other use
of `x8`'s value is an unknown address. `brk` and `udf` fall through (the harness's handlers
resume after them), except `brk #0x3e8` (GCC's `__builtin_trap`, the dynamic area's checks),
after which no harness using this script resumes. Both successors of every conditional branch
are followed, joining the states at merges: by the hull of the intervals, except at the target
of a backward branch, where a bound that moves goes to infinity (so the dataflow converges);
on the edges of a `cbz`/`cbnz` the tested register is refined (zero, or not zero), and an edge
it rules out is not followed.

**Signed return addresses and dynamic areas** (milestone 21, step 21.15). `paciasp` makes `x30`
the value `signed(v, m)`, `v` signed with `sp`'s value `m` as the modifier; `autiasp` gives `v`
back exactly when `m` is an exact value and `sp` is that value now, else an unknown value (a
failed authentication), and so does `retaa` for the address it returns to (leaving `x30`
signed). A PAuth hint objdump does not name is an error, not a `hint`. The prologue's probe loop
(`sub sp, sp, #1, lsl #12; ldr xzr, [sp]; sub x16, x16, #1; cbnz x16`) is run once from a
summary, for a count known exactly or within finite bounds of at least 1; a dynamic
allocation's descent (`Frame.dynAlloc`: the distance from `sp` to the target in `x16`, its pages
by that loop and the rest by one `sub`) ends with `sp` exactly the target, which must be known
relative to the CFA (its size a constant, or a register set by `movz`/`movk`).

**Checks**, at every reachable instruction:
* a selected name is on function symbols only, and (`--expect N`, or `--names FILE`) the
  functions are exactly the generated ones;
* exactly one FDE overlaps the function, and no two FDEs overlap, and both readelf views give
  it the same range (and the two views list the same FDEs); only `.eh_frame` counts (not
  `.debug_frame`), and an FDE belongs to the section its `pc_begin` relocation names
  (`.rela.eh_frame`), so an FDE of another section at the same offset does not cover it;
* the row exists (an FDE covers the instruction), its CFA rule is `sp + n` or `x29 + n` and
  computes `E` exactly;
* each of `x19`-`x29` and the return-address column 30 (the CIE's) has the CIE default (no rule,
  or a rule removed by `DW_CFA_restore`) exactly where the register holds its entry value, or
  `c-n` exactly where the word at `E - n` holds it; every explicit `DW_CFA_undefined` in the raw
  stream is an error, wherever it is (any register, an unreachable address, the CIE, or undone by
  a restore at the same address);
* **the RA state** (AADWARF64's `RA_SIGN_STATE`, DWARF column 34, toggled by
  `DW_CFA_AARCH64_negate_ra_state`, 0 in the CIE, saved and restored with the other columns by
  `remember_state`/`restore_state`): where it is 0 the return-address column's location holds
  the return address, and where it is 1 the return address signed with the CFA as the modifier
  (which the unwinder authenticates or strips); any other operation on column 34 in the raw
  stream (a restore, an offset, `same_value`, ...) is an error, wherever it is, even when a later
  negation leaves the rows as they should be; so is any operation the script does not model
  (`DW_CFA_AARCH64_negate_ra_state_with_pc`, expressions, user-defined operations), even when a
  CFA definition at the same address hides it;
* independently of the CFI, the return address (unsigned, or signed at entry) lives only in
  `x30` or in the frame record's `x30` word (the record being the function's first instruction
  after its entry pad, `bti c` or `paciasp`, `stp x29, x30, [sp, #-n]!`):
  one of them holds it at every boundary, and a column-30 `c-n` rule names the record's word;
  while the record may be live (stored and not yet deallocated on some path: at or above `sp`'s
  lower bound), its `x30` word holds it, whether or not `x30` does too;
* no column other than the CFA and 19-30 has a rule (one for `sp`, say, is not checked to
  recover the entry value, so it is rejected);
* at a call to a callee with a declared spec, each writable range's location points to its
  start, and every frame address (below the CFA) in `x0`-`x8` or in one of its stack-argument
  words is the start of a writable range bound to that location (so a result pointer redirected
  to a by-reference copy's smaller range is caught), so that what the callee writes is bounded
  by its spec;
* `sp` is 16-byte aligned (QEMU user mode never faults on a misaligned `sp`, step 17.0a's probe 3,
  so this is checked statically at every boundary, adjustments with no `sp` access included);
* at a call, the row also holds in the state the callee starts in (`x30` overwritten, so the
  return address must be in its saved slot), since the unwinder uses that row from inside the
  callee;
* at every `ret`: it returns through `x30`, which holds the entry return address, `sp` is `E`,
  and `x19`-`x29` hold their entry values; at every `retaa` likewise, with `x30` authenticating
  to the entry return address at that `sp`.

**Rows** are computed at every address from both `readelf --debug-dump=frames` (the raw CFA
instructions) and `readelf --debug-dump=frames-interp`, which must agree, allowing for step
17.0a's `readelf` quirks: `frames-interp` prints an extra row at a `remember_state` address,
identical to the row before it (comparing at each address merges it), and an FDE with no CFA
instructions gets no table at all (read as the CIE row at every address). `frames-interp` prints
`u` both for the default rule and for an explicit `DW_CFA_undefined` (and for a restored rule), so
the raw stream decides those.

**Self-tests** (`--self-test`): frames written as `Frame.function` emits them (twoStep with an
early return, a GOT call and a trap; onePush; noRecord with a general-purpose save area;
realigned; a 2^24-byte frame; empty) must be clean, and each injected fault must be reported
with its own diagnostic: a wrong offset, a missing `.cfi_restore`, a wrong CFA register, an
added `.cfi_undefined` (also on x30 while it is unsaved), an overwritten return address, a
clobbered x30 in a recordless leaf, a wrong row on one side of an early return, a misaligned
`sp`, a call from a recordless frame, a GOT call to a callee whose stack arguments are unknown,
a call to `__stack_chk_failx` (which returns; `__stack_chk_fail` does not), an unknown
instruction, a resolved `bl .Llocal` (a call, though it has no relocation), a relocated branch
out of the function, `x30` spilled outside the frame record (described in the CFI) in a
recordless leaf, a `.cfi_undefined` undone at the same address, on a register outside x19-x30,
or at an unreachable address, zero words objdump would elide, data in a function, a selected
symbol outside `.text`, with no size, or extending past its code, an `:lo12:` `add` from a
register that is not the symbol's page, a GOT-relocated `ldr` from a CFA-relative base, a
GOT-relocated `ldrsw`, a scaled index wrapping onto the record's `x30` word, the record's `x30`
word overwritten and repaired under `.cfi_same_value 30`, a transient misaligned `sp` with no
access in between, a second FDE overlapping the function, a GOT-relocated `ldr` from the wrong
base feeding a `blr`, a store through a global plus a runtime index, rules for `sp` and for
`x1`, data after the `ret`, an FDE of another section at the same offset, an FDE in
`.debug_frame` only, a selected name on an object symbol, a missing generated function, the
record's `x30` word overwritten on one path into a join, `b.al` and `b.nv` over a call, a TLS
relocation on an `add` to `sp`, a frames-interp FDE range shortened, an FDE in frames-interp
only, a global plus a constant index past its end (and, clean, inside it), a bad row reached
only by a taken branch, a `ret` with `sp` not restored, a `frames-interp` dump that
disagrees with the raw one, a call's writable range (an indirect result buffer) placed over the
saved `x19` or over the record's `x30` word, a frame address passed in a register or a stack
argument that is not a declared range (in a realigned frame too: directly, through a copy of
`sp`, stored before an `sp` adjustment, and spilled to an `sp`-relative local and reloaded; one spilled above the CFA
is forgotten across a call), a
pointer in a realigned frame with the interval of a range's start but not proved to be it (in
a register and in a stack argument), a store through `x8` before the buffer after a pre-indexed
access moved `x8`, a result pointer redirected to a by-reference copy's range, a range bound to `x8`
while `x8` points elsewhere, a store through `x8` past the declared result buffer or with no
`--result` (and, clean, declared ranges, a stack argument pointing to one in a realigned frame,
and a store inside the buffer), and a value spilled above the CFA reloaded after a call or a
store through `x8`. Step 21.15's: signed frames as `Frame.function` emits them (`autiasp; ret`
with an early return, a call and a trap; `retaa`; a recordless leaf) must be clean, and so must a
dynamic frame (a mark, an allocation with its probe loop, a call and a trap with the block live,
the release); reported are a `.cfi_negate_ra_state` missing after `paciasp` (with and without a
record) or after the last `autiasp`, one added after an early return's `restore_state` or
before `retaa`, `autiasp`, `retaa` and `paciasp` at an `sp` other than the entry one, a rule for
column 34 other than the negation, a restore of column 34 before the negation,
`DW_CFA_AARCH64_negate_ra_state_with_pc` and a user-defined operation (each followed by a CFA
definition at the same address), a dynamic frame
with an `sp`-based CFA, an allocation of an unknown size, one aligned to 8 bytes only, and its
probe loop without the `cbz` that skips a count of 0. And `--forms`: the dynamic frame (at
least a page) is clean, and reported are its page loop without its probe (no recognised
descent), its allocation made too small to reach the probe loop, and a signed form asked of an
unsigned function. Each is reported on its own line.

Usage:
  check_cfi.py [--functions REGEX] [--callee [FUNC:]SYM=BYTES[,OFF:LEN@LOC]...]...
               [--result FUNC=BYTES]... [--interp FILE] [--frames FILE] [--expect N]
               [--names FILE] [--args-file FILE] [--forms FILE] [--max-errors N] OBJECT
  check_cfi.py --self-test     (assembles its test functions with the AArch64 `as` on PATH)
`objdump` and `readelf` on PATH must read AArch64 objects. `--interp FILE` reads the
`frames-interp` dump from FILE instead of running readelf (for the self-test of the
comparison), and `--frames FILE` the raw `frames` dump likewise (for the self-test of
overlapping FDEs). `--expect N`: the selected functions must be exactly `gen_f0` ..
`gen_f<N-1>` (run.sh passes the case table's count); `--names FILE`: exactly the
whitespace-separated names in FILE. `--args-file FILE` reads more options from FILE
(whitespace-separated), as if given in its place. `--forms FILE` checks each function's
instructions against the forms a64-frames-gen asked for (`check_forms`); `--max-errors N`
prints at most N errors (default 50).
"""

import math
import os
import re
import shutil
import subprocess
import sys
import tempfile

INF = float("inf")
CALLEE_SAVED = [f"x{n}" for n in range(19, 30)]   # x19-x29
ROW_REGS = CALLEE_SAVED + ["x30"]                 # with the return-address column
CALLER_SAVED = [f"x{n}" for n in range(0, 19)]    # x0-x18 (x16, x17: IP0, IP1; x18 too)
ALL_X = [f"x{n}" for n in range(0, 31)]
RA_COL = 30
# AADWARF64's RA_SIGN_STATE pseudo-register: bit 0 says the return address (column 30's value)
# is signed, with key A and the CFA as the modifier. `.cfi_negate_ra_state`
# (DW_CFA_AARCH64_negate_ra_state) toggles it; its CIE default is 0 (not signed).
RA_STATE_COL = 34
ENTRY_RA = ("entry", "x30")


# ---------------------------------------------------------------------------------------------
# Abstract values
#
# None: unknown. Otherwise a tuple whose first element is its kind:
#   ("cfa", lo, hi, m, r): E + x, lo <= x <= hi, x = r (mod m); m = 0 means x = r exactly
#   ("abs", lo, hi, m, r): a number x, likewise
#   ("entry", reg):        the entry value of reg (x19-x30; x30's is the return address)
#   ("gotpage", (sym, a)): the page of sym's GOT slot (adrp :got:), a the addend
#   ("fn", sym):           the contents of sym's GOT slot: sym's address
#   ("page", (sym, a)):    the page of sym + a (adrp)
#   ("glob", (sym, a)):    the address sym + a, of a global (never on the stack)
# ---------------------------------------------------------------------------------------------

TWO64, TWO63 = 1 << 64, 1 << 63


def wrap64(x):
    """x as a signed 64-bit value: the machine computes addresses and offsets modulo 2^64."""
    return (int(x) + TWO63) % TWO64 - TWO63


def num(kind, x):
    x = wrap64(x)
    return (kind, x, x, 0, x)


def norm(kind, lo, hi, m, r):
    if lo > hi:
        return None
    if lo == hi and abs(lo) != INF:
        x = wrap64(lo)
        return (kind, x, x, 0, x)
    if (abs(lo) != INF and not -TWO63 <= lo < TWO63) or \
            (abs(hi) != INF and not -TWO63 <= hi < TWO63):
        # An interval that may wrap: any value, with the residue modulo a power of 2 dividing
        # 2^64 kept (a wrap moves a value by a multiple of 2^64).
        lo, hi = -INF, INF
        m = math.gcd(m, TWO64) if m else 0
        if not m:
            return None
    if m:
        r %= m
    return (kind, lo, hi, m, r)


def is_num(v, kind=None):
    return v is not None and v[0] in ("cfa", "abs") and (kind is None or v[0] == kind)


def exact(v, kind="cfa"):
    """The offset of an exact value of the kind, or None."""
    if is_num(v, kind) and v[1] == v[2] and abs(v[1]) != INF:
        return int(v[1])
    return None


def vadd(v, k, kind=None):
    """v + k for a number k; the result's kind is v's (or `kind`)."""
    if v is not None and v[0] == "ind" and kind is None:
        return ("ind", v[1] + k, v[2])
    if not is_num(v):
        return None
    m = v[3]
    r = v[4] + k
    return norm(kind or v[0], v[1] + k, v[2] + k, m, r)


def vsum(a, b, sign):
    """a + sign * b. At most one may be CFA-relative, and a CFA-relative b only subtracted from
    a CFA-relative a (giving a number)."""
    if not (is_num(a) and is_num(b)):
        return None
    if sign > 0:
        if a[0] == b[0] == "cfa":
            return None
        kind = "cfa" if "cfa" in (a[0], b[0]) else "abs"
        lo, hi = a[1] + b[1], a[2] + b[2]
    else:
        if b[0] == "cfa" and a[0] != "cfa":
            return None
        kind = "abs" if b[0] == "cfa" else a[0]
        lo, hi = a[1] - b[2], a[2] - b[1]
    return norm(kind, lo, hi, math.gcd(a[3], b[3]), a[4] + sign * b[4])


def vjoin(a, b, widen=True):
    """Join with widening (a bound that moves goes to infinity, so loops converge), or without
    (`widen` False: the hull of the two intervals)."""
    if a == b:
        return a
    if not (is_num(a) and is_num(b)) or a[0] != b[0]:
        return None
    lo = a[1] if b[1] >= a[1] else -INF if widen else b[1]
    hi = a[2] if b[2] <= a[2] else INF if widen else b[2]
    m = math.gcd(math.gcd(a[3], b[3]), abs(a[4] - b[4]))
    return norm(a[0], lo, hi, m, a[4])


def aligned(v, n):
    """Every value of v is a multiple of n (for E + x, with E 16-aligned: x is, for n <= 16)."""
    if not is_num(v):
        return False
    if v[3] == 0:
        return v[4] % n == 0
    return v[3] % n == 0 and v[4] % n == 0


def ceil_to(x, m):
    return x if abs(x) == INF or m <= 1 else -((-x) // m) * m


def floor_to(x, m):
    return x if abs(x) == INF or m <= 1 else (x // m) * m


def valign_down(v, k):
    """alignDown(v, 2^k). For E + x (E 16-aligned) the result is E + x' with
    x - (2^k - 1) <= x' <= x and x' = 0 (mod min(2^k, 16))."""
    a = 1 << k
    if exact(v, "abs") is not None:
        return num("abs", exact(v, "abs") & ~(a - 1))
    if not is_num(v, "cfa"):
        return None
    m = min(a, 16)
    lo = ceil_to(v[1] - (a - 1), m)
    hi = floor_to(v[2], m)
    return norm("cfa", lo, hi, m, 0)


def signed(v, mod):
    """`v` signed by `paciasp` with the modifier `mod` (the value of `sp`)."""
    return ("signed", v, mod)


# The return address signed as AADWARF64 describes it under RA_SIGN_STATE 1: with the CFA (the
# entry sp, E + 0) as the modifier.
SIGNED_RA = signed(ENTRY_RA, ("cfa", 0, 0, 0, 0))


def auth(v, mod):
    """What `autiasp` (or `retaa`) gives for `v` at `sp = mod`: the signed value back when `v`
    was signed with exactly that modifier (an exact value), else unknown (a failed
    authentication)."""
    if v is not None and v[0] == "signed" and v[2] is not None and v[2] == mod and \
            v[2][0] == "cfa" and exact(mod) is not None:
        return v[1]
    return None


def is_ra(v):
    """`v` is the return address, unsigned or as `paciasp` signs it at entry."""
    return v in (ENTRY_RA, SIGNED_RA)


def vlsr(v, n):
    """v >> n (logical) for a nonnegative number v: the interval's bounds shifted."""
    if not is_num(v, "abs") or v[1] < 0 or not 0 <= n < 64:
        return None
    if exact(v, "abs") is not None:
        return num("abs", exact(v, "abs") >> n)
    hi = v[2] if v[2] == INF else int(v[2]) >> n
    return norm("abs", int(v[1]) >> n, hi, 1, 0)


def vlow_bits(v, n):
    """v & (2^n - 1) for a nonnegative number v: v itself shifted down by a multiple of 2^n when
    the interval lies in one block of 2^n, else [0, 2^n - 1]; the residue modulo a divisor of
    2^n kept."""
    if not is_num(v, "abs") or v[1] < 0:
        return None
    a = 1 << n
    m = math.gcd(v[3], a) if v[3] else a
    if v[2] != INF and int(v[1]) // a == int(v[2]) // a:
        base = int(v[1]) // a * a
        return norm("abs", int(v[1]) - base, int(v[2]) - base, m, v[4] - base)
    r = v[4] % m
    return norm("abs", r, a - m + r, m, r)


def nonzero(v):
    """v refined by v != 0 (a `cbz`'s fall-through, a `cbnz`'s branch): False if v is exactly 0
    (the edge is not taken), else v with a lower bound of 0 raised to the next value of its
    residue."""
    if exact(v, "abs") == 0:
        return False
    if is_num(v, "abs") and v[1] == 0:
        m = v[3] or 1
        lo = m if v[4] % m == 0 else v[4] % m
        return norm("abs", lo, v[2], v[3], v[4])
    return v


def refine_edge(st, c, branch):
    """The state on one edge of `cbz`/`cbnz` (`branch`: the taken one), with the tested
    register refined by its value being zero or not; None if the edge cannot be taken. Other
    instructions' edges are unrefined."""
    if c.mnem not in ("cbz", "cbnz") or not c.ops:
        return st
    r = reg_of(c.ops[0])
    if r is None or r[0] != "x" or r[2] != 8:
        return st
    v = st.regs.get(r[1])
    if (c.mnem == "cbz") == branch:
        # Zero on this edge.
        if is_num(v, "abs") and (v[1] > 0 or v[2] < 0):
            return None
        if not is_num(v, "abs"):
            return st
        v = num("abs", 0)
    else:
        v = nonzero(v)
        if v is False:
            return None
    st = st.copy()
    st.regs[r[1]] = v
    return st


def show(v):
    if v is None:
        return "unknown"
    if v[0] == "signed":
        return f"signed({show(v[1])}, modifier {show(v[2])})"
    if v[0] in ("cfa", "abs"):
        base = "E" if v[0] == "cfa" else ""
        if v[1] == v[2]:
            return f"{base}{v[1]:+d}" if base else f"{v[1]}"
        mod = f" (mod {v[3]} = {v[4] % v[3]})" if v[3] else ""
        return f"{base}+[{v[1]}, {v[2]}]{mod}"
    return f"{v[0]} {v[1]}"


# ---------------------------------------------------------------------------------------------
# The machine state
# ---------------------------------------------------------------------------------------------

class State:
    """regs: register (x0-x30, sp) -> value. mem: CFA offset of an 8-byte word -> value.
    out: offset from the current `sp` of an 8-byte word -> (value, the offset from the current
    `sp` it is known to equal, or None), and spo: register -> its offset from the current `sp`,
    both exact even where `sp` is only known as an interval (a realigned frame), where equal
    intervals do not prove equal addresses: for the pointers a call is given (`frame_pointers`)
    and for reloads of spilled pointers."""

    def __init__(self, regs, mem, out=None, spo=None):
        self.regs, self.mem = regs, mem
        self.out = out if out is not None else {}
        self.spo = spo if spo is not None else {}

    def copy(self):
        return State(dict(self.regs), dict(self.mem), dict(self.out), dict(self.spo))

    def join(self, other, widen=True):
        regs = {r: vjoin(self.regs.get(r), other.regs.get(r), widen) for r in ALL_X + ["sp"]}
        mem = {}
        for k, v in self.mem.items():
            j = vjoin(v, other.mem.get(k), widen) if k in other.mem else None
            if j is not None:
                mem[k] = j
        # sp-relative facts survive a join only where both sides agree, and sp is the same
        # value on both (else "sp + k" names two different words).
        same_sp = self.regs.get("sp") == other.regs.get("sp")
        out = {k: v for k, v in self.out.items() if same_sp and other.out.get(k) == v}
        spo = {r: k for r, k in self.spo.items() if same_sp and other.spo.get(r) == k}
        return State(regs, mem, out, spo)

    def same(self, other):
        return self.regs == other.regs and self.mem == other.mem and \
            self.out == other.out and self.spo == other.spo

    def holds(self, r):
        return self.regs.get(r) == ("entry", r)


def entry_state(result=None):
    """`result`: the size of the indirect result buffer `x8` points to (outside the frame)."""
    regs = {r: None for r in ALL_X}
    for r in ROW_REGS:
        regs[r] = ("entry", r)
    regs["sp"] = num("cfa", 0)
    if result is not None:
        regs["x8"] = ("ind", 0, result)
    return State(regs, {})


def keep_above(st, extra=0):
    """Keep only the words at or above sp's upper bound plus `extra` bytes."""
    sp = st.regs.get("sp")
    if not is_num(sp, "cfa") or sp[2] == INF:
        st.mem = {}
    else:
        st.mem = {w: c for w, c in st.mem.items() if w >= sp[2] + extra}


def store(st, addr, width, what):
    """A store of `width` bytes at the abstract address `addr` (None: anywhere)."""
    if addr is not None and addr[0] == "glob":
        return  # a global: not on the stack
    if addr is not None and addr[0] == "ind":
        # The indirect result buffer: outside the frame, perhaps in the caller's.
        st.mem = {w: c for w, c in st.mem.items() if w <= -8}
        return
    if not is_num(addr, "cfa"):
        st.mem = {}
        return
    lo, hi = addr[1], addr[2]
    for w in list(st.mem):
        if lo < w + 8 and w < hi + width:
            del st.mem[w]
    if lo == hi and width == 8 and what is not None:
        st.mem[int(lo)] = what


def load(st, addr, width):
    off = exact(addr)
    if width == 8 and off is not None:
        return st.mem.get(off)
    return None


# ---------------------------------------------------------------------------------------------
# Disassembly
# ---------------------------------------------------------------------------------------------

def run(cmd):
    return subprocess.run(cmd, check=True, capture_output=True, text=True).stdout


def section_names(obj):
    """{section index: name}, from `readelf -SW`."""
    names = {}
    for line in run(["readelf", "-SW", obj]).splitlines():
        m = re.match(r"^\s*\[\s*(\d+)\]\s+(\S+)", line)
        if m:
            names[int(m.group(1))] = m.group(2)
    return names


def symbols(obj):
    """[(name, value, size, type, section index or None)], from `readelf -sW`."""
    syms = []
    for line in run(["readelf", "-sW", obj]).splitlines():
        f = line.split()
        if len(f) >= 8 and f[0].endswith(":") and re.fullmatch(r"[0-9a-f]+", f[1]):
            # readelf prints a size of 100000 or more in hex (`0x100000`).
            syms.append((f[7], int(f[1], 16), int(f[2], 0), f[3],
                         int(f[6]) if f[6].isdigit() else None))
    return syms


def function_extents(obj, select, errors):
    """{name: (start, end, section name)} of the selected FUNC/NOTYPE symbols, from
    `readelf -sW`. A selected name on any other symbol (an object, say, or undefined) is an
    error: it would otherwise go unchecked."""
    secs = section_names(obj)
    ext = {}
    for name, start, size, typ, ndx in symbols(obj):
        if not select.fullmatch(name):
            continue
        if typ in ("FUNC", "NOTYPE") and ndx is not None:
            ext[name] = (start, start + size if size else None, secs.get(ndx))
        else:
            errors.append(f"{name}: a {typ} symbol" + (" (undefined)" if ndx is None else "") +
                          ", not a function")
    return ext


def fde_sections(obj):
    """{FDE offset in .eh_frame: the section its pc_begin is relocated against}, from the
    relocations of `.rela.eh_frame` (pc_begin is the word 8 bytes into the FDE)."""
    secs = section_names(obj)
    by_name = {n: n for n in secs.values()}
    for name, _, _, typ, ndx in symbols(obj):
        if typ != "SECTION" and ndx is not None and name not in by_name:
            by_name[name] = secs.get(ndx)
    out, cur = {}, None
    for line in run(["readelf", "-rW", obj]).splitlines():
        m = re.match(r"^Relocation section '([^']+)'", line)
        if m:
            cur = m.group(1)
            continue
        f = line.split()
        if cur == ".rela.eh_frame" and len(f) >= 5 and re.fullmatch(r"[0-9a-f]+", f[0]):
            out[int(f[0], 16) - 8] = by_name.get(f[4])
    return out


def disassemble(obj, extents):
    """{function: [(addr, mnemonic, operands, relocs)]} for the selected functions, with
    `relocs` the list of (type, symbol, addend) of the relocation lines after the instruction.
    A function without a size runs to the next symbol (an error in check_function)."""
    out = run(["objdump", "-drz", "--no-show-raw-insn", obj])
    funcs, cur, last = {}, None, None
    for line in out.splitlines():
        m = re.match(r"^([0-9a-f]+) <(.*)>:$", line)
        if m:
            name = m.group(2)
            cur = name if name in extents else None
            if cur:
                funcs[cur] = []
            last = None
            continue
        if cur is None:
            continue
        r = re.match(r"^\s+([0-9a-f]+): (R_AARCH64_\w+)\s+(\S+)$", line)
        if r:
            if last is not None:
                sym, add = r.group(3), 0
                mm = re.fullmatch(r"(.*?)([+-]0x[0-9a-f]+)", sym)
                if mm:
                    sym, add = mm.group(1), int(mm.group(2), 16)
                last[3].append((r.group(2), sym, add))
            continue
        m = re.match(r"^\s+([0-9a-f]+):\t(\S+)(?:\t(.*))?$", line)
        if m:
            addr = int(m.group(1), 16)
            lo, hi, _ = extents[cur]
            if addr < lo or (hi is not None and addr >= hi):
                last = None
                continue
            ops = (m.group(3) or "").split("//")[0].strip()
            last = [addr, m.group(2), ops, []]
            funcs[cur].append(last)
    return {f: [tuple(i) for i in insns] for f, insns in funcs.items()}


# ---------------------------------------------------------------------------------------------
# Operands
# ---------------------------------------------------------------------------------------------

def split_ops(ops):
    """Split at top-level commas (not inside [...])."""
    parts, depth, cur = [], 0, ""
    for ch in ops:
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        parts.append(cur.strip())
    return parts


def parse_imm(text):
    text = text.strip().lstrip("#")
    neg = text.startswith("-")
    if neg:
        text = text[1:]
    v = int(text, 16) if text.startswith("0x") else int(text)
    return -v if neg else v


GP = re.compile(r"^([xw])(\d+)$")


def reg_of(op):
    """('x', name, width) for a general-purpose register operand, ('sp', 'sp', 8|4),
    ('zr', None, 8|4), ('fp', None, bytes) for an FP/SIMD register, or None."""
    op = op.strip()
    m = GP.match(op)
    if m and int(m.group(2)) <= 30:
        return ("x", f"x{m.group(2)}", 8 if m.group(1) == "x" else 4)
    if op in ("sp", "wsp"):
        return ("sp", "sp", 8 if op == "sp" else 4)
    if op in ("xzr", "wzr"):
        return ("zr", None, 8 if op == "xzr" else 4)
    m = re.match(r"^([bhsdq])(\d+)$", op)
    if m and int(m.group(2)) <= 31:
        return ("fp", None, {"b": 1, "h": 2, "s": 4, "d": 8, "q": 16}[m.group(1)])
    return None


def is_x(op):
    r = reg_of(op)
    return r is not None and r[0] in ("x", "sp", "zr")


# ---------------------------------------------------------------------------------------------
# Alias normalisation (step 17.0a's table)
# ---------------------------------------------------------------------------------------------

def mov_imm(dst, value, width):
    """`mov dst, #value` as its base form: movz, movn, or orr from the zero register."""
    mask = (1 << (8 * width)) - 1
    v = value & mask
    for s in range(0, 8 * width, 16):
        if v & ~(0xffff << s) & mask == 0:
            return "movz", f"{dst}, #{(v >> s) & 0xffff:#x}, lsl #{s}"
    nv = ~v & mask
    for s in range(0, 8 * width, 16):
        if nv & ~(0xffff << s) & mask == 0:
            return "movn", f"{dst}, #{(nv >> s) & 0xffff:#x}, lsl #{s}"
    zr = "xzr" if width == 8 else "wzr"
    return "orr", f"{dst}, {zr}, #{v:#x}"


def normalise(mnem, ops):
    """objdump's aliases to base forms; returns (mnemonic, operand list)."""
    o = split_ops(ops)
    if mnem == "mov" and len(o) == 2:
        d, s = o
        if s.startswith("#"):
            w = reg_of(d)
            return normalise(*mov_imm(d, parse_imm(s), w[2] if w else 8))
        if "sp" in (d, s) or "wsp" in (d, s):
            return "add", [d, s, "#0"]
        zr = "xzr" if reg_of(d) and reg_of(d)[2] == 8 else "wzr"
        return "orr", [d, zr, s]
    if mnem in ("add", "sub", "adds", "subs") and len(o) == 3 and is_x(o[2]) and \
            ("sp" in o[:2] or "wsp" in o[:2]):
        # `sub sp, sp, x16`: the extended-register form, whose `uxtx` objdump drops.
        return mnem, o + ["uxtx"]
    if mnem in ("and", "ands", "orr", "eor") and len(o) == 3 and o[2].startswith("#"):
        w = reg_of(o[0]) or reg_of(o[1])
        bits = 8 * (w[2] if w else 8)
        v = parse_imm(o[2]) & ((1 << bits) - 1)
        if v >> (bits - 1):
            v -= 1 << bits
        return mnem, [o[0], o[1], f"#{v}"]
    if mnem in ("cmp", "cmn", "tst") and len(o) >= 2:
        zr = "xzr" if reg_of(o[0]) and reg_of(o[0])[2] == 8 else "wzr"
        base = {"cmp": "subs", "cmn": "adds", "tst": "ands"}[mnem]
        return normalise(base, ", ".join([zr] + o))
    if mnem in ("neg", "negs") and len(o) >= 2:
        zr = "xzr" if reg_of(o[0]) and reg_of(o[0])[2] == 8 else "wzr"
        return ("sub" if mnem == "neg" else "subs"), [o[0], zr] + o[1:]
    if mnem in ("movz", "movn", "movk") and len(o) == 2:
        return mnem, o + ["lsl #0"]
    return mnem, o


# ---------------------------------------------------------------------------------------------
# The interpreter
# ---------------------------------------------------------------------------------------------

# Instructions that write their first operand (a general-purpose register) with a value this
# script does not track, and touch nothing else.
ALU = {"eor", "eon", "orn", "bic", "bics", "lsl", "lsr", "asr", "ror", "lslv", "lsrv", "asrv",
       "rorv", "mul", "madd", "msub", "smull", "umull", "smulh", "umulh", "smaddl", "umaddl",
       "udiv", "sdiv", "csel", "csinc", "csinv", "csneg", "cset", "csetm", "cinc", "cinv",
       "cneg", "mvn", "sxtb", "sxth", "sxtw", "uxtb", "uxth", "ubfx", "sbfx", "ubfiz",
       "sbfiz", "ubfm", "sbfm", "bfi", "bfxil", "bfm", "extr", "clz", "cls", "rbit", "rev",
       "rev16", "rev32", "adr", "mrs", "adc", "adcs", "sbc", "sbcs", "ngc", "ngcs"}
# Instructions that only set the flags, or nothing.
FLAGS = {"ccmp", "ccmn", "nop", "hint", "dmb", "dsb", "isb", "prfm", "yield", "bti",
         "fcmp", "fcmpe"}
BRANCH_COND = re.compile(r"^b\.[a-z]+$")
LOADS = {"ldr": None, "ldrb": 1, "ldrh": 2, "ldrsb": 1, "ldrsh": 2, "ldrsw": 4, "ldur": None,
         "ldurb": 1, "ldurh": 2, "ldursb": 1, "ldursh": 2, "ldursw": 4, "ldar": None,
         "ldarb": 1, "ldarh": 2, "ldxr": None, "ldaxr": None}
STORES = {"str": None, "strb": 1, "strh": 2, "stur": None, "sturb": 1, "sturh": 2,
          "stlr": None, "stlrb": 1, "stlrh": 2}


class Insn:
    """A decoded instruction: the normalised mnemonic and operands, its relocations, and the
    branch target if it has one."""

    def __init__(self, addr, mnem, ops, relocs):
        self.addr = addr
        self.raw = f"{mnem} {ops}".strip()
        self.mnem, self.ops = normalise(mnem, ops)
        self.relocs = relocs
        self.target = None
        self.target_sym = None
        m = re.search(r"\b([0-9a-f]+) <([^>]*)>$", ops)
        if m:
            self.target = int(m.group(1), 16)
            self.target_sym = m.group(2)

    def reloc(self, *types):
        for t, s, a in self.relocs:
            if t in types:
                return (s, a)
        return None


class Ctx:
    """`callees`: {(function or None, callee): (stack-argument bytes, [(offset, length, location)])},
    the writable ranges being relative to `sp` at the call and bound to an argument location; `results`: {function: bytes}, the size of
    the indirect result buffer `x8` points to at entry."""

    def __init__(self, name, callees, results=None):
        self.name = name
        self.callees = callees
        self.result = (results or {}).get(name)

    def spec_of(self, callee):
        """(stack-argument bytes, writable ranges) of a call, or None for an unknown callee."""
        if callee is None:
            return None
        m = re.fullmatch(r"frames_helper(\d+)", callee)
        if m:
            return 8 * int(m.group(1)), []
        if callee == "__stack_chk_fail":
            return 0, []
        return self.callees.get((self.name, callee), self.callees.get((None, callee)))


# The sizes of the object's defined symbols (set by `check`): a global's address plus a constant
# stays off the stack only within its symbol.
SYM_SIZES = {}


def in_global(g, off, width):
    """g + off .. + width lies inside the global object (sym, addend) = g, of a known size."""
    size = SYM_SIZES.get(g[0])
    return size is not None and 0 <= g[1] + off and g[1] + off + width <= size


def address(st, op, insn, width):
    """The abstract address of a memory operand `[base{, #off | , xm{, ext}}]{!}` and the
    write-back (base register, new value) or None. Post-index `[base], #off` is handled by the
    caller. Returns (address, writeback) or raises ValueError."""
    m = re.fullmatch(r"\[([^\]]*)\](!?)", op)
    if not m:
        raise ValueError(f"memory operand {op}")
    parts = [p.strip() for p in m.group(1).split(",")]
    base = reg_of(parts[0])
    if base is None or base[0] not in ("x", "sp"):
        raise ValueError(f"memory base {parts[0]}")
    bv = st.regs.get(base[1])
    if len(parts) == 1:
        off = num("abs", 0)
    elif parts[1].startswith("#") or parts[1].startswith(":"):
        off = num("abs", parse_imm(parts[1])) if parts[1].startswith("#") else None
    else:
        idx = reg_of(parts[1])
        if idx is None or idx[0] != "x":
            raise ValueError(f"memory index {parts[1]}")
        iv = st.regs.get(idx[1])
        shift = 0
        if len(parts) > 2:
            sm = re.fullmatch(r"(?:lsl|uxtw|sxtw|sxtx|uxtx)(?: #(\d+))?", parts[2])
            if not sm:
                raise ValueError(f"memory extend {parts[2]}")
            shift = int(sm.group(1) or 0)
            if not parts[2].startswith(("lsl", "uxtx", "sxtx")):
                iv = None
        if exact(iv, "abs") is not None:
            off = num("abs", exact(iv, "abs") << shift)
        else:
            off = None
    # A `:lo12:` offset of a global, by relocation.
    lo12 = insn.reloc("R_AARCH64_LDST8_ABS_LO12_NC", "R_AARCH64_LDST16_ABS_LO12_NC",
                      "R_AARCH64_LDST32_ABS_LO12_NC", "R_AARCH64_LDST64_ABS_LO12_NC",
                      "R_AARCH64_LDST128_ABS_LO12_NC")
    if lo12:
        # Only through the page of the same symbol and addend; anything else is unknown.
        if bv == ("page", lo12) and in_global(lo12, 0, width):
            return ("glob", lo12), None
        return None, None
    if insn.relocs:
        # Any other relocated offset (a GOT slot's, say): the displacement objdump shows in the
        # unlinked object is not the one the linker supplies, so the address is unknown.
        return None, (base[1], None) if m.group(2) == "!" else None
    if bv is not None and bv[0] == "ind":
        # Inside the indirect result buffer (of a known size) at a constant offset, or unknown.
        k = exact(off, "abs") if off is not None else None
        # A pre-indexed access writes the moved pointer back (in the buffer or not).
        wb = ((base[1], ("ind", bv[1] + k, bv[2]) if k is not None else None)
              if m.group(2) == "!" else None)
        if k is not None and 0 <= bv[1] + k and bv[1] + k + width <= bv[2]:
            return ("ind", bv[1] + k, bv[2]), wb
        return None, wb
    if bv is not None and bv[0] == "glob":
        # Off the stack only at a known offset that stays inside the global object; a runtime
        # index, or one past its end, can reach anything.
        k = exact(off, "abs") if off is not None else None
        if k is not None and in_global(bv[1], k, width):
            return ("glob", (bv[1][0], bv[1][1] + k)), None
        return None, (base[1], None) if m.group(2) == "!" else None
    a = vsum(bv, off, 1) if off is not None else None
    wb = (base[1], a) if m.group(2) == "!" else None
    return a, wb


def set_reg(st, op, value):
    r = reg_of(op)
    if r is None:
        raise ValueError(f"destination {op}")
    if r[0] == "zr":
        return
    if r[0] == "fp":
        return
    if r[2] == 4:
        # A w register: the upper half is zeroed. Only small exact numbers survive.
        e = exact(value, "abs")
        value = num("abs", e & 0xffffffff) if e is not None else None
    st.regs[r[1]] = value


def get(st, op):
    """The value of a register or immediate operand."""
    if op.startswith("#"):
        return num("abs", parse_imm(op))
    r = reg_of(op)
    if r is None:
        return None
    if r[0] == "zr":
        return num("abs", 0)
    if r[0] == "fp":
        return None
    v = st.regs.get(r[1])
    if r[2] == 4:
        e = exact(v, "abs")
        return num("abs", e & 0xffffffff) if e is not None else None
    return v


def shifted(op_list, i):
    """The immediate at op_list[i], shifted by a following `lsl #n`."""
    v = parse_imm(op_list[i])
    if len(op_list) > i + 1:
        m = re.fullmatch(r"lsl #(\d+)", op_list[i + 1])
        if m:
            v <<= int(m.group(1))
    return v


class Unknown(Exception):
    pass


def step(st, insn, ctx, errors, where):
    """Apply one instruction to the state, in place. Returns (falls through, branch target or
    None, call info or None). `errors` collects problems the instruction itself shows."""
    mn, o = insn.mnem, insn.ops
    try:
        before = dict(st.regs)
        stores = sp_stores(st, insn)
        loads = sp_loads(st, insn)
        res = step_raw(st, insn, mn, o, ctx, errors, where)
        track_sp(st, insn, before, stores, loads)
        return res
    except (ValueError, IndexError) as e:
        raise Unknown(f"cannot interpret `{insn.raw}` ({e})")


def sp_operand(st, mem):
    """The offset from `sp` of a memory operand `[base{, #k}]{!}` (or a post-indexed `[base]`)
    whose base is `sp` or a register at a known offset from it, or None."""
    m = re.fullmatch(r"\[([^\]]*)\]!?", mem)
    if not m:
        return None
    parts = [p.strip() for p in m.group(1).split(",")]
    base = reg_of(parts[0])
    if base is None:
        return None
    off = 0 if base[1] == "sp" else st.spo.get(base[1])
    if off is None:
        return None
    if len(parts) == 1:
        return off
    if len(parts) == 2 and parts[1].startswith("#"):
        return off + parse_imm(parts[1])
    return None


def sp_stores(st, insn):
    """The stores of `insn`, in the state before it: a list of (offset from sp or None, width,
    the stored word or None). An offset of None is a store that may hit any stack word (one that
    is not sp-relative and not through a global or the indirect result buffer)."""
    mn, o = insn.mnem, insn.ops
    if mn in ("stp", "stnp"):
        regs, mem, post = o[:2], o[2], o[3] if len(o) > 3 else None
    elif mn in STORES:
        regs, mem, post = o[:1], o[1], o[2] if len(o) > 2 else None
    else:
        return []
    width = STORES.get(mn) or reg_of(regs[0])[2]
    if post is not None:
        mem = mem.replace("]", ", #0]") if "," not in mem else mem
    off = sp_operand(st, mem)
    if off is None:
        try:
            addr, _ = address(st, mem, insn, width * len(regs))
        except ValueError:
            addr = None
        if addr is not None and addr[0] == "glob":
            return []
        if addr is not None and addr[0] == "ind":
            return [("above", 0, None)]   # the result buffer: perhaps the caller's frame
        return [(None, width, None)]
    return [(off + width * i, width, (content(st, r, width), ident(st, r, width)))
            for i, r in enumerate(regs)]


def ident(st, r, width):
    """The offset from `sp` register operand `r` is known to hold, or None."""
    rr = reg_of(r)
    return st.spo.get(rr[1]) if width == 8 and rr and rr[0] == "x" else None


def sp_loads(st, insn):
    """The 8-byte loads of `insn` from sp-relative words where sp is not exact (a realigned
    frame), in the state before it: a list of (destination register, (value, offset from sp or
    None))."""
    mn, o = insn.mnem, insn.ops
    sp = st.regs.get("sp")
    if insn.relocs or (is_num(sp, "cfa") and sp[1] == sp[2]):
        return []   # where sp is exact, the CFA-relative memory gives the value
    if mn == "ldp":
        regs, mem = o[:2], o[2]
    elif mn in ("ldr", "ldur"):
        regs, mem = o[:1], o[1]
    else:
        return []
    if any(reg_of(r) is None or reg_of(r)[0] != "x" or reg_of(r)[2] != 8 for r in regs):
        return []
    off = sp_operand(st, mem)
    if off is None:
        return []
    return [(reg_of(r)[1], st.out[off + 8 * i]) for i, r in enumerate(regs)
            if off + 8 * i in st.out]


def sp_delta(insn):
    """Whether `insn` writes sp, and by how much it moves it if that is a known constant."""
    mn, o = insn.mnem, insn.ops
    if o and o[0] == "sp":
        if mn in ("add", "sub") and len(o) >= 3 and o[1] == "sp" and o[2].startswith("#") and \
                not insn.relocs:
            return True, (1 if mn == "add" else -1) * shifted(o, 2)
        return True, None
    mems = [x for x in o if x.startswith("[")]
    if mems and reg_of(mems[0].strip("[]!").split(",")[0]) and \
            reg_of(mems[0].strip("[]!").split(",")[0])[1] == "sp":
        mem = mems[0]
        i = o.index(mem)
        if mem.endswith("!"):
            return True, sp_operand(State({}, {}), mem)
        if len(o) > i + 1:
            return True, parse_imm(o[i + 1])
    return False, 0


def out_below_cfa(sp, out):
    """The sp-relative words of `out` wholly below the CFA (those a callee or a store through
    the result buffer cannot reach), with sp's value `sp`."""
    if not is_num(sp, "cfa") or abs(sp[2]) == INF:
        return {}
    return {w: v for w, v in out.items() if sp[2] + w + 8 <= 0}


def track_sp(st, insn, before, stores, loads=()):
    """Update the sp-relative words (`out`) and registers (`spo`) after `insn`, and give a
    register reloaded from an sp-relative word that word's value and identity."""
    mn, o = insn.mnem, insn.ops
    spo = {}
    for r, k in st.spo.items():
        if st.regs.get(r) is before.get(r):
            spo[r] = k
    # A register set from sp or from an sp-relative register, by a constant.
    if mn in ("add", "sub") and len(o) >= 3 and reg_of(o[0]) and reg_of(o[0])[0] == "x" and \
            reg_of(o[0])[2] == 8 and not insn.relocs:
        src = reg_of(o[1])
        k = None
        if o[2].startswith("#"):
            k = shifted(o, 2)
        elif reg_of(o[2]) and (len(o) == 3 or re.fullmatch(r"(uxtx|sxtx|lsl)( #0)?", o[3])):
            k = exact(before.get(reg_of(o[2])[1]), "abs")
        if src is not None and k is not None:
            b = 0 if src[1] == "sp" else st.spo.get(src[1])
            if b is not None:
                spo[reg_of(o[0])[1]] = b + (k if mn == "add" else -k)
    if mn == "orr" and len(o) == 3 and o[1] == "xzr" and reg_of(o[2]) and \
            st.spo.get(reg_of(o[2])[1]) is not None:
        spo[reg_of(o[0])[1]] = st.spo[reg_of(o[2])[1]]
    for r, (v, k) in loads:
        if v is not None:
            st.regs[r] = v
        if k is not None:
            spo[r] = k
        else:
            spo.pop(r, None)
    out = dict(st.out)
    for off, width, what in stores:
        if off is None:
            out = {}
            continue
        if off == "above":
            out = out_below_cfa(st.regs.get("sp"), out)
            continue
        out = {w: v for w, v in out.items() if not (off < w + 8 and w < off + width)}
        if width == 8 and what[0] is not None:
            out[off] = what
    writes, delta = sp_delta(insn)
    if writes and delta is None:
        out, spo = {}, {}
    elif writes:
        out = {w - delta: (v, k - delta if k is not None else None) for w, (v, k) in out.items()}
        spo = {r: k - delta for r, k in spo.items()}
    # Only words at or above sp survive (a signal may write below it).
    st.out = {w: v for w, v in out.items() if w >= 0}
    st.spo = spo


def callee_writes(st, spec):
    """Forget the words a callee may write: every one for an unknown callee (`spec` None);
    otherwise those below sp's upper bound plus its stack arguments, those overlapping a writable
    range of the call (relative to sp, an interval in a realigned frame), and those at or above
    the CFA (memory outside the frame it may have been given a pointer to)."""
    if spec is None:
        st.mem, st.out = {}, {}
        return
    nargs, ranges = spec
    st.out = out_below_cfa(st.regs.get("sp"), {
        w: v for w, v in st.out.items() if w >= nargs and
        not any(off < w + 8 and w < off + length for off, length, _ in ranges)})
    sp = st.regs.get("sp")
    keep_above(st, nargs)
    if not is_num(sp, "cfa") or abs(sp[1]) == INF or abs(sp[2]) == INF:
        st.mem = {}
        return
    for off, length, _ in ranges:
        lo, hi = sp[1] + off, sp[2] + off + length
        st.mem = {w: c for w, c in st.mem.items() if not (lo < w + 8 and w < hi)}
    st.mem = {w: c for w, c in st.mem.items() if w <= -8}


def loc_name(loc):
    return loc if loc.startswith("x") else f"the stack argument at sp+{loc[1:]}"


def frame_pointers(st, spec, errors, where):
    """At a call to a known callee, each writable range is bound to the argument location
    (`x0`-`x8`, or the stack-argument word at `sp+k`) that must point to its start, and every
    frame address passed in a location must be the start of a range bound to it: a callee
    writes only its stack arguments and, through each pointer, the range of that pointer, so a
    pointer to anything else in the frame, or to another argument's (perhaps smaller) range, is
    a write the analysis cannot bound. Where sp is exact, equal values are equal addresses, and
    the stack-argument words are read from the tracked memory. In a realigned frame sp is only
    an interval, and equal intervals are not equal addresses (alignDown(E-96, 64) + 32 and
    alignDown(E-80, 64) + 16 have the same bounds and residue), so a pointer must be proved
    `sp` plus the range's offset (`State.spo`, and the identity of a word in `State.out`), and
    a frame address of no proven offset is not accepted."""
    if spec is None:
        return
    nargs, ranges = spec
    sp = st.regs.get("sp")
    exact_sp = is_num(sp, "cfa") and sp[1] == sp[2]

    def at(loc):
        """(value, proven offset from sp or None) of a location."""
        if loc.startswith("x"):
            return st.regs.get(loc), st.spo.get(loc)
        w = int(loc[1:])
        if exact_sp:
            return st.mem.get(int(sp[1]) + w), None
        return st.out.get(w, (None, None))

    def points_to(loc, off):
        v, k = at(loc)
        return v == vadd(sp, off) if exact_sp else k == off

    for off, length, loc in ranges:
        if not points_to(loc, off):
            v, k = at(loc)
            held = show(v) if exact_sp or k is None else f"sp+{k}"
            errors.append(f"{where}: the writable range {off}:{length} is bound to "
                          f"{loc_name(loc)}, which holds {held}, not sp+{off}")
    locs = [f"x{r}" for r in range(9)] + [f"s{w}" for w in range(0, nargs, 8)]
    for loc in locs:
        v, _ = at(loc)
        if is_num(v, "cfa") and v[1] < 0 and \
                not any(points_to(loc, off) for off, _, b in ranges if b == loc):
            errors.append(f"{where}: passes a frame address ({show(v)}) in {loc_name(loc)}, "
                          "which is not the start of a writable range of the call bound to it")


def call_effects(st, callee, ctx):
    """What a returning call does to the caller's state (x30 is the return address)."""
    callee_writes(st, ctx.spec_of(callee))
    for r in CALLER_SAVED:
        st.regs[r] = None
        st.spo.pop(r, None)
    st.regs["x30"] = None
    st.spo.pop("x30", None)


def step_raw(st, insn, mn, o, ctx, errors, where):
    # Branches, calls, returns, traps.
    if mn == "ret":
        reg = o[0] if o else "x30"
        if reg != "x30":
            errors.append(f"{where}: ret through {reg}, not x30")
        return False, None, None
    if mn == "b" or BRANCH_COND.match(mn) or mn in ("cbz", "cbnz", "tbz", "tbnz"):
        rel = insn.reloc("R_AARCH64_JUMP26", "R_AARCH64_CONDBR19", "R_AARCH64_TSTBR14")
        if rel:
            # To a symbol `as` left to the linker: outside this function.
            errors.append(f"{where}: {insn.raw}: a branch to {rel[0]} (relocated), out of the "
                          f"function")
            return mn not in ("b", "b.al", "b.nv"), None, None
        if insn.target is None:
            raise ValueError("cannot decode the branch target")
        # b.al and b.nv always branch.
        return mn not in ("b", "b.al", "b.nv"), insn.target, None
    if mn in ("bl", "blr"):
        if mn == "bl":
            rel = insn.reloc("R_AARCH64_CALL26")
            if rel:
                callee = rel[0] if rel[1] == 0 else None
            else:
                sym = insn.target_sym
                callee = sym if sym and "+" not in sym and "-" not in sym else None
        else:
            v = st.regs.get(reg_of(o[0])[1]) if reg_of(o[0]) else None
            callee = v[1] if v is not None and v[0] == "fn" else None
        if callee == "__stack_chk_fail":
            return False, None, ("call", callee)
        return True, None, ("call", callee)
    if mn == "brk" and o and parse_imm(o[0]) == 0x3e8:
        # GCC's __builtin_trap, the dynamic area's checks (`Frame.dynAlloc`, `Frame.release`):
        # no harness using this script resumes after it.
        return False, None, None
    if mn in ("brk", "udf"):
        return True, None, None
    if mn == "retaa":
        # Authenticates x30 with sp as the modifier and returns to the result (x30 itself
        # unchanged): checked at the return (`check_function`).
        return False, None, None
    if mn == "paciasp":
        st.regs["x30"] = signed(st.regs.get("x30"), st.regs.get("sp"))
        return True, None, None
    if mn == "autiasp":
        st.regs["x30"] = auth(st.regs.get("x30"), st.regs.get("sp"))
        return True, None, None
    if mn == "hint" and o and o[0].startswith("#") and \
            parse_imm(o[0]) in (8, 10, 12, 14, 24, 25, 26, 27, 28, 29, 30, 31, 7):
        # A PAuth hint (or xpaclri) objdump did not name: not modelled as a nop.
        raise ValueError("a PAuth hint")
    if mn in ("br", "blraa", "blrab", "braa", "brab", "retab", "eret"):
        errors.append(f"{where}: {insn.raw}: leaves the function by a register")
        return False, None, None
    if mn in FLAGS:
        return True, None, None

    # Data processing.
    if mn in ("add", "sub", "adds", "subs"):
        d, n, m_ = o[0], o[1], o[2]
        sign = 1 if mn.startswith("add") else -1
        if m_.startswith("#") or m_.startswith(":"):
            lo12 = insn.reloc("R_AARCH64_ADD_ABS_LO12_NC")
            if insn.relocs and not lo12:
                # The printed immediate is a placeholder for the linker's (a TLS offset, say).
                raise ValueError(f"unhandled relocation {insn.relocs[0][0]}")
            nv = get(st, n)
            if lo12 and sign > 0 and nv == ("page", lo12):
                val = ("glob", lo12)
            elif lo12:
                val = None
            elif m_.startswith(":"):
                val = None
            else:
                val = vadd(nv, sign * shifted(o, 2))
        else:
            mv = get(st, m_)
            ext = o[3] if len(o) > 3 else None
            if ext is not None and not re.fullmatch(r"(uxtx|sxtx|lsl)( #0)?", ext):
                mv = None
            val = vsum(get(st, n), mv, sign)
        if reg_of(d) and reg_of(d)[0] == "zr":
            return True, None, None
        set_reg(st, d, val)
        return True, None, None
    if mn in ("and", "ands", "orr"):
        d, n, m_ = o[0], o[1], o[2]
        nv = get(st, n)
        val = None
        if m_.startswith("#"):
            k = parse_imm(m_)
            if mn == "and" and k < 0 and (-k) & (-k - 1) == 0:
                val = valign_down(nv, (-k).bit_length() - 1)
            elif mn == "orr" and exact(nv, "abs") == 0:
                val = num("abs", k)
            elif exact(nv, "abs") is not None:
                e = exact(nv, "abs")
                val = num("abs", (e & k) if mn != "orr" else (e | k))
            elif mn == "and" and k > 0 and k & (k + 1) == 0:
                val = vlow_bits(nv, k.bit_length())
        elif mn == "orr" and len(o) == 3 and exact(nv, "abs") == 0:
            val = get(st, m_)   # mov
            src = reg_of(m_)
            if src and src[0] == "x" and src[2] == 4:
                val = get(st, m_)
        if reg_of(d)[0] == "zr":
            return True, None, None
        set_reg(st, d, val)
        return True, None, None
    if mn in ("movz", "movn", "movk"):
        d = o[0]
        imm = parse_imm(o[1])
        sh = int(re.fullmatch(r"lsl #(\d+)", o[2]).group(1)) if len(o) > 2 else 0
        w = reg_of(d)[2]
        mask = (1 << (8 * w)) - 1
        if insn.relocs:
            set_reg(st, d, None)
            return True, None, None
        if mn == "movz":
            v = imm << sh
        elif mn == "movn":
            v = ~(imm << sh) & mask
        else:
            cur = exact(get(st, d), "abs")
            if cur is None:
                set_reg(st, d, None)
                return True, None, None
            v = (cur & ~(0xffff << sh) & mask) | (imm << sh)
        if w == 8 and v >> 63:
            v -= 1 << 64
        set_reg(st, d, num("abs", v))
        return True, None, None
    if mn == "adrp":
        got = insn.reloc("R_AARCH64_ADR_GOT_PAGE")
        page = insn.reloc("R_AARCH64_ADR_PREL_PG_HI21", "R_AARCH64_ADR_PREL_PG_HI21_NC")
        set_reg(st, o[0], ("gotpage", got) if got else ("page", page) if page else None)
        return True, None, None
    if mn == "lsr" and len(o) == 3 and o[2].startswith("#") and is_x(o[0]):
        set_reg(st, o[0], vlsr(get(st, o[1]), parse_imm(o[2])))
        return True, None, None
    if mn in ALU:
        set_reg(st, o[0], None)
        return True, None, None

    # Loads and stores.
    if mn in ("ldp", "stp", "ldpsw", "ldnp", "stnp"):
        a, b = o[0], o[1]
        mem = o[2]
        post = o[3] if len(o) > 3 else None
        width = reg_of(a)[2] if mn != "ldpsw" else 4
        addr, wb = address(st, mem if post is None else mem, insn, 2 * width)
        if mn.startswith("st"):
            store(st, addr, width, content(st, a, width))
            store(st, vadd(addr, width) if is_num(addr) else addr, width, content(st, b, width))
        else:
            va = load(st, addr, width)
            vb = load(st, vadd(addr, width) if is_num(addr) else None, width)
            set_reg(st, a, va)
            set_reg(st, b, vb)
        writeback(st, mem, wb, post, insn)
        return True, None, None
    base = mn
    if base in LOADS or base in STORES:
        t = o[0]
        mem = o[1]
        post = o[2] if len(o) > 2 else None
        width = (LOADS if base in LOADS else STORES)[base] or reg_of(t)[2]
        addr, wb = address(st, mem, insn, width)
        if base in STORES:
            store(st, addr, width, content(st, t, width))
        else:
            got = insn.reloc("R_AARCH64_LD64_GOT_LO12_NC")
            bv = st.regs.get(reg_of(mem.strip("[]!").split(",")[0])[1])
            if got and base == "ldr" and width == 8 and bv == ("gotpage", got):
                # A GOT load: a 64-bit ldr through the page of the same slot, only.
                set_reg(st, t, ("fn", got[0]))
            elif got:
                set_reg(st, t, None)
            elif addr is not None and addr[0] == "glob":
                set_reg(st, t, None)
            else:
                v = load(st, addr, width)
                set_reg(st, t, v if width == 8 else None)
        writeback(st, mem, wb, post, insn)
        return True, None, None
    raise ValueError("unknown instruction")


def content(st, op, width):
    """What a store of register `op` writes, as a tracked word (8 bytes only)."""
    if width != 8:
        return None
    r = reg_of(op)
    if r is None or r[0] == "fp":
        return None
    if r[0] == "zr":
        return num("abs", 0)
    return st.regs.get(r[1])


def writeback(st, mem, wb, post, insn):
    if wb is not None:
        st.regs[wb[0]] = wb[1]
    if post is not None:
        base = reg_of(mem.strip("[]").split(",")[0])
        st.regs[base[1]] = vadd(st.regs.get(base[1]), parse_imm(post))


# ---------------------------------------------------------------------------------------------
# Unwind rows
# ---------------------------------------------------------------------------------------------

def reg_name(col):
    return {31: "sp", RA_COL: "x30"}.get(col, f"x{col}")


# The augmentation string of each FDE's CIE, by the FDE's offset in `.eh_frame` (set by
# `raw_rows`): a `B` says the return address is signed with key B (`.cfi_b_key_frame`).
FDE_AUG = {}
# The operations this script does not accept, by the FDE's offset (set by `raw_rows`): (address
# or "CIE", operation, why). Those on RA_SIGN_STATE (column 34) other than
# DW_CFA_AARCH64_negate_ra_state, and every operation it does not model (with or without a
# register operand: DW_CFA_AARCH64_negate_ra_state_with_pc, an expression, a user-defined op
# readelf prints as `DW_CFA_???`). Each is an error wherever it is, so that a later operation
# (a negation after a restore, a CFA definition at the same address) cannot hide it from the
# rows.
FDE_BADOPS = {}
# The operations `raw_rows` models; any other is in FDE_BADOPS.
MODELLED_OPS = {"nop", "def_cfa", "def_cfa_offset", "def_cfa_register", "offset",
                "offset_extended", "offset_extended_sf", "restore", "restore_extended",
                "undefined", "same_value", "AARCH64_negate_ra_state", "GNU_window_save",
                "remember_state", "restore_state"}
# Each function's dynamic allocations' descents (set by `check_function`): (address, whether
# its probe loop is entered).
DESCENTS = {}


def raw_rows(text):
    """The rows of `readelf --debug-dump=frames`, of `.eh_frame` only: a list of FDEs
    [lo, hi, racol, rows, undefs, offset], offset the FDE's in `.eh_frame`, undefs the (address
    or "CIE", column) of every explicit DW_CFA_undefined that applies, rows a
    list of (loc, row), a row {"CFA": (reg, off) or "?", reg: rule}, with the rules ("c", n)
    for a register saved at CFA - n, "undef" for DW_CFA_undefined, "same" for
    DW_CFA_same_value, and "?" for anything else; a register with no rule (the CIE default, or a
    rule removed by DW_CFA_restore) is absent."""
    cies, fdes, cur, section = {}, [], None, None

    def snap(st):
        row = {"CFA": st["cfa"]}
        row.update(st["regs"])
        return row

    for line in text.splitlines():
        m = re.match(r"^Contents of the (\S+) section:", line)
        if m:
            # Only the runtime unwind table counts: rows from .debug_frame are not used.
            section, cur = m.group(1), None
            continue
        if section != ".eh_frame":
            continue
        m = re.match(r"^([0-9a-f]+) [0-9a-f]+ [0-9a-f]+ CIE", line)
        if m:
            cur = {"kind": "cie", "st": {"cfa": "?", "regs": {}}, "racol": None, "undefs": [],
                   "badops": []}
            cies[int(m.group(1), 16)] = cur
            continue
        m = re.search(r"^([0-9a-f]+) .*FDE cie=([0-9a-f]+) pc=([0-9a-f]+)\.\.([0-9a-f]+)", line)
        if m:
            off = int(m.group(1), 16)
            m = re.search(r"FDE cie=([0-9a-f]+) pc=([0-9a-f]+)\.\.([0-9a-f]+)", line)
            cie = cies.get(int(m.group(1), 16))
            init = cie["st"] if cie else {"cfa": "?", "regs": {}}
            lo = int(m.group(2), 16)
            st = {"cfa": init["cfa"], "regs": dict(init["regs"])}
            cur = {"kind": "fde", "st": st, "init": init, "stack": [], "loc": lo,
                   "racol": cie["racol"] if cie else None, "rows": [],
                   "undefs": [("CIE", col) for _, col in (cie["undefs"] if cie else [])]}
            cur["rows"].append((lo, snap(st)))
            FDE_AUG[off] = cie.get("aug", "") if cie else "?"
            cur["badops"] = FDE_BADOPS[off] = [("CIE", o, w)
                                               for _, o, w in (cie["badops"] if cie else [])]
            fdes.append([lo, int(m.group(3), 16), cur["racol"], cur["rows"], cur["undefs"], off])
            continue
        m = re.match(r'^\s+Augmentation:\s+"([^"]*)"', line)
        if m and cur is not None and cur["kind"] == "cie":
            cur["aug"] = m.group(1)
            continue
        m = re.match(r"^\s+Return address column:\s+(\d+)", line)
        if m and cur is not None and cur["kind"] == "cie":
            cur["racol"] = int(m.group(1))
            continue
        if cur is None or not re.match(r"^\s+DW_CFA_", line):
            continue
        at = cur["loc"] if cur["kind"] == "fde" else "CIE"
        m = re.match(r"^\s+DW_CFA_(\w+)(?::\s*(.*))?$", line)
        if not m:
            # An operation readelf does not name (`DW_CFA_??? (User defined ...)`).
            cur["badops"].append((at, line.strip(), "an operation this script does not model"))
            cur["st"]["cfa"] = "?"
            continue
        op, arg = m.group(1), (m.group(2) or "")
        st = cur["st"]
        col = re.match(r"r(\d+)", arg)
        col = int(col.group(1)) if col else None
        if op.startswith("advance_loc"):
            cur["loc"] = int(re.search(r"to ([0-9a-f]+)", arg).group(1), 16)
            continue
        if op == "nop":
            continue
        if col == RA_STATE_COL and op not in ("AARCH64_negate_ra_state", "GNU_window_save"):
            # Only the negation is emitted for RA_SIGN_STATE: libgcc aborts on, or misreads, a
            # restore (to the CIE's rule), an offset or any other rule for it.
            cur["badops"].append((at, f"DW_CFA_{op}", "of RA_SIGN_STATE (r34): only "
                                  "DW_CFA_AARCH64_negate_ra_state may change it"))
            st["regs"][col] = "?"
            continue
        if op not in MODELLED_OPS:
            # (Before a CFA definition at the same address could make the rows look right.)
            cur["badops"].append((at, f"DW_CFA_{op}", "an operation this script does not model"))
        if op == "def_cfa":
            mm = re.match(r"r(\d+) \(\w+\) ofs (\d+)", arg)
            st["cfa"] = (int(mm.group(1)), int(mm.group(2))) if mm else "?"
        elif op == "def_cfa_offset":
            st["cfa"] = (st["cfa"][0], int(arg)) if st["cfa"] != "?" else "?"
        elif op == "def_cfa_register":
            st["cfa"] = (col, st["cfa"][1]) if st["cfa"] != "?" else "?"
        elif op in ("offset", "offset_extended", "offset_extended_sf"):
            mm = re.search(r"at cfa(-?\d+)", arg)
            st["regs"][col] = ("c", -int(mm.group(1))) if mm else "?"
        elif op in ("restore", "restore_extended"):
            init = cur.get("init", {"regs": {}})["regs"]
            if col in init:
                st["regs"][col] = init[col]
            else:
                st["regs"].pop(col, None)
        elif op == "undefined":
            # Always an error, wherever it is (at an unreachable address, on any register, or
            # undone at the same address by a restore, so no row shows it): recorded here.
            st["regs"][col] = "undef"
            cur["undefs"].append((cur["loc"] if cur["kind"] == "fde" else "CIE", col))
        elif op == "same_value":
            st["regs"][col] = "same"
        elif op in ("AARCH64_negate_ra_state", "GNU_window_save"):
            # (0x2d, which readelf before binutils 2.31 names after SPARC's window save.)
            # RA_SIGN_STATE toggled (remember_state and restore_state save and restore it with
            # the other columns, as libgcc's do).
            ra = st["regs"].get(RA_STATE_COL, ("ra_state", 0))
            st["regs"][RA_STATE_COL] = ("ra_state", 1 - ra[1]) if ra[0] == "ra_state" else "?"
        elif op == "remember_state":
            cur["stack"].append({"cfa": st["cfa"], "regs": dict(st["regs"])})
            continue
        elif op == "restore_state":
            if cur["stack"]:
                saved = cur["stack"].pop()
                st["cfa"], st["regs"] = saved["cfa"], saved["regs"]
            else:
                st["cfa"] = "?"
        else:
            if col is not None:
                st["regs"][col] = "?"
            else:
                st["cfa"] = "?"
        if cur["kind"] == "fde":
            cur["rows"].append((cur["loc"], snap(st)))
    return fdes


def raw_ops(text):
    """The raw CFA operations of each FDE of `.eh_frame` in `readelf --debug-dump=frames`:
    {FDE offset: [(loc, op)]}, op the operation as readelf prints it without its `DW_CFA_`
    prefix (`def_cfa_offset: 16`, `offset: r29 (x29) at cfa-16`), loc its address (the
    advances themselves are not listed, nor the nops), every operation of the FDE in order,
    so that one no row shows (a state readelf's rows do not model, or one a later operation
    overrides) is still listed."""
    fdes, cur, loc, section = {}, None, 0, None
    for line in text.splitlines():
        m = re.match(r"^Contents of the (\S+) section:", line)
        if m:
            section, cur = m.group(1), None
            continue
        if section != ".eh_frame":
            continue
        m = re.match(r"^([0-9a-f]+) [0-9a-f]+ [0-9a-f]+ (CIE|FDE cie=[0-9a-f]+ pc=([0-9a-f]+)\.\.)", line)
        if m:
            cur = None
            if m.group(3) is not None:
                cur = fdes.setdefault(int(m.group(1), 16), [])
                loc = int(m.group(3), 16)
            continue
        m = re.match(r"^\s+DW_CFA_(\w+)(?::\s*(.*))?$", line)
        if not m or cur is None:
            continue
        op, arg = m.group(1), (m.group(2) or "").strip()
        if op.startswith("advance_loc"):
            loc = int(re.search(r"to ([0-9a-f]+)", arg).group(1), 16)
        elif op != "nop":
            cur.append((loc, f"{op}: {arg}" if arg else op))
    return fdes


def interp_rows(text):
    """The rows of `readelf --debug-dump=frames-interp`, of `.eh_frame` only: {FDE offset:
    [(loc, {column: text})]},
    and the CIE rows by CIE offset. An FDE with no table has an empty list (step 17.0a's quirk:
    it is read as the CIE row at every address)."""
    fdes, cies, cur, cols, cie_of, section, ranges = {}, {}, None, None, {}, None, {}
    for line in text.splitlines():
        m = re.match(r"^Contents of the (\S+) section:", line)
        if m:
            section, cur, cols = m.group(1), None, None
            continue
        if section != ".eh_frame":
            continue
        m = re.match(r"^([0-9a-f]+) [0-9a-f]+ [0-9a-f]+ CIE", line)
        if m:
            cur = ("cie", int(m.group(1), 16))
            cies[cur[1]] = []
            cols = None
            continue
        m = re.search(r"^([0-9a-f]+) .*FDE cie=([0-9a-f]+) pc=([0-9a-f]+)\.\.([0-9a-f]+)", line)
        if m:
            key = int(m.group(1), 16)
            cur = ("fde", key)
            fdes[key] = []
            cie_of[key] = int(m.group(2), 16)
            ranges[key] = (int(m.group(3), 16), int(m.group(4), 16))
            cols = None
            continue
        f = line.split()
        if f and f[0] == "LOC":
            cols = f[1:]
            continue
        if cur is not None and cols is not None and f and re.fullmatch(r"[0-9a-f]+", f[0]):
            row = dict(zip(cols, f[1:]))
            (cies[cur[1]] if cur[0] == "cie" else fdes[cur[1]]).append((int(f[0], 16), row))
    return fdes, cies, cie_of, ranges


def row_at(rows, addr):
    best = None
    for loc, row in rows:
        if loc <= addr:
            best = row
    return best


def raw_as_interp(row, racol):
    """A raw row as frames-interp spells it: CFA `sp+n`/`x29+n`, `c-n`, `u` (the default, an
    explicit DW_CFA_undefined or a restored rule alike), `s` for same_value."""
    out = {}
    cfa = row.get("CFA", "?")
    out["CFA"] = "?" if cfa == "?" else f"{reg_name(cfa[0])}+{cfa[1]}"
    for col, rule in row.items():
        if col == "CFA" or col == RA_STATE_COL:
            # frames-interp does not print RA_SIGN_STATE: the raw stream decides it.
            continue
        name = "ra" if col == racol else reg_name(col)
        out[name] = (f"c-{rule[1]}" if isinstance(rule, tuple) else
                     "s" if rule == "same" else "u" if rule == "undef" else "?")
    return out


def compare_views(raw, interp, racol):
    """The raw row (as frames-interp would print it) against frames-interp's at `addr`; a
    message if they differ. Columns absent from either are `u`."""
    a = raw_as_interp(raw, racol)
    b = dict(interp)
    for k in set(a) | set(b):
        if k == "CFA":
            if a.get(k) != b.get(k):
                return f"CFA {a.get(k)} (frames) but {b.get(k)} (frames-interp)"
        elif a.get(k, "u") != b.get(k, "u"):
            return f"{k} {a.get(k, 'u')} (frames) but {b.get(k, 'u')} (frames-interp)"
    return None


# ---------------------------------------------------------------------------------------------
# The checks
# ---------------------------------------------------------------------------------------------

def check_row(st, row, racol, errors, where, during=""):
    if racol != RA_COL:
        errors.append(f"{where}: return-address column {racol}, not {RA_COL}")
    cfa = row.get("CFA", "?")
    if cfa == "?" or cfa[0] not in (31, 29):
        errors.append(f"{where}: unexpected CFA rule {cfa}")
    else:
        base = st.regs.get("sp" if cfa[0] == 31 else "x29")
        rel = exact(base)
        if rel is None or rel + cfa[1] != 0:
            errors.append(f"{where}: CFA rule {reg_name(cfa[0])}+{cfa[1]} wrong "
                          f"({reg_name(cfa[0])} = {show(base)})")
    ra_state = row.get(RA_STATE_COL, ("ra_state", 0))
    if not (isinstance(ra_state, tuple) and ra_state[0] == "ra_state"):
        errors.append(f"{where}: unexpected rule {ra_state} for column {RA_STATE_COL} "
                      f"(RA_SIGN_STATE)")
        ra_state = ("ra_state", 0)
    for col in list(range(19, 30)) + [RA_COL]:
        reg = reg_name(col)
        name = "ra (x30)" if col == RA_COL else reg
        rule = row.get(col)
        # The value the unwinder takes the rule's location to hold: the register's entry value,
        # and for the return address under RA_SIGN_STATE 1, the return address signed with
        # the CFA as the modifier (which the unwinder authenticates or strips).
        want = ("entry", reg)
        signed_ra = col == RA_COL and ra_state[1] == 1
        if signed_ra:
            want = SIGNED_RA
        what = ("the return address signed with the CFA as the modifier (RA_SIGN_STATE 1)"
                if signed_ra else "its entry value")
        if rule is None or rule == "same":
            if st.regs.get(reg) != want:
                errors.append(f"{where}: {name} has the default rule but {reg} no longer holds "
                              f"{what}{during}: it holds {show(st.regs.get(reg))}")
        elif rule == "undef":
            errors.append(f"{where}: {name}: explicit DW_CFA_undefined (the caller's value is "
                          f"lost)")
        elif isinstance(rule, tuple) and rule[0] == "c":
            if st.mem.get(-rule[1]) != want:
                errors.append(f"{where}: {name} rule c-{rule[1]} wrong: the word at CFA-{rule[1]} "
                              f"may not hold {what}{during}: it holds {show(st.mem.get(-rule[1]))}")
        else:
            errors.append(f"{where}: {name}: unexpected rule {rule}")
    # Any other column (x0-x18, sp, anything else) must have no rule: the frame code describes
    # only the CFA and x19-x30, and a rule elsewhere (say, sp's) is not checked to recover its
    # register's entry value.
    for col in sorted(k for k in row if k not in ("CFA", RA_STATE_COL) and k not in range(19, 31)):
        errors.append(f"{where}: unexpected rule {row[col]} for column {col} "
                      f"({reg_name(col)})")


PAGE = 4096


def probe_loop_at(code, i, relocs=False):
    """Whether code[i:i + 4] is the prologue's probe loop with its head at code[i]:
    `sub sp, sp, #1, lsl #12; ldr xzr, [sp]; sub x16, x16, #1; cbnz x16, <code[i]>`, none of
    them relocated (a relocated immediate is not known until link time), or, with `relocs`, the
    same shape with some of them relocated."""
    if i + 4 > len(code):
        return False
    a, b, c, d = code[i:i + 4]

    def one(op):
        return op.startswith("#") and parse_imm(op) == 1
    return (a.mnem == "sub" and a.ops[:2] == ["sp", "sp"] and len(a.ops) == 4 and
            one(a.ops[2]) and a.ops[3] == "lsl #12" and
            b.mnem == "ldr" and b.ops == ["xzr", "[sp]"] and
            c.mnem == "sub" and c.ops[:2] == ["x16", "x16"] and len(c.ops) == 3 and
            one(c.ops[2]) and
            d.mnem == "cbnz" and d.ops[0] == "x16" and d.target == a.addr and
            bool(a.relocs or b.relocs or c.relocs or d.relocs) == relocs)


def dyn_descent_at(code, i):
    """The address of `.Ldone` if code[i:i + 11] is a dynamic allocation's descent
    (`Frame.dynAlloc`, from `sp = C` to the target `T` in `x16`):
    `sub x17, sp, x16; lsr x16, x17, #12; and x17, x17, #0xfff; cbz x16, .Lrest; <the probe
    loop>; .Lrest: cbz x17, .Ldone; sub sp, sp, x17; ldr xzr, [sp]; .Ldone:`, none of it
    relocated; else None."""
    if i + 11 > len(code):
        return None
    c = code[i:i + 11]
    done = c[10].addr + 4
    ok = (c[0].mnem == "sub" and c[0].ops == ["x17", "sp", "x16", "uxtx"] and
          c[1].mnem == "lsr" and c[1].ops == ["x16", "x17", "#12"] and
          c[2].mnem == "and" and c[2].ops[:2] == ["x17", "x17"] and len(c[2].ops) == 3 and
          c[2].ops[2].startswith("#") and parse_imm(c[2].ops[2]) == PAGE - 1 and
          c[3].mnem == "cbz" and c[3].ops[0] == "x16" and c[3].target == c[8].addr and
          probe_loop_at(code, i + 4) and
          c[8].mnem == "cbz" and c[8].ops[0] == "x17" and c[8].target == done and
          c[9].mnem == "sub" and c[9].ops == ["sp", "sp", "x17", "uxtx"] and
          c[10].mnem == "ldr" and c[10].ops == ["xzr", "[sp]"] and
          not any(x.relocs for x in c))
    return done if ok else None


def dyn_descent_summary(st):
    """The state at `.Ldone` after a dynamic allocation's descent entered in `st` (`sp = C`,
    `x16 = T`): `sp = T` (the distance `C - T` is the loop's pages and the rest), `x16 = 0`, `x17`
    the distance's low 12 bits; facts relative to the current `sp` shifted by the distance when
    it is exact, else dropped. None unless `T` is known relative to the CFA."""
    sp, t = st.regs.get("sp"), st.regs.get("x16")
    if not (is_num(sp, "cfa") and is_num(t, "cfa")):
        return None
    after = st.copy()
    dist = vsum(sp, t, -1)
    after.regs["sp"] = t
    after.regs["x16"] = num("abs", 0)
    after.regs["x17"] = vlow_bits(dist, 12)
    d = exact(dist, "abs")
    if d is not None:
        after.out = {k + d: (v, None if o is None else o + d) for k, (v, o) in st.out.items()}
        after.spo = {r: k + d for r, k in st.spo.items()}
    else:
        after.out, after.spo = {}, {}
    keep_above(after)
    return after


def probe_loop_summary(st, qs):
    """The counted probe loop of `q` pages, `1 <= qlo <= q <= qhi` (`qs = (qlo, qhi)`), entered
    in `st` (`x16 = q`, `sp = X`): the state at its head over every iteration (`sp` in
    `[X - 4096 (qhi - 1), X]`, a multiple of 4096 from `X`; `x16` in `[1, qhi]`), and the state
    after its `cbnz` falls through (`sp = X - 4096 q`, exactly for an exact count, `x16 = 0`).
    Facts relative to the current `sp` are dropped inside the loop, and after it shifted by the
    loop's descent for an exact count, else dropped."""
    sp = st.regs.get("sp")
    if not is_num(sp, "cfa"):
        return None, None
    qlo, qhi = qs
    m = math.gcd(sp[3], PAGE) if sp[3] else PAGE
    head = st.copy()
    head.regs["sp"] = norm("cfa", sp[1] - PAGE * (qhi - 1), sp[2], m, sp[4])
    head.regs["x16"] = norm("abs", 1, qhi, 1, 0)
    head.out, head.spo = {}, {}
    after = st.copy()
    after.regs["x16"] = num("abs", 0)
    if qlo == qhi:
        q = qlo
        after.regs["sp"] = vadd(sp, -PAGE * q)
        after.out = {k + PAGE * q: (v, None if o is None else o + PAGE * q)
                     for k, (v, o) in st.out.items()}
        after.spo = {r: k + PAGE * q for r, k in st.spo.items()}
    else:
        after.regs["sp"] = norm("cfa", sp[1] - PAGE * qhi, sp[2] - PAGE * qlo, m, sp[4])
        after.out, after.spo = {}, {}
    return head, after


def check_function(name, insns, fdes, interp, ctx):
    """The abstract state at every reachable instruction (a forward dataflow fixpoint over
    fall-through and branch edges, joining at merges), then the checks at each of them."""
    errors = []
    if not insns:
        return [f"{name}: no instructions"]
    # The disassembly covers the symbol's whole extent, one word after another (objdump -z: no
    # zero words elided).
    lo_, hi_, sec = ctx.extent
    want = lo_
    for a, _, _, _ in insns:
        if a != want:
            errors.append(f"{name}+{want - lo_:#x}: no instruction disassembled at "
                          f"{want:#x} (next at {a:#x})")
        want = a + 4
    if hi_ is None:
        errors.append(f"{name}: the symbol has no size")
    elif want != hi_:
        errors.append(f"{name}: the disassembly ends at {want:#x}, not at the symbol's end "
                      f"{hi_:#x}")
    fdes_i, cies_i, cie_of, ranges_i = interp
    code = [Insn(a, m, o, r) for a, m, o, r in insns]
    index = {c.addr: i for i, c in enumerate(code)}
    start = code[0].addr

    def where(c):
        return f"{name}+{c.addr - start:#x}"

    # The frame record, if the function stores one: its first instruction, after the entry pad
    # (`bti c`, or the signing `paciasp`) if there is one.
    record = None
    pad = code[0].mnem == "paciasp" or (code[0].mnem, code[0].ops) == ("bti", ["c"])
    first = code[1] if pad and len(code) > 1 else code[0]
    if first.mnem == "stp" and first.ops[:2] == ["x29", "x30"] and \
            re.fullmatch(r"\[sp, #-(\d+)\]!", first.ops[2]) and len(first.ops) == 3:
        record = -int(re.fullmatch(r"\[sp, #-(\d+)\]!", first.ops[2]).group(1)) + 8
    states = {start: entry_state(ctx.result)}
    work = [start]
    steps = 0
    unknown = {}
    # The probe loops (`probe_loop_at`), by their `cbnz`'s address: the state after the loop,
    # from the state entering its head. The dataflow runs each loop once, from its head's
    # summary state (`probe_loop_summary`), and leaves it only by its `cbnz`'s fall-through,
    # in the exit state: a counted loop, not a fixpoint, which would widen `sp` to unbounded.
    # The summary assumes the loop has one entry, the fall-through into its head: every
    # instruction of the loop (`loop_body`, to its `cbnz`) is reached only from the one before
    # it, or, for the head, by the `cbnz`'s back edge. Any other branch into it is an error.
    loop_heads = {code[i].addr: code[i + 3].addr for i in range(len(code))
                  if probe_loop_at(code, i)}
    loop_body = {h + 4 * k: e for h, e in loop_heads.items() for k in range(4)}
    for i in range(len(code)):
        if probe_loop_at(code, i, relocs=True):
            errors.append(f"{where(code[i])}: a probe loop with a relocated instruction (its "
                          f"count is not known before linking; not summarised)")
    # The state entering each loop's head (by its address), joined over the dataflow's updates
    # of that one fall-through edge; the summary and the exit state are recomputed from it.
    loop_entry = {}
    loop_exit = {}
    back_targets = {c.target for c in code if c.target is not None and c.target <= c.addr}
    # The dynamic allocations' descents (`dyn_descent_at`), by their `.Ldone`: the addresses of
    # the descent and the address of its first instruction. Every edge into `.Ldone` from the
    # descent carries its summary (`dyn_descent_summary`) of the state at that instruction,
    # which keeps `sp = T` exactly (the dataflow's own state there only bounds the loop's pages
    # and the rest apart, losing that they add up to the distance).
    # The summary assumes the descent has one entry, the fall-through into its first instruction:
    # a branch from outside into any other of its instructions (or to `.Ldone`) is an error, and
    # that descent is not summarised.
    descents = {}
    for i in range(len(code)):
        done = dyn_descent_at(code, i)
        if done is None:
            continue
        inside = {code[i + k].addr for k in range(11)}
        bad = [x for x in code if x.addr not in inside and x.target is not None and
               (x.target in inside - {code[i].addr} or x.target == done)]
        for x in bad:
            errors.append(f"{where(x)}: a branch into the dynamic allocation's descent at "
                          f"{name}+{x.target - start:#x} (its only entry is the fall-through into "
                          f"{name}+{code[i].addr - start:#x})")
        if not bad:
            descents[done] = (code[i].addr, inside)
    while work:
        steps += 1
        if steps > 200000:
            errors.append(f"{name}: dataflow did not converge")
            break
        addr = work.pop()
        c = code[index[addr]]
        st = states[addr].copy()
        try:
            falls, target, call = step(st, c, ctx, [], "")
        except Unknown as e:
            unknown[addr] = str(e)
            continue
        if call is not None:
            call_effects(st, call[1], ctx)
        keep_above(st)
        succs = []
        if falls:
            i = index[addr] + 1
            if i < len(code):
                succs.append((code[i].addr, False))
            else:
                errors.append(f"{where(c)}: falls off the end of the function")
        if target is not None:
            if target in index:
                succs.append((target, True))
            else:
                errors.append(f"{where(c)}: branch out of the function ({c.raw})")
        if addr in loop_exit:
            # A probe loop's `cbnz`: out by the fall-through only, in the loop's exit state.
            succs = [(t, b) for t, b in succs if not b]
            st = loop_exit[addr]
        for t, branch in succs:
            st_t = refine_edge(st, c, branch)
            if st_t is None:
                continue
            if t in descents and addr in descents[t][1]:
                st_t = dyn_descent_summary(states[descents[t][0]])
                if st_t is None:
                    ent = states[descents[t][0]]
                    errors.append(f"{name}+{t - start:#x}: a dynamic allocation's descent "
                                  f"entered with x16 = {show(ent.regs.get('x16'))} and sp = "
                                  f"{show(ent.regs.get('sp'))}, not known relative to the CFA")
                    continue
            if branch and t in loop_body and loop_body[t] != addr:
                errors.append(f"{where(c)}: a branch into the probe loop at "
                              f"{name}+{t - start:#x} (its only entry is the fall-through "
                              f"into its head)")
                continue
            if t in loop_heads and not branch:
                # Entering a probe loop (its one entry, joined over the dataflow's updates):
                # the count must be known, exactly (the prologue's) or within finite bounds
                # of at least 1 (a dynamic allocation's, `Frame.dynAlloc`, after its `cbz`).
                ent = st_t if t not in loop_entry else loop_entry[t].join(st_t, widen=False)
                loop_entry[t] = ent
                qv = ent.regs.get("x16")
                q = ((int(qv[1]), int(qv[2])) if is_num(qv, "abs") and qv[1] >= 1 and
                     qv[2] != INF else None)
                head, after = probe_loop_summary(ent, q) if q is not None else (None, None)
                if head is None:
                    errors.append(f"{name}+{t - start:#x}: a probe loop entered with x16 = "
                                  f"{show(ent.regs.get('x16'))} and sp = "
                                  f"{show(ent.regs.get('sp'))}, not a known count and sp")
                    continue
                e = loop_heads[t]
                if e not in loop_exit or not loop_exit[e].same(after):
                    loop_exit[e] = after
                    # The revised exit leaves by the `cbnz` again.
                    if e in states:
                        work.append(e)
                st_t = head
            old = states.get(t)
            # Joins widen only at the target of a backward branch, which every cycle has, so the
            # dataflow converges; elsewhere they take the hull (the paths of a dynamic
            # allocation meet with different bounds on sp).
            new = st_t if old is None else old.join(st_t, widen=t in back_targets)
            if old is None or not new.same(old):
                states[t] = new
                work.append(t)
    # Each recognised descent, and whether its probe loop was reached (with a count of at least
    # 1, else an error above): `check_forms` requires a descent of every dynamic function, and a
    # reached probe loop of one whose allocation is of at least a page.
    DESCENTS[name] = [(a, code[index[a] + 4].addr in loop_entry) for a, _ in descents.values()]
    # Every word of the function is an instruction this script interprets, reachable or not
    # (no data in a frame body).
    for c in code:
        if c.addr not in states:
            try:
                step(entry_state(), c, ctx, [], "")
            except Unknown as e:
                unknown[c.addr] = f"{e} (unreachable)"
    for addr, msg in sorted(unknown.items()):
        errors.append(f"{name}+{addr - start:#x}: {msg}")
    # Only FDEs of the function's own section (by their relocation) count.
    fdes = [f for f in fdes if f[6] in (sec, "*")]
    end = hi_ if hi_ is not None else code[-1].addr + 4
    over = [f for f in fdes if f[0] < end and start < f[1]]
    if len(over) > 1:
        errors.append(f"{name}: {len(over)} FDEs overlap the function: " +
                      ", ".join(f"{f[0]:#x}..{f[1]:#x}" for f in over))
    fde = next((f for f in fdes if f[0] <= start < f[1]), None)
    if fde is None:
        return errors + [f"{name}: no FDE covers the function"]
    lo, hi, racol, rows, undefs, foff, _ = fde
    # The key the unwinder authenticates a signed return address with is the CIE's: A, unless
    # its augmentation has `B`. The signing this script models is `paciasp`, key A.
    if "B" in FDE_AUG.get(foff, "") and any(c.mnem in ("paciasp", "autiasp", "retaa")
                                             for c in code):
        errors.append(f"{name}: the CIE's augmentation {FDE_AUG[foff]!r} selects key B, but the "
                      f"function signs its return address with key A (paciasp)")
    for loc, op, why in FDE_BADOPS.get(foff, []):
        at = f"{name}+{loc - start:#x}" if loc != "CIE" else f"{name} (in the CIE)"
        errors.append(f"{at}: {op} in the raw stream: {why}")
    for loc, col in undefs:
        at = f"{name}+{loc - start:#x}" if loc != "CIE" else f"{name} (in the CIE)"
        errors.append(f"{at}: explicit DW_CFA_undefined of r{col} (in the raw stream)")
    if lo != start:
        errors.append(f"{name}: the FDE starts at {lo:#x}, not at the function ({start:#x})")
    irows = fdes_i.get(foff)
    if foff in ranges_i and ranges_i[foff] != (lo, hi):
        ilo, ihi = ranges_i[foff]
        errors.append(f"{name}: frames and frames-interp disagree on the FDE's range: "
                      f"{lo:#x}..{hi:#x} (frames) but {ilo:#x}..{ihi:#x} (frames-interp)")
    if irows is None:
        errors.append(f"{name}: frames-interp has no FDE at .eh_frame+{foff:#x}")
    elif not irows:
        irows = cies_i.get(cie_of.get(foff), [])
    for c in code:
        w = where(c)
        if not lo <= c.addr < hi:
            errors.append(f"{w}: no unwind row (outside the FDE {lo:#x}..{hi:#x})")
            continue
        row = row_at(rows, c.addr)
        if irows is not None:
            msg = compare_views(row, row_at(irows, c.addr) or {}, racol)
            if msg:
                errors.append(f"{w}: frames and frames-interp disagree: {msg}")
        if c.addr not in states:
            continue
        st = states[c.addr]
        sp = st.regs.get("sp")
        if not is_num(sp, "cfa"):
            errors.append(f"{w}: sp is not known relative to the CFA ({show(sp)})")
        elif not aligned(sp, 16):
            errors.append(f"{w}: sp is not 16-byte aligned (sp = {show(sp)})")
        check_row(st, row, racol, errors, w)
        # The return address's lifetime, independently of the CFI: x30 holds it, or the frame
        # record's x30 word does (the record is the function's first instruction,
        # `stp x29, x30, [sp, #-n]!`, at CFA - n); nowhere else.
        if not is_ra(st.regs.get("x30")) and (record is None or not is_ra(st.mem.get(record))):
            errors.append(f"{w}: x30 does not hold the return address, and " +
                          ("the frame has no record" if record is None
                           else f"neither does the frame record's word at CFA{record:+d}"))
        # While the record may be live (stored, and not yet deallocated on some path into
        # here: its word at or above sp's lower bound), its x30 word holds the return address,
        # whether or not x30 does too.
        if record is not None and is_num(sp, "cfa") and sp[1] <= record and \
                not is_ra(st.mem.get(record)):
            errors.append(f"{w}: the frame record's x30 word at CFA{record:+d} does not hold "
                          "the return address while the record is live")
        rule = row.get(RA_COL)
        if isinstance(rule, tuple) and rule[0] == "c" and -rule[1] != record:
            errors.append(f"{w}: ra (x30) rule c-{rule[1]}: saved outside the frame record")
        if c.addr in unknown:
            continue
        after = st.copy()
        try:
            _, _, call = step(after, c, ctx, errors, w)
        except Unknown:
            continue
        if call is not None:
            # The row at the call is also the callee's caller row: check it with x30
            # overwritten by the call (and the callee's stack arguments its own).
            during = st.copy()
            during.regs["x30"] = None
            spec = ctx.spec_of(call[1])
            frame_pointers(st, spec, errors, w)
            callee_writes(during, spec)
            check_row(during, row, racol, errors, w, " (during the call)")
        if c.mnem == "retaa" and auth(st.regs.get("x30"), sp) != ENTRY_RA:
            errors.append(f"{w}: retaa with x30 = {show(st.regs.get('x30'))} and sp = {show(sp)}: "
                          f"does not authenticate to the entry return address")
        if c.mnem in ("ret", "retaa"):
            if c.mnem == "ret" and not st.holds("x30"):
                errors.append(f"{w}: ret with x30 = {show(st.regs.get('x30'))}, not the entry "
                              f"return address")
            if exact(sp) != 0:
                errors.append(f"{w}: ret with sp = {show(sp)}, not the entry sp")
            for r in CALLEE_SAVED:
                if not st.holds(r):
                    errors.append(f"{w}: ret with {r} not restored")
    return errors


def dests(mnem, ops):
    """The general registers an instruction writes, as x-names: every destination (both of a
    pair, the status register of a store-exclusive, the result of an atomic), a written-back
    base, and for a call x16, x17 (a veneer may clobber them) and x30. Branches, compares and
    plain stores write none (their writeback aside)."""
    o = [x.strip() for x in re.split(r",(?![^\[]*\])", ops)] if ops else []

    def x(r):
        r = r.strip()
        return "x" + r[1:] if re.fullmatch(r"[wx]\d+", r) else r
    out = set()
    m = mnem
    if m in ("bl", "blr", "blraa", "blrab", "blraaz", "blrabz"):
        return {"x16", "x17", "x30"}
    base = re.search(r"\[\s*([wx]\d+|sp)\b[^\]]*\](!|\s*,)", ops or "")
    if base and (base.group(2) == "!" or re.search(r"\],\s*#?-?\w", ops)):
        out.add(x(base.group(1)))
    if re.match(r"^(pac|aut)i[ab]", m):                # PAuth: in place
        if m.endswith("1716"):
            return out | {"x17"}
        if m.endswith(("sp", "z")) and not o:
            return out | {"x30"}
        return out | ({x(o[0])} if o else set())
    if m.startswith(("b", "cb", "tb", "ret", "cmp", "cmn", "tst", "ccmp", "ccmn", "prfm",
                     "hint", "nop", "brk", "udf", "msr", "dmb", "dsb", "isb")) and \
            not m.startswith(("bic", "bfi", "bfx", "bfm")):
        return out
    if re.match(r"^st(l|n)?(x|ax)?r[bh]?$|^st[l]?xp$|^stlxp$", m):
        if "x" in m.replace("st", "", 1)[:3]:      # stxr/stlxr/stxp: the status register
            out.add(x(o[0]))
        return out
    if m.startswith("st"):                          # str, stur, stp, stnp, ...: no destination
        return out
    if re.match(r"^ld(n?p|psw|xp|axp)$", m) or m in ("casp", "caspa", "caspl", "caspal"):
        out |= {x(o[0]), x(o[1])}
    elif re.match(r"^(swp|ld(add|clr|eor|set|smax|smin|umax|umin))", m):
        out.add(x(o[1]))
    elif o:
        out.add(x(o[0]))
    return out


def check_forms(funcs, forms):
    """The forms each function was asked for (`--forms FILE`: lines `NAME bti=B pac=P
    protector=R dynamic=D`), against its instructions: the entry pad (`paciasp` first when
    signed, else `bti c` first with `bti=1`, else neither); the signing (`pac=1`: every return
    an `autiasp; ret`, `pac=2`: every return a `retaa`, `pac=0`: no PAuth instruction, and with
    `paciasp` only first); with the protector, a call of `__stack_chk_fail` between each return
    and the one before it (or the entry), and none without; with both, the canary at `x29 - 8`
    (`canary_dyn`): one store `stur x17, [x29, #-8]`, and for each return the guard comparison
    of its check (the last such call before it: `cmp x17, x16; mov; mov; b.eq` just before the
    call) compares the `x17` of a load `ldur x17, [x29, #-8]` (the nearest write of `x17` before
    the comparison, after the previous return); with a dynamic area, an allocation's
    descent (`dyn_descent_at`, summarised by `check_function`, which runs first), and none
    without (no `sub sp, sp, x17`); with `pages=1` (an allocation of at least a page), a descent
    whose probe loop is reached, with a count of at least 1; with `returns=N`, exactly N returns;
    with `call=C`, the helper call's form: none (0), one direct `bl` of a helper and no GOT
    reference or `blr` (1), or one `adrp`/`ldr` pair of a helper's GOT slot and one `blr` of the
    loaded register, and no direct call (2). The write of `x17` that feeds a comparison is found
    with `dests`: every register an instruction writes. Every function must have a line."""
    errors = []
    for name in sorted(funcs, key=lambda n: (len(n), n)):
        want = forms.get(name)
        if want is None:
            errors.append(f"{name}: form: no line in the forms file")
            continue
        ins = [(m, o.strip(), r) for _, m, o, r in funcs[name]]
        mn = [m for m, _, _ in ins]
        bad = []
        first = ins[0][:2] if ins else ("", "")
        if want["pac"]:
            if first[0] != "paciasp":
                bad.append(f"signed (pac={want['pac']}) but the first instruction is not paciasp")
        elif want["bti"]:
            if first != ("bti", "c"):
                bad.append("BTI-padded but the first instruction is not bti c")
        elif first[0] in ("bti", "paciasp"):
            bad.append(f"no entry pad asked for, but the function starts with {first[0]}")
        if mn[1:].count("paciasp") or (not want["pac"] and mn[:1] == ["paciasp"]):
            bad.append("a paciasp not asked for")
        rets = [k for k, m in enumerate(mn) if m in ("ret", "retaa", "retab")]
        if not rets:
            bad.append("no return")
        for k in rets:
            m = mn[k]
            if want["pac"] == 1 and not (m == "ret" and k > 0 and mn[k - 1] == "autiasp"):
                bad.append(f"a return ({m}) at +{4 * k:#x} not by autiasp; ret")
            if want["pac"] == 2 and m != "retaa":
                bad.append(f"a return ({m}) at +{4 * k:#x} not by retaa")
            if want["pac"] == 0 and m != "ret":
                bad.append(f"a return ({m}) at +{4 * k:#x} in an unsigned function")
        if want["pac"] != 1 and "autiasp" in mn:
            bad.append("an autiasp not asked for")
        chk = [k for k, (m, _, r) in enumerate(ins) if m == "bl" and
               any(t == "R_AARCH64_CALL26" and sy == "__stack_chk_fail" for t, sy, _ in r)]
        if want["protector"]:
            prev = -1
            for k in rets:
                if not any(prev < j < k for j in chk):
                    bad.append(f"protected, but no __stack_chk_fail check before the return at "
                               f"+{4 * k:#x}")
                prev = k
        elif chk:
            bad.append("a __stack_chk_fail call in an unprotected function")
        if want["protector"] and want["dynamic"]:
            # A protected dynamic frame's canary is at x29 - 8, wherever the blocks put sp.
            def at_fp(m):
                return [k for k, (mm, o, _) in enumerate(ins) if mm == m and
                        o.replace(" ", "") == "x17,[x29,#-8]"]
            stores, loads = at_fp("stur"), at_fp("ldur")
            if len(stores) != 1:
                bad.append(f"protected dynamic, but {len(stores)} canary stores at x29 - 8 "
                           f"(stur x17, [x29, #-8]), not one")
            def writes(i, reg):
                return reg in dests(*ins[i][:2])

            def compares_canary(j, prev):
                # cmp x17, x16 (or subs xzr, x17, x16); the two clearing movs; b.eq; then the call.
                if j < 4 or mn[j - 1] != "b.eq":
                    return False
                m, o, _ = ins[j - 4]
                o = o.replace(" ", "")
                if not ((m == "cmp" and o == "x17,x16") or (m == "subs" and o == "xzr,x17,x16")):
                    return False
                for i in range(j - 5, prev, -1):
                    if writes(i, "x17"):
                        return i in loads
                return False
            prev = -1
            for k in rets:
                calls = [j for j in chk if prev < j < k]
                if calls and not compares_canary(calls[-1], prev):
                    bad.append(f"protected dynamic, but the guard comparison of the check of the "
                               f"return at +{4 * k:#x} does not compare the canary loaded from "
                               f"x29 - 8 (ldur x17, [x29, #-8])")
                prev = k
        if "returns" in want and len(rets) != want["returns"]:
            bad.append(f"{len(rets)} returns, not the {want['returns']} asked for")
        if "call" in want:
            # The helper call's form: none (0), a direct bl (1), or through its GOT slot (2:
            # adrp xN, :got:frames_helperK; ldr xN, [xN, :got_lo12:frames_helperK]; ...; blr xN).
            def helper_relocs(kind):
                return [k for k, (_, _, r) in enumerate(ins) if any(
                    t == kind and sy.startswith("frames_helper") for t, sy, _ in r)]
            direct = helper_relocs("R_AARCH64_CALL26") + helper_relocs("R_AARCH64_JUMP26")
            page, lo = helper_relocs("R_AARCH64_ADR_GOT_PAGE"), helper_relocs(
                "R_AARCH64_LD64_GOT_LO12_NC")
            blrs = [k for k, (m, _, _) in enumerate(ins) if m == "blr"]
            c = want["call"]
            if c == 0 and (direct or page or lo or blrs):
                bad.append("a helper call in a leaf")
            if c == 1 and (len(direct) != 1 or page or lo or blrs):
                bad.append(f"a direct call asked for, but {len(direct)} direct calls of a helper, "
                           f"{len(page)} GOT references, {len(blrs)} blr")
            if c == 2:
                ok = len(direct) == 0 and len(page) == 1 and len(lo) == 1 and lo[0] > page[0]
                if ok:
                    reg = ins[lo[0]][1].split(",")[0].strip()
                    ok = ins[lo[0]][0] == "ldr" and \
                        ins[page[0]][1].split(",")[0].strip() == reg and \
                        [k for k in blrs if k > lo[0] and ins[k][1].strip() == reg] != [] and \
                        len(blrs) == 1
                if not ok:
                    bad.append(f"a call through the GOT asked for, but {len(page)} GOT page and "
                               f"{len(lo)} GOT slot references to a helper, {len(blrs)} blr "
                               f"(through the loaded slot), {len(direct)} direct calls")
        descents = sum(1 for m, o, _ in ins if m == "sub" and o.replace(" ", "") in
                       ("sp,sp,x17", "sp,sp,x17,uxtx"))
        rec = DESCENTS.get(name, [])
        if want["dynamic"] and not rec:
            bad.append("dynamic, but no allocation's descent (Frame.dynAlloc's, summarised)")
        if want.get("pages") and not any(probed for _, probed in rec):
            bad.append("an allocation of at least a page, but no descent's probe loop is "
                       "reached with a count of at least 1")
        if not want["dynamic"] and descents:
            bad.append("an allocation's descent in a function without a dynamic area")
        errors += [f"{name}: form: {b}" for b in bad]
    for name in sorted(set(forms) - set(funcs)):
        errors.append(f"{name}: form: in the forms file, but not a function of the object")
    return errors


def read_forms(path):
    forms = {}
    with open(path) as f:
        for line in f:
            w = line.split()
            if w:
                forms[w[0]] = {k: int(v) for k, v in (x.split("=") for x in w[1:])}
    return forms


def check(obj, select, callees, interp_file=None, frames_file=None, expect=None, results=None,
          names=None, forms=None):
    """`expect`: the number of functions there must be, gen_f0 .. gen_f<expect - 1>; `names`:
    the set of their names instead. `callees` and `results` as for `Ctx`."""
    errors = []
    extents = function_extents(obj, select, errors)
    if expect is not None or names is not None:
        want = set(names) if names is not None else {f"gen_f{i}" for i in range(expect)}
        for name in sorted(want - set(extents)):
            errors.append(f"{name}: expected, but not a function of the object")
        for name in sorted(set(extents) - want):
            errors.append(f"{name}: not one of the {len(want)} expected functions")
    funcs = disassemble(obj, extents)
    fdes = raw_rows(open(frames_file).read() if frames_file else
                    run(["readelf", "--debug-dump=frames", obj]))
    itext = open(interp_file).read() if interp_file else \
        run(["readelf", "--debug-dump=frames-interp", obj])
    interp = interp_rows(itext)
    # Each FDE's section, from its pc_begin relocation. An FDE without one (none in an object
    # `as` writes) is an error, and is taken to cover its range in every section.
    SYM_SIZES.clear()
    SYM_SIZES.update({n: size for n, _, size, _, ndx in symbols(obj) if ndx is not None and size})
    fsecs = fde_sections(obj)
    for f in fdes:
        if f[5] not in fsecs:
            errors.append(f"the FDE at .eh_frame+{f[5]:#x} has no pc relocation")
        f.append(fsecs.get(f[5], "*"))
    # The two views list the same FDEs (by offset in .eh_frame).
    raw_offs, interp_offs = {f[5] for f in fdes}, set(interp[0])
    for off in sorted(interp_offs - raw_offs):
        errors.append(f"frames-interp has an FDE at .eh_frame+{off:#x} that frames does not")
    for off in sorted(raw_offs - interp_offs):
        errors.append(f"frames has an FDE at .eh_frame+{off:#x} that frames-interp does not")
    spans = sorted((f[6], f[0], f[1]) for f in fdes)
    for (s0, a0, a1), (s1, b0, b1) in zip(spans, spans[1:]):
        if b0 < a1 and (s0 == s1 or "*" in (s0, s1)):
            errors.append(f"FDEs {a0:#x}..{a1:#x} and {b0:#x}..{b1:#x} of {s1} overlap")
    for name in sorted(set(extents) - set(funcs)):
        errors.append(f"{name}: selected but not disassembled")
    DESCENTS.clear()
    for name in sorted(funcs, key=lambda n: (len(n), n)):
        ctx = Ctx(name, callees, results)
        ctx.extent = extents[name]
        errors += check_function(name, funcs[name], fdes, interp, ctx)
    if forms is not None:
        errors += check_forms(funcs, forms)
    return len(funcs), errors


# ---------------------------------------------------------------------------------------------
# Self-tests
# ---------------------------------------------------------------------------------------------

# Frames written as `Frame.function` emits them (AArch64Asm/Frame/Code.lean), each the function
# `gen_f0`, between `.cfi_startproc` and `.cfi_endproc`.

# twoStep with a frame pointer, x19 and x20 saved, a 32-byte body, an early return, a call
# with one stack argument through the GOT, and a direct call.
TWO_STEP = """
	stp x29, x30, [sp, #-32]!
	.cfi_def_cfa_offset 32
	.cfi_offset 29, -32
	.cfi_offset 30, -24
	stp x19, x20, [sp, #16]
	.cfi_offset 19, -16
	.cfi_offset 20, -8
	add x29, sp, #0
	.cfi_def_cfa 29, 32
	sub sp, sp, #32
	movz x19, #1
	movz x20, #2
	cbz x0, .Lcont
	.cfi_remember_state
	add sp, sp, #32
	ldp x19, x20, [sp, #16]
	.cfi_restore 19
	.cfi_restore 20
	ldp x29, x30, [sp], #32
	.cfi_restore 30
	.cfi_restore 29
	.cfi_def_cfa 31, 0
	ret
	.cfi_restore_state
.Lcont:
	strb w9, [sp, #20]
	movz x9, #7
	str x9, [sp]
	adrp x16, :got:frames_helper1
	ldr x16, [x16, :got_lo12:frames_helper1]
	cbz x16, .Lskip
	blr x16
.Lskip:
	bl frames_helper0
	brk #0x7a1
	add sp, sp, #32
	ldp x19, x20, [sp, #16]
	.cfi_restore 19
	.cfi_restore 20
	ldp x29, x30, [sp], #32
	.cfi_restore 30
	.cfi_restore 29
	.cfi_def_cfa 31, 0
	ret
"""

# onePush without a frame pointer: the record at the bottom, a 16-byte body above it.
ONE_PUSH = """
	stp x29, x30, [sp, #-32]!
	.cfi_def_cfa_offset 32
	.cfi_offset 29, -32
	.cfi_offset 30, -24
	movz x9, #5
	str x9, [sp, #16]
	bl frames_helper0
	ldp x29, x30, [sp], #32
	.cfi_restore 30
	.cfi_restore 29
	.cfi_def_cfa_offset 0
	ret
"""

# A recordless leaf (noRecord): x19 saved, a general-purpose save area (NGRN 6), a body.
NO_RECORD = """
	sub sp, sp, #32
	.cfi_def_cfa_offset 32
	str x19, [sp, #8]
	.cfi_offset 19, -24
	stp x6, x7, [sp, #16]
	sub sp, sp, #16
	.cfi_def_cfa_offset 48
	movz x19, #3
	strb w9, [sp, #3]
	udf #0x7a2
	add sp, sp, #16
	.cfi_def_cfa_offset 32
	ldr x19, [sp, #8]
	.cfi_restore 19
	add sp, sp, #32
	.cfi_def_cfa_offset 0
	ret
"""

# realigned to 64 bytes, x19 saved, the body addressed from sp (an interval), a frame of more
# than 2^24 bytes allocated through x16 in a second function would not change the shape.
REALIGNED = """
	stp x29, x30, [sp, #-32]!
	.cfi_def_cfa_offset 32
	.cfi_offset 29, -32
	.cfi_offset 30, -24
	str x19, [sp, #24]
	.cfi_offset 19, -8
	add x29, sp, #0
	.cfi_def_cfa 29, 32
	sub x16, sp, #64
	and sp, x16, #-64
	movz x19, #9
	movz x11, #63
	add x10, sp, x11, uxtx
	strb w9, [x10]
	stp x9, x9, [sp, #32]
	bl frames_helper0
	add sp, x29, #0
	.cfi_def_cfa 31, 32
	ldr x19, [sp, #24]
	.cfi_restore 19
	ldp x29, x30, [sp], #32
	.cfi_restore 30
	.cfi_restore 29
	.cfi_def_cfa_offset 0
	ret
"""

# twoStep without a frame pointer and a body of 0x1001230 bytes (movz/movk x16, uxtx).
LARGE = """
	stp x29, x30, [sp, #-16]!
	.cfi_def_cfa_offset 16
	.cfi_offset 29, -16
	.cfi_offset 30, -8
	movz x16, #0x1230
	movk x16, #0x100, lsl #16
	sub sp, sp, x16, uxtx
	.cfi_def_cfa_offset 16781888
	movz x11, #0x1000
	movk x11, #0x100, lsl #16
	add x10, sp, x11, uxtx
	strb w9, [x10]
	bl frames_helper0
	movz x16, #0x1230
	movk x16, #0x100, lsl #16
	add sp, sp, x16, uxtx
	.cfi_def_cfa_offset 16
	ldp x29, x30, [sp], #16
	.cfi_restore 30
	.cfi_restore 29
	.cfi_def_cfa_offset 0
	ret
"""

# twoStep with a body area of 64 KiB or more (step 21.3): the frame pointer forced, the probe
# loop of 17 pages under the x29-based CFA, then the rest and its probe, and a call.
PROBED = """
	stp x29, x30, [sp, #-16]!
	.cfi_def_cfa_offset 16
	.cfi_offset 29, -16
	.cfi_offset 30, -8
	add x29, sp, #0
	.cfi_def_cfa 29, 16
	movz x16, #17
.Lprobe:
	sub sp, sp, #1, lsl #12
	ldr xzr, [sp]
	sub x16, x16, #1
	cbnz x16, .Lprobe
	sub sp, sp, #368
	ldr xzr, [sp]
	movz x9, #7
	str x9, [sp]
	bl frames_helper0
	add sp, sp, #368
	add sp, sp, #17, lsl #12
	ldp x29, x30, [sp], #16
	.cfi_restore 30
	.cfi_restore 29
	.cfi_def_cfa 31, 0
	ret
"""

# empty: no CFA instructions at all (frames-interp prints no table for its FDE).
EMPTY = """
	nop
	ret
"""

# A recordless leaf with a `bl` that `as` resolves itself (to a local function after it, so no
# relocation): still a call, which overwrites x30.
LOCAL_CALL = """
	sub sp, sp, #16
	.cfi_def_cfa_offset 16
	bl .Llocal_fn
	add sp, sp, #16
	.cfi_def_cfa_offset 0
	ret
"""
LOCAL_FN = """
	.type .Llocal_fn, %function
.Llocal_fn:
	ret
"""


# Milestone 21, step 21.15: a signed twoStep frame (`pacRet = adjacent`, `paciasp` first and
# `autiasp; ret` in each epilogue, `.cfi_negate_ra_state` after each), with an early return
# (whose remember_state and restore_state carry the RA state), a call and a trap.
PAC_TWO_STEP = """
	paciasp
	.cfi_negate_ra_state
	stp x29, x30, [sp, #-32]!
	.cfi_def_cfa_offset 32
	.cfi_offset 29, -32
	.cfi_offset 30, -24
	stp x19, x20, [sp, #16]
	.cfi_offset 19, -16
	.cfi_offset 20, -8
	add x29, sp, #0
	.cfi_def_cfa 29, 32
	sub sp, sp, #32
	movz x19, #1
	cbz x0, .Lcont
	.cfi_remember_state
	add sp, sp, #32
	ldp x19, x20, [sp, #16]
	.cfi_restore 19
	.cfi_restore 20
	ldp x29, x30, [sp], #32
	.cfi_restore 30
	.cfi_restore 29
	.cfi_def_cfa 31, 0
	autiasp
	.cfi_negate_ra_state
	ret
	.cfi_restore_state
.Lcont:
	bl frames_helper0
	brk #0x7a1
	add sp, sp, #32
	ldp x19, x20, [sp, #16]
	.cfi_restore 19
	.cfi_restore 20
	ldp x29, x30, [sp], #32
	.cfi_restore 30
	.cfi_restore 29
	.cfi_def_cfa 31, 0
	autiasp
	.cfi_negate_ra_state
	ret
"""

# The same frame with `pacRet = combined`: `retaa` authenticates and returns, and the row stays
# signed (no negation).
PAC_COMBINED = "\t.arch_extension pauth\n" + PAC_TWO_STEP.replace(
    "\tautiasp\n\t.cfi_negate_ra_state\n\tret\n", "\tretaa\n")

# A signed recordless leaf: the signed return address stays in x30 (the default rule) under
# RA_SIGN_STATE 1.
PAC_LEAF = """
	paciasp
	.cfi_negate_ra_state
	sub sp, sp, #16
	.cfi_def_cfa_offset 16
	udf #0x7a2
	add sp, sp, #16
	.cfi_def_cfa_offset 0
	autiasp
	.cfi_negate_ra_state
	ret
"""

# A dynamic frame (step 21.5a's code): twoStep with the frame pointer, the mark slot at x29 - 16,
# `Frame.mark`, `Frame.dynAlloc` of 4050 bytes aligned to 64 (a distance of 4066 to 4114
# bytes: the probe loop over its page, if there is one, then the rest), a call with a stack
# argument and a trap with the block live, `Frame.release`, and the epilogue from x29.
DYN = """
	stp x29, x30, [sp, #-32]!
	.cfi_def_cfa_offset 32
	.cfi_offset 29, -32
	.cfi_offset 30, -24
	str x19, [sp, #16]
	.cfi_offset 19, -16
	add x29, sp, #0
	.cfi_def_cfa 29, 32
	sub sp, sp, #16
	movz x19, #1
	add x16, sp, #0
	stur x16, [x29, #-16]
	movz x17, #4050
	subs x16, sp, x17, uxtx
	b.lo .Ltrap
	and x16, x16, #-64
	subs x16, x16, #16
	b.hs .Lok
.Ltrap:
	brk #0x3e8
.Lok:
	sub x17, sp, x16, uxtx
	lsr x16, x17, #12
	and x17, x17, #0xfff
	cbz x16, .Lrest
.Lloop:
	sub sp, sp, #1, lsl #12
	ldr xzr, [sp]
	sub x16, x16, #1
	cbnz x16, .Lloop
.Lrest:
	cbz x17, .Ldone
	sub sp, sp, x17, uxtx
	ldr xzr, [sp]
.Ldone:
	add x10, sp, #16
	str x9, [sp]
	bl frames_helper1
	brk #0x7a1
	ldur x16, [x29, #-16]
	cmp sp, x16
	b.ls .Lrel
	brk #0x3e8
.Lrel:
	add sp, x16, #0
	strb w9, [sp, #8]
	add sp, x29, #0
	.cfi_def_cfa 31, 32
	ldr x19, [sp, #16]
	.cfi_restore 19
	ldp x29, x30, [sp], #32
	.cfi_restore 30
	.cfi_restore 29
	.cfi_def_cfa_offset 0
	ret
"""


def mutate(src, old, new, count=1):
    if src.count(old) < count:
        raise SystemExit(f"self-test source has no {old!r}")
    return src.replace(old, new, count)


def drop_last(src, old):
    i = src.rindex(old)
    return src[:i] + src[i + len(old):]


# A 16-byte global object, gobj.
GOBJ = ("\t.data\n\t.globl gobj\n\t.type gobj, %object\n\t.p2align 3\ngobj:\n\t.quad 0, 0\n"
        "\t.size gobj, 16\n\t.text\n")

SELF_TESTS = [
    # name, source, expected: "clean" or a regex some error must match
    ("clean twoStep (early return, GOT call, call, trap)", TWO_STEP, "clean"),
    ("clean onePush", ONE_PUSH, "clean"),
    ("clean noRecord leaf", NO_RECORD, "clean"),
    ("clean realigned", REALIGNED, "clean"),
    ("clean 2^24-byte frame (x16, uxtx)", LARGE, "clean"),
    ("clean empty frame (no CFA instructions)", EMPTY, "clean"),
    ("clean probed frame (a 17-page probe loop)", PROBED, "clean"),
    ("a probe loop of an unknown count", mutate(PROBED, "movz x16, #17", "add x16, x0, #17"),
     r"a probe loop entered with x16 = unknown"),
    ("a probe loop with one page too many", mutate(PROBED, "movz x16, #17", "movz x16, #18"),
     r"ret with sp = E-4096"),
    ("a probe loop under an sp-based CFA", mutate(PROBED, "\t.cfi_def_cfa 29, 16\n", ""),
     r"CFA rule sp\+16 wrong"),
    # Codex's PR #197 round-1 reproducer: a second entry at the loop's first probe skips one
    # page; the summary of the fall-through entry must not cover it.
    ("a branch into the middle of a probe loop",
     mutate(mutate(PROBED, "movz x16, #17\n.Lprobe:\n",
                   "movz x16, #17\n\tcbz x0, .Lload\n.Lprobe:\n"),
            "\tldr xzr, [sp]\n", ".Lload:\n\tldr xzr, [sp]\n"),
     r"a branch into the probe loop"),
    # Codex's round-2 reproducers: a relocated decrement is not a known count, and a join
    # before the loop's one entry is not a second entry.
    ("a probe loop with a relocated decrement",
     mutate(PROBED, "\tsub x16, x16, #1\n",
            "\t.reloc ., R_AARCH64_ADD_ABS_LO12_NC, loop_count_adjust\n"
            "\tsub x16, x16, #1\n"),
     r"a probe loop with a relocated instruction"),
    ("clean probed frame with a join before its loop",
     mutate(PROBED, "\tmovz x16, #17\n",
            "\tmovz x10, #1\n\tcbz x0, .Linit\n\tmovz x10, #2\n.Linit:\n\tmovz x16, #17\n"),
     "clean"),
    ("a wrong offset", mutate(TWO_STEP, ".cfi_offset 20, -8", ".cfi_offset 20, -16"),
     r"x20 rule c-16 wrong"),
    ("a missing .cfi_restore", drop_last(TWO_STEP, "\t.cfi_restore 19\n"),
     r"x19 rule c-16 wrong"),
    ("a wrong CFA register", mutate(TWO_STEP, ".cfi_def_cfa 29, 32", ".cfi_def_cfa 31, 32"),
     r"CFA rule sp\+32 wrong"),
    ("an added .cfi_undefined", mutate(TWO_STEP, "\tmovz x20, #2\n",
                                       "\tmovz x20, #2\n\t.cfi_undefined 21\n"),
     r"x21: explicit DW_CFA_undefined"),
    ("an added .cfi_undefined on x30 while unsaved",
     mutate(NO_RECORD, "\tmovz x19, #3\n", "\tmovz x19, #3\n\t.cfi_undefined 30\n"),
     r"ra \(x30\): explicit DW_CFA_undefined"),
    ("an overwritten return address", mutate(ONE_PUSH, "str x9, [sp, #16]", "str x9, [sp, #8]"),
     r"ra \(x30\) rule c-24 wrong"),
    ("a clobbered x30 in a recordless leaf",
     mutate(NO_RECORD, "\tmovz x19, #3\n", "\tmovz x19, #3\n\tmovz x30, #3\n"),
     r"ra \(x30\) has the default rule but x30 no longer holds"),
    ("a wrong row on one side of an early return",
     mutate(TWO_STEP, "\t.cfi_restore_state\n", ""), r"CFA rule sp\+0 wrong"),
    ("a misaligned sp", mutate(NO_RECORD, "sub sp, sp, #16\n\t.cfi_def_cfa_offset 48",
                               "sub sp, sp, #24\n\t.cfi_def_cfa_offset 56", 1),
     r"sp is not 16-byte aligned"),
    ("a call in a recordless frame (x30 overwritten during it)",
     mutate(NO_RECORD, "\tudf #0x7a2\n", "\tbl frames_helper0\n"),
     r"default rule but x30 no longer holds its entry value \(during the call\)"),
    ("a GOT call to a callee with unknown stack arguments",
     mutate(TWO_STEP, "frames_helper1", "other_fn", 2), r"rule c-\d+ wrong"),
    ("a call to __stack_chk_failx returns", mutate(ONE_PUSH, "bl frames_helper0\n",
                                                   "bl __stack_chk_failx\n\tsub sp, sp, #16\n"),
     r"CFA rule sp\+32 wrong"),
    ("a call to __stack_chk_fail does not return", mutate(ONE_PUSH, "bl frames_helper0\n",
                                                          "bl __stack_chk_fail\n\tsub sp, sp, #16\n"),
     "clean"),
    ("an unknown instruction", mutate(NO_RECORD, "\tmovz x19, #3\n",
                                      "\tmovz x19, #3\n\tfmov d0, x9\n"),
     r"cannot interpret `fmov"),
    ("a resolved local bl is a call", LOCAL_CALL,
     r"ra \(x30\) has the default rule but x30 no longer holds", LOCAL_FN),
    ("a branch to a symbol (relocated)", mutate(NO_RECORD, "\tudf #0x7a2\n", "\tb.eq other_fn\n"),
     r"a branch to other_fn \(relocated\)"),
    ("x30 spilled outside the frame record in a recordless leaf",
     mutate(NO_RECORD, "\tmovz x19, #3\n", "\tmovz x19, #3\n\tstr x30, [sp, #8]\n"
            "\t.cfi_offset 30, -40\n\tmovz x30, #3\n\tldr x30, [sp, #8]\n\t.cfi_restore 30\n"),
     r"x30 does not hold the return address, and the frame has no record"),
    ("a .cfi_undefined undone by a .cfi_restore at the same address",
     mutate(NO_RECORD, "\tmovz x19, #3\n",
            "\tmovz x19, #3\n\t.cfi_undefined 30\n\t.cfi_restore 30\n"),
     r"explicit DW_CFA_undefined of r30 \(in the raw stream\)"),
    ("a .cfi_undefined of a register outside x19-x30",
     mutate(NO_RECORD, "\tmovz x19, #3\n", "\tmovz x19, #3\n\t.cfi_undefined 5\n"),
     r"explicit DW_CFA_undefined of r5 \(in the raw stream\)"),
    ("a .cfi_undefined at an unreachable instruction",
     NO_RECORD + "\t.cfi_undefined 19\n\tnop\n",
     r"explicit DW_CFA_undefined of r19 \(in the raw stream\)"),
    ("zero words objdump would elide",
     mutate(NO_RECORD, "\tmovz x19, #3\n", "\tmovz x19, #3\n\t.cfi_def_cfa_offset 99\n"
            + "\t.inst 0\n" * 8 + "\t.cfi_def_cfa_offset 48\n"),
     r"CFA rule sp\+99 wrong"),
    ("a selected symbol outside .text", NO_RECORD,
     r"gen_f1: selected but not disassembled",
     "\t.data\n\t.globl gen_f1\n\t.type gen_f1, %function\ngen_f1:\n\t.word 0\n"
     "\t.size gen_f1, 4\n\t.text\n"),
    ("a selected symbol with no size", NO_RECORD, r"gen_f1: the symbol has no size",
     "\t.globl gen_f1\ngen_f1:\n\t.cfi_startproc\n\tret\n\t.cfi_endproc\n"),
    ("a symbol extending past its code", NO_RECORD,
     r"gen_f1: the disassembly ends at 0x[0-9a-f]+, not at the symbol's end",
     "\t.globl gen_f1\n\t.type gen_f1, %function\ngen_f1:\n\t.cfi_startproc\n\tret\n"
     "\t.cfi_endproc\n\t.size gen_f1, 8\n"),
    ("data in the function",
     mutate(NO_RECORD, "\tmovz x19, #3\n", "\tmovz x19, #3\n\t.word 0x1234\n"),
     r"cannot interpret `\.word"),
    ("an :lo12: add from a register that is not the symbol's page",
     mutate(ONE_PUSH, "str x9, [sp, #16]", "add x10, sp, :lo12:gsym\n\tstr x9, [x10, #8]"),
     r"ra \(x30\) rule c-24 wrong"),
    # Not the displacement objdump shows (0) in the unlinked object: x30 reloaded from the
    # record's word plus a GOT slot's offset is not the return address.
    ("a GOT-relocated ldr from a CFA-relative base (the unlinked displacement)",
     mutate(ONE_PUSH, "\tldp x29, x30, [sp], #32\n",
            "\tadd x10, sp, #8\n\tldr x30, [x10, :got_lo12:gsym]\n\tldr x29, [sp]\n"
            "\tadd sp, sp, #32\n"),
     r"ra \(x30\) has the default rule but x30 no longer holds"),
    ("a GOT-relocated ldr from the wrong base, then blr",
     mutate(TWO_STEP, "\tldr x16, [x16, :got_lo12:frames_helper1]\n",
            "\tldr x16, [x29, :got_lo12:frames_helper1]\n"),
     r"rule c-\d+ wrong: .* \(during the call\)"),
    ("a store through a global plus a runtime index",
     mutate(ONE_PUSH, "\tmovz x9, #5\n", "\tmovz x9, #5\n\tadrp x10, gsym\n"
            "\tadd x10, x10, :lo12:gsym\n\tstr xzr, [x10, x11]\n"),
     r"the frame record's x30 word at CFA-24 does not hold|ra \(x30\) rule c-24 wrong"),
    ("a rule for sp (column 31)",
     mutate(ONE_PUSH, "\tmovz x9, #5\n", "\tmovz x9, #5\n\t.cfi_offset 31, -24\n"),
     r"unexpected rule \('c', 24\) for column 31 \(sp\)"),
    ("a rule for x1",
     mutate(ONE_PUSH, "\tmovz x9, #5\n", "\tmovz x9, #5\n\t.cfi_offset 1, -16\n"),
     r"unexpected rule \('c', 16\) for column 1 \(x1\)"),
    ("data after the ret", NO_RECORD + "\t.word 0x1234\n",
     r"cannot interpret `\.word.*\(unreachable\)"),
    ("a selected name on an object symbol", NO_RECORD, r"gen_f1: a OBJECT symbol, not a function",
     "\t.data\n\t.globl gen_f1\n\t.type gen_f1, %object\ngen_f1:\n\t.quad 0\n"
     "\t.size gen_f1, 8\n\t.text\n"),
    # x29-based CFA, x30 live: one path releases the record, the other overwrites its x30 word
    # just before the join.
    ("the record's x30 word overwritten on one path into a join", """
	stp x29, x30, [sp, #-32]!
	.cfi_def_cfa_offset 32
	.cfi_offset 29, -32
	.cfi_offset 30, -24
	add x29, sp, #0
	.cfi_def_cfa 29, 32
	.cfi_same_value 30
	cbz x0, 1f
	add sp, sp, #32
	b 2f
1:	str xzr, [sp, #8]
2:	nop
	add sp, x29, #0
	ldp x29, x30, [sp], #32
	.cfi_def_cfa 31, 0
	.cfi_restore 29
	ret
""", r"gen_f0\+0x18: the frame record's x30 word at CFA-24 does not hold"),
    ("b.al over a call in a recordless leaf",
     mutate(NO_RECORD, "\tmovz x19, #3\n", "\tmovz x19, #3\n\tb.al 1f\n\tbl frames_helper0\n1:\n"),
     "clean"),
    ("b.nv over a call in a recordless leaf",
     mutate(NO_RECORD, "\tmovz x19, #3\n", "\tmovz x19, #3\n\tb.nv 1f\n\tbl frames_helper0\n1:\n"),
     "clean"),
    ("a TLS relocation on an add to sp",
     mutate(NO_RECORD, "\tmovz x19, #3\n", "\tmovz x19, #3\n\tadd sp, sp, #:tprel_lo12_nc:tsym\n"),
     r"cannot interpret `mov sp, sp` \(unhandled relocation R_AARCH64_TLSLE_ADD_TPREL_LO12_NC\)"),
    ("a global plus a constant index past its end",
     mutate(ONE_PUSH, "\tmovz x9, #5\n", "\tmovz x9, #5\n\tadrp x10, gobj\n"
            "\tadd x10, x10, :lo12:gobj\n\tmovz x11, #64\n\tstr xzr, [x10, x11]\n"),
     r"the frame record's x30 word at CFA-24 does not hold|ra \(x30\) rule c-24 wrong", GOBJ),
    ("a global plus a constant index inside it",
     mutate(ONE_PUSH, "\tmovz x9, #5\n", "\tmovz x9, #5\n\tadrp x10, gobj\n"
            "\tadd x10, x10, :lo12:gobj\n\tmovz x11, #8\n\tstr xzr, [x10, x11]\n"),
     "clean", GOBJ),
    # Only the taken edge of the b.al reaches the bad row (sp moved without CFI).
    ("a bad row reached only by a taken branch",
     mutate(NO_RECORD, "\tmovz x19, #3\n", "\tmovz x19, #3\n\tb.al 1f\n\tret\n"
            "1:\tsub sp, sp, #16\n\tadd sp, sp, #16\n"),
     r"CFA rule sp\+48 wrong"),
    ("a GOT-relocated ldrsw through the slot's page",
     mutate(TWO_STEP, "\tldr x16, [x16, :got_lo12:frames_helper1]\n",
            "\tldrsw x16, [x16, :got_lo12:frames_helper1]\n"),
     r"ra \(x30\) rule c-24 wrong: .* \(during the call\)"),
    ("a scaled index wrapping onto the record's x30 word",
     mutate(ONE_PUSH, "\tmovz x9, #5\n", "\tmovz x9, #5\n\tadd x10, sp, #8\n"
            "\tmovz x11, #0x8000, lsl #48\n\tstr xzr, [x10, x11, lsl #3]\n"),
     r"the frame record's x30 word at CFA-24 does not hold|ra \(x30\) rule c-24 wrong"),
    ("the record's x30 word overwritten and repaired under .cfi_same_value 30",
     mutate(ONE_PUSH, "\tmovz x9, #5\n", "\tmovz x9, #5\n\t.cfi_same_value 30\n"
            "\tstr xzr, [sp, #8]\n\tstr x30, [sp, #8]\n\t.cfi_offset 30, -24\n"),
     r"gen_f0\+0xc: the frame record's x30 word at CFA-24 does not hold the return address"),
    ("a transient misaligned sp with no access in between",
     mutate(NO_RECORD, "\tmovz x19, #3\n", "\tmovz x19, #3\n\tsub sp, sp, #8\n"
            "\t.cfi_def_cfa_offset 56\n\tadd sp, sp, #8\n\t.cfi_def_cfa_offset 48\n"),
     r"gen_f0\+0x18: sp is not 16-byte aligned"),
    ("a ret with sp not restored", drop_last(NO_RECORD, "\tadd sp, sp, #32\n"),
     r"ret with sp = E-32"),
    # Milestone 21, step 21.15: signed frames and RA_SIGN_STATE (column 34), dynamic frames.
    ("clean signed twoStep (autiasp; ret, early return, call, trap)", PAC_TWO_STEP, "clean"),
    ("clean signed twoStep (retaa)", PAC_COMBINED, "clean"),
    ("clean signed recordless leaf", PAC_LEAF, "clean"),
    ("no .cfi_negate_ra_state after paciasp",
     mutate(PAC_TWO_STEP, "\tpaciasp\n\t.cfi_negate_ra_state\n", "\tpaciasp\n"),
     r"gen_f0\+0x8: ra \(x30\) rule c-24 wrong: the word at CFA-24 may not hold its entry "
     r"value: it holds signed\(entry x30, modifier E\+0\)"),
    ("no .cfi_negate_ra_state after the last autiasp",
     drop_last(PAC_TWO_STEP, "\t.cfi_negate_ra_state\n"),
     r"ra \(x30\) has the default rule but x30 no longer holds the return address signed with "
     r"the CFA as the modifier \(RA_SIGN_STATE 1\): it holds entry x30"),
    ("no .cfi_negate_ra_state after paciasp in a recordless leaf",
     mutate(PAC_LEAF, "\tpaciasp\n\t.cfi_negate_ra_state\n", "\tpaciasp\n"),
     r"gen_f0\+0x4: ra \(x30\) has the default rule but x30 no longer holds its entry value: "
     r"it holds signed"),
    ("the RA state negated after the early return's restore_state",
     mutate(PAC_TWO_STEP, "\t.cfi_restore_state\n",
            "\t.cfi_restore_state\n\t.cfi_negate_ra_state\n"),
     r"ra \(x30\) rule c-24 wrong: the word at CFA-24 may not hold its entry value: it holds "
     r"signed"),
    ("a .cfi_negate_ra_state before retaa",
     mutate(PAC_COMBINED, "\tretaa\n", "\t.cfi_negate_ra_state\n\tretaa\n"),
     r"ra \(x30\) has the default rule but x30 no longer holds its entry value: it holds signed"),
    ("autiasp with sp not the entry sp (a failed authentication)",
     mutate(PAC_LEAF, "\tadd sp, sp, #16\n\t.cfi_def_cfa_offset 0\n\tautiasp\n",
            "\tautiasp\n\tadd sp, sp, #16\n\t.cfi_def_cfa_offset 0\n"),
     r"ret with x30 = unknown, not the entry return address"),
    ("retaa with sp not the entry sp",
     drop_last(PAC_COMBINED, "\t.cfi_def_cfa 31, 0\n").replace(
         "\tldp x29, x30, [sp], #32\n\t.cfi_restore 30\n\t.cfi_restore 29\n\tretaa\n",
         "\tldp x29, x30, [sp], #16\n\t.cfi_restore 30\n\t.cfi_restore 29\n"
         "\t.cfi_def_cfa 31, 16\n\tretaa\n"),
     r"retaa with x30 = signed\(entry x30, modifier E\+0\) and sp = E-16: does not "
     r"authenticate"),
    ("paciasp with sp not the entry sp",
     mutate(PAC_LEAF,
            "\tpaciasp\n\t.cfi_negate_ra_state\n\tsub sp, sp, #16\n\t.cfi_def_cfa_offset 16\n",
            "\tsub sp, sp, #16\n\t.cfi_def_cfa_offset 16\n\tpaciasp\n\t.cfi_negate_ra_state\n"),
     r"ra \(x30\) has the default rule but x30 no longer holds the return address signed with "
     r"the CFA as the modifier \(RA_SIGN_STATE 1\): it holds signed\(entry x30, modifier E-16\)"),
    ("a rule for column 34 other than the negation (.cfi_same_value 34)",
     mutate(PAC_LEAF, "\tudf #0x7a2\n", "\t.cfi_same_value 34\n\tudf #0x7a2\n"),
     r"DW_CFA_same_value in the raw stream: of RA_SIGN_STATE \(r34\)"),
    ("a restore of column 34 before the negation (.cfi_restore 34; hidden by the negation)",
     mutate(PAC_LEAF, "\tpaciasp\n\t.cfi_negate_ra_state\n",
            "\tpaciasp\n\t.cfi_restore 34\n\t.cfi_negate_ra_state\n"),
     r"DW_CFA_restore in the raw stream: of RA_SIGN_STATE \(r34\)"),
    ("DW_CFA_AARCH64_negate_ra_state_with_pc (0x2c) after the negation, then a CFA definition at "
     "the same address",
     mutate(PAC_LEAF, "\tpaciasp\n\t.cfi_negate_ra_state\n",
            "\tpaciasp\n\t.cfi_negate_ra_state\n\t.cfi_escape 0x2c\n"
            "\t.cfi_def_cfa_offset 0\n"),
     r"gen_f0\+0x4: DW_CFA_(AARCH64_negate_ra_state_with_pc|\?\?\? \(User defined call frame "
     r"op: 0x2c\)) in the raw stream: an operation this script does not model"),
    ("a user-defined CFA operation (0x3f), then a CFA definition at the same address",
     mutate(PAC_LEAF, "\tpaciasp\n\t.cfi_negate_ra_state\n",
            "\tpaciasp\n\t.cfi_negate_ra_state\n\t.cfi_escape 0x3f\n"
            "\t.cfi_def_cfa_offset 0\n"),
     r"gen_f0\+0x4: DW_CFA_\?\?\? \(User defined call frame op: 0x3f\) in the raw stream"),
    ("a signed frame whose CIE selects key B (.cfi_b_key_frame)",
     "\t.cfi_b_key_frame\n" + PAC_LEAF, r"augmentation 'zRB' selects key B"),
    ("clean dynamic frame (mark, dynAlloc with a probe loop, call, release)", DYN, "clean"),
    ("a branch into a dynamic allocation's descent (past the allocation)",
     mutate(DYN, "\tmovz x17, #4050\n", "\tmovz x17, #0\n\tcbz x0, .Lrest\n\tmovz x17, #4050\n"),
     r"a branch into the dynamic allocation's descent"),
    ("clean dynamic frame with either of two sizes (the probe count joined, not widened)",
     mutate(DYN, "\tmovz x17, #4050\n",
            "\tmovz x17, #4096\n\tcbz x0, .Lsize\n\tmovz x17, #8192\n.Lsize:\n"), "clean"),
    ("a dynamic frame with an sp-based CFA",
     mutate(DYN, "\tadd x29, sp, #0\n\t.cfi_def_cfa 29, 32\n\tsub sp, sp, #16\n",
            "\tadd x29, sp, #0\n\tsub sp, sp, #16\n\t.cfi_def_cfa_offset 48\n"),
     r"CFA rule sp\+48 wrong \(sp = E\+\["),
    ("a dynamic allocation of an unknown size",
     mutate(DYN, "\tmovz x17, #4050\n", "\tldr x17, [x0]\n"),
     r"a probe loop entered with x16 = unknown"),
    ("a dynamic allocation aligned to 8 only", mutate(DYN, "#-64", "#-8"),
     r"sp is not 16-byte aligned"),
    ("a dynamic allocation's probe loop without its cbz (a count of 0)",
     mutate(DYN, "\tcbz x16, .Lrest\n", ""),
     r"a probe loop entered with x16 = \+\[0, 1\]"),
]


# Whole sources (not wrapped by `assemble`), each with a selected function gen_f0.
ALONE = ("\t.text\n\t.globl gen_f0\n\t.type gen_f0, %function\ngen_f0:\n{body}"
         "\t.size gen_f0, .-gen_f0\n{tail}\t.section .note.GNU-stack,\"\",%progbits\n")
RAW_SELF_TESTS = [
    # gen_f0 has no FDE; a function of another section at the same offset has one.
    ("an FDE of another section at the same offset",
     ALONE.format(body="\tret\n", tail="\t.section .text.other,\"ax\",%progbits\n"
                  "\t.type other_fn, %function\nother_fn:\n\t.cfi_startproc\n\tret\n"
                  "\t.cfi_endproc\n\t.size other_fn, .-other_fn\n"),
     r"gen_f0: no FDE covers the function"),
    # gen_f0's FDE only in .debug_frame, not in the runtime .eh_frame.
    ("an FDE in .debug_frame only",
     "\t.cfi_sections .debug_frame\n" +
     ALONE.format(body="\t.cfi_startproc\n\tret\n\t.cfi_endproc\n", tail=""),
     r"gen_f0: no FDE covers the function"),
]

# A call passing a frame buffer: a 32-byte record (x19 at E-16, the record's x30 word at E-24)
# and a 32-byte body, `x0` = sp+16, the body's lower 16 bytes past the outgoing area.
CALL_BUF = """
	stp x29, x30, [sp, #-32]!
	.cfi_def_cfa_offset 32
	.cfi_offset 29, -32
	.cfi_offset 30, -24
	str x19, [sp, #16]
	.cfi_offset 19, -16
	sub sp, sp, #32
	.cfi_def_cfa_offset 64
	movz x19, #1
	add x0, sp, #16
	bl callee
	add sp, sp, #32
	.cfi_def_cfa_offset 32
	ldr x19, [sp, #16]
	.cfi_restore 19
	ldp x29, x30, [sp], #32
	.cfi_restore 30
	.cfi_restore 29
	.cfi_def_cfa_offset 0
	ret
"""

# A store through the indirect result pointer `x8` (after x19's save).
X8_STORE = mutate(CALL_BUF, "\tmovz x19, #1\n", "\tmovz x19, #1\n\tstr x1, [x8, #8]\n")

# x19 spilled above the CFA (to the caller's memory) and reloaded after `{between}`.
SPILL_ABOVE = """
	stp x29, x30, [sp, #-32]!
	.cfi_def_cfa_offset 32
	.cfi_offset 29, -32
	.cfi_offset 30, -24
	str x19, [sp, #32]
{between}	ldr x19, [sp, #32]
	ldp x29, x30, [sp], #32
	.cfi_restore 30
	.cfi_restore 29
	.cfi_def_cfa_offset 0
	ret
"""


# A by-reference copy at sp+0 (x1) and a result buffer at sp+16 (x8), each of 16 bytes, in
# CALL_BUF's frame.
CALL_COPY_RES = mutate(CALL_BUF, "\tadd x0, sp, #16\n", "\tadd x1, sp, #0\n\tadd x8, sp, #16\n")

# Realigned to 64 bytes as REALIGNED, then a call with one stack-argument word at sp+0, which
# `{ptr}` writes, and a 16-byte buffer at sp+32 below the realigned base.
REALIGNED_ARG = """
	stp x29, x30, [sp, #-32]!
	.cfi_def_cfa_offset 32
	.cfi_offset 29, -32
	.cfi_offset 30, -24
	str x19, [sp, #24]
	.cfi_offset 19, -8
	add x29, sp, #0
	.cfi_def_cfa 29, 32
	sub x16, sp, #64
	and sp, x16, #-64
	movz x19, #9
{ptr}	bl callee
	add sp, x29, #0
	.cfi_def_cfa 31, 32
	ldr x19, [sp, #24]
	.cfi_restore 19
	ldp x29, x30, [sp], #32
	.cfi_restore 30
	.cfi_restore 29
	.cfi_def_cfa_offset 0
	ret
"""


def buf(n, ranges):
    """The spec of `callee` with `n` stack-argument bytes and writable `ranges` (offset, length,
    the argument location bound to it)."""
    return {(None, "callee"): (n, ranges)}


CALL_SELF_TESTS = [
    # name, source, expected, callee specs, results
    ("clean writable range (x0 = sp+16, range 16:16)", CALL_BUF, "clean", buf(0, [(16, 16, "x0")]),
     {}),
    ("a writable range over the saved x19 (sp+48)",
     mutate(CALL_BUF, "add x0, sp, #16", "add x0, sp, #48"),
     r"gen_f0\+0x\w+: x19 rule c-16 wrong: .* \(during the call\)", buf(0, [(48, 16, "x0")]), {}),
    ("a writable range over the record's x30 word (sp+40)",
     mutate(CALL_BUF, "add x0, sp, #16", "add x0, sp, #40"),
     r"gen_f0\+0x\w+: ra \(x30\) rule c-24 wrong: .* \(during the call\)", buf(0, [(40, 8, "x0")]),
     {}),
    ("a frame address in x0 that is not a writable range", CALL_BUF,
     r"passes a frame address \(E-48\) in x0, which is not the start of a writable range",
     buf(0, []), {}),
    ("clean range declared for this function (gen_f0:callee)", CALL_BUF, "clean",
     {("gen_f0", "callee"): (0, [(16, 16, "x0")])}, {}),
    ("a range declared for another function only (an unknown callee)", CALL_BUF,
     r"gen_f0\+0x\w+: x19 rule c-16 wrong: .* \(during the call\)",
     {("gen_f1", "callee"): (0, [(16, 16, "x0")])}, {}),
    ("a frame address in a stack argument",
     mutate(CALL_BUF, "\tadd x0, sp, #16\n", "\tadd x9, sp, #16\n\tstr x9, [sp]\n"),
     r"passes a frame address \(E-48\) in the stack argument at sp\+0", buf(8, []), {}),
    ("clean store through x8 inside the result buffer", X8_STORE, "clean", buf(0, [(16, 16, "x0")]),
     {"gen_f0": 16}),
    ("a store through x8 past the result buffer", X8_STORE,
     r"gen_f0\+0x\w+: x19 rule c-16 wrong", buf(0, [(16, 16, "x0")]), {"gen_f0": 8}),
    ("a store through x8 with no --result", X8_STORE,
     r"gen_f0\+0x\w+: x19 rule c-16 wrong", buf(0, [(16, 16, "x0")]), {}),
    # A callee, or a store through x8, may write the caller's memory above the CFA.
    ("a value spilled above the CFA, across a call", SPILL_ABOVE.format(between="\tbl callee\n"),
     r"gen_f0\+0x\w+: .*x19", buf(0, []), {}),
    ("a value spilled above the CFA, across a store through x8",
     SPILL_ABOVE.format(between="\tstr x1, [x8, #8]\n"), r"gen_f0\+0x\w+: .*x19", {},
     {"gen_f0": 16}),
    ("clean value spilled above the CFA", SPILL_ABOVE.format(between="\tnop\n"), "clean", {}, {}),
    # Each range is bound to the location that points to it.
    ("clean by-reference copy (x1) and result buffer (x8)", CALL_COPY_RES, "clean",
     buf(0, [(0, 16, "x1"), (16, 16, "x8")]), {}),
    ("a result pointer redirected to the smaller by-reference copy's range",
     mutate(CALL_COPY_RES, "add x8, sp, #16", "add x8, sp, #0"),
     r"passes a frame address \(E-64\) in x8, which is not the start of a writable range of "
     r"the call bound to it", buf(0, [(0, 16, "x1"), (16, 16, "x8")]), {}),
    ("a range bound to x8, which points elsewhere (outside the frame)",
     mutate(CALL_COPY_RES, "\tadd x8, sp, #16\n", ""),
     r"the writable range 16:16 is bound to x8, which holds unknown, not sp\+16",
     buf(0, [(0, 16, "x1"), (16, 16, "x8")]), {}),
    # A realigned frame: the stack-argument words are tracked from sp.
    ("clean pointer to a declared range in a stack argument (realigned frame)",
     REALIGNED_ARG.format(ptr="\tadd x9, sp, #32\n\tstr x9, [sp]\n"), "clean", buf(8, [(32, 16, "s0")]), {}),
    ("a frame address in a stack argument (realigned frame)",
     REALIGNED_ARG.format(ptr="\tadd x9, x29, #24\n\tstr x9, [sp]\n"),
     r"passes a frame address \(E-8\) in the stack argument at sp\+0", buf(8, []), {}),
    ("a frame address in a stack argument, through a copy of sp (realigned frame)",
     REALIGNED_ARG.format(ptr="\tadd x10, sp, #8\n\tadd x9, x29, #24\n\tstur x9, [x10, #-8]\n"),
     r"passes a frame address \(E-8\) in the stack argument at sp\+0", buf(8, []), {}),
    # Equal intervals are not equal addresses: alignDown(E-80, 64) + 16 has the bounds and
    # residue of sp + 32 = alignDown(E-96, 64) + 32, but is not proved to be it.
    ("a pointer of sp+32's interval, not proved sp+32 (realigned frame)",
     REALIGNED_ARG.format(ptr="\tsub x16, x29, #48\n\tand x16, x16, #-64\n\tadd x0, x16, #16\n"),
     r"the writable range 32:16 is bound to x0, which holds E\+\[-112, -64\]",
     buf(0, [(32, 16, "x0")]), {}),
    ("a pointer of sp+32's interval, not proved sp+32, in a stack argument (realigned frame)",
     REALIGNED_ARG.format(ptr="\tsub x16, x29, #48\n\tand x16, x16, #-64\n\tadd x9, x16, #16\n"
                          "\tstr x9, [sp]\n"),
     r"the writable range 32:16 is bound to the stack argument at sp\+0, which holds E\+\[-112, -64\]",
     buf(8, [(32, 16, "s0")]), {}),
    # Spilled to an sp-relative local and reloaded: the value and its identity survive.
    ("clean pointer to a declared range spilled and reloaded (realigned frame)",
     REALIGNED_ARG.format(ptr="\tadd x9, sp, #32\n\tstr x9, [sp, #16]\n\tldr x0, [sp, #16]\n"),
     "clean", buf(0, [(32, 16, "x0")]), {}),
    ("a frame address spilled and reloaded into x0 (realigned frame)",
     REALIGNED_ARG.format(ptr="\tadd x9, x29, #24\n\tstr x9, [sp, #16]\n\tldr x0, [sp, #16]\n"),
     r"passes a frame address \(E-8\) in x0", buf(0, []), {}),
    # A word above the CFA (the caller's memory) does not survive a call: a pointer spilled
    # there and reloaded after one is unknown.
    ("a pointer spilled above the CFA and reloaded after a call (realigned frame)",
     mutate(REALIGNED_ARG.format(ptr="\tadd x0, sp, #32\n\tstr x0, [sp, #160]\n"),
            "\tbl callee\n", "\tbl callee\n\tldr x0, [sp, #160]\n\tbl callee\n"),
     r"the writable range 32:16 is bound to x0, which holds unknown, not sp\+32",
     {(None, "callee"): (0, [(32, 16, "x0")])}, {}),
    ("clean pointer spilled below the CFA and reloaded after a call (realigned frame)",
     mutate(REALIGNED_ARG.format(ptr="\tadd x0, sp, #32\n\tstr x0, [sp, #16]\n"),
            "\tbl callee\n", "\tbl callee\n\tldr x0, [sp, #16]\n\tbl callee\n"),
     "clean", {(None, "callee"): (0, [(32, 16, "x0")])}, {}),
    # A pre-indexed access through x8 moves it: x8 at buffer+8, back to +0, then a store at -8.
    ("clean pre-indexed store through x8 inside the result buffer",
     mutate(CALL_BUF, "\tmovz x19, #1\n", "\tmovz x19, #1\n\tadd x8, x8, #8\n\tstr x1, [x8, #-8]!\n"),
     "clean", buf(0, [(16, 16, "x0")]), {"gen_f0": 16}),
    ("a store through x8 before the result buffer, after a pre-indexed one moved it",
     mutate(CALL_BUF, "\tmovz x19, #1\n",
            "\tmovz x19, #1\n\tadd x8, x8, #8\n\tstr x1, [x8, #-8]!\n\tstr x1, [x8, #-8]\n"),
     r"gen_f0\+0x\w+: x19 rule c-16 wrong", buf(0, [(16, 16, "x0")]), {"gen_f0": 16}),
    ("a frame address in a stack argument stored before an sp adjustment (realigned frame)",
     REALIGNED_ARG.format(ptr="\tadd x9, x29, #24\n\tstr x9, [sp, #16]\n\tadd sp, sp, #16\n"),
     r"passes a frame address \(E-8\) in the stack argument at sp\+0", buf(8, []), {}),
]


# `--forms` against a function (its line for gen_f0): (name, source, form, expected).
DYN_FORM = {"bti": 0, "pac": 0, "protector": 0, "dynamic": 1, "pages": 1}
GUARD = "\tadrp x16, :got:__stack_chk_guard\n\tldr x16, [x16, :got_lo12:__stack_chk_guard]\n"
# DYN protected (the canary at x29 - 8, above the mark slot): the store after the prologue, the
# check before the epilogue (the body's byte store at sp + 8 after the release, which is the
# canary's, taken out).
DYN_PROT = mutate(mutate(mutate(
    DYN, "\tsub sp, sp, #16\n\tmovz x19, #1\n",
    "\tsub sp, sp, #16\n" + GUARD + "\tldr x17, [x16]\n\tstur x17, [x29, #-8]\n\tmovz x17, #0\n"
    "\tmovz x19, #1\n"),
    "\tstrb w9, [sp, #8]\n", ""),
    "\tadd sp, x29, #0\n",
    "\tldur x17, [x29, #-8]\n" + GUARD + "\tldr x16, [x16]\n\tsubs xzr, x17, x16\n\tmovz x16, #0\n"
    "\tmovz x17, #0\n\tb.eq .Lssp_ok\n\tbl __stack_chk_fail\n.Lssp_ok:\n\tadd sp, x29, #0\n")
DYN_PROT_FORM = dict(DYN_FORM, protector=1)
# DYN with its helper called through the GOT (CodeModel.call with nullable), and the forms
# asking for the call and the number of returns.
DYN_GOT = mutate(DYN, "\tbl frames_helper1\n",
                 "\tadrp x16, :got:frames_helper1\n\tldr x16, [x16, :got_lo12:frames_helper1]\n"
                 "\tcbz x16, .Lskiph\n\tblr x16\n.Lskiph:\n")
CALL_FORM = dict(DYN_FORM, call=1, returns=1)
FORMS_SELF_TESTS = [
    ("forms: clean dynamic frame with its probe loop reached (pages=1)", DYN, DYN_FORM, "clean"),
    ("forms: a dynamic frame's page loop without its probe (not Frame.dynAlloc's descent)",
     mutate(DYN, "\tsub sp, sp, #1, lsl #12\n\tldr xzr, [sp]\n", "\tsub sp, sp, #1, lsl #12\n"),
     DYN_FORM, r"form: dynamic, but no allocation's descent"),
    ("forms: a dynamic frame of at least a page whose probe loop is never reached",
     mutate(DYN, "\tmovz x17, #4050\n", "\tmovz x17, #16\n"), DYN_FORM,
     r"form: an allocation of at least a page, but no descent's probe loop is reached"),
    ("forms: an unsigned frame asked for as signed",
     DYN, dict(DYN_FORM, pac=1), r"form: signed \(pac=1\) but the first instruction is not "
     r"paciasp"),
    ("forms: clean protected dynamic frame (the canary at x29 - 8)", DYN_PROT, DYN_PROT_FORM,
     "clean"),
    ("forms: a protected dynamic frame storing its canary at x29 - 16",
     mutate(DYN_PROT, "\tstur x17, [x29, #-8]\n", "\tstur x17, [x29, #-16]\n"), DYN_PROT_FORM,
     r"form: protected dynamic, but 0 canary stores at x29 - 8"),
    ("forms: a protected dynamic frame checking its canary at x29 - 16",
     mutate(DYN_PROT, "\tldur x17, [x29, #-8]\n", "\tldur x17, [x29, #-16]\n"), DYN_PROT_FORM,
     r"form: protected dynamic, but the guard comparison of the check of the return at \+0x\w+ "
     r"does not compare the canary loaded from x29 - 8"),
    ("forms: a protected dynamic frame whose check compares a load from x29 - 16 after an "
     "unrelated load from x29 - 8",
     mutate(DYN_PROT, "\tldur x17, [x29, #-8]\n",
            "\tldur x17, [x29, #-8]\n\tldur x17, [x29, #-16]\n"), DYN_PROT_FORM,
     r"form: protected dynamic, but the guard comparison of the check of the return at \+0x\w+ "
     r"does not compare the canary loaded from x29 - 8"),
    ("forms: a protected dynamic frame whose canary load is overwritten before the comparison",
     mutate(DYN_PROT, "\tldr x16, [x16]\n\tsubs xzr, x17, x16\n",
            "\tldr x16, [x16]\n\tadd x17, x16, #0\n\tsubs xzr, x17, x16\n"), DYN_PROT_FORM,
     r"form: protected dynamic, but the guard comparison of the check of the return at \+0x\w+ "
     r"does not compare the canary loaded from x29 - 8"),
    ("forms: a protected dynamic frame whose canary load is replaced by a paired load's second "
     "register before the comparison",
     mutate(DYN_PROT, "\tldr x16, [x16]\n\tsubs xzr, x17, x16\n",
            "\tldr x16, [x16]\n\tldp x9, x17, [sp]\n\tsubs xzr, x17, x16\n"), DYN_PROT_FORM,
     r"form: protected dynamic, but the guard comparison of the check of the return at \+0x\w+ "
     r"does not compare the canary loaded from x29 - 8"),
    ("forms: a protected dynamic frame whose canary register is a written-back base before "
     "the comparison",
     mutate(DYN_PROT, "\tldr x16, [x16]\n\tsubs xzr, x17, x16\n",
            "\tldr x16, [x16]\n\tldr x9, [x17], #0\n\tsubs xzr, x17, x16\n"), DYN_PROT_FORM,
     r"form: protected dynamic, but the guard comparison of the check of the return at \+0x\w+ "
     r"does not compare the canary loaded from x29 - 8"),
    ("forms: clean direct helper call, one return", DYN, CALL_FORM, "clean"),
    ("forms: clean helper call through the GOT", DYN_GOT, dict(CALL_FORM, call=2), "clean"),
    ("forms: a direct helper call asked for through the GOT", DYN, dict(CALL_FORM, call=2),
     r"form: a call through the GOT asked for, but 0 GOT page"),
    ("forms: a helper call through the GOT asked for as direct", DYN_GOT, CALL_FORM,
     r"form: a direct call asked for, but 0 direct calls"),
    ("forms: a GOT call whose blr is not of the loaded slot",
     mutate(DYN_GOT, "\tblr x16\n", "\tblr x9\n"), dict(CALL_FORM, call=2),
     r"form: a call through the GOT asked for"),
    ("forms: a helper call in a frame asked for as a leaf", DYN, dict(CALL_FORM, call=0),
     r"form: a helper call in a leaf"),
    ("forms: one return where two are asked for", DYN, dict(CALL_FORM, returns=2),
     r"form: 1 returns, not the 2 asked for"),
    ("forms: a protected dynamic frame without its check's failure call",
     mutate(DYN_PROT, "\tbl __stack_chk_fail\n", ""), DYN_PROT_FORM,
     r"form: protected, but no __stack_chk_fail check before the return"),
]


def assemble_src(d, name, src):
    path = os.path.join(d, name + ".s")
    with open(path, "w") as f:
        f.write(src)
    obj = os.path.join(d, name + ".o")
    r = subprocess.run(["as", "--fatal-warnings", "-o", obj, path], capture_output=True, text=True)
    return (obj, None) if r.returncode == 0 else (None, r.stderr)


def assemble(d, name, body, tail=""):
    src = os.path.join(d, name + ".s")
    with open(src, "w") as f:
        f.write("\t.text\n\t.globl gen_f0\n\t.type gen_f0, %function\ngen_f0:\n\t.cfi_startproc\n")
        f.write(body)
        f.write("\t.cfi_endproc\n\t.size gen_f0, .-gen_f0\n"
                + tail + "\t.section .note.GNU-stack,\"\",%progbits\n")
    obj = os.path.join(d, name + ".o")
    r = subprocess.run(["as", "--fatal-warnings", "-o", obj, src], capture_output=True, text=True)
    if r.returncode != 0:
        return None, r.stderr
    return obj, None


def self_test():
    select = re.compile(r"gen_f\d+")
    fail = 0
    d = tempfile.mkdtemp(prefix="check_cfi.")
    try:
        cases = list(SELF_TESTS)
        for k, (name, src, expect, *tail) in enumerate(cases):
            obj, err = assemble(d, f"t{k}", src, *tail)
            if obj is None:
                print(f"check_cfi self-test: {name}: as failed: {err.strip()}")
                fail = 1
                continue
            n, errors = check(obj, select, {})
            fail |= report(name, n, errors, expect)
        for k, (name, src, form, expect) in enumerate(FORMS_SELF_TESTS):
            obj, err = assemble(d, f"f{k}", src)
            if obj is None:
                print(f"check_cfi self-test: {name}: as failed: {err.strip()}")
                fail = 1
                continue
            n, errors = check(obj, select, {}, forms={"gen_f0": form})
            fail |= report(name, n, errors, expect)
        for k, (name, src, expect, callees, results) in enumerate(CALL_SELF_TESTS):
            obj, err = assemble(d, f"c{k}", src)
            if obj is None:
                print(f"check_cfi self-test: {name}: as failed: {err.strip()}")
                fail = 1
                continue
            n, errors = check(obj, select, callees, results=results)
            fail |= report(name, n, errors, expect)
        for k, (name, src, expect) in enumerate(RAW_SELF_TESTS):
            obj, err = assemble_src(d, f"r{k}", src)
            if obj is None:
                print(f"check_cfi self-test: {name}: as failed: {err.strip()}")
                fail = 1
                continue
            n, errors = check(obj, select, {})
            fail |= report(name, n, errors, expect)
        # The two views must agree: frames-interp doctored at one rule.
        obj, err = assemble(d, "tinterp", TWO_STEP)
        text = run(["readelf", "--debug-dump=frames-interp", obj])
        bad = os.path.join(d, "interp.txt")
        with open(bad, "w") as f:
            f.write(text.replace("c-16", "c-24", 1))
        n, errors = check(obj, select, {}, interp_file=bad)
        fail |= report("frames and frames-interp disagree", n, errors,
                       r"frames and frames-interp disagree: x19 c-16 \(frames\) but c-24")
        # frames-interp doctored to shorten the FDE's range (to the nop of EMPTY, so the CIE
        # fallback would still agree at the ret).
        obj, err = assemble(d, "trange", EMPTY)
        text = run(["readelf", "--debug-dump=frames-interp", obj])
        bad = os.path.join(d, "interp-range.txt")
        with open(bad, "w") as f:
            f.write(re.sub(r"(FDE cie=[0-9a-f]+ pc=)([0-9a-f]+)\.\.([0-9a-f]+)",
                           lambda m: f"{m.group(1)}{m.group(2)}..{int(m.group(2), 16) + 4:016x}",
                           text, count=1))
        n, errors = check(obj, select, {}, interp_file=bad)
        fail |= report("frames-interp with a shortened FDE range", n, errors,
                       r"disagree on the FDE's range: 0x0\.\.0x8 \(frames\) but 0x0\.\.0x4")
        # frames-interp doctored with an FDE of its own over the function.
        obj, err = assemble(d, "tinterp-extra", EMPTY)
        text = run(["readelf", "--debug-dump=frames-interp", obj])
        m = re.search(r"FDE cie=([0-9a-f]+) pc=", text)
        bad = os.path.join(d, "interp-extra.txt")
        with open(bad, "w") as f:
            f.write(text + f"\n00000100 0000000000000010 00000104 FDE cie={m.group(1)} "
                    "pc=0000000000000000..0000000000000008\n"
                    "   LOC           CFA      ra\n0000000000000000 sp+16    c-8\n")
        n, errors = check(obj, select, {}, interp_file=bad)
        fail |= report("an FDE in frames-interp only", n, errors,
                       r"frames-interp has an FDE at \.eh_frame\+0x100 that frames does not")
        # The expected functions: two, and the object has one.
        obj, err = assemble(d, "texpect", NO_RECORD)
        n, errors = check(obj, select, {}, expect=2)
        fail |= report("a generated function missing (--expect 2)", n, errors,
                       r"gen_f1: expected, but not a function of the object")
        n, errors = check(obj, select, {}, expect=1)
        fail |= report("the expected functions (--expect 1)", n, errors, "clean")
        # A second FDE overlapping the function, with an explicit undefined rule.
        obj, err = assemble(d, "toverlap", ONE_PUSH)
        text = run(["readelf", "--debug-dump=frames", obj])
        m = re.search(r"FDE cie=([0-9a-f]+) pc=", text)
        extra = (f"\n00000100 0000000000000010 00000104 FDE cie={m.group(1)} "
                 "pc=0000000000000004..0000000000000008\n  DW_CFA_undefined: r19 (x19)\n")
        bad = os.path.join(d, "frames.txt")
        with open(bad, "w") as f:
            f.write(text + extra)
        n, errors = check(obj, select, {}, frames_file=bad)
        fail |= report("a second FDE overlapping the function", n, errors,
                       r"gen_f0: 2 FDEs overlap the function")
    finally:
        shutil.rmtree(d)
    print("check_cfi self-test: " + ("ok" if not fail else "FAILED"))
    return fail


def report(name, n, errors, expect):
    if expect == "clean":
        ok = n == 1 and not errors
    else:
        ok = n >= 1 and any(re.search(expect, e) for e in errors)
    got = "clean" if not errors else f"{len(errors)} errors, first: {errors[0]}"
    if ok:
        print(f"check_cfi self-test: {name}: ok ({'clean' if expect == 'clean' else 'reported'})")
        return 0
    print(f"check_cfi self-test: {name}: FAILED: expected {expect}, got {got}")
    for e in errors[:10]:
        print(f"  {e}")
    return 1


def main(argv):
    if argv == ["--self-test"]:
        return self_test()
    select = re.compile(r"gen_f\d+")
    callees, results = {}, {}
    interp_file = frames_file = expect = names = forms = None
    max_errors = 50
    args = list(argv)
    obj = None
    while args:
        a = args.pop(0)
        if a == "--functions":
            select = re.compile(args.pop(0))
        elif a == "--callee":
            m = re.fullmatch(r"(?:([\w.$]+):)?([\w.$]+)=(\d+)((?:,\d+:\d+@(?:x[0-8]|s\d+))*)",
                             args.pop(0))
            if not m:
                obj = None
                break
            ranges = []
            for r in m.group(4).split(",")[1:]:
                rm = re.fullmatch(r"(\d+):(\d+)@(.*)", r)
                ranges.append((int(rm.group(1)), int(rm.group(2)), rm.group(3)))
            callees[(m.group(1), m.group(2))] = (int(m.group(3)), ranges)
        elif a == "--result":
            fn, _, n = args.pop(0).partition("=")
            results[fn] = int(n)
        elif a == "--names":
            with open(args.pop(0)) as f:
                names = f.read().split()
        elif a == "--args-file":
            with open(args.pop(0)) as f:
                args = f.read().split() + args
        elif a == "--interp":
            interp_file = args.pop(0)
        elif a == "--frames":
            frames_file = args.pop(0)
        elif a == "--expect":
            expect = int(args.pop(0))
        elif a == "--forms":
            forms = read_forms(args.pop(0))
        elif a == "--max-errors":
            max_errors = int(args.pop(0))
        elif obj is None and not a.startswith("--"):
            obj = a
        else:
            obj = None
            break
    if obj is None:
        print(__doc__.split("Usage:")[1].split("`objdump`")[0], file=sys.stderr)
        return 2
    n, errors = check(obj, select, callees, interp_file, frames_file, expect, results, names,
                      forms)
    for e in errors[:max_errors]:
        print(e)
    print(f"check_cfi: {n} functions, {len(errors)} errors")
    return 1 if errors or not n else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
