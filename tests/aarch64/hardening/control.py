#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""The hardening harness's negative controls (tests/aarch64/hardening/run.sh): a copy of a
generated program with one feature taken out, on stdout.

  control.py FILE.s nopad-entry    bti-{cm}.s without hb_leaf's entry pad (its `bti c`)
  control.py FILE.s nopad-case     bti-{cm}.s without the `bti j` of hb_switch's case 2
  control.py FILE.s nopad-hpentry  bp-{cm}.s without hp_leaf's entry pad (its `paciasp`)
  control.py FILE.s nonegate       a signed dyn.s (a64-dynstack-gen ... adjacent|combined)
                                   without its `.cfi_negate_ra_state` directives
  control.py FILE.s nocheck-d      prot-{cm}.s without sp_copy_d's `bl __stack_chk_fail` (its
                                   canary check no longer calls the handler)
  control.py FILE.s moveslot-d     prot-{cm}.s with sp_copy_d's canary moved from x29 - 8 to
                                   x29 - 16 (its store and its check's load, together)
  control.py FILE.s freeblock-d    prot-{cm}.s with sp_copy_d's block freed after the probe:
                                   `sub sp, x29, #A` (the body base, from its buffer's
                                   `sub x0, x29, #A`: the buffer is the bottom slot) after its
                                   `bl sp_observe`, so the copy runs with sp off the block
  control.py FILE.s earlysp-d      prot-{cm}.s with sp moved 16 bytes down for the first
                                   iteration of sp_copy_d's copy loop only (x11, the bytes
                                   left, still the length x20), around its per-byte sp sample
                                   (`add x15, sp, #0`): sp is back at the block for the later
                                   bytes and the call of sp_copied

Each must change the program exactly where it says (one pad; every negate directive, at least
one; sp_copy_d's one failure call; its one canary store and one canary load; its one probe
call; its one per-byte sp sample), or the script fails.
"""
import sys


def take_after(lines, label, want):
    """Drop the first line `want` after the line `label`, before the next label."""
    for i, l in enumerate(lines):
        if l == label:
            for j in range(i + 1, len(lines)):
                if lines[j] == want:
                    return lines[:j] + lines[j + 1:]
                if lines[j].endswith(":") and not lines[j].startswith("\t"):
                    break
            break
    sys.exit(f"control.py: no {want.strip()!r} after {label!r}")


def in_function(lines, name, edit):
    """Apply `edit` (line -> new line, or None to drop it, or the line itself) to the lines of
    function `name`, from `name:` to `.Lend_name:`; return the new lines and the number changed."""
    out, on, n = [], False, 0
    for l in lines:
        if l == f"{name}:":
            on = True
        elif l == f".Lend_{name}:":
            on = False
        new = edit(l) if on else l
        if new != l:
            n += 1
        if new is not None:
            out.append(new)
    return out, n


def main():
    src, kind = sys.argv[1], sys.argv[2]
    lines = open(src).read().split("\n")
    if kind == "nopad-entry":
        lines = take_after(lines, "hb_leaf:", "\tbti c")
    elif kind == "nopad-case":
        lines = take_after(lines, ".Lhb_switch_c2:", "\tbti j")
    elif kind == "nopad-hpentry":
        lines = take_after(lines, "hp_leaf:", "\tpaciasp")
    elif kind == "nonegate":
        n = len(lines)
        lines = [l for l in lines if l != "\t.cfi_negate_ra_state"]
        if len(lines) == n:
            sys.exit("control.py: no .cfi_negate_ra_state")
    elif kind == "nocheck-d":
        lines, n = in_function(lines, "sp_copy_d",
                               lambda l: None if l == "\tbl __stack_chk_fail" else l)
        if n != 1:
            sys.exit(f"control.py: {n} failure calls in sp_copy_d, expected 1")
    elif kind == "moveslot-d":
        moved = {"\tstur x17, [x29, #-8]": "\tstur x17, [x29, #-16]",
                 "\tldur x17, [x29, #-8]": "\tldur x17, [x29, #-16]"}
        lines, n = in_function(lines, "sp_copy_d", lambda l: moved.get(l, l))
        if n != 2:
            sys.exit(f"control.py: {n} canary accesses at x29 - 8 in sp_copy_d, expected 2")
    elif kind == "freeblock-d":
        base = [l for l in in_function(lines, "sp_copy_d", lambda l: l)[0]]
        i0 = base.index("sp_copy_d:")
        a = next((l.split("#")[1] for l in base[i0:] if l.startswith("\tsub x0, x29, #")), None)
        if a is None:
            sys.exit("control.py: no buffer address (sub x0, x29, #A) in sp_copy_d")
        lines, n = in_function(lines, "sp_copy_d", lambda l: l + f"\n\tsub sp, x29, #{a}"
                               if l == "\tbl sp_observe" else l)
        if n != 1:
            sys.exit(f"control.py: {n} calls of sp_observe in sp_copy_d, expected 1")
    elif kind == "earlysp-d":
        early = ("\tcmp x11, x20\n\tb.ne .Learlysp_1\n\tsub sp, sp, #16\n.Learlysp_1:\n"
                 "\tadd x15, sp, #0\n\tb.ne .Learlysp_2\n\tadd sp, sp, #16\n.Learlysp_2:")
        lines, n = in_function(lines, "sp_copy_d",
                               lambda l: early if l == "\tadd x15, sp, #0" else l)
        if n != 1:
            sys.exit(f"control.py: {n} per-byte sp samples in sp_copy_d, expected 1")
    else:
        sys.exit(f"control.py: unknown control {kind}")
    sys.stdout.write("\n".join(lines))


main()
