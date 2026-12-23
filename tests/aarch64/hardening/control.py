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

Each must change the program exactly where it says (one pad; every negate directive, at least
one), or the script fails.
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
    else:
        sys.exit(f"control.py: unknown control {kind}")
    sys.stdout.write("\n".join(lines))


main()
