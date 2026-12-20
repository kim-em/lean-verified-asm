#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""The link mode of a traced GNU ld command line, parsed as ld parses it (tests/aarch64/link-oracle.sh).

    ld_mode.py LOG
        LOG is a `gcc -v -Wl,-v` trace. Its one ld command line (the line whose first word is
        `ld` or ends in `/ld`) is parsed against the option table of the `ld` on PATH, which
        `ld --help` prints. Prints the mode the line asks for: `pie`, `nopie`, `shared` or
        `relocatable`. Prints `unknown (WHY)` when the line cannot be parsed as ld would accept
        it: an option ld does not have, an ambiguous abbreviation, or no single ld line.

ld reads its options with getopt_long_only (binutils ld/lexsup.c), and this script does the same:
- a word starting `--` is a long option;
- a word starting with one `-` is a long option too, unless it is a single valid short letter;
- a long option may be given as any unambiguous prefix of its name. `ld --help` does not list
  every option ld has (`--no-pi` is ambiguous to ld, not to the list), so an abbreviation of a
  mode option is not resolved here: the line's mode is then `unknown`, never a guess;
- an option's argument follows `=` or is the next word (or, for a short option, the rest of the
  word);
- `@FILE` words are expanded first.

The mode options are `-shared` and `-Bshareable` (shared), `-pie` and `-pic-executable` (pie) and
`-no-pie` (nopie), each with one dash or two; the last of them wins, as ld sets one
output type per option, and with none the link is nopie. `-r`, `-i`, `-relocatable` and `-Ur`
make the link relocatable, whatever comes after them (ld refuses `-r` with `-shared` or `-pie`).
"""
import os
import re
import shlex
import subprocess
import sys

MODES = {"shared": "shared", "Bshareable": "shared", "pie": "pie", "pic-executable": "pie",
         "no-pie": "nopie", "relocatable": "relocatable", "Ur": "relocatable",
         "r": "relocatable", "i": "relocatable"}


def table():
    """ld's options from `ld --help`: (short letter -> takes an argument, long name -> 'no', 'required' or 'optional')."""
    shorts, longs = {}, {}
    out = subprocess.run(["ld", "--help"], capture_output=True, text=True, check=True).stdout
    for line in out.splitlines():
        if not line.startswith("  -"):
            continue
        spec = re.split(r"\s{2,}", line.strip(), maxsplit=1)[0]
        for sp in spec.split(", "):
            m = re.match(r"(-{1,2})([^\s=\[<]+)(.*)$", sp)
            if not m:
                continue
            dashes, name, rest = m.groups()
            arg = "optional" if rest.startswith("[") else "required" if rest else "no"
            if dashes == "-" and len(name) == 1:
                shorts[name] = arg == "required"
            else:
                longs[name] = arg
    return shorts, longs


def expand(words, depth=0):
    out = []
    for w in words:
        if w.startswith("@") and os.path.isfile(w[1:]) and depth < 10:
            out += expand(shlex.split(open(w[1:]).read()), depth + 1)
        else:
            out.append(w)
    return out


def mode(words, shorts, longs):
    m, reloc, i = "nopie", False, 0
    while i < len(words):
        w = words[i]
        i += 1
        if w == "--":
            break
        if not w.startswith("-") or w == "-":
            continue
        two = w.startswith("--")
        body = w[2:] if two else w[1:]
        name = None
        if two or len(body) > 1 or body[0] not in shorts:
            key, eq, _ = body.partition("=")
            if key in longs:
                name = key
            else:
                cands = [n for n in longs if n.startswith(key)]
                if any(n in MODES for n in cands):
                    return f"unknown (an abbreviation, {w}, of a mode option)"
                if len(cands) > 1:
                    return f"unknown (ambiguous {w}: {' '.join(sorted(cands)[:4])})"
                if cands:
                    name = cands[0]
                elif two or body[0] not in shorts:
                    return f"unknown (ld has no option {w})"
        if name is not None:
            if longs[name] == "required" and not eq:
                i += 1
            if name in MODES:
                if MODES[name] == "relocatable":
                    reloc = True
                else:
                    m = MODES[name]
            continue
        # Short options, clustered: each letter until one that takes an argument.
        for j, c in enumerate(body):
            if c not in shorts:
                return f"unknown (ld has no option -{c}, in {w})"
            if MODES.get(c) == "relocatable":
                reloc = True
            if shorts[c]:
                if j == len(body) - 1:
                    i += 1
                break
    return "relocatable" if reloc else m


def main(argv):
    if len(argv) != 1:
        print(__doc__)
        return 2
    lines = [l.split() for l in open(argv[0], errors="replace")]
    lds = [l for l in lines if l and re.search(r"(^|/)ld$", l[0])]
    if len(lds) != 1:
        print(f"unknown ({len(lds)} ld command lines)")
        return 0
    shorts, longs = table()
    print(mode(expand(lds[0][1:]), shorts, longs))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
