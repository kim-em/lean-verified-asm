# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Sourced by the harnesses: how test programs become objects (PLAN.md, Testing item 8).
# The generators write each program as BASE.s and as a direct object BASE.lxa.o (tests/ElfOut).
# By default the harnesses assemble BASE.s with `as`; under LXA_EMIT=obj they use the direct
# object instead, and `lxa_compare` compares every pair's normalised objects
# (tests/elf/compare.py).
LXA_ELF_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)

# lxa_as SRC.s OUT.o [AS-FLAGS...]: assemble SRC.s with `as --64 --fatal-warnings`, or under
# LXA_EMIT=obj copy its direct object (BASE-L.lxa.o for `-L`).
lxa_as() {
  local src=$1 out=$2; shift 2
  if [ "${LXA_EMIT:-asm}" = obj ]; then
    local obj=${src%.s}.lxa.o f
    for f in "$@"; do [ "$f" = -L ] && obj=${src%.s}-L.lxa.o; done
    cp "$obj" "$out"
  else
    as --64 --fatal-warnings "$@" "$src" -o "$out"
  fi
}

# lxa_compare DIR...: under LXA_EMIT=obj, compare every BASE.s (assembled by `as`) with its
# direct object; prints the summary line, fails on any difference.
lxa_compare() {
  [ "${LXA_EMIT:-asm}" = obj ] || return 0
  python3 "$LXA_ELF_DIR/compare.py" --pairs --quiet ${LXA_STATS:+--stats "$LXA_STATS"} "$@"
}

# lxa_as_version: the MAJOR.MINOR version of the `as` on PATH (e.g. `2.46`).
lxa_as_version() {
  as --version | head -1 | sed -E 's/\([^)]*\)//g' | grep -oE '[0-9]+\.[0-9]+' | head -1
}

# lxa_version_ge A B: whether version A (MAJOR.MINOR) is at least B.
lxa_version_ge() {
  [ "$(printf '%s\n%s\n' "$2" "$1" | sort -V | head -1)" = "$2" ]
}
