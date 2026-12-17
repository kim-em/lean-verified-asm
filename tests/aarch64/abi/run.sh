#!/bin/bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Probe 17.0a/2: GCC's AAPCS64 layout and argument passing, black-box.
# Usage: run.sh CC OUTDIR     (CC: an AArch64 gcc; natively on AArch64, or cross with LXA_EXEC)
#   LXA_EXEC: the emulator prefix for cross runs, e.g. "qemu-aarch64 -L SYSROOT" (empty natively).
#   JOBS: parallel compiles and runs (default 8).
# Writes OUTDIR/results.tsv: compiler <TAB> probe <TAB> case <TAB> item <TAB> value, with probes
#   layout   sizeof/alignof/offsetof/bit masks of each type
#   arg      where the caller puts argument i (x regs, q regs, sp+N, ref(..);copy=.., none)
#   argcopy  alignment of the caller's copy of a by-reference argument
#   argext   what the other bits of an x register hold for a narrow integer argument
#   callee   ok when the callee, given only the located bits with all else poisoned, reads every argument
#            (with both of the case's argument values)
#   va       the callee's va_list right after va_start: __stack - E (E the entry sp), the two
#            offsets, and __gr_top and __vr_top mod 16
#   vaaddr   __gr_top - E and __vr_top - E, where the callee put its save areas (a diagnostic)
#   ret / retx0 / retext / retcaller   the same for results
#   psabi    each distinct note or warning the compiler printed (the item), per translation unit,
#            with the number of times it was printed
#   asm      the stores and extensions of selected callers/callees
#   unsupported  a type the compiler rejects (its declaration alone does not compile): the
#            type and every case using it are left out for this compiler (the error is in
#            OUTDIR/unsupported/NAME.txt)
# and OUTDIR/s/*.s, the assembly of every translation unit.
set -euo pipefail
[ $# -eq 2 ] || { echo "usage: $0 CC OUTDIR" >&2; exit 2; }
CC=$1; OUT=$2; D=$(cd "$(dirname "$0")" && pwd); JOBS=${JOBS:-8}
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
read -r -a EX <<< "${LXA_EXEC:-}"
if [ "$(uname -m)" != aarch64 ] && [ ${#EX[@]} -eq 0 ]; then echo "not on aarch64 and LXA_EXEC unset" >&2; exit 2; fi
CCV=$("$CC" --version | head -1)
ID=$("$CC" -dumpfullversion 2>/dev/null || "$CC" -dumpversion)
ID="gcc-$ID-$("$CC" -dumpmachine)"
echo "compiler: $CC: $CCV ($ID)"
rm -rf "$OUT/src" "$OUT/s" "$OUT/o" "$OUT/notes" "$OUT/unsupported"
mkdir -p "$OUT/s" "$OUT/o" "$OUT/notes" "$OUT/unsupported"
python3 -I "$D/gen.py" "$OUT/src"
cp "$D/lib.h" "$OUT/src/"
CFLAGS="-O2 -std=gnu11 -fno-optimize-sibling-calls -Wpsabi"
export CC OUT CFLAGS
# the types this compiler rejects, each declared alone; then the sources without them
decl_one() {
  "$CC" $CFLAGS -fsyntax-only -I"$OUT/src" "$OUT/src/decl/$1.c" 2> "$OUT/unsupported/$1.txt" && rm -f "$OUT/unsupported/$1.txt"
  return 0
}
export -f decl_one
xargs -P "$JOBS" -n 1 bash -c 'decl_one $0' < "$OUT/src/decls.txt"
REJECTED=$(while read -r n; do if [ -e "$OUT/unsupported/$n.txt" ]; then echo "$n"; fi; done < "$OUT/src/decls.txt" | paste -sd, -)
if [ -n "$REJECTED" ]; then
  echo "unsupported types: $REJECTED"
  rm -rf "$OUT/src"; python3 -I "$D/gen.py" "$OUT/src" --exclude "$REJECTED"
fi
tr , '\n' <<< "$REJECTED" | while read -r n; do if [ -n "$n" ]; then printf 'unsupported\t%s\t-\trejected\n' "$n"; fi; done > "$OUT/unsupported.tsv"
cp "$D/lib.h" "$D/lib.c" "$D/probe.S" "$OUT/src/"
# compile every TU to assembly (keeping the notes), then to an object
compile_one() {
  n=$1; extra=; [ "${2:-}" = gro ] && extra=-mgeneral-regs-only
  "$CC" $CFLAGS $extra -I"$OUT/src" -S "$OUT/src/$n.c" -o "$OUT/s/$n.s" 2> "$OUT/notes/$n.txt" || { echo "COMPILE-FAILED $n"; cat "$OUT/notes/$n.txt"; return 0; }
  "$CC" -c "$OUT/s/$n.s" -o "$OUT/o/$n.o"
}
export -f compile_one
xargs -P "$JOBS" -n 2 < "$OUT/src/tus.txt" bash -c 'compile_one $0 $1' | tee "$OUT/compile.log"
"$CC" -O2 -std=gnu11 -I"$OUT/src" -c "$OUT/src/main.c" -o "$OUT/o/main.o" 2> "$OUT/notes/main.txt"
"$CC" -O2 -std=gnu11 -c "$OUT/src/lib.c" -o "$OUT/o/lib.o"
"$CC" -c "$OUT/src/probe.S" -o "$OUT/o/probe.o"
"$CC" -o "$OUT/probe" "$OUT/o/"*.o
# run each case in its own process so that one crash loses one case
: > "$OUT/run.tsv"
export OUTP="$OUT/probe" EXS="${LXA_EXEC:-}"
run_one() { ulimit -c 0; read -r -a ex <<< "$EXS"; "${ex[@]}" "$OUTP" "$1" > "$OUT/o/run.$1.tsv" 2>&1 || echo "run	$1	-	CRASH(exit $?)" >> "$OUT/o/run.$1.tsv"; }
export -f run_one
xargs -P "$JOBS" -n 1 bash -c 'run_one $0' < "$OUT/src/cases.txt"
while read -r c; do cat "$OUT/o/run.$c.tsv"; done < "$OUT/src/cases.txt" > "$OUT/run.tsv"
# notes
for f in "$OUT/notes/"*.txt; do
  n=$(basename "$f" .txt)
  { grep -E 'note:|warning:|error:' "$f" || true; } | sed -E 's/^[^:]*:[0-9]+:[0-9]+: //; s/\t/ /g' | sort | uniq -c |
    while read -r k l; do printf 'psabi\t%s\t%s\t%s\n' "$n" "$l" "$k"; done
done > "$OUT/psabi.tsv"
# assembly facts: the narrow-argument stores and extensions
asm_rows() {
  "$CC" -O2 -std=gnu11 -S "$D/narrowcall.c" -o "$OUT/s/narrowcall.s"
  # one row per function: its instructions, without directives
  awk '/^[a-z_0-9]+:$/{if (f) print f"\t"b; f=substr($0,1,length($0)-1); b=""; next}
       /^\t\./ || /^\./ {next}
       /^\t[a-z]/ && f {sub(/^\t/,""); gsub(/\t/," "); b = b (b==""?"":"; ") $0}
       END{if (f) print f"\t"b}' "$OUT/s/narrowcall.s" |
    while IFS=$'\t' read -r fn body; do printf 'asm\tnarrowcall\t%s\t%s\n' "$fn" "$body"; done
}
asm_rows > "$OUT/asm.tsv"
{ printf 'compiler\tprobe\tcase\titem\tvalue\n'
  cat "$OUT/unsupported.tsv" "$OUT/run.tsv" "$OUT/psabi.tsv" "$OUT/asm.tsv" | sed "s|^|$ID\t|"; } > "$OUT/results.tsv"
echo "$CCV" > "$OUT/compiler.txt"
echo "rows: $(($(wc -l < "$OUT/results.tsv") - 1)); crashes: $(grep -c CRASH "$OUT/results.tsv" || true); callee FAIL: $(grep -P '\tcallee\t' "$OUT/results.tsv" | grep -c FAIL || true); retcaller FAIL: $(grep -P '\tretcaller\t' "$OUT/results.tsv" | grep -c FAIL || true)"
