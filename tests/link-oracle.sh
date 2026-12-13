#!/usr/bin/env bash
# The link oracle: assembles, links and runs the code-model samples (see tests/LinkOracle.lean).
#   tests/link-oracle.sh
# Needs `gcc` (with `as` and `ld`) and `readelf`.
set -uo pipefail
cd "$(dirname "$0")/.."
lake build link-oracle >/dev/null || { echo "link-oracle: build failed"; exit 2; }
. tests/elf/lib.sh
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
.lake/build/bin/link-oracle "$tmp" || exit 1
fail=0
note() { echo "FAIL: $*"; fail=1; }

asm() { lxa_as "$1.s" "$1.o" 2> "$1.err" || { note "as rejects $1.s"; head -5 "$1.err"; return 1; }; }

# No dynamic relocations against read-only segments.
notextrel() {
  if readelf -dW "$1" | grep -q TEXTREL; then note "$1 has TEXTREL"; fi
}

run() {
  if ! "$@" > "$tmp/run.out" 2>&1; then note "running $* failed:"; head -20 "$tmp/run.out"; fi
}

cd "$tmp"
# Non-PIC: a position-dependent executable.
if asm nonpic && gcc -no-pie -fno-pie -o nonpic nonpic-harness.c nonpic.o 2> nonpic.ld; then
  run ./nonpic
else note "linking nonpic failed"; head -5 nonpic.ld; fi
# PIE.
if asm pie && gcc -pie -fPIE -Wl,-z,text -o pie pie-harness.c pie.o 2> pie.ld; then
  notextrel pie; run ./pie
else note "linking pie failed"; head -5 pie.ld; fi
# PIC: a shared library, and a PIE harness linked against it that interposes its globals.
if asm pic && gcc -shared -Wl,-z,text -o liblx.so pic.o 2> pic.ld &&
    gcc -pie -fPIE -Wl,-z,text -o pic pic-harness.c -L. -llx -Wl,-rpath,"$tmp" 2>> pic.ld; then
  notextrel liblx.so; notextrel pic; run ./pic
else note "linking pic failed"; head -5 pic.ld; fi
# PIC with initial-exec TLS: the GOT slots of the thread-pointer offsets are filled by the loader.
if asm pic-ie && gcc -shared -Wl,-z,text -o liblx-ie.so pic-ie.o 2> pic-ie.ld &&
    gcc -pie -fPIE -Wl,-z,text -o pic-ie pic-ie-harness.c -L. -llx-ie -Wl,-rpath,"$tmp" 2>> pic-ie.ld; then
  notextrel liblx-ie.so; notextrel pic-ie
  ntp=$(readelf -rW liblx-ie.so | grep -c R_X86_64_TPOFF64)
  [ "$ntp" -ge 4 ] || note "liblx-ie.so has $ntp R_X86_64_TPOFF64 relocations, expected 4"
  run ./pic-ie
else note "linking pic-ie failed"; head -5 pic-ie.ld; fi

# Negative samples: the checker rejects them, and so must the linker with -z text.
nneg=0
for s in neg-*.s; do
  b=${s%.s}; nneg=$((nneg + 1))
  asm "$b" || continue
  case $b in
    neg-pie-*) cmd=(gcc -pie -nostartfiles -Wl,-z,text -Wl,-e,lx_f -o "$b" "$b.o") ;;
    neg-pic-*) cmd=(gcc -shared -Wl,-z,text -o "$b.so" "$b.o") ;;
  esac
  if "${cmd[@]}" 2> "$b.ld"; then note "$b links, but the checker rejects it"; fi
done

lxa_compare "$tmp" || fail=1
if [ $fail -eq 0 ]; then
  echo "link-oracle: ok (nonpic, pie, pic, pic-ie samples linked and run, no TEXTREL; $nneg rejected samples fail to link)"
fi
exit $fail
