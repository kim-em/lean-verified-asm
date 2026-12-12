#!/usr/bin/env bash
# The encoding oracle: compares the encoder with GNU `as` (see tests/EncodingOracle.lean).
#   tests/encoding-oracle.sh [quick|large] [SEED]
# Needs `as`, `objcopy`, `nm`, `readelf` and `objdump` (binutils).
set -uo pipefail
cd "$(dirname "$0")/.."
mode=${1:-quick}
seed=${2:-20261212}
lake build encoding-oracle >/dev/null || { echo "encoding-oracle: build failed"; exit 2; }
exe=.lake/build/bin/encoding-oracle
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0

"$exe" gen "$mode" "$seed" "$tmp" || exit 2

# Instances: compare bytes and relocations.
if ! as --64 --fatal-warnings "$tmp/cases.s" -o "$tmp/cases.o" 2> "$tmp/cases.err"; then
  echo "FAIL: as rejects generated instances:"; head -20 "$tmp/cases.err"; exit 1
fi
objcopy -O binary --only-section=.text "$tmp/cases.o" "$tmp/text.bin"
nm "$tmp/cases.o" > "$tmp/syms.txt"
readelf -rW "$tmp/cases.o" > "$tmp/relocs.txt"
"$exe" compare "$mode" "$seed" "$tmp" || fail=1

# Alternative encodings: both must disassemble to the same instruction.
dis() {
  printf "$(echo "$1" | sed 's/\([0-9a-f][0-9a-f]\) */\\x\1/g')" > "$tmp/x.bin"
  objdump -D -b binary -mi386:x86-64 "$tmp/x.bin" |
    awk -F'\t' '/^ +0:/ { print $3 }' | sed -e 's/ *#.*//' -e 's/  */ /g'
}
nalt=0
while IFS=$'\t' read -r k ours theirs att how; do
  nalt=$((nalt + 1))
  a=$(dis "$ours"); b=$(dis "$theirs")
  if [ "$how" = known ]; then
    echo "  alternative [$k] $att: ours [$ours] ($a), as [$theirs] ($b) (documented)"
  elif [ "$a" != "$b" ]; then
    echo "FAIL: alternative [$k] $att: objdump gives '$a' for ours, '$b' for as"; fail=1
  fi
done < "$tmp/alts.txt"

# Unencodable forms: as must reject every line.
n=$(wc -l < "$tmp/unencodable.s")
as --64 --fatal-warnings "$tmp/unencodable.s" -o "$tmp/u.o" 2> "$tmp/u.err"
for i in $(seq 1 "$n"); do
  if ! grep -q "unencodable.s:$i: \(Error\|Warning\)" "$tmp/u.err"; then
    echo "FAIL: as accepts unencodable line $i: $(sed -n "${i}p" "$tmp/unencodable.s")"; fail=1
  fi
done
echo "encoding-oracle: as rejects all $n unencodable samples" | { [ $fail -eq 0 ] && cat || true; }

# Feature-gated and unsupported forms: as accepts them.
if as --64 --fatal-warnings "$tmp/accepted.s" -o "$tmp/a.o" 2> "$tmp/a.err"; then
  echo "encoding-oracle: as accepts the feature-gated and unsupported samples"
else
  echo "FAIL: as rejects feature-gated or unsupported samples:"; cat "$tmp/a.err"; fail=1
fi

[ $fail -eq 0 ] && echo "encoding-oracle ($mode): ok"
exit $fail
