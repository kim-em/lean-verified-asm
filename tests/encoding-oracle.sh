#!/usr/bin/env bash
# The encoding oracle: compares the encoder with GNU `as` (see tests/EncodingOracle.lean).
#   tests/encoding-oracle.sh [quick|large] [SEED]
# Needs `as`, `objcopy`, `nm`, `readelf` and `objdump` (binutils).
set -uo pipefail
cd "$(dirname "$0")/.."
mode=${1:-quick}
seed=${2:-20261212}
lake build encoding-oracle >/dev/null || { echo "encoding-oracle: build failed"; exit 2; }
. tests/elf/lib.sh
exe=.lake/build/bin/encoding-oracle
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0

# Exit 1: the checker accepts an unencodable sample (reported; the other checks still run).
st=0; "$exe" gen "$mode" "$seed" "$tmp" || st=$?
[ $st -eq 1 ] && fail=1
[ $st -gt 1 ] && exit 2

# Instances: compare bytes and relocations.
if ! as --64 --fatal-warnings "$tmp/cases.s" -o "$tmp/cases.o" 2> "$tmp/cases.err"; then
  echo "FAIL: as rejects generated instances:"; head -20 "$tmp/cases.err"; exit 1
fi
objcopy -O binary --only-section=.text "$tmp/cases.o" "$tmp/text.bin"
nm "$tmp/cases.o" > "$tmp/syms.txt"
readelf -rW "$tmp/cases.o" > "$tmp/relocs.txt"
"$exe" compare "$mode" "$seed" "$tmp" || fail=1

# The text path: objdump of as's object, and of our bytes and fixups (ours.s), on every instance.
if ! as --64 --fatal-warnings "$tmp/ours.s" -o "$tmp/ours.o" 2> "$tmp/ours.err"; then
  echo "FAIL: as rejects our bytes and relocations:"; head -20 "$tmp/ours.err"; exit 1
fi
for o in as:cases ours:ours; do
  if ! objdump -drz --no-show-raw-insn -w "$tmp/${o#*:}.o" > "$tmp/dis_${o%%:*}.txt"; then
    echo "FAIL: objdump failed on ${o#*:}.o"; exit 1
  fi
done
"$exe" text "$mode" "$seed" "$tmp" || fail=1

# Unencodable forms: as must reject every line.
n=$(wc -l < "$tmp/unencodable.s")
as --64 --fatal-warnings "$tmp/unencodable.s" -o "$tmp/u.o" 2> "$tmp/u.err"
for i in $(seq 1 "$n"); do
  if ! grep -q "unencodable.s:$i: \(Error\|Warning\)" "$tmp/u.err"; then
    echo "FAIL: as accepts unencodable line $i: $(sed -n "${i}p" "$tmp/unencodable.s")"; fail=1
  fi
done
echo "encoding-oracle: as rejects all $n unencodable samples" | { [ $fail -eq 0 ] && cat || true; }

# The forms GNU `as` rejects from 2.46 on (and 2.41 accepts): checked with such an `as` only;
# the encoder refuses them whatever the version.
n=$(wc -l < "$tmp/unencodable-246.s")
v=$(lxa_as_version)
if lxa_version_ge "$v" 2.46; then
  f0=$fail
  as --64 --fatal-warnings "$tmp/unencodable-246.s" -o "$tmp/u.o" 2> "$tmp/u246.err"
  for i in $(seq 1 "$n"); do
    if ! grep -q "unencodable-246.s:$i: \(Error\|Warning\)" "$tmp/u246.err"; then
      echo "FAIL: as $v accepts unencodable line $i: $(sed -n "${i}p" "$tmp/unencodable-246.s")"; fail=1
    fi
  done
  [ $fail -eq $f0 ] && echo "encoding-oracle: as $v rejects all $n samples rejected from binutils 2.46 on"
else
  echo "encoding-oracle: as $v is older than 2.46: its $n samples rejected from 2.46 on not checked"
fi

# Feature-gated and unsupported forms: as accepts them.
if as --64 --fatal-warnings "$tmp/accepted.s" -o "$tmp/a.o" 2> "$tmp/a.err"; then
  echo "encoding-oracle: as accepts the feature-gated, unsupported and refused samples"
else
  echo "FAIL: as rejects feature-gated, unsupported or refused samples:"; cat "$tmp/a.err"; fail=1
fi

[ $fail -eq 0 ] && echo "encoding-oracle ($mode): ok"
exit $fail
