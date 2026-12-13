#!/usr/bin/env bash
# The jump-table and constant-pool harness (see tests/JumpHarness.lean).
#   tests/jump-harness.sh [quick|long] [SEED]
# quick: 20 random switches and 20 random constants; long: 300 of each.
# Needs `gcc` (with `as` and `ld`), `readelf`, `objdump` and `python3`.
set -uo pipefail
cd "$(dirname "$0")/.."
mode=${1:-quick}
seed=${2:-1}
case $mode in
  quick) count=20 ;;
  long) count=300 ;;
  *) echo "usage: $0 [quick|long] [SEED]"; exit 2 ;;
esac
lake build jump-harness >/dev/null || { echo "jump-harness: build failed"; exit 2; }
check=$PWD/tests/jump_check.py
. tests/elf/lib.sh
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
.lake/build/bin/jump-harness "$tmp" "$seed" "$count" || exit 1
fail=0
note() { echo "FAIL: $*"; fail=1; }
cd "$tmp"

# `as -L` keeps the local labels, for the endbr64 check of the linked tables.
asm() {
  lxa_as "$1.s" "$1.o" 2> "$1.err" &&
    lxa_as "$1.s" "$1-L.o" -L 2>> "$1.err" ||
    { note "as rejects $1.s"; head -5 "$1.err"; return 1; }
}
notextrel() { if readelf -dW "$1" | grep -q TEXTREL; then note "$1 has TEXTREL"; fi; }
# (The notes are read in full first: with `pipefail`, `grep -q` exiting early would make a
# still-writing `readelf` fail with SIGPIPE, and the check with it.)
ibt() { local n; n=$(readelf -nW "$1" 2>/dev/null); grep -q "x86 feature: IBT" <<< "$n"; }
run() {
  if "$@" > run.out 2>&1; then tail -1 run.out | sed "s|^|  $*: |"
  else note "running $* failed:"; head -20 run.out; fi
}

# Does this toolchain's C runtime carry the IBT property (so that a linked output has it)?
echo 'int main(void) { return 0; }' > ctl.c
gcc -fcf-protection=full -o ctl ctl.c && ibt ctl && crtibt=1 || crtibt=0

# link NAME OBJ CM HARNESS CET: link OBJ (assembled from NAME.s) with the C harness under the code
# model CM, as an executable (nonpic, pie) or a shared library and a PIE harness (pic); prints the
# outputs, executable last.
link() {
  local name=$1 obj=$2 cm=$3 h=$4 cet=$5 cf=()
  [ "$cet" = 1 ] && cf=(-fcf-protection=full)
  case $cm in
    nonpic) gcc -O2 "${cf[@]}" -no-pie -fno-pie -o "$name-$cm" "$h" "$obj" 2> ld.err &&
      echo "$name-$cm" ;;
    pie) gcc -O2 "${cf[@]}" -fPIE -pie -Wl,-z,text -o "$name-$cm" "$h" "$obj" 2> ld.err &&
      echo "$name-$cm" ;;
    pic) gcc -shared -Wl,-z,text -o "lib$name.so" "$obj" 2> ld.err &&
      gcc -O2 "${cf[@]}" -fPIE -pie -Wl,-z,text -o "$name-$cm" "$h" -L. -l"$name" \
        -Wl,-rpath,"$tmp" 2>> ld.err && echo "lib$name.so $name-$cm" ;;
  esac
}

nsw=0
for form in abs rel; do
  for cet in off notrack endbr; do
    name=sw-$form-$cet
    asm "$name" || continue
    c=0; [ "$cet" != off ] && c=1
    if [ $c = 1 ]; then ibt "$name.o" || note "$name.o has no IBT property"
    elif ibt "$name.o"; then note "$name.o has the IBT property"; fi
    if [ "$cet" = notrack ]; then python3 "$check" notrack "$name.o" | sed 's/^/  /' || fail=1; fi
    if [ $form = abs ]; then cmsl="nonpic"; else cmsl="nonpic pie pic"; fi
    for cm in $cmsl; do
      if outs=$(link "$name" "$name.o" "$cm" sw-harness.c $c); then
        for o in $outs; do notextrel "$o"; done
        if [ $c = 1 ] && [ $crtibt = 1 ]; then
          for o in $outs; do ibt "$o" || note "$o has no IBT property"; done
        fi
        run "./${outs##* }"; nsw=$((nsw + 1))
      else note "linking $name ($cm) failed"; head -5 ld.err; fi
      if [ "$cet" = endbr ]; then
        if outs=$(link "$name-L" "$name-L.o" "$cm" sw-harness.c 1); then
          for o in $outs; do
            [ "${o%.so}" != "$o" ] || [ "$cm" != pic ] || continue
            python3 "$check" endbr "$o" sw-tables.txt $form | sed 's/^/  /' || fail=1
          done
        else note "linking $name-L ($cm) failed"; head -5 ld.err; fi
      fi
    done
    # The absolute form is position-dependent: the linker must reject it with -z text.
    if [ $form = abs ]; then
      if gcc -shared -Wl,-z,text -o "lib$name-neg.so" "$name.o" 2> /dev/null; then
        note "$name.o links into a shared library with -z text"; fi
      if gcc -fPIE -pie -Wl,-z,text -o "$name-neg" sw-harness.c "$name.o" 2> /dev/null; then
        note "$name.o links into a PIE with -z text"; fi
    fi
  done
done

read -r n4 n8 nloads < pool-expect.txt
npool=0
for name in pool pool-cet; do
  asm "$name" || continue
  c=0; [ $name = pool-cet ] && c=1
  python3 "$check" pool "$name.o" "$n4" "$n8" | sed 's/^/  /' || fail=1
  [ $c = 1 ] && { ibt "$name.o" || note "$name.o has no IBT property"; }
  for cm in nonpic pie pic; do
    if outs=$(link "$name" "$name.o" "$cm" pool-harness.c $c); then
      for o in $outs; do notextrel "$o"; done
      run "./${outs##* }"; npool=$((npool + 1))
    else note "linking $name ($cm) failed"; head -5 ld.err; fi
  done
done

# The CET helper sample (a table-free program `peephole` changes under LXA_PEEPHOLE): it must
# carry the IBT property, start with endbr64 and compute its sums, called directly and through a
# pointer, in every code model.
nhelper=0
if asm helper; then
  ibt helper.o || note "helper.o has no IBT property"
  objdump -d helper.o | grep -A1 '<jh_helper>:' | grep -q endbr64 ||
    note "jh_helper does not start with endbr64"
  for cm in nonpic pie pic; do
    if outs=$(link helper helper.o "$cm" helper-harness.c 1); then
      for o in $outs; do notextrel "$o"; done
      if [ $crtibt = 1 ]; then
        for o in $outs; do ibt "$o" || note "$o has no IBT property"; done
      fi
      run "./${outs##* }"; nhelper=$((nhelper + 1))
    else note "linking helper ($cm) failed"; head -5 ld.err; fi
  done
fi

lxa_compare "$tmp" || fail=1
if [ $fail -eq 0 ]; then
  echo "jump-harness: ok ($mode, seed $seed: $count switches in $nsw linked programs" \
    "(abs: nonpic; rel: nonpic, pie, pic; CET off/notrack/endbr); $nloads constant loads" \
    "($n4 float + $n8 double pool entries) in $npool linked programs; the CET helper in" \
    "$nhelper; no TEXTREL)"
fi
exit $fail
