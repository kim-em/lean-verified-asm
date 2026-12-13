#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# TLS harness: tls-gen writes accessors of thread-local variables by `Tls.address` under the
# nonPic, pie and pic code models (checked by Program.check and Program.checkLink); the models
# of the accesses actually emitted (models.txt, per accessor function) must be the expected
# ones, and each accessor's relocations in the assembled object must be exactly its model's,
# counted, each TLS one against the accessor's own variable and PLT32 against __tls_get_addr
# (LE: one TPOFF32; IE: one GOTTPOFF; GD: one TLSGD and one PLT32; LD: one TLSLD, one PLT32
# and one DTPOFF32), so a second lookup or another variable's relocation is rejected. They are
# assembled with `as --fatal-warnings` and
# linked (-z text, no TEXTREL) with the C driver main.c (which defines lx_counter) and libtls.so
# (which defines lx_libtls):
#   nonpic: gen_nonpic.o in a -no-pie executable;   pie: gen_pie.o in a PIE;
#   lib:    gen_pic.o as libgen.so, linked by a PIE (with the initial-exec accessors);
#   dlopen: gen_dyn.o (general- and local-dynamic accessors only) as libdyn.so, dlopen'ed by a
#           PIE; libdyn.so must not have the STATIC_TLS flag (DF_STATIC_TLS), which the
#           initial-exec accessors would set and which can make dlopen fail;
#   picexe: gen_pic.o in a PIE (ld relaxes general- and local-dynamic: the padding must be the
#           one the TLS ABI specifies);
#   ldonly: gen_ld.o (local-dynamic accessors only, each with a self-move the peephole pass
#           deletes under LXA_PEEPHOLE, which tls-gen checks) as libld.so, dlopen'ed by a PIE.
# Each runs with lazy and eager binding; see main.c for the checks. Then tests/tls/bytes.sh.
# Under LXA_EMIT=obj (tests/elf/run.sh) the direct objects are linked instead of `as`'s, and
# compared with them.
#
# Usage: tests/tls/run.sh [REPEAT]   (run every executable REPEAT times; default 1)
set -euo pipefail
cd "$(dirname "$0")/../.."
. tests/elf/lib.sh
repeat=${1:-1}
root=$PWD
lake build tls-gen >/dev/null
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
.lake/build/bin/tls-gen "$tmp"
cd "$tmp"
cat > expected.txt <<'MODELS'
nonpic lx_own LE
nonpic lx_own_loc LE
nonpic lx_counter IE
nonpic lx_libtls IE
pie lx_own LE
pie lx_own_loc LE
pie lx_counter IE
pie lx_libtls IE
pic lx_own GD
pic lx_own_loc LD
pic lx_own_hid LD
pic lx_own_hid_ie IE
pic lx_counter GD
pic lx_counter_ie IE
pic lx_libtls GD
ld lx_own_loc LD
ld lx_own_hid LD
MODELS
# per accessor function (`_addr`, `_inc`); `dyn` (gen_dyn.s) is `pic` without initial-exec
# (`ld`, gen_ld.s, is written last)
{ grep -v '^ld ' expected.txt; awk '$1 == "pic" && $2 !~ /_ie$/ { print "dyn", $2, $3 }' expected.txt
  grep '^ld ' expected.txt; } |
  awk '{ print $1, $2 "_addr", $3; print $1, $2 "_inc", $3 }' > expected_fns.txt
diff expected_fns.txt models.txt || { echo "tls: the emitted accesses have other models"; exit 1; }
init() { case $1 in lx_counter) echo 5 ;; lx_libtls) echo 7 ;; lx_own) echo 0x1111 ;;
  lx_own_loc) echo 0x2222 ;; lx_own_hid) echo 0x3333 ;; esac; }
# acc.h for code model $1; $2 = 1 to include the initial-exec accessors.
acc() {
  awk -v cm="$1" '$1 == cm { print $2 }' expected.txt | while read -r a; do
    case $a in *_ie) [ "$2" = 1 ] || continue; s=${a%_ie} ;; *) s=$a ;; esac
    echo "ACC(\"$s\", \"$a\", $(init "$s"))"
  done
}
for cm in nonpic pie pic dyn ld; do lxa_as "gen_$cm.s" "gen_$cm.o"; done
# each accessor's relocations (type and target, counted) against the model listed for it
python3 - models.txt <<'PY'
import re, subprocess, sys
from collections import Counter
want = {"LE": ["R_X86_64_TPOFF32"], "IE": ["R_X86_64_GOTTPOFF"],
        "GD": ["R_X86_64_TLSGD", "R_X86_64_PLT32"],
        "LD": ["R_X86_64_TLSLD", "R_X86_64_PLT32", "R_X86_64_DTPOFF32"]}
def expect(fn, m):
    # the accessor's variable: the function name without _addr/_inc and _ie
    var = re.sub(r"(_ie)?_(addr|inc)$", "", fn)
    return Counter((t, "__tls_get_addr" if t == "R_X86_64_PLT32" else var) for t in want[m])
models = {}
for line in open(sys.argv[1]):
    cm, fn, m = line.split()
    models.setdefault(cm, {})[fn] = m
ok = True
for cm, fns in models.items():
    out = subprocess.run(["objdump", "-dr", "-w", f"gen_{cm}.o"], capture_output=True, text=True,
                         check=True).stdout
    rel, fn = {}, None
    for line in out.splitlines():
        h = re.match(r"^[0-9a-f]+ <([^>]+)>:$", line)
        if h:
            fn = h.group(1); rel[fn] = Counter(); continue
        for t, sym in re.findall(r"\t[0-9a-f]+: (R_X86_64_\w+)\t([^\s+-]+)", line):
            rel[fn][(t, sym)] += 1
    for f, m in fns.items():
        got, exp = rel.get(f, Counter()), expect(f, m)
        if got != exp:
            print(f"FAIL: gen_{cm}.o: {f} ({m}) has relocations {sorted(got.items())}, not {sorted(exp.items())}")
            ok = False
sys.exit(0 if ok else 1)
PY
cflags=(-O1 -Wall -Werror -pthread -Wl,-z,text -Wl,--export-dynamic)
gcc -O1 -fPIC -shared -Wl,-z,text -o libtls.so "$root/tests/tls/libtls.c"
gcc -shared -Wl,-z,text -o libgen.so gen_pic.o -L. -ltls
gcc -shared -Wl,-z,text -o libdyn.so gen_dyn.o -L. -ltls
gcc -shared -Wl,-z,text -o libld.so gen_ld.o -L. -ltls
if readelf -dW libdyn.so | grep -q STATIC_TLS; then echo "FAIL: libdyn.so has STATIC_TLS"; exit 1; fi
readelf -dW libgen.so | grep -q STATIC_TLS || { echo "FAIL: libgen.so (initial-exec) lacks STATIC_TLS"; exit 1; }
libs=(-L. -Wl,--no-as-needed -ltls -ldl -Wl,-rpath,"$tmp")
build() { # name cm ie extra...
  local n=$1 cm=$2 ie=$3; shift 3
  mkdir -p "$n"; acc "$cm" "$ie" > "$n/acc.h"
  # --no-as-needed comes first: Ubuntu's gcc links --as-needed, which would
  # drop -lgen (main.c reaches it only through dlsym).
  gcc "${cflags[@]}" -I"$n" -o "$n/main" "$root/tests/tls/main.c" -Wl,--no-as-needed "$@" "${libs[@]}"
}
build nonpic nonpic 0 -fno-pie -no-pie gen_nonpic.o
build pie pie 0 -fPIE -pie gen_pie.o
build lib pic 1 -fPIE -pie -lgen
build dlopen pic 0 -fPIE -pie -DLX_DLOPEN='"libdyn.so"'
build picexe pic 1 -fPIE -pie gen_pic.o
build ldonly ld 0 -fPIE -pie -DLX_DLOPEN='"libld.so"'
fail=0
for f in libtls.so libgen.so libdyn.so libld.so */main; do
  if readelf -dW "$f" | grep -q TEXTREL; then echo "FAIL: $f has TEXTREL"; fail=1; fi
done
n=0; checks=0
for e in nonpic pie lib dlopen picexe ldonly; do
  for _ in $(seq "$repeat"); do
    for now in "" 1; do
      if ! out=$(LD_BIND_NOW=$now "./$e/main" 2>&1); then echo "FAIL ($e):"; echo "$out" | head; fail=1; fi
      c=$(echo "$out" | sed -n 's/^ok \([0-9]*\) checks$/\1/p'); n=$((n + 1)); checks=$((checks + ${c:-0}))
    done
  done
done
[ $fail -eq 0 ] || exit 1
echo "tls: ok ($n runs, $checks checks, of 6 executables: nonpic, pie, libgen.so linked, libdyn.so dlopen'ed, gen_pic.o in a PIE, libld.so dlopen'ed)"
lxa_compare "$tmp"
cd "$root"
tests/tls/bytes.sh
