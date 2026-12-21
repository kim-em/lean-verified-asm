#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 atomics compared with GCC (milestone 20, step 20.20a):
#   tests/aarch64/atomics/compare.sh                                          (arm64)
#   PATH=$CROSS/wrap:$PATH tests/aarch64/atomics/compare.sh                   (any host)
# It runs nothing on the target, so it needs no LXA_EXEC.
#
# For every row of the matrix (tests/aarch64/atomics/matrix.txt), one C function with GCC's
# __atomic builtin for the row's operation, size and orders, its result used, compiled by the
# `gcc` on PATH with `-O2 -mno-outline-atomics` and `-march=armv8-a` (baseline rows),
# `armv8-a+rcpc` (rcpc) or `armv8-a+lse` (lse); and the generator's function for the row
# (atomics.s, seed 1, assembled with `as --fatal-warnings`). Both objects are read by
# `a64-atomics-facts` (tests/A64AtomicsFacts.lean), which decodes every word of each function
# symbol's extent (its ELF value and size; a run of zero words is decoded like any other, as
# udf #0) with our AArch64 decoder, and prints each instruction's text, control flow, branch
# target and tested register (a ret's too), written registers (architectural: w and x alike),
# store-exclusive status register, and whether any relocation applies to it.
#
# Each function must match one of a few templates, the shapes GCC's output and ours come in
# (shape()). Every word is classified (a register operation from a fixed list, a plain or
# ordered load or store, an LSE access, a barrier, a load- or store-exclusive, cbnz, b.ne, b.eq,
# b or ret; anything else, a relocation on any word, or a write to x30 matches none), and the
# class string must be one of:
#   - straight-line: register operations, loads, stores, LSE accesses and barriers, then ret;
#   - the LL/SC loop: register operations, then the head ld{a}xr, register operations,
#     st{l}xr ws and `cbnz ws, head`, then ret;
#   - a strong compare-exchange: the expected value's load, register operations, the LL/SC loop
#     with its compare and `b.ne` to the exit, and the exit: a register operation and `b.eq`
#     over the writeback store to the ret (GCC's), or a register operation and `b` over the
#     writeback (the b.ne's target), a register operation and the ret (ours);
#   - a weak compare-exchange: the same with no retry, its status tested by `subs` (read by the
#     exit's b.eq; GCC's) or by `cbnz ws` to the writeback (ours);
#   - the LSE compare-exchange: the expected value's load, register operations, cas, register
#     operations and `b.eq` over the writeback store to the ret;
# with every branch to the template's own target, the store-exclusive to the load-exclusive's
# base register, unwritten between them, the cbnz (or subs) reading the store-exclusive's
# status, and the ret through x30. A function that matches none fails as an unrecognized shape
# (gcc.shape), or with the role it breaks (gcc.roles). Both sides must match a template of the
# same family, one the row's operation admits (gcc.family): a strong or weak compare-exchange's
# loop, or the LSE cas, for its compare-exchange rows, and straight-line or the LL/SC loop for
# the rest. Then their access sequences must be equal: every load, store (exclusive, ordered,
# LSE or plain) and barrier in program order, as its mnemonic (size suffix included), the
# architectural width of each data register (w or x), a barrier's operand (dmb ish against
# ishld), and for an LSE load-operate or swap whether its destination is the zero register (the
# `st<op>` aliases read as `ld<op>` with a zero destination). Each row gives a ledger line
# `RUN gcc ROW@gcc-VERSION - done insns=OURS,GCC|fail WHY`, and `matrix.py join gcc` must find
# every row done, with its evidence. A function name defined twice in an object is an error; a
# row's GCC peer must be defined in its own path's object, and in no other.
#
# Every failure names its claim, `[claim ID]` (docs/ASM-aarch64.md, "The claims and their
# controls"). The clean comparison must pass first. Then the negative controls run, each
# recorded with its diagnostic and printed `control NAME: caught`: the gcc join must refuse its
# ledger with a record removed, repeated, without its evidence, or with evidence of the wrong
# arity, a second record of a row on another CPU (a gcc record's CPU is `-`), and the clean ledger
# as a mutant's; each mutant (one row of atomics.s edited by lib.sh's atomics_mutate, or the GCC
# side's C changed) must assemble, and its comparison must exit 0 with a complete ledger in which
# exactly its row fails, once, and every other row is done with its evidence (matrix.py join gcc
# --mutant). The mutants (each commented where it is made) break the sequence, a barrier
# operand, a register width, a size suffix or a zero destination; add a branch, trap, undecoded
# word, call, relocation or instruction no template has; break a register role; give a row
# another family's loop; or remove a function or a GCC peer, or put a peer in two objects or
# the wrong one. The join must also refuse a mutant's ledger cut after its row, and one in which
# its row fails twice. Every comparison and join runs through lib.sh's `tool` (its exit status
# checked) and its ledger through matrix.py's record layer. Last, `matrix.py claims` must find
# the claims table equal to the sources' ids and every control of compare.sh caught by its own
# claim.
set -uo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../../.."
dir=tests/aarch64/atomics
. "$dir/lib.sh"
lake build a64-atomics-gen a64-atomics-facts >/dev/null || { echo "a64-atomics-gcc: [harness] build failed"; exit 2; }
gen=$PWD/.lake/build/bin/a64-atomics-gen facts=$PWD/.lake/build/bin/a64-atomics-facts
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0
bad() { echo "a64-atomics-gcc: FAIL: $*"; fail=1; }  # [relay] each caller's message is tagged
ver=gcc-$(gcc -dumpfullversion)
echo "a64-atomics-gcc: $(command -v gcc): $(gcc --version | head -1) ($ver); as: $(as --version | head -1)"

cat > "$tmp/cmp.py" <<'PY'
import re, sys
ORD = {o: f'__ATOMIC_{o.upper()}' for o in ['relaxed', 'consume', 'acquire', 'release', 'acq_rel', 'seq_cst']}

def rows(matrix):
    return [l.split() for l in open(matrix) if l.strip()]

def rid(r): return '.'.join(r)

def fname(r):
    return 'lxa_a_' + '_'.join(x for x in r if x != '-')

def csrc(matrix, path, drop):
    out = ['#include <stdint.h>']
    for r in rows(matrix):
        op, size, s, f, p = r
        if p != path or rid(r) == drop: continue
        n = fname(r)
        if op == 'fence':
            out.append(f'void {n}(void) {{ __atomic_thread_fence({ORD[s]}); }}'); continue
        t = f'uint{8 * int(size)}_t'
        if op == 'load':
            out.append(f'{t} {n}({t} *p) {{ return __atomic_load_n(p, {ORD[s]}); }}')
        elif op == 'store':
            out.append(f'void {n}({t} *p, {t} v) {{ __atomic_store_n(p, v, {ORD[s]}); }}')
        elif op == 'exchange':
            out.append(f'{t} {n}({t} *p, {t} v) {{ return __atomic_exchange_n(p, v, {ORD[s]}); }}')
        elif op.startswith('fetch_'):
            out.append(f'{t} {n}({t} *p, {t} v) {{ return __atomic_{op}(p, v, {ORD[s]}); }}')
        else:
            weak = int(op == 'cas_weak')
            out.append(f'_Bool {n}({t} *p, {t} *e, {t} d) {{ return __atomic_compare_exchange_n(p, e, d, {weak}, {ORD[s]}, {ORD[f]}); }}')
    print('\n'.join(out))

LDX = re.compile(r'^ld(a?)xr[bh]?$')
STX = re.compile(r'^st(l?)xr[bh]?$')
MEM = re.compile(r'^(ldr|ldar|ldapr|str|stlr)[bh]?$')
LSE = re.compile(r'^(cas|swp|ld(add|clr|eor|set|smax|smin|umax|umin)|st(add|clr|eor|set|smax|smin|umax|umin))a?l?[bh]?$')
LSE_OP = re.compile(r'^(ldadd|ldclr|ldeor|ldset|ldsmax|ldsmin|ldumax|ldumin|swp)a?l?[bh]?$')
ST_ALIAS = re.compile(r'^st(add|clr|eor|set|smax|smin|umax|umin)(l?)([bh]?)$')
# The register operations the templates admit: those GCC's and our functions use.
ALU = {'add', 'sub', 'subs', 'and', 'orr', 'orn', 'eor', 'csinc', 'movz'}
BRANCH = {'cbnz': 'n', 'b.ne': 'c', 'b.eq': 'e', 'b': 'b', 'ret': 'R'}

def letter(x):
    """An instruction's class in the templates: A a register operation, M a plain or ordered
    load or store, L an LSE access, D a barrier, X a load-exclusive, S a store-exclusive; the
    branches n (cbnz), c (b.ne), e (b.eq), b and R (ret); '?' anything else."""
    mn, cf = x['mn'], x['cf']
    if cf != '-': return BRANCH.get(cf, '?')
    if mn in ALU: return 'A'
    if MEM.match(mn): return 'M'
    if LSE.match(mn): return 'L'
    if mn in ('dmb', 'dsb', 'isb'): return 'D'
    if LDX.match(mn): return 'X'
    if STX.match(mn): return 'S'
    return '?'

# The templates: (family, variant, the class string, the branch targets: {branch: target}, a
# position being a letter (its one occurrence), 'M2' the last M, or 'n+1' and 'S+2' the words
# after those). Every word of the function is in the string, so no other instruction, branch or
# edge is admitted.
TEMPLATES = [
    ('straight', 'straight-line', r'[AMLD]*R', {}),
    ('llsc', 'LL/SC loop', r'A*XA*SnR', {'n': 'X'}),
    ('cas-strong', 'LL/SC, exit by b.eq', r'MA*XA*cSnAeMR', {'c': 'n+1', 'n': 'X', 'e': 'R'}),
    ('cas-strong', 'LL/SC, exit by b', r'MA*XA*cSnAbMAR', {'c': 'M2', 'n': 'X', 'b': 'R'}),
    ('cas-weak', 'LL/SC, status tested by subs', r'MA*XA*cSAAeMR', {'c': 'S+2', 'e': 'R'}),
    ('cas-weak', 'LL/SC, status tested by cbnz', r'MA*XA*cSnAbMAR', {'c': 'M2', 'n': 'M2', 'b': 'R'}),
    ('cas-lse', 'LSE cas', r'MA*LA*eMR', {'e': 'R'}),
]

def base(x): return re.search(r'\[(x\d+|sp)\]', x['ops']).group(1)

def shape(mine):
    """The template the function's words match: (family, None), or (None, why not)."""
    def tag(x): return f'{x["mn"] or "?"}+{x["a"] - mine[0]["a"]}'
    for x in mine:
        if x['reloc']: return None, f'[claim gcc.shape] a relocation applies to {tag(x)}'
        if letter(x) == '?': return None, f'[claim gcc.shape] {tag(x)} is in no template'
        if 'x30' in x['w']: return None, f'[claim gcc.roles] {tag(x)} writes x30'
    if mine[-1]['cf'] == 'ret' and mine[-1]['r'] != 'x30':
        return None, f'[claim gcc.roles] {tag(mine[-1])} returns through {mine[-1]["r"]}, not x30'
    s = ''.join(letter(x) for x in mine)
    for fam, var, pat, edges in TEMPLATES:
        if not re.fullmatch(pat, s): continue
        at = {c: s.index(c) for c in set(s) if c != 'A' and s.count(c) == 1}
        at.update({'M2': s.rfind('M'), 'n+1': at.get('n', -2) + 1, 'S+2': at.get('S', -3) + 2})
        if any(mine[i]['t'] != mine[at[t]]['a'] for b, t in edges.items() for i in [at[b]]): continue
        if 'S' in at:
            x, st = mine[at['X']], mine[at['S']]
            ws = st['st']
            if base(x) != base(st) or any(base(x) in mine[i]['w'] for i in range(at['X'], at['S'])):
                return None, f'[claim gcc.roles] {var}: {tag(st)} is not to {tag(x)}\'s address, its base register unwritten between'
            if 'n' in at and mine[at['n']]['r'] != ws or ws == 'zr':
                return None, f'[claim gcc.roles] {var}: the cbnz does not test {tag(st)}\'s status'
            if 'n' not in at and not re.search(rf'\bw{ws[1:]}\b', mine[at['S'] + 1]['ops']):
                return None, f'[claim gcc.roles] {var}: {tag(mine[at["S"] + 1])} does not read {tag(st)}\'s status'
        return fam, None
    return None, f'[claim gcc.shape] unrecognized shape {s}'

def keys(facts):
    """a64-atomics-facts' output for an object -> {function: its key (a dict)}: its template
    (shape()), its access sequence and its number of words."""
    fns, cur = {}, None
    for line in open(facts):
        x = line.rstrip('\n').split('\t')
        if x[0] == 'F':
            if x[1] in fns: sys.exit(f'compare: [harness] {facts}: two functions named {x[1]}')
            cur = fns[x[1]] = []
        else:
            a, text, cf, t, r, bit, w, st, rel = x[1:]
            mn, _, ops = text.partition(' ')
            cur.append(dict(a=int(a), mn='' if text == '?' else mn, ops=ops, cf=cf, t=None if t == '-' else int(t),
                            r=r, w=set() if w == '-' else set(w.split(',')), st=st, reloc=rel == '1'))
    out = {}
    for fn, mine in fns.items():
        seq = []
        for x in mine:
            mn, ops = x['mn'], x['ops'].split('[')[0]
            regs = re.findall(r'\b([wx])(?:\d+|zr)\b', ops)
            zero = re.findall(r'\b[wx](\d+|zr)\b', ops)
            st = ST_ALIAS.match(mn)
            if st: seq.append(f'ld{st.group(1)}{st.group(2)}{st.group(3)}:{regs[0] * 2}:zd')
            elif mn in ('dmb', 'dsb', 'isb'): seq.append(f'{mn}:{x["ops"]}')
            elif letter(x) in 'MLXS':
                tok = f'{mn}:{"".join(regs)}'
                if LSE_OP.match(mn): tok += ':zd' if zero[1] == 'zr' else ':rd'
                seq.append(tok)
        fam, err = shape(mine) if mine else (None, '[claim gcc.shape] an empty function')
        out[fn] = dict(seq=tuple(seq), fam=fam, err=err, words=len(mine))
    return out

def why(a, b):
    """The key two different sequences differ in, with its claim."""
    if len(a) != len(b): return '[claim gcc.sequence] sequence'
    for x, y in zip(a, b):
        if x == y: continue
        xm, ym = x.split(':'), y.split(':')
        if xm[0] in ('dmb', 'dsb') and xm[0] == ym[0]: return '[claim gcc.barrier] barrier operand'
        if xm[0] == ym[0] and len(xm) > 2 and len(ym) > 2 and xm[1] == ym[1]: return '[claim gcc.zero-destination] zero destination'
        if xm[0] == ym[0]: return '[claim gcc.width] width'
        if re.sub(r'[bh]$', '', xm[0]) == re.sub(r'[bh]$', '', ym[0]): return '[claim gcc.suffix] size suffix'
        return '[claim gcc.sequence] sequence'
    return '[claim gcc.sequence] sequence'

PATHS = ['baseline', 'rcpc', 'lse']
# The families a row's operation admits.
FAMILY = {'cas_strong': {'cas-strong', 'cas-lse'}, 'cas_weak': {'cas-weak', 'cas-lse'}}

def compare(matrix, ours_od, gcc_ods, comp):
    """GCC_ODS: the baseline, rcpc and lse objects' facts, in that order."""
    ours, gcc = keys(ours_od), {p: keys(g) for p, g in zip(PATHS, gcc_ods)}
    for r in rows(matrix):
        i, n, path = rid(r), fname(r), r[4]
        case = f'RUN gcc {i}@{comp} -'
        where = [p for p in PATHS if n in gcc[p]]
        if n not in ours: print(f'{case} fail [claim gcc.present] missing function: no {n} in atomics.o'); continue
        if not where: print(f'{case} fail [claim gcc.present] missing GCC peer: no {n} in GCC\'s objects'); continue
        if len(where) > 1: print(f'{case} fail [claim gcc.unique-peer] duplicate GCC peer: {n} in the {" and ".join(where)} objects'); continue
        if where != [path]: print(f'{case} fail [claim gcc.peer-path] the GCC peer {n} is in the {where[0]} object, not the {path} one'); continue
        a, b = ours[n], gcc[path][n]
        want = FAMILY.get(r[0], {'straight', 'llsc'})
        errs = [f'{side}: {k["err"]}' for side, k in (('ours', a), ('gcc', b)) if k['err']]  # [relay] shape() tags
        errs += [f'[claim gcc.family] {side} is a {k["fam"]} function, which a {r[0]} row is not'
                 for side, k in (('ours', a), ('gcc', b)) if k['fam'] and k['fam'] not in want]
        if not errs and a['fam'] != b['fam']: errs.append(f'[claim gcc.family] ours is a {a["fam"]} function, gcc a {b["fam"]} one')
        if not errs and a['seq'] != b['seq']:
            errs.append(f'{why(a["seq"], b["seq"])}: ours {" ".join(a["seq"])} | gcc {" ".join(b["seq"])}')  # [relay] why() names the claim
        print(f'{case} ' + (f'fail {"; ".join(errs)}' if errs else f'done insns={a["words"]},{b["words"]}'))  # [relay] errs are tagged

a = sys.argv[1:]
if a[0] == 'csrc': csrc(a[1], a[2], a[3] if len(a) > 3 else '')
elif a[0] == 'compare': compare(a[1], a[2], a[4:], a[3])
elif a[0] == 'keys':
    for fn, k in sorted(keys(a[1]).items()): print(fn, k['fam'] or k['err'], ' '.join(k['seq']))
PY
py() { python3 -I "$tmp/cmp.py" "$@"; }

"$gen" 1 "$tmp" > "$tmp/gen.log" 2>&1 || { echo "a64-atomics-gcc: the generator failed: $(tail -3 "$tmp/gen.log")"; exit 1; }  # [relay] its diagnostic
python3 -I "$dir/matrix.py" check "$dir/matrix.txt" "$tmp/matrix.txt" || exit 1  # [relay] matrix.py's diagnostic
declare -A march=([baseline]=armv8-a [rcpc]=armv8-a+rcpc [lse]=armv8-a+lse)
# gccobj DIR [DROP [DUP [TO]]]: compile each path's C (without row DROP; with the baseline row
# DUP's function also in the TO object, default rcpc) and decode its functions (a64-atomics-facts).
gccobj() {
  local d=$1 p
  mkdir -p "$d"
  for p in baseline rcpc lse; do
    py csrc "$dir/matrix.txt" $p "${2:-}" > "$d/$p.c" || return 1
    if [ -n "${3:-}" ] && [ $p = "${4:-rcpc}" ]; then
      py csrc "$dir/matrix.txt" baseline | grep -F " lxa_a_$(echo "$3" | sed 's/\.-//g; s/\./_/g')(" >> "$d/$p.c" || return 1
    fi
    gcc -O2 -mno-outline-atomics -march="${march[$p]}" -c -o "$d/$p.o" "$d/$p.c" &&
      "$facts" "$d/$p.o" > "$d/$p.facts" || return 1
  done
}
# ours FILE.s: assemble, and decode its functions.
ours() {
  as --fatal-warnings -o "${1%.s}.o" "$1" 2> "${1%.s}.err" || { head -3 "${1%.s}.err"; return 1; }
  "$facts" "${1%.s}.o" > "${1%.s}.facts"
}
gccobj "$tmp/gcc" || { echo "a64-atomics-gcc: [harness] GCC failed"; exit 1; }
ours "$tmp/atomics.s" || { echo "a64-atomics-gcc: [harness] as rejects atomics.s"; exit 1; }
# cmpw DIR OURS GCC: the comparison of OURS (an object's facts) with GCC's objects in GCC, through
# `tool` (exit 0), its ledger DIR/out.
cmpw() { tool "$1" 0 '' py compare "$dir/matrix.txt" "$2" "$ver" "$3/baseline.facts" "$3/rcpc.facts" "$3/lse.facts"; }
# gjoin DIR LEDGER [CASE]: the gcc join of LEDGER (with --mutant CASE), through `tool`: its
# status (0 a pass, 4 refused, 3 not evidence) in DIR/status, its verdict line required.
gjoin() {
  local v='^(gcc: [0-9]+ of [0-9]+ required cases done|FAIL: not evidence: )'  # [relay] the join's verdict lines
  tool "$1" 0,3,4 "$v" python3 -I "$dir/matrix.py" join gcc "$2" --compilers "$ver" ${3:+--mutant "$3"}
}
d=$(cmpw "$tmp/clean" "$tmp/atomics.facts" "$tmp/gcc") || { bad "$d"; exit 1; }  # [relay] tool's diagnostic
cp "$tmp/clean/out" "$tmp/ledger"
grep ' fail ' "$tmp/ledger" | head -20 | sed 's/^/a64-atomics-gcc: FAIL: /'  # [relay] the ledger's tagged failures
d=$(gjoin "$tmp/clean-join" "$tmp/ledger") || { bad "$d"; exit 1; }  # [relay] tool's diagnostic
cat "$tmp/clean-join/out"
[ "$(cat "$tmp/clean-join/status")" = 0 ] || { bad "[relay] the clean comparison (above)"; exit 1; }
# The negative controls: each must be caught, and docs/ASM-aarch64.md's claims table must give
# every claim of compare.sh at least one, all caught (matrix.py claims).
: > "$tmp/controls"
control() { # NAME caught|missed DIAGNOSTIC: recorded for the claims check
  printf '%s %s %s\n' "$1" "$2" "$(tr '\n' ' ' <<< "${3:-}")" >> "$tmp/controls"
  if [ "$2" = caught ]; then echo "control $1: caught (${3:-})" | cut -c1-220
  else echo "control $1: NOT CAUGHT (${3:-})" | cut -c1-260; fi
}
# refused NAME DIR LEDGER [CASE]: the gcc join must refuse LEDGER (status 3 or 4, its diagnostic).
refused() {
  local d
  if ! d=$(gjoin "$2" "$3" "${4:-}"); then control "$1" missed "$d"
  elif [ "$(cat "$2/status")" = 0 ]; then control "$1" missed "accepted"
  else control "$1" caught "$(grep -m1 -F FAIL "$2/out")"; fi  # [relay] reads the join's diagnostic
}
# The gcc join refuses its ledger with a row's record removed, repeated, without its evidence,
# with evidence of the wrong arity, and with a second record of a row on another CPU; and the
# clean ledger as a mutant's (its row did not fail).
r1=$(awk '$2 == "gcc" && $5 == "done" { print $3; exit }' "$tmp/ledger")
awk -v c="$r1" '$3 != c' "$tmp/ledger" > "$tmp/l-removed"
awk -v c="$r1" '{ print } $3 == c { print }' "$tmp/ledger" > "$tmp/l-dup"
awk -v c="$r1" '$3 == c { print $1, $2, $3, $4, $5; next } { print }' "$tmp/ledger" > "$tmp/l-noevidence"
awk -v c="$r1" '$3 == c { $6 = "insns=5" } { print }' "$tmp/ledger" > "$tmp/l-arity"
awk -v c="$r1" '{ print } $3 == c { $4 = "cortex-a53"; print }' "$tmp/ledger" > "$tmp/l-cpu"
for v in removed dup noevidence arity cpu; do refused "gcc-join-$v" "$tmp/j-$v" "$tmp/l-$v"; done
refused mutant-done "$tmp/j-mutant-done" "$tmp/ledger" "$r1"

# The mutants: NAME ROW, then the edits of ROW's function in atomics.s. The comparison must
# exit 0 with a complete ledger: ROW failing, exactly once, and every other row done with its
# evidence (matrix.py join gcc --mutant).
judge() { # NAME ROW OURS GCC: the comparison (through cmpw), then its ledger's join as ROW's mutant's
  local name=$1 row=$2 m=$tmp/mut/$1 d
  d=$(cmpw "$m/cmp" "$3" "$4") || { control "$name" missed "$d"; return; }
  d=$(gjoin "$m/join" "$m/cmp/out" "$row@$ver") || { control "$name" missed "$d"; return; }
  if [ "$(cat "$m/join/status")" = 0 ]; then
    control "$name" caught "$(grep ' fail ' "$m/cmp/out" | cut -d' ' -f6- | cut -c1-160)"
  else
    control "$name" missed "want $row failing and every other row done: $(grep -m2 FAIL "$m/join/out" | tr '\n' ' ' | cut -c1-200)"  # [relay] reads the join's diagnostic
  fi
}
mut() {
  local name=$1 row=$2 m=$tmp/mut/$1; shift 2
  mkdir -p "$m"
  local fn="lxa_a_$(echo "$row" | sed 's/\.-//g; s/\./_/g')"
  atomics_mutate "$tmp/atomics.s" "$m/atomics.s" "$fn" "$@" || { control "$name" missed "the edit does not apply"; return; }
  ours "$m/atomics.s" || { control "$name" missed "does not assemble"; return; }
  judge "$name" "$row" "$m/atomics.facts" "$tmp/gcc"
}
mut load-relaxed load.4.acquire.-.baseline 's/^\tldar /\tldr /1'
mut store-relaxed store.4.release.-.baseline 's/^\tstlr /\tstr /1'
mut rcpc-stronger load.4.acquire.-.rcpc 's/^\tldapr /\tldar /1'
mut swp-acquire exchange.4.seq_cst.-.lse 's/^\tswpal /\tswpa /1'
mut fence-ishld fence.-.release.-.baseline 's/^\tdmb ish$/\tdmb ishld/1'
# A fence branching over its barrier to its ret (the barrier never runs), one whose barrier a
# conditional branch can skip, and a load branching over its load.
mut fence-skip fence.-.acq_rel.-.baseline 's/^\tdmb ish$/\tb 1f\n\tdmb ish\n1:/1'
mut fence-cond-skip fence.-.seq_cst.-.baseline 's/^\tdmb ish$/\tcbnz x0, 1f\n\tdmb ish\n1:/1'
# An exchange branching over its retry edge (cbnz), so that a failed store-exclusive returns,
# and one whose ret is removed, falling through its extent into a trap.
mut retry-dead exchange.4.relaxed.-.baseline 's/^\t(cbnz w\d+, \.La\d+_retry)$/\tb 1f\n\t\1\n1:/1'
mut no-ret exchange.4.relaxed.-.baseline 'd/^\tret$/1' 's/^(\.Lend_lxa_a_exchange_4_relaxed_baseline:)$/\1\n\tudf #0/1'
# Always-taken branches over a load (b.al, cbz on the zero register), a never-taken retry edge
# (cbnz on the zero register), and a load followed by a branch to itself (no ret).
mut bal-skip load.4.acquire.-.baseline 's/^\tldar (w\d+), (\[x\d+\])$/\tb.al 1f\n\tldar \1, \2\n1:/1'
mut cbz-zr-skip load.4.acquire.-.baseline 's/^\tldar (w\d+), (\[x\d+\])$/\tcbz xzr, 1f\n\tldar \1, \2\n1:/1'
mut cbnz-zr-retry exchange.4.relaxed.-.baseline 's/^\tcbnz w\d+, (\.La\d+_retry)$/\tcbnz wzr, \1/1'
mut self-loop load.4.acquire.-.baseline 's/^\tret$/1:\n\tb 1b/1'
# A trap before the load (execution never reaches the load or the ret), and an exchange whose
# retry is tested on its status's bit 0 clear (taken after a successful store, not a failed one).
mut trap-load load.4.acquire.-.baseline 'i/^\tldar /1/\tbrk #0'
mut retry-on-success exchange.4.relaxed.-.baseline 's/^\tcbnz (w\d+), (\.La\d+_retry)$/\ttbz \1, #0, \2/1'
# Two zero words (each `udf #0`) before the load: every word of the extent is decoded, so the
# zero run is a trap in the function; and a word the decoder refuses (hlt) before it.
mut zero-run load.4.acquire.-.baseline 'i/^\tldar /1/\t.inst 0\n\t.inst 0'
mut undecoded load.4.acquire.-.baseline 'i/^\tldar /1/\thlt #0'
# An exchange whose status register is cleared through its X alias before its cbnz (the branch
# is never taken), one retrying through cmp and b.ne (a retry edge not proven failure-taken),
# and a weak compare-exchange retrying the same way (which must have no retry edge at all).
mut status-x-clobber exchange.4.relaxed.-.baseline 's/^(\tstxr w(\d+), .*)$/\1\n\tmovz x\2, #0/1'
mut cmp-retry exchange.4.relaxed.-.baseline 's/^\tcbnz (w\d+), (\.La\d+_retry)$/\tcmp \1, #0\n\tb.ne \2/1'
mut weak-cmp-retry cas_weak.4.relaxed.relaxed.baseline 's/^\tcbnz (w\d+), (\.La\d+)_fail$/\tcmp \1, #0\n\tb.ne \2_retry/1'
# An exchange whose failed store exits at a cbnz on its status just before the real retry, so
# the retry is never taken on failure (its status is known 0 there), and a weak compare-exchange
# whose store failure branches back to its load of the expected value, before the load-exclusive
# (a cycle through the exclusive, wherever it lands).
mut retry-exit-first exchange.4.relaxed.-.baseline 's/^\tcbnz (w\d+), (\.La\d+_retry)$/\tcbnz \1, 1f\n\tcbnz \1, \2/1' 's/^\tret$/1:\n\tret/1'
mut weak-retry-early cas_weak.4.relaxed.relaxed.baseline 's/^(\tldr w\d+, \[x\d+\])$/1:\n\1/1' 's/^\tcbnz (w\d+), \.La\d+_fail$/\tcbnz \1, 1b/1'
# A load a cbz on its own register branches around (the load reachable, but not on every path
# to the return), a return through x0, and a return after x30 is overwritten.
mut load-cond-skip load.4.acquire.-.baseline 's/^\tldar (w\d+), (\[x\d+\])$/\tcbz \1, 1f\n\tldar \1, \2\n1:/1'
mut ret-x0 load.4.acquire.-.baseline 's/^\tret$/\tret x0/1'
mut lr-clobber load.4.acquire.-.baseline 'i/^\tret$/1/\tmovz x30, #0, lsl #0'
# An exchange that branches around its retry test on a zero operand (so a failed store returns,
# its success never established), a strong compare-exchange whose cbz on a register just set to
# 0 skips its store (the store unreachable, with the constant known), a fence that may branch to
# an unconditional self-loop before its dmb (a closed loop), and a load returning with retaa (an
# authenticated return, which faults without pointer authentication; as .inst, since `as` takes
# it only with +pauth).
mut xchg-bypass exchange.4.relaxed.-.baseline 's/^(\tstxr (w\d+), (w\d+), (\[x\d+\]))$/\1\n\tcbz \3, 1f/1' 's/^\tret$/1:\n\tret/1'
mut cas-const-skip cas_strong.4.relaxed.relaxed.baseline 'i/^\tstxr /1/\tmovz w9, #0, lsl #0\n\tcbz w9, 1f' 's/^(\.La\d+_fail:)$/\1\n1:/1'
mut fence-loop fence.-.seq_cst.-.baseline 's/^\tdmb ish$/\tcbnz x0, 2f\n\tdmb ish/1' 's/^\tret$/\tret\n2:\n\tb 2b/1'
mut retaa load.4.acquire.-.baseline 's/^\tret$/\t.inst 0xd65f0bff/1'
mut load-dead load.8.relaxed.-.baseline 's/^\tldr (x\d+), (\[x\d+\])$/\tb 1f\n\tldr \1, \2\n1:\n\tmovz \1, #0, lsl #0/1'
mut load-w load.8.acquire.-.baseline 's/^\tldar x(\d+), /\tldar w\1, /1'
mut ldxrh fetch_add.1.relaxed.-.baseline 's/^\tldxrb /\tldxrh /1'
mut ldadda-zero fetch_add.4.acquire.-.lse 's/^\tldadda (w\d+), w\d+, /\tldadda \1, wzr, /1'
mut strong-weak-exit cas_strong.4.relaxed.relaxed.baseline 's/^\tcbnz (w\d+), (\.La\d+)_retry$/\tcbnz \1, \2_fail/1'
mut nand-no-loop fetch_nand.4.relaxed.-.lse 'd/^\tcbnz /1'
mut clrex load.4.relaxed.-.baseline 'i/^\tret$/1/\tclrex'
mut call load.4.relaxed.-.baseline 'i/^\tret$/1/\tbl lxa_atomics_nowhere'
mut tail-branch load.4.relaxed.-.baseline 's/^\tret$/\tb .Lend_lxa_a_load_1_relaxed_baseline/1'
# A branch to an unlabelled helper just past the function's ELF extent (no symbol marks where
# it begins), the ldar left unreachable.
mut helper-outside load.4.acquire.-.baseline 's/^\tldar (w\d+), (\[x\d+\])$/\tb .Lxhelper\n\tldar \1, \2/1' \
  's/^(\.Lend_lxa_a_load_4_acquire_baseline:)$/\1\n.Lxhelper:\n\tret/1'
# A cbz to a helper in another section: its encoded offset is 0 (its own address), and only
# its CONDBR19 relocation shows where it goes.
mut cross-section load.4.acquire.-.baseline 's/^\tldar (w\d+), (\[x\d+\])$/\tcbz \1, .Lxother\n\tldar \1, \2/1' \
  's/^(\.Lend_lxa_a_load_4_acquire_baseline:)$/\1\n\t.pushsection .text.lxa_other,"ax",@progbits\n.Lxother:\n\tret\n\t.popsection/1'
mut split-store store.8.relaxed.-.baseline 's/^\tstr x(\d+), \[(x\d+)\]$/\tstr w\1, [\2]\n\tstr w\1, [\2, #4]/1'
# A fence whose dmb a cbz on a W register skips, its X register set to 1 << 32 (W zero); a load
# with a relocated immediate move (the linker rewrites it); an exchange retrying to its
# store-exclusive, not its load-exclusive (a failed store clears the reservation); a fence that
# sets x1 to 0 or 1 on two paths and then loops on cbnz x1 to itself; a fetch_add whose loop
# writes its base register; and a weak compare-exchange retrying to its load-exclusive (a strong
# one's loop).
mut width-skip fence.-.seq_cst.-.baseline 's/^\tdmb ish$/\tmovz x1, #1, lsl #32\n\tcbz w1, 1f\n\tdmb ish\n1:/1'
mut reloc-imm load.4.relaxed.-.baseline 'i/^\tret$/1/\tmovz x9, #:abs_g0:lxa_atomics_nowhere'
mut stxr-retry exchange.4.relaxed.-.baseline 's/^(\tstxr w\d+, .*)$/2:\n\1/1' 's/^\tcbnz (w\d+), \.La\d+_retry$/\tcbnz \1, 2b/1'
mut merged-loop fence.-.seq_cst.-.baseline 's/^\tdmb ish$/\tcbz x0, 1f\n\tmovz x1, #1\n\tb 2f\n1:\n\tmovz x1, #0\n2:\n\tcbnz x1, 2b\n\tdmb ish/1'
mut base-write fetch_add.4.relaxed.-.baseline 's/^(\tldxr w\d+, \[(x\d+)\])$/\1\n\tadd \2, \2, #8/1'
mut weak-strong-loop cas_weak.4.relaxed.relaxed.baseline 's/^\tcbnz (w\d+), (\.La\d+)_fail$/\tcbnz \1, \2_retry/1'
# A function deleted, a GCC peer missing, a GCC peer defined in two path objects, and one
# defined only in another path's object.
fn=lxa_a_load_2_seq_cst_baseline
mkdir -p "$tmp/mut/deleted"
sed "/^$fn:\$/,/^\t\.size $fn,/d" "$tmp/atomics.s" > "$tmp/mut/deleted/atomics.s"
if ours "$tmp/mut/deleted/atomics.s"; then judge deleted load.2.seq_cst.-.baseline "$tmp/mut/deleted/atomics.facts" "$tmp/gcc"
else control deleted missed "does not assemble"; fi
gccobj "$tmp/mut/nopeer/gcc" exchange.2.acq_rel.-.rcpc || bad "[harness] mutant nopeer: GCC failed"
judge nopeer exchange.2.acq_rel.-.rcpc "$tmp/atomics.facts" "$tmp/mut/nopeer/gcc"
gccobj "$tmp/mut/dup-peer/gcc" "" load.4.acquire.-.baseline || bad "[harness] mutant dup-peer: GCC failed"
judge dup-peer load.4.acquire.-.baseline "$tmp/atomics.facts" "$tmp/mut/dup-peer/gcc"
gccobj "$tmp/mut/moved-peer/gcc" load.4.acquire.-.baseline load.4.acquire.-.baseline lse || bad "[harness] mutant moved-peer: GCC failed"
judge moved-peer load.4.acquire.-.baseline "$tmp/atomics.facts" "$tmp/mut/moved-peer/gcc"
# A comparison that stops after the mutant's row (a truncated ledger) must not count as a caught
# mutant: the load-relaxed mutant's ledger cut after its failing row.
r=load.4.acquire.-.baseline
awk -v c="$r@$ver" '{ print } $3 == c { exit }' "$tmp/mut/load-relaxed/cmp/out" > "$tmp/mut/truncated.ledger"
refused truncated "$tmp/mut/j-truncated" "$tmp/mut/truncated.ledger" "$r@$ver"
# ... nor one whose row fails twice.
awk -v c="$r@$ver" '{ print } $3 == c { print }' "$tmp/mut/load-relaxed/cmp/out" > "$tmp/mut/twice.ledger"
refused mutant-twice "$tmp/mut/j-twice" "$tmp/mut/twice.ledger" "$r@$ver"
python3 -I "$dir/matrix.py" claims docs/ASM-aarch64.md compare "$tmp/controls" || fail=1  # [relay] its diagnostics
[ $fail -eq 0 ] && echo "a64-atomics-gcc: OK" || echo "a64-atomics-gcc: FAILED"
exit $fail
