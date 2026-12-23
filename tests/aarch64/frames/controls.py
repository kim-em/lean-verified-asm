#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""The frames harness's negative controls (milestone 21, step 21.15; run.sh runs them on the
first seed): each takes a feature out of frames.s, and the run and check_cfi.py must notice it in
every function that has the feature.

  controls.py mutate KIND FORMS IN.s OUT.s      write the control's source
  controls.py expect KIND FORMS RUN.log CFI.log check the run's and check_cfi.py's reports

KIND (FORMS is a64-frames-gen's frames_forms.txt, which says which functions have what):
  noalloc   every dynamic allocation's code removed (its descent, from `subs x16, sp, ...` to
            `.Ld<N>_a_done:` and the `add` of the block's address after it), marks and releases
            kept: every dynamic case must fail its run (the block's placement checks), no other
            case may, and check_cfi.py --forms must report every dynamic function;
  nocheck   every `bl __stack_chk_fail` removed (the protector's checks no longer call it): every
            protected case must fail its smash runs, no other case may, and check_cfi.py --forms
            must report every protected function;
  nobti     every `bti c` removed: check_cfi.py --forms must report every function asked to be
            BTI-padded without signing (no run: BTI is not enforced here);
  nopair    in every function signed by `autiasp; ret`, the `paciasp`, the `autiasp`s and their
            `.cfi_negate_ra_state`s removed together (consistent CFI, and the run still returns):
            check_cfi.py --forms must report every such function.
A run that stops early (a fault) must have failed only in functions with the feature, and every
case with it up to where it stopped.
"""
import re
import sys


def read_forms(path):
    forms = {}
    for line in open(path):
        w = line.split()
        if w:
            forms[w[0]] = {k: int(v) for k, v in (x.split("=") for x in w[1:])}
    return forms


def has(kind, f):
    return {"noalloc": f["dynamic"] == 1, "nocheck": f["protector"] == 1,
            "nobti": f["bti"] == 1 and f["pac"] == 0, "nopair": f["pac"] == 1}[kind]


def mutate(kind, forms, src):
    out, fn, skip, drop_next = [], None, False, False
    for line in src.splitlines(keepends=True):
        m = re.match(r"^(gen_f\d+):$", line)
        if m:
            fn = m.group(1)
        f = forms.get(fn)
        if kind == "noalloc":
            if drop_next:
                drop_next = False
                continue
            if re.match(r"^\tsubs x16, sp, ", line):
                skip = True
            if skip:
                if re.match(r"^\.Ld\d+_a_done:$", line):
                    skip, drop_next = False, True
                continue
        elif kind == "nocheck" and line == "\tbl __stack_chk_fail\n":
            continue
        elif kind == "nobti" and line == "\tbti c\n":
            continue
        elif kind == "nopair" and f is not None and f["pac"] == 1 and \
                line in ("\tpaciasp\n", "\tautiasp\n", "\t.cfi_negate_ra_state\n"):
            continue
        out.append(line)
    return "".join(out)


def expect(kind, forms, run_log, cfi_log):
    want = {n for n, f in forms.items() if has(kind, f)}
    errs = []
    if not want:
        errs.append(f"no function has the feature {kind} takes out")
    reported = {line.split(":")[0] for line in open(cfi_log) if ": form: " in line}
    for n in sorted(want - reported, key=lambda n: (len(n), n)):
        errs.append(f"check_cfi.py --forms does not report {n}")
    for n in sorted(reported - want, key=lambda n: (len(n), n)):
        errs.append(f"check_cfi.py --forms reports {n}, which does not have the feature")
    if kind in ("noalloc", "nocheck"):
        text = open(run_log).read()
        failed = {f"gen_f{m}" for m in re.findall(r"^case (\d+)", text, re.M)}
        done = re.search(r"^frames: \d+ cases", text, re.M) is not None
        last = max((int(n[5:]) for n in failed), default=-1)
        ran = {n for n in forms if done or int(n[5:]) <= last}
        if not failed:
            errs.append("the run reports no failure")
        for n in sorted(failed - want, key=lambda n: (len(n), n)):
            errs.append(f"the run fails {n}, which does not have the feature")
        for n in sorted((want & ran) - failed, key=lambda n: (len(n), n)):
            errs.append(f"the run does not fail {n}")
        if not done:
            print(f"{kind}: the run stopped after case {last}")
    return errs, len(want)


def main(argv):
    if len(argv) == 5 and argv[0] == "mutate":
        with open(argv[4], "w") as f:
            f.write(mutate(argv[1], read_forms(argv[2]), open(argv[3]).read()))
        return 0
    if len(argv) == 5 and argv[0] == "expect":
        errs, n = expect(argv[1], read_forms(argv[2]), argv[3], argv[4])
        for e in errs:
            print(f"{argv[1]} control: FAIL: {e}")
        if not errs:
            print(f"{argv[1]} control: ok (all {n} functions with the feature caught)")
        return 1 if errs else 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
