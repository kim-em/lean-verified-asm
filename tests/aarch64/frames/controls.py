#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""The frames harness's negative controls (milestone 21, step 21.15; run.sh runs them on the
first seed): each takes a feature out of frames.s, and the run and check_cfi.py must notice it in
every function that has the feature.

  controls.py mutate KIND FORMS IN.s OUT.s             write the control's source
  controls.py expect KIND FORMS RUN.log CFI.log STATUS check the run's (and its exit status's)
                                                       and check_cfi.py's reports

KIND (FORMS is a64-frames-gen's frames_forms.txt, which says which functions have what):
  ra        (run.sh writes the source: every `.cfi_negate_ra_state` removed; run with
            --ra-control) the run must fail first at the case the driver names, by the
            unwinder (`unwinding from ... failed`, or a fault `during unwinding`), and
            check_cfi.py must report a rule or register holding a signed value in every signed
            function, and in no other;
  noalloc   every dynamic allocation's code removed (its descent, from `subs x16, sp, ...` to
            `.Ld<N>_a_done:` and the `add` of the block's address after it), marks and releases
            kept: every dynamic case must fail first by its block's checks (`a dynamic-block
            check failed`), on its normal and early-return runs, and check_cfi.py --forms must
            report each dynamic function's missing descent (a failed block check abandons that
            run, so the run finishes);
  nocheck   every `bl __stack_chk_fail` removed (the protector's checks no longer call it): every
            protected case must fail exactly its smash runs (`__stack_chk_fail called 0 times`,
            normal and early return), the run must finish, and check_cfi.py --forms must report
            each protected function's missing check (protected dynamic ones included: their
            smash runs corrupt the canary with the block live);
  moveslot  in every protected dynamic function, the canary's store and its checks' loads moved
            together from x29 - 8 to x29 - 16 (`stur`/`ldur x17, [x29, #-16]`): every run of
            every protected dynamic case (normal, early return, smash and smash with the early
            return; each run delimited by the driver's `run: case N MODE` line, so that every
            report, tagged with the mode or not, is its run's) must fail first at its protector
            trap (`the canary at sp + C is ..., not __stack_chk_guard`, x29 - 8 holding no guard,
            the driver having cleared the stack), the run must finish, and check_cfi.py --forms
            must report each such function's store not at x29 - 8, and the comparison not of a
            load from there at every one of its returns (FORMS' `returns`);
  relfail   in every protected dynamic function, its block released before each check's
            failure call: `sub sp, x29, #A_b` (the body base, A_b from the function's line in
            frames_cases.h, next to FORMS) after each `ldur x17, [x29, #-8]` (the check's
            comparison and branch unchanged, and the epilogue's `add sp, x29, #0` after it):
            exactly the smash runs whose path has the block live at the failure call (the early
            return; the last return when FORMS' `released=0`, an alloca frame) must fail, by
            `__stack_chk_fail called with sp ..., not the live block's ...` alone, and nothing
            else (a released block's sp is the body base already); check_cfi.py reports nothing
            (the CFA is from x29, and the check's form is kept);
  nobti     every `bti c` removed: check_cfi.py --forms must report every function asked to be
            BTI-padded without signing (no run: BTI is not enforced here);
  nopair    in every function signed by `autiasp; ret`, the `paciasp`, the `autiasp`s and their
            `.cfi_negate_ra_state`s removed together (consistent CFI, and the run still returns):
            check_cfi.py --forms must report every such function's missing paciasp and autiasp.
No other function may be reported, by the run or by check_cfi.py. A noalloc, nocheck, moveslot
or relfail run must finish (its `frames: N cases` line), and no run may exit 0 or time out (124).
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
            "moveslot": f["protector"] == 1 and f["dynamic"] == 1,
            "relfail": f["protector"] == 1 and f["dynamic"] == 1 and
            (f["early"] == 1 or f["released"] == 0),
            "nobti": f["bti"] == 1 and f["pac"] == 0, "nopair": f["pac"] == 1,
            "ra": f["pac"] != 0}[kind]


def body_bases(forms_path):
    """Each function's A_b (its body base is x29 - A_b), from frames_cases.h's comments."""
    import os
    hdr = open(os.path.join(os.path.dirname(forms_path), "frames_cases.h")).read()
    return {m.group(1): int(m.group(2))
            for m in re.finditer(r"^/\* (gen_f\d+): .* A_b=(\d+) ", hdr, re.M)}


def mutate(kind, forms, src, abody=None):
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
        elif kind == "moveslot" and f is not None and has(kind, f) and \
                line in ("\tstur x17, [x29, #-8]\n", "\tldur x17, [x29, #-8]\n"):
            line = line.replace("#-8]", "#-16]")
        elif kind == "relfail" and f is not None and f["protector"] == 1 and \
                f["dynamic"] == 1 and line == "\tldur x17, [x29, #-8]\n":
            line += f"\tsub sp, x29, #{abody[fn]}\n"
        elif kind == "nobti" and line == "\tbti c\n":
            continue
        elif kind == "nopair" and f is not None and f["pac"] == 1 and \
                line in ("\tpaciasp\n", "\tautiasp\n", "\t.cfi_negate_ra_state\n"):
            continue
        out.append(line)
    return "".join(out)


# The form error each control must cause in each function with its feature (check_cfi.py
# --forms): all of them.
FORM_ERRORS = {
    "noalloc": [r"form: dynamic, but no allocation's descent"],
    "nocheck": [r"form: protected, but no __stack_chk_fail check before the return"],
    "moveslot": [r"form: protected dynamic, but 0 canary stores at x29 - 8",
                 r"form: protected dynamic, but the guard comparison of the check of the "
                 r"return at \+0x[0-9a-f]+ does not compare the canary loaded from x29 - 8"],
    "relfail": [],
    "nobti": [r"form: BTI-padded but the first instruction is not bti c"],
    "nopair": [r"form: signed \(pac=1\) but the first instruction is not paciasp",
               r"form: a return \(ret\) at \+0x[0-9a-f]+ not by autiasp; ret"],
}
MODE = r"(?: \(own stack\))?"


def name_key(n):
    return (len(n), n)


def case_lines(text):
    """The run's failure lines, by case number, in order."""
    lines = {}
    for m in re.finditer(r"^case (\d+)(.*)$", text, re.M):
        lines.setdefault(int(m.group(1)), []).append(f"case {m.group(1)}{m.group(2)}")
    return lines


def runs_of(text):
    """The driver's runs, in order: (case, mode, the lines after its `run: case N MODE` line up
    to the next one)."""
    runs = []
    for line in text.splitlines():
        m = re.match(r"^run: case (\d+)(.*)$", line)
        if m:
            runs.append((int(m.group(1)), m.group(2), []))
        elif runs:
            runs[-1][2].append(line)
    return runs


def expect_static(kind, want, cfi_log, errs, forms):
    """check_cfi.py's report: each function with the feature has the control's errors, and no
    other function has any (the RA control: a signed rule in each signed function only). For
    moveslot, a moved comparison is reported at as many distinct returns as the function has
    (FORMS' `returns`: the early one and the last)."""
    text = open(cfi_log).read()
    if kind == "ra":
        pats, line_re = [r"it holds signed"], r"^(gen_f\d+)\+0x[0-9a-f]+: .*$"
    else:
        pats, line_re = FORM_ERRORS[kind], r"^(gen_f\d+): (form: .*)$"
    by = {}
    for m in re.finditer(line_re, text, re.M):
        by.setdefault(m.group(1), []).append(m.group(0))
    for n in sorted(want, key=name_key):
        for p in pats:
            if not any(re.search(p, x) for x in by.get(n, [])):
                errs.append(f"check_cfi.py does not report {n} with /{p}/")
        if kind == "moveslot":
            at = {m.group(1) for x in by.get(n, []) for m in
                  [re.search(r"guard comparison of the check of the return at \+(0x[0-9a-f]+) ", x)]
                  if m}
            if len(at) != forms[n]["returns"]:
                errs.append(f"check_cfi.py reports {n}'s moved comparison at {len(at)} returns "
                            f"({', '.join(sorted(at)) or 'none'}), not its {forms[n]['returns']}")
    for n in sorted(set(by) - want, key=name_key):
        if kind != "ra" or any(re.search(pats[0], x) for x in by[n]):
            errs.append(f"check_cfi.py reports {n}, which does not have the feature: {by[n][0]}")


def expect(kind, forms, run_log, cfi_log, status):
    want = {n for n, f in forms.items() if has(kind, f)}
    errs = []
    if not want:
        errs.append(f"no function has the feature {kind} takes out")
    expect_static(kind, want, cfi_log, errs, forms)
    if kind not in ("noalloc", "nocheck", "moveslot", "relfail", "ra"):
        return errs, len(want)
    text = open(run_log).read()
    lines = case_lines(text)
    run_list = runs_of(text)
    done = re.search(r"^frames: \d+ cases", text, re.M) is not None
    if status == 124:
        errs.append("the run timed out")
    elif status == 0:
        errs.append("the run exited 0")
    if kind == "ra":
        m = re.search(r"^ra-control: case (\d+) \(signed", text, re.M)
        if m is None:
            errs.append("the run names no signed case whose return address differs")
            return errs, len(want)
        k = int(m.group(1))
        first = min(lines, default=None)
        # The unwinder must fail at case k first: _Unwind_Backtrace's report, or a fault in it.
        if first != k or not re.search(r"unwinding from .* failed|during unwinding",
                                       lines[k][0]):
            got = lines[first][0] if first is not None else "no failure"
            errs.append(f"the run does not fail first at case {k} in unwinding: {got}")
        return errs, len(want)
    for n in sorted(lines):
        if f"gen_f{n}" not in want:
            errs.append(f"the run fails gen_f{n}, which does not have the feature: {lines[n][0]}")
    for n in sorted(want, key=name_key):
        i, f = int(n[5:]), forms[n]
        got = lines.get(i, [])
        # Each exercised path's failure.
        if kind == "noalloc":
            modes = ["", " \\(early return\\)"] if f.get("early") else [""]
            ps = [rf"^case {i}{MODE}{md}: a dynamic-block check failed" for md in modes]
            if not got or not re.search(ps[0], got[0]):
                errs.append(f"the run does not fail {n} first by its block's placement: "
                            f"{got[0] if got else 'no failure'}")
        elif kind == "moveslot":
            # Every run of the case (normal, early return, and both smash runs) must fail first
            # at its protector trap: the first report among the run's own lines (delimited by
            # the driver's `run: case N MODE`), whatever it is tagged with.
            modes = ["", " (early return)"] if f.get("early") else [""]
            modes += [" (smash)"] + ([" (smash, early return)"] if f.get("early") else [])
            for md in modes:
                rs = [r for r in run_list if r[0] == i and re.fullmatch(rf"{MODE}{re.escape(md)}",
                                                                      r[1])]
                first = next((x for r in rs for x in r[2] if x.startswith("case ")), None)
                pat = (rf"^case {i}{MODE}{re.escape(md)}: the canary at sp \+ \d+ is "
                       r"(?:0|0x[0-9a-f]+), not __stack_chk_guard")
                if len(rs) != 1 or first is None or not re.search(pat, first):
                    errs.append(f"the run{md} of {n} ({len(rs)} found) does not fail first at its "
                                f"protector trap's canary: {first or 'no failure'}")
            ps = []
        elif kind == "relfail":
            # Exactly the smash runs with the block live at the failure call, each once, by
            # the handler's sp alone.
            modes = (["smash"] if f["released"] == 0 else []) + \
                (["smash, early return"] if f["early"] else [])
            ps = [rf"^case {i}{MODE} \({md}\): __stack_chk_fail called with sp 0x[0-9a-f]+, "
                  r"not the live block's 0x[0-9a-f]+ - \d+$" for md in modes]
            bad = [x for x in got if not any(re.search(p, x) for p in ps)]
            if bad:
                errs.append(f"the run fails {n} otherwise: {bad[0]}")
            for p in ps:
                if sum(1 for x in got if re.search(p, x)) != 1:
                    errs.append(f"the run does not fail {n} exactly once with /{p}/")
            ps = []
        else:
            modes = ["smash", "smash, early return"] if f.get("early") else ["smash"]
            ps = [rf"^case {i}{MODE} \({md}\): __stack_chk_fail called 0 times" for md in modes]
            bad = [x for x in got if not any(re.search(p, x) for p in ps)]
            if bad:
                errs.append(f"the run fails {n} otherwise: {bad[0]}")
        for p in ps:
            if not any(re.search(p, x) for x in got):
                errs.append(f"the run does not fail {n} with /{p}/")
    if not done:
        errs.append(f"the run stopped early (exit {status}), after case {max(lines, default=-1)}")
    return errs, len(want)


def main(argv):
    if len(argv) == 5 and argv[0] == "mutate":
        with open(argv[4], "w") as f:
            f.write(mutate(argv[1], read_forms(argv[2]), open(argv[3]).read(),
                           body_bases(argv[2]) if argv[1] == "relfail" else None))
        return 0
    if len(argv) == 6 and argv[0] == "expect":
        errs, n = expect(argv[1], read_forms(argv[2]), argv[3], argv[4], int(argv[5]))
        for e in errs:
            print(f"{argv[1]} control: FAIL: {e}")
        if not errs:
            print(f"{argv[1]} control: ok (all {n} functions with the feature caught)")
        return 1 if errs else 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
