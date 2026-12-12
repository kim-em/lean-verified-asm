#!/usr/bin/env python3
"""JSON fixtures, schema and CLI test (CI step "JSON fixtures and CLI").

1. Validates every fixture against `schema/program.schema.json` (draft 2020-12): valid ones
   must pass; each invalid one passes or fails as `cases.json` says (some are well-formed JSON
   the schema accepts, but the Lean decoder or checker rejects: register widths, symbol
   resolution, encodability, ...).
2. Runs `lean-x86asm` on every case of `cases.json` with its flags: the exit code and an
   expected substring of stderr must match; nothing may be written on failure. On success it
   runs the CLI a second time and compares the outputs byte for byte (determinism), assembles
   the output with `as --fatal-warnings`, and does the case's extra checks: `run` (link with
   GCC, run, compare stdout), `lines` (the DWARF line table maps every instruction after a
   `.loc` to that file and line), `ibt` (the IBT property note).
3. Generates the sample programs (`lake exe json-gen`), validates every one against the schema,
   and runs the CLI on those that should pass `check`, assembling and comparing repeat runs.

Usage: tests/json/run.py  (from anywhere; needs `lake build lean-x86asm json-gen` first)
"""
import json, os, subprocess, sys, tempfile

import jsonschema

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
HERE = os.path.join(ROOT, "tests", "json")
CLI = os.path.join(ROOT, ".lake", "build", "bin", "lean-x86asm")
GEN = os.path.join(ROOT, ".lake", "build", "bin", "json-gen")

failures = []


def fail(msg):
    failures.append(msg)
    print("FAIL " + msg)


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def validator():
    with open(os.path.join(ROOT, "schema", "program.schema.json")) as f:
        schema = json.load(f)
    jsonschema.Draft202012Validator.check_schema(schema)
    return jsonschema.Draft202012Validator(schema)


def schema_ok(v, path):
    """True/False for JSON files, None for files that are not JSON at all."""
    try:
        with open(path) as f:
            doc = json.load(f)
    except json.JSONDecodeError:
        return None
    return v.is_valid(doc)


def instructions_after_locs(doc):
    """The (file, line) in effect at each instruction of `.text`, in order: that of the last
    `.loc` before it (None before the first)."""
    out = []
    current = None
    for sec in doc.get("sections", []):
        if sec["name"] != ".text":
            continue
        for it in sec.get("items", []):
            if "loc" in it:
                current = (it["loc"]["file"], it["loc"]["line"])
            elif "instr" in it:
                out.append(current)
    return out


def check_lines(tmp, obj, doc):
    """Every instruction following a `.loc` maps back to that file and line."""
    dis = run(["objdump", "-d", "--no-show-raw-insn", obj]).stdout
    addrs = []
    for line in dis.splitlines():
        parts = line.split(":", 1)
        if len(parts) == 2 and parts[0].strip() and all(c in "0123456789abcdef" for c in parts[0].strip()) \
                and line.startswith(" "):
            addrs.append(int(parts[0].strip(), 16))
    expected = instructions_after_locs(doc)
    if len(addrs) != len(expected):
        return f"{len(addrs)} instructions disassembled, {len(expected)} in the program"
    rows = {}
    current = None
    for line in run(["objdump", "--dwarf=decodedline", obj]).stdout.splitlines():
        f = line.split()
        if len(f) == 1 and f[0].endswith(":"):
            current = os.path.basename(f[0][:-1])
        elif len(f) >= 3 and f[1].isdigit() and f[2].startswith("0x") or (len(f) >= 3 and f[1].isdigit() and f[2] == "0"):
            rows[int(f[2], 16)] = (f[0], int(f[1]))
    files = doc.get("files", [])
    # The line program also names every file of `.file` (readelf).
    table = run(["readelf", "--debug-dump=line", obj]).stdout
    for name in files:
        if os.path.basename(name) not in table:
            return f"file {name} missing from the line table"
    seen = 0
    for addr, exp in zip(addrs, expected):
        if exp is None:
            continue
        seen += 1
        want = (os.path.basename(files[exp[0] - 1]), exp[1])
        # The row in effect at `addr`: the last one at or before it.
        at = max((a for a in rows if a <= addr), default=None)
        got = rows.get(at)
        if got != want:
            return f"address {addr:#x}: line table has {got}, expected {want}"
    if seen == 0:
        return "no .loc in the program"
    return None


def check_ibt(obj):
    notes = run(["readelf", "-n", obj]).stdout
    return None if "IBT" in notes else "no IBT property note"


def cli_case(v, tmp, case, idx):
    path = os.path.join(HERE, case["file"])
    name = f'{case["file"]} {" ".join(case.get("flags", []))}'.strip()
    flags = case.get("flags", [])
    exp_exit = case.get("exit", 0)
    out = os.path.join(tmp, f"case{idx}.s")
    r = run([CLI, path, "-o", out] + flags)
    if r.returncode != exp_exit:
        return fail(f"{name}: exit {r.returncode}, expected {exp_exit}: {r.stderr.strip()}")
    if "stderr" in case and case["stderr"] not in r.stderr:
        return fail(f"{name}: stderr lacks {case['stderr']!r}: {r.stderr.strip()}")
    if exp_exit != 0:
        if os.path.exists(out):
            fail(f"{name}: output written despite exit {r.returncode}")
        return
    assemble_and_compare(name, path, out, flags, tmp, idx, case)


def assemble_and_compare(name, path, out, flags, tmp, idx, case={}):
    out2 = out + ".again.s"
    r2 = run([CLI, path, "-o", out2] + flags)
    if r2.returncode != 0 or open(out, "rb").read() != open(out2, "rb").read():
        return fail(f"{name}: a second run gave different output")
    obj = out[:-2] + ".o"
    a = run(["as", "--fatal-warnings", "-o", obj, out])
    if a.returncode != 0:
        return fail(f"{name}: as failed: {a.stderr.strip()}")
    for c in case.get("checks", []):
        with open(path) as f:
            doc = json.load(f)
        err = check_lines(tmp, obj, doc) if c == "lines" else check_ibt(obj)
        if err:
            fail(f"{name}: {c}: {err}")
    if "run" in case:
        exe = out[:-2] + ".exe"
        l = run(["gcc"] + case["run"].get("link", []) + ["-o", exe, obj])
        if l.returncode != 0:
            return fail(f"{name}: link failed: {l.stderr.strip()}")
        x = run([exe])
        if x.returncode != 0 or x.stdout != case["run"]["stdout"]:
            fail(f"{name}: ran with exit {x.returncode}, stdout {x.stdout!r}")


def main():
    v = validator()
    with open(os.path.join(HERE, "cases.json")) as f:
        cases = json.load(f)
    listed = {c["file"] for c in cases}
    for d in ["valid", "invalid"]:
        for fn in sorted(os.listdir(os.path.join(HERE, d))):
            if fn.endswith(".json") and f"{d}/{fn}" not in listed:
                fail(f"{d}/{fn} has no case in cases.json")
    nschema = 0
    for c in cases:
        want = c.get("schema", True)
        got = schema_ok(v, os.path.join(HERE, c["file"]))
        nschema += 1
        if got != want:
            fail(f'{c["file"]}: schema says {got}, expected {want}')
    with tempfile.TemporaryDirectory() as tmp:
        for i, c in enumerate(cases):
            cli_case(v, tmp, c, i)
        gen = os.path.join(tmp, "gen")
        g = run([GEN, gen])
        if g.returncode != 0:
            fail(f"json-gen failed: {g.stderr}")
        else:
            with open(os.path.join(gen, "index.json")) as f:
                index = json.load(f)
            for j, s in enumerate(index):
                p = os.path.join(gen, s["name"] + ".json")
                with open(p) as f:
                    doc = json.load(f)
                errs = sorted(v.iter_errors(doc), key=lambda e: list(e.path))
                if errs:
                    fail(f'generated {s["name"]}: schema: {errs[0].message[:200]} at {list(errs[0].path)}')
                if s["checks"]:
                    out = os.path.join(tmp, f"gen{j}.s")
                    r = run([CLI, p, "-o", out] + s["flags"])
                    if r.returncode != 0:
                        fail(f'generated {s["name"]}: exit {r.returncode}: {r.stderr.strip()[:300]}')
                    else:
                        assemble_and_compare(f'generated {s["name"]}', p, out, s["flags"], tmp, j)
            print(f"json: {len(cases)} fixture cases, {len(index)} generated programs")
    if failures:
        print(f"json: {len(failures)} failure(s)")
        return 1
    print("json: ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
