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
   `.loc` to that file's full path, line and column), `ibt` (the IBT property note).
3. Generates the sample programs (`lake exe json-gen`), validates every one against the schema,
   and runs the CLI on those that should pass `check`, assembling and comparing repeat runs.
4. Output failures: writing to `/dev/full` (the flush fails) and past a file-size limit with
   `SIGXFSZ` ignored (the write fails) exit 5; with the default disposition the limit kills
   the process with `SIGXFSZ`.

Numbers are read exactly (`decimal.Decimal`, not binary floats), and the schema's `integer`
accepts an integral decimal (`3.0`, `30e-1`) as the Lean decoder does.

Usage: tests/json/run.py  (from anywhere; needs `lake build lean-x86asm json-gen` first)
"""
import decimal, json, os, re, resource, signal, subprocess, sys, tempfile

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
    return subprocess.run(cmd, capture_output=True, text=True, timeout=120, **kw)


def load_exact(f):
    """JSON with exact numbers: integers as `int`, others as `Decimal`."""
    return json.load(f, parse_float=decimal.Decimal)


def is_integer(checker, x):
    if isinstance(x, decimal.Decimal):
        return x.is_finite() and (x.is_zero() or x.adjusted() >= 0 and x == x.to_integral_value())
    return jsonschema.Draft202012Validator.TYPE_CHECKER.is_type(x, "integer")


def validator():
    with open(os.path.join(ROOT, "schema", "program.schema.json")) as f:
        schema = json.load(f)
    jsonschema.Draft202012Validator.check_schema(schema)
    checker = jsonschema.Draft202012Validator.TYPE_CHECKER.redefine("integer", is_integer)
    cls = jsonschema.validators.extend(jsonschema.Draft202012Validator, type_checker=checker)
    return cls(schema)


def schema_ok(v, path):
    """True/False for JSON files, None for files that are not JSON (or not UTF-8) at all."""
    try:
        with open(path, encoding="utf-8") as f:
            doc = load_exact(f)
    except (json.JSONDecodeError, UnicodeDecodeError):
        return None
    return v.is_valid(doc)


def instructions_after_locs(doc):
    """The (file, line, column) in effect at each instruction of `.text`, in order: that of the
    last `.loc` before it (None before the first)."""
    out = []
    current = None
    for sec in doc.get("sections", []):
        if sec["name"] != ".text":
            continue
        for it in sec.get("items", []):
            if "loc" in it:
                l = it["loc"]
                current = (l["file"], l["line"], l.get("column", 0))
            elif "instr" in it:
                out.append(current)
    return out


def line_rows(obj):
    """The rows of the DWARF line program, decoded from `readelf --debug-dump=rawline`: address
    to (full path, line, column). The path is the file's directory and name joined."""
    raw = run(["readelf", "--debug-dump=rawline", obj]).stdout
    dirs, files, rows = {}, {}, {}
    table = None
    state = None
    num = r"(0x[0-9a-fA-F]+|\d+)"
    for line in raw.splitlines():
        if "The Directory Table" in line:
            table = "dirs"
            continue
        if "The File Name Table" in line:
            table = "files"
            continue
        if "Line Number Statements" in line:
            table = None
            state = {"addr": 0, "file": 1, "line": 1, "col": 0}
            continue
        f = line.split("\t")
        if table == "dirs" and len(f) >= 2 and f[0].strip().isdigit():
            dirs[int(f[0])] = re.sub(r"^\(.*?\):\s*", "", f[-1].strip())
        elif table == "files" and len(f) >= 3 and f[0].strip().isdigit():
            files[int(f[0])] = (int(f[1]), re.sub(r"^\(.*?\):\s*", "", f[-1].strip()))
        elif state is not None:
            if m := re.search(r"Set File Name to entry (\d+)", line):
                state["file"] = int(m.group(1))
            elif m := re.search(r"Set column to (\d+)", line):
                state["col"] = int(m.group(1))
            elif m := re.search(r"set Address to " + num, line):
                state["addr"] = int(m.group(1), 0)
            elif m := re.search(r"Advance Line by -?\d+ to (\d+)", line):
                state["line"] = int(m.group(1))
            elif m := re.search(r"Advance PC by (?:constant )?\d+ to " + num, line):
                state["addr"] = int(m.group(1), 0)
            elif m := re.search(r"Special opcode \d+: advance Address by \d+ to " + num +
                                r" and Line by -?\d+ to (\d+)", line):
                state["addr"] = int(m.group(1), 0)
                state["line"] = int(m.group(2))
                rows[state["addr"]] = (state["file"], state["line"], state["col"])
            elif re.search(r"\]\s+Copy", line):
                rows[state["addr"]] = (state["file"], state["line"], state["col"])
            elif "End of Sequence" in line:
                state = {"addr": 0, "file": 1, "line": 1, "col": 0}

    def path(fi):
        d, n = files.get(fi, (0, f"?{fi}"))
        return os.path.normpath(os.path.join(dirs[d], n) if d in dirs else n)
    return {a: (path(fi), l, c) for a, (fi, l, c) in rows.items()}


def check_lines(tmp, obj, doc):
    """Every instruction following a `.loc` maps back to that file (full path), line and
    column; the columns are nonzero, so a dropped column would show."""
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
    rows = line_rows(obj)
    files = doc.get("files", [])
    if len({os.path.basename(f) for f in files}) == len(files):
        return "the fixture should have two files with the same basename"
    seen = 0
    for addr, exp in zip(addrs, expected):
        if exp is None:
            continue
        seen += 1
        if exp[2] == 0:
            return f"address {addr:#x}: the fixture's .loc has no column"
        want = (os.path.normpath(files[exp[0] - 1]), exp[1], exp[2])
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
    # `stderr`: a substring, or a list of substrings that must appear in this order.
    want = case.get("stderr", [])
    pos = 0
    for w in [want] if isinstance(want, str) else want:
        at = r.stderr.find(w, pos)
        if at < 0:
            return fail(f"{name}: stderr lacks {w!r} (in order): {r.stderr.strip()}")
        pos = at + len(w)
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
            doc = load_exact(f)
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


def no_dumps():
    """A function that makes the calling process non-dumpable (`prctl(PR_SET_DUMPABLE, 0)`), so
    that no core handler runs for it, piped ones included; None where that is not available."""
    if not sys.platform.startswith("linux"):
        return None
    try:
        import ctypes
        libc = ctypes.CDLL(None, use_errno=True)
        prctl = libc.prctl
    except (OSError, AttributeError, ImportError):
        return None
    PR_SET_DUMPABLE = 4

    def f():
        if prctl(PR_SET_DUMPABLE, 0, 0, 0, 0) != 0:
            raise OSError(ctypes.get_errno(), "prctl(PR_SET_DUMPABLE, 0)")
    return f


def write_failures(tmp):
    """Exit 5 on a failed flush (`/dev/full`) or write (a file-size limit with `SIGXFSZ`
    ignored); under the default disposition the limit kills the process with `SIGXFSZ` (run
    non-dumpable, so no core handler delays it; skipped where that cannot be arranged)."""
    src = os.path.join(HERE, "valid", "debug_lines.json")
    r = run([CLI, src, "-o", "/dev/full"])
    if r.returncode != 5:
        fail(f"/dev/full: exit {r.returncode}, expected 5: {r.stderr.strip()}")
    out = os.path.join(tmp, "limited.s")
    undumpable = no_dumps()

    def limit(ignore):
        def f():
            if ignore:
                signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
            else:
                undumpable()
            resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
            resource.setrlimit(resource.RLIMIT_FSIZE, (64, 64))
        return f
    r = subprocess.run([CLI, src, "-o", out], capture_output=True, text=True,
                       preexec_fn=limit(True), timeout=60)
    if r.returncode != 5:
        fail(f"file-size limit, SIGXFSZ ignored: exit {r.returncode}, expected 5: {r.stderr.strip()}")
    if undumpable is None:
        print("json: skipped the default-SIGXFSZ case: prctl(PR_SET_DUMPABLE) is not available")
        return
    r = subprocess.run([CLI, src, "-o", out], capture_output=True, text=True,
                       preexec_fn=limit(False), timeout=60)
    if r.returncode != -signal.SIGXFSZ:
        fail(f"file-size limit, default SIGXFSZ: exit {r.returncode}, expected -{int(signal.SIGXFSZ)}")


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
        write_failures(tmp)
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
                    doc = load_exact(f)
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
