#!/usr/bin/env python3
"""JSON fixtures, schema and CLI test (CI step "JSON fixtures and CLI").

1. Validates every fixture against `schema/program.schema.json` (draft 2020-12): valid ones
   must pass; each invalid one passes or fails as `cases.json` says (some are well-formed JSON
   the schema accepts, but the Lean decoder or checker rejects: register widths, symbol
   resolution, encodability, ...).
2. Runs `lean-verified-asm` on every case of `cases.json` with its flags (after
   `--target=x86_64`, unless the flags give a target): the exit code and an
   expected substring of stderr must match; nothing may be written on failure. On success it
   runs the CLI a second time and compares the outputs byte for byte (determinism), assembles
   the output with `as --fatal-warnings`, and does the case's extra checks: `run` (link with
   GCC, run, compare stdout), `lines` (the DWARF line table maps every instruction after a
   `.loc` to that file's full path, line and column), `ibt` (the IBT property note), `shstk` /
   `noshstk` (the x86 feature property declares SHSTK, or does not), `symorder` (`as` gives the
   output the symbol table, in order, of a compiler's source for the same program, in
   `tests/json/conventional/`; `check_symorder`). It also writes the
   object directly (`--emit=obj`, twice: deterministic), compares it with `as`'s object
   (`tests/elf/compare.py`), and does the same checks and run on it. `--decls-at-use` is a
   printing option, so the direct object is written without it (and compared with `as`'s
   object for the source printed with it: only the order of the symbol table may differ, and
   the comparison counts the named symbols as a multiset); without it, the source is also
   printed with `--decls-at-use`, assembled, and compared with the object of the default
   source by `tests/elf/compare.py`: every symbol's attributes (a multiset, so not the symbol
   table's order), every non-debug section and relocation, the line rows and the compilation
   unit's attributes must be the same. Not compared, because `--decls-at-use` may legitimately
   reorder them: the `DW_TAG_subprogram` records `as` 2.46 adds to `.debug_info` (with
   `.debug_str` and `.rela.debug_info`), which follow the order in which the functions'
   symbols are created; `compare.py` never compares those records or the debug sections'
   bytes. A case whose `run` lists
   `requires` (CPU features, e.g. `["fma"]`) skips only the execution, with a "skipped
   execution" line, when the host lacks them (`host_supports`); everything else still runs.
   Also checks that the schema's AArch64 branch is what `scripts/gen-a64-schema.py` generates
   (`--check`). A case for `--target=aarch64` that succeeds (`a64_output`) is checked here
   only for determinism, for `a64source` (the text the source starts with) and
   `a64contains` (texts it contains, e.g. a declaration after its first use), and for
   `--decls-at-use`'s exit code: x86-64 `as` cannot assemble it, and the AArch64 backend writes
   no object yet. `tests/aarch64/cli.sh` (CI step "AArch64: CLI output assembles") assembles
   those outputs with AArch64 `as`, and links and runs the cases with `a64run`.
3. Generates the sample programs (`lake exe json-gen`), validates every one against the schema,
   and runs the CLI on those that should pass `check`, assembling and comparing repeat runs
   (and the direct object, as in 2). The AArch64 program `a64-all-instrs` (every constructor of
   Kraken's AArch64 `Operation`) is validated against the schema only, and each of the AArch64
   register probes (`a64-register-probes.json`) must pass the schema if and only if the decoder
   decodes it (`register_probes`).
4. The AArch64 fixtures (`tests/json/aarch64/{valid,invalid}`, listed in
   `tests/json/aarch64/cases.json`): each is validated against the schema's `aarch64` branch, and
   passes or fails as its case says, and the CLI runs on it with `--target=aarch64`: a fixture
   that decodes exits with its case's `exit` (default 0; 4 when `check` rejects it, with
   `stderr` and `line` as in `cases.json`), one that does not exits 3 with the decoder's `error`
   (or the case's `stderr`) on stderr. (The Lean decoder's verdict on each, and its error
   message, are checked by `lake test`: `tests/A64JsonTests.lean`.) The end-to-end programs of
   `tests/aarch64/e2e/` must be valid against the schema too (`tests/aarch64/e2e.sh` runs them).
5. Deep nesting: constants nested 250 to 2000 levels deep validate in at most 4 times the time
   a minimal recursive schema takes on them, for both targets, a ratio that does not grow with
   the depth (`deep_nesting`).
6. Output failures: writing to `/dev/full` (the flush fails; also with `--emit=obj`) and past a file-size limit with
   `SIGXFSZ` ignored (the write fails) exit 5. (With the default disposition the limit kills
   the process with `SIGXFSZ`; that is not tested.)

Two reduced modes, for a machine that is not x86-64 (the AArch64 CI job; PLAN.md, milestone 13):
- `--no-native`: the schema and the decoder only. Steps 1, 3 (schema), 4, 5 and 6 (with the
  schema generator's `--check`), and in 2 and 3 the
  CLI's exit codes, stderr, refusal to write on failure, and the determinism of its source and of
  its direct object (and `--decls-at-use`'s exit code); nothing that runs `as`, `objdump`,
  `readelf`, `objcopy` or `gcc`, or executes a program.
- `--no-exec`: everything but linking and running (`run`): the `as` text path, the comparison of
  the direct object with `as`'s, and the `lines`/`ibt`/`shstk`/`rodata`/`symorder` checks, with x86-64
  binutils (`as`, `objdump`, `readelf`, `objcopy`) first on PATH, e.g. Ubuntu's
  `binutils-x86-64-linux-gnu` through symbolic links with the native names.
Either prints how many checks it left out.

Numbers are read exactly (`decimal.Decimal`, not binary floats), and the schema's `integer`
accepts an integral decimal (`3.0`, `30e-1`) as the Lean decoder does.

Usage: tests/json/run.py [--no-native | --no-exec]
  (from anywhere; needs `lake build lean-verified-asm json-gen` first)
"""
import decimal, json, os, re, resource, signal, subprocess, sys, tempfile, time

import jsonschema

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
HERE = os.path.join(ROOT, "tests", "json")
A64 = os.path.join(HERE, "aarch64")
CLI = os.path.join(ROOT, ".lake", "build", "bin", "lean-verified-asm")
# `LXA_PEEPHOLE=1`: every case and generated program again with `--peephole` (PLAN, Testing 5).
EXTRA = ["--peephole"] if os.environ.get("LXA_PEEPHOLE") == "1" else []
GEN = os.path.join(ROOT, ".lake", "build", "bin", "json-gen")
# Every run is for x86-64: `--target=x86_64` comes first, unless the arguments name a target.
TARGET = "--target=x86_64"
COMPARE = os.path.join(ROOT, "tests", "elf", "compare.py")
STATS = os.environ.get("LXA_STATS")
# The mode (see above): "full", "no-native" or "no-exec".
MODE = "full"
# How many checks the mode left out, by kind.
skipped = {}


def skip(kind):
    skipped[kind] = skipped.get(kind, 0) + 1

failures = []


def fail(msg):
    failures.append(msg)
    print("FAIL " + msg)


def cli(args):
    """The CLI's command line: `TARGET` first, unless `args` give their own `--target=`."""
    own = any(a.startswith("--target=") for a in args)
    return [CLI] + ([] if own else [TARGET]) + args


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


_host = {}


def host_supports(feature, tmp):
    """Whether this host can execute instructions needing `feature`. For `fma` (VEX-encoded),
    the CPU must have FMA and AVX and the OS must have enabled the AVX register state: a tiny
    GCC-built helper asks `__builtin_cpu_supports` (CPUID and `xgetbv`), and `/proc/cpuinfo`
    must list the flags too (Linux lists `avx` only when the OS supports it)."""
    if feature in _host:
        return _host[feature]
    flags = set()
    try:
        with open("/proc/cpuinfo") as f:
            for line in f:
                if line.startswith("flags"):
                    flags = set(line.split(":", 1)[1].split())
                    break
    except OSError:
        pass
    if feature == "fma":
        need = ["fma", "avx"]
    else:
        need = [feature]
    ok = all(n in flags for n in need)
    if ok:
        src, exe = os.path.join(tmp, "cpu_check.c"), os.path.join(tmp, "cpu_check")
        with open(src, "w") as f:
            f.write("int main(void) { __builtin_cpu_init(); return !(" +
                    " && ".join(f'__builtin_cpu_supports("{n}")' for n in need) + "); }\n")
        c = run(["gcc", "-o", exe, src])
        ok = c.returncode == 0 and run([exe]).returncode == 0
    _host[feature] = ok
    return ok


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


def check_rodata(tmp, obj, want_hex):
    """The assembled `.rodata` is exactly `want_hex` (bytes specified in cases.json, independently
    of the decoder)."""
    out = obj + ".rodata.bin"
    r = run(["objcopy", "-O", "binary", "--only-section=.rodata", obj, out])
    if r.returncode != 0:
        return f"objcopy failed: {r.stderr.strip()}"
    got = open(out, "rb").read().hex()
    return None if got == want_hex.replace(" ", "") else f".rodata is {got}, expected {want_hex}"


def symbol_order(obj):
    """The symbol table of `obj` as (type, binding, visibility, name) rows, in order, without the
    null entry and `STT_FILE` symbols (a compiler's `.file "x.c"` makes one; the printer writes
    none)."""
    rows = []
    for l in run(["readelf", "-sW", obj]).stdout.splitlines():
        f = l.split()
        if len(f) >= 8 and f[0].endswith(":") and f[0][:-1].isdigit() and f[0] != "0:" \
                and f[3] != "FILE":
            rows.append((f[3], f[4], f[5], f[7]))
    return rows


def check_symorder(tmp, obj, ref):
    """`as` gives `obj` the symbol table of the conventional (compiler-written) source `ref`,
    in the same order (`symbol_order`)."""
    ref_obj = os.path.join(tmp, os.path.basename(ref) + ".o")
    a = run(["as", "--fatal-warnings", "-o", ref_obj, os.path.join(HERE, ref)])
    if a.returncode != 0:
        return f"as failed on {ref}: {a.stderr.strip()}"
    got, want = symbol_order(obj), symbol_order(ref_obj)
    return None if got == want else f"symbol order {got}, but {ref} gives {want}"


def check_ibt(obj):
    notes = run(["readelf", "-n", obj]).stdout
    return None if "IBT" in notes else "no IBT property note"


def check_shstk(obj, want):
    """The x86 feature property declares SHSTK exactly when `want`."""
    notes = run(["readelf", "-n", obj]).stdout
    feat = [l for l in notes.splitlines() if "x86 feature:" in l]
    if len(feat) != 1:
        return f"expected one x86 feature property, got {feat}"
    has = "SHSTK" in feat[0]
    if has != want:
        return f"SHSTK {'missing from' if want else 'declared in'} {feat[0].strip()!r}"
    return None


def stderr_mismatch(stderr, want, line):
    """Why `stderr` does not match a case, or None. `want`: a substring, or a list of substrings
    that must appear in this order; `line`: a whole line that must come after the line of the
    last match (e.g. the error-count summary)."""
    pos = 0
    for w in [want] if isinstance(want, str) else want:
        at = stderr.find(w, pos)
        if at < 0:
            return f"stderr lacks {w!r} (in order)"
        pos = at + len(w)
    if line is not None:
        # Strictly after the line of the last match.
        if pos == 0 or stderr[pos - 1] == "\n":
            start = pos  # the last match ended its line: the next line starts here
        else:
            start = stderr.find("\n", pos) + 1
        if start == 0 and pos or line not in stderr[start:].splitlines():
            return f"stderr has no line {line!r} after the diagnostics"
    return None


def stderr_selftest():
    """The matcher itself: accepted and rejected synthetic outputs."""
    s = "lean-verified-asm: 1 error(s); no output written"
    cases = [
        ("d1\nd2\n" + s + "\n", ["d1", "d2"], s, True),
        ("d1\n" + s + "\n", "d1\n", s, True),         # the match ends its line
        ("d1 " + s + "\n", "d1", s, False),             # summary on the matched line
        ("d1 " + s + "\n", "d1 ", s, False),
        (s + "\nd1\n", "d1", s, False),                # summary before the diagnostic
        ("d1\nx" + s + "\n", "d1", s, False),           # not a whole line
        ("d2\nd1\n", ["d1", "d2"], None, False),        # out of order
    ]
    for text, want, line, ok in cases:
        if (stderr_mismatch(text, want, line) is None) != ok:
            fail(f"stderr matcher self-test: {text!r} with {want!r}: expected {'match' if ok else 'mismatch'}")


def is_a64(flags):
    return "--target=aarch64" in flags


def cli_case(v, tmp, case, idx):
    path = os.path.join(HERE, case["file"])
    name = f'{case["file"]} {" ".join(case.get("flags", []))}'.strip()
    # `--peephole` is not yet supported for AArch64: `LXA_PEEPHOLE` leaves those cases alone.
    flags = case.get("flags", []) + ([] if is_a64(case.get("flags", [])) else EXTRA)
    exp_exit = case.get("exit", 0)
    out = os.path.join(tmp, f"case{idx}.s")
    r = run(cli([path, "-o", out] + flags))
    if r.returncode != exp_exit:
        return fail(f"{name}: exit {r.returncode}, expected {exp_exit}: {r.stderr.strip()}")
    err = stderr_mismatch(r.stderr, case.get("stderr", []), case.get("line"))
    if err:
        return fail(f"{name}: {err}: {r.stderr.strip()}")
    if exp_exit != 0:
        if os.path.exists(out):
            fail(f"{name}: output written despite exit {r.returncode}")
        return
    if is_a64(flags):
        return a64_output(name, path, out, flags, case)
    assemble_and_compare(name, path, out, flags, tmp, idx, case)


def a64_output(name, path, out, flags, case={}):
    """A successful `--target=aarch64` run: the same source a second time, the case's
    `a64source` at its start, and `--decls-at-use` (when not given) exits 0. Assembling,
    linking and running are `tests/aarch64/cli.sh`'s."""
    out2 = out + ".again.s"
    r2 = run(cli([path, "-o", out2] + flags))
    text = open(out, "rb").read()
    if r2.returncode != 0 or text != open(out2, "rb").read():
        return fail(f"{name}: a second run gave different output")
    if "a64source" in case and not text.decode().startswith(case["a64source"]):
        fail(f"{name}: the source does not start with {case['a64source']!r}: {text[:120]!r}")
    for c in case.get("a64contains", []):
        if c not in text.decode():
            fail(f"{name}: the source lacks {c!r}")
    if "--decls-at-use" not in flags:
        r3 = run(cli([path, "-o", out[:-2] + ".du.s", "--decls-at-use"] + flags))
        if r3.returncode != 0:
            fail(f"{name}: --decls-at-use: exit {r3.returncode}: {r3.stderr.strip()[:300]}")
    skip("AArch64 as (tests/aarch64/cli.sh)")


def assemble_and_compare(name, path, out, flags, tmp, idx, case={}):
    out2 = out + ".again.s"
    r2 = run(cli([path, "-o", out2] + flags))
    if r2.returncode != 0 or open(out, "rb").read() != open(out2, "rb").read():
        return fail(f"{name}: a second run gave different output")
    if MODE == "no-native":
        return decoder_only(name, path, out, flags)
    obj = out[:-2] + ".o"
    a = run(["as", "--fatal-warnings", "-o", obj, out])
    if a.returncode != 0:
        return fail(f"{name}: as failed: {a.stderr.strip()}")
    # The direct object (`--emit=obj`): deterministic, and equal to `as`'s after normalisation
    # (tests/elf/compare.py); the checks and the run below apply to both objects.
    du = "--decls-at-use" in flags
    obj_flags = [f for f in flags if f != "--decls-at-use"]
    if not du:
        # The declarations at their first use: the same object up to the symbol table's order
        # and the order of `.debug_info`'s subprogram records (which compare.py leaves out).
        dus = out[:-2] + ".du.s"
        duo = out[:-2] + ".du.o"
        r3 = run(cli([path, "-o", dus, "--decls-at-use"] + flags))
        if r3.returncode != 0:
            return fail(f"{name}: --decls-at-use: exit {r3.returncode}: {r3.stderr.strip()[:300]}")
        a3 = run(["as", "--fatal-warnings", "-o", duo, dus])
        if a3.returncode != 0:
            return fail(f"{name}: --decls-at-use: as failed: {a3.stderr.strip()}")
        c3 = run([sys.executable, COMPARE, "--quiet", obj, duo])
        if c3.returncode != 0:
            return fail(f"{name}: --decls-at-use gives another object: {c3.stdout.strip()[:600]}")
    direct = out[:-2] + ".lxa.o"
    d1 = run(cli([path, "-o", direct, "--emit=obj"] + obj_flags))
    d2 = run(cli([path, "-o", direct + ".again", "--emit=obj"] + obj_flags))
    if d1.returncode != 0:
        return fail(f"{name}: --emit=obj: exit {d1.returncode}: {d1.stderr.strip()[:300]}")
    if d2.returncode != 0 or open(direct, "rb").read() != open(direct + ".again", "rb").read():
        return fail(f"{name}: --emit=obj: a second run gave a different object")
    c = run([sys.executable, COMPARE, "--quiet"] + (["--stats", STATS] if STATS else [])
            + [obj, direct])
    if c.returncode != 0:
        return fail(f"{name}: --emit=obj differs from as: {c.stdout.strip()[:600]}")
    for o in (obj, direct):
        for c in case.get("checks", []):
            with open(path) as f:
                doc = load_exact(f)
            if c == "lines":
                err = check_lines(tmp, o, doc)
            elif c == "ibt":
                err = check_ibt(o)
            elif c in ("shstk", "noshstk"):
                err = check_shstk(o, c == "shstk")
            else:
                err = f"unknown check {c!r}"
            if err:
                fail(f"{name}: {c} ({os.path.basename(o)}): {err}")
        if "rodata" in case:
            err = check_rodata(tmp, o, case["rodata"])
            if err:
                fail(f"{name}: {os.path.basename(o)}: {err}")
        # Only `as`'s object: the direct object has the object writer's own order.
        if "symorder" in case and o == obj:
            err = check_symorder(tmp, o, case["symorder"])
            if err:
                fail(f"{name}: {err}")
        if "run" in case and MODE == "no-exec":
            skip("link and run")
        elif "run" in case:
            exe = o + ".exe"
            l = run(["gcc"] + case["run"].get("link", []) + ["-o", exe, o])
            if l.returncode != 0:
                return fail(f"{name}: link failed ({os.path.basename(o)}): {l.stderr.strip()}")
            missing = [r for r in case["run"].get("requires", []) if not host_supports(r, tmp)]
            if missing:
                print(f"json: {name}: skipped execution ({os.path.basename(o)}): the host lacks "
                      f"{', '.join(missing)} (or the OS has not enabled AVX)")
                continue
            x = run([exe])
            if x.returncode != 0 or x.stdout != case["run"]["stdout"]:
                fail(f"{name}: {os.path.basename(o)} ran with exit {x.returncode}, "
                     f"stdout {x.stdout!r}")


def decoder_only(name, path, out, flags):
    """`--no-native`'s part of `assemble_and_compare`, after the source's determinism: the
    `--decls-at-use` source is written (exit 0), and the direct object twice, byte for byte the
    same. Counts what it leaves out."""
    du = "--decls-at-use" in flags
    obj_flags = [f for f in flags if f != "--decls-at-use"]
    if not du:
        r3 = run(cli([path, "-o", out[:-2] + ".du.s", "--decls-at-use"] + flags))
        if r3.returncode != 0:
            return fail(f"{name}: --decls-at-use: exit {r3.returncode}: {r3.stderr.strip()[:300]}")
    direct = out[:-2] + ".lxa.o"
    d1 = run(cli([path, "-o", direct, "--emit=obj"] + obj_flags))
    d2 = run(cli([path, "-o", direct + ".again", "--emit=obj"] + obj_flags))
    if d1.returncode != 0:
        return fail(f"{name}: --emit=obj: exit {d1.returncode}: {d1.stderr.strip()[:300]}")
    if d2.returncode != 0 or open(direct, "rb").read() != open(direct + ".again", "rb").read():
        return fail(f"{name}: --emit=obj: a second run gave a different object")
    if not open(direct, "rb").read().startswith(b"\x7fELF"):
        return fail(f"{name}: --emit=obj: not an ELF file")
    skip("as and the object comparison")


def aarch64_fixtures(v, tmp):
    """Step 4: the AArch64 fixtures' schema verdicts, and the CLI on each (`--target=aarch64`):
    the exit code and stderr of its case, nothing written on failure, the same source on a
    second run on success. Returns the number of cases."""
    with open(os.path.join(A64, "cases.json")) as f:
        cases = json.load(f)
    listed = {c["file"] for c in cases}
    for d in ["valid", "invalid"]:
        for fn in sorted(os.listdir(os.path.join(A64, d))):
            if fn.endswith(".json") and f"{d}/{fn}" not in listed:
                fail(f"aarch64/{d}/{fn} has no case in aarch64/cases.json")
    for i, c in enumerate(cases):
        path = os.path.join(A64, c["file"])
        got = schema_ok(v, path)
        if got != c["schema"]:
            fail(f'aarch64/{c["file"]}: schema says {got}, expected {c["schema"]}')
        out = os.path.join(tmp, f"a64case{i}.s")
        name = f'aarch64/{c["file"]} --target=aarch64'
        flags = ["--target=aarch64"]
        r = run(cli([path, "-o", out] + flags))
        want = c.get("exit", 0) if c.get("decode") else 3
        if r.returncode != want:
            fail(f'{name}: exit {r.returncode}, expected {want}: {r.stderr.strip()[:300]}')
            continue
        err = stderr_mismatch(r.stderr, c.get("stderr", c.get("error", [])), c.get("line"))
        if err:
            fail(f"{name}: {err}: {r.stderr.strip()[:300]}")
        if want != 0:
            if os.path.exists(out):
                fail(f"{name}: output written despite exit {want}")
            continue
        a64_output(name, path, out, flags)
    # The end-to-end programs (tests/aarch64/e2e.sh, which assembles, links and runs them) are
    # valid against the schema too.
    e2e = os.path.join(HERE, "..", "aarch64", "e2e")
    for fn in sorted(os.listdir(e2e)):
        if fn.endswith(".json") and schema_ok(v, os.path.join(e2e, fn)) is not True:
            fail(f"aarch64/e2e/{fn}: not valid against the schema")
    return len(cases)


def deep_nesting(v):
    """Validating deeply nested constant expressions costs a small constant multiple of
    validating them against a minimal recursive schema, `reference` (any integer, string or
    array of them), at every depth. A program whose constant nests `DEPTHS` levels deep (unary
    and binary AArch64 operators, both mixed, and x86-64's `add`) is validated against the
    schema, and its constant alone against `reference`; at each depth the ratio of the two
    times must be at most `RATIO`, and it must not grow with the depth: the ratio at the deepest
    level is at most `GROWTH` times the ratio at the shallowest.

    The test compares growth shapes, not a wall-clock limit, so that a loaded machine does not
    fail it (#94, as #91 did for the link oracle): each time is the CPU time of this thread, the
    fastest of three runs, the two validations alternate, and both run in the same process and
    validator class. The comparison is with `reference` because `jsonschema` itself is
    super-linear in the depth: it validates with generators, nested once per level, and CPython
    runs a generator in time proportional to the number of generators it is nested in
    (`reference` takes 3 times as long at 2000 levels as at 1000, and 5 times at 4000 as at
    2000). Measured with `jsonschema` 4.26 on Python 3.12, the schema takes 1.1 to 2.5 times as
    long as `reference` at every depth from 250 to 4000 (issue #70). The schema before #70 took
    up to 9 times as long, growing with the depth (`if` conditions in an `allOf` on each array,
    so a longer chain of generators per level); a schema whose failed alternatives (`oneOf`)
    format the rest of the expression in their error messages took 32 to 48 times as long; one
    that tries every recursive alternative on each operand takes time exponential in the
    depth."""
    DEPTHS, RATIO, GROWTH = [250, 500, 1000, 2000], 4.0, 1.5
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 100000))
    reference = type(v)({"$ref": "#/$defs/e", "$defs": {"e": {
        "type": ["integer", "string", "array"], "items": {"$ref": "#/$defs/e"}}}})

    def prog(target, instr):
        return {"format": "lean-verified-asm", "version": 1, "target": target,
                "sections": [{"name": ".text", "items": [{"instr": instr}]}]}

    def chain(n, f):
        e = 0
        for _ in range(n):
            e = f(e)
        return e

    def a64(e):
        return prog("aarch64", {"op": "B", "target": e})

    def x86(e):
        return prog("x86_64", {"op": "jmp", "size": 64, "target": {"rel": e}})
    timings = []
    for name, step, levels, wrap in [
            ("aarch64 lo12", lambda e: ["lo12", e], 1, a64),
            ("aarch64 add", lambda e: ["add", e, 1], 1, a64),
            ("aarch64 mixed", lambda e: ["sub", 4, ["hi12", e]], 2, a64),
            ("x86_64 add", lambda e: ["add", e, 1], 1, x86)]:
        ratios = []
        for depth in DEPTHS:
            e = chain(depth // levels, step)
            doc = wrap(e)
            ok, ref_ok, t, r = True, True, None, None
            # CPU time of this thread, so time spent descheduled on a loaded machine counts
            # towards neither measurement.
            for _ in range(3):
                t0 = time.thread_time()
                ok = v.is_valid(doc) and ok
                t1 = time.thread_time()
                ref_ok = reference.is_valid(e) and ref_ok
                t2 = time.thread_time()
                t = t1 - t0 if t is None else min(t, t1 - t0)
                r = t2 - t1 if r is None else min(r, t2 - t1)
            if not ok:
                fail(f"deep nesting ({name}, {depth} levels): the schema refuses it")
                break
            if not ref_ok:
                fail(f"deep nesting ({name}, {depth} levels): the reference schema refuses it")
                break
            ratios.append(t / max(r, 1e-6))
            if ratios[-1] > RATIO:
                fail(f"deep nesting ({name}, {depth} levels): validation took {t:.3f} s, "
                     f"{ratios[-1]:.1f} times the reference schema's {r:.3f} s (limit {RATIO})")
        else:
            if ratios[-1] > GROWTH * ratios[0]:
                fail(f"deep nesting ({name}): the ratio to the reference schema grows from "
                     f"{ratios[0]:.1f} at {DEPTHS[0]} levels to {ratios[-1]:.1f} at {DEPTHS[-1]} "
                     f"(limit {GROWTH} times)")
            timings.append(f"{name} " + "/".join(f"{x:.1f}" for x in ratios) + "x")
    print(f"json: deep nesting at {'/'.join(map(str, DEPTHS))} levels, times the reference "
          f"schema's: {', '.join(timings)}")


def register_probes(v, path):
    """The schema's `aarch64` branch refuses exactly the register names the decoder refuses
    (issue #70): every probe of `a64-register-probes.json` (`A64JsonTests.registerProbes`: an
    instruction of every constructor with one register name, at any depth, or its `size`
    changed) passes the schema if and only if `decInstr` decodes it. Returns the number of
    probes."""
    with open(path) as f:
        probes = load_exact(f)
    wrong = []
    for p in probes:
        doc = {"format": "lean-verified-asm", "version": 1, "target": "aarch64",
               "sections": [{"name": ".text", "items": [{"instr": p["instr"]}]}]}
        if v.is_valid(doc) != p["decodes"]:
            wrong.append(p)
    if not any(p["decodes"] for p in probes) or all(p["decodes"] for p in probes):
        fail(f"a64-register-probes: {len(probes)} probes, not both verdicts among them")
    for p in wrong[:5]:
        fail(f'a64-register-probes: the schema {"refuses" if p["decodes"] else "accepts"} '
             f'{json.dumps(p["instr"], default=str)}, which the decoder '
             f'{"decodes" if p["decodes"] else "refuses"}')
    if len(wrong) > 5:
        fail(f"a64-register-probes: {len(wrong) - 5} more probes where the schema and the "
             f"decoder disagree")
    return len(probes)


def write_failures(tmp):
    """Exit 5 on a failed flush (`/dev/full`) or write (a file-size limit with `SIGXFSZ`
    ignored). Under the default disposition the kernel kills the process with `SIGXFSZ`
    instead (standard Unix behaviour, documented, not tested here)."""
    src = os.path.join(HERE, "valid", "debug_lines.json")
    r = run(cli([src, "-o", "/dev/full"]))
    if r.returncode != 5:
        fail(f"/dev/full: exit {r.returncode}, expected 5: {r.stderr.strip()}")
    r = run(cli([src, "-o", "/dev/full", "--emit=obj"]))
    if r.returncode != 5:
        fail(f"/dev/full, --emit=obj: exit {r.returncode}, expected 5: {r.stderr.strip()}")
    out = os.path.join(tmp, "limited.s")

    def limit():
        signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
        resource.setrlimit(resource.RLIMIT_FSIZE, (64, 64))
    r = subprocess.run(cli([src, "-o", out]), capture_output=True, text=True,
                       preexec_fn=limit, timeout=60)
    if r.returncode != 5:
        fail(f"file-size limit, SIGXFSZ ignored: exit {r.returncode}, expected 5: {r.stderr.strip()}")


def main():
    global MODE
    args = sys.argv[1:]
    if args not in ([], ["--no-native"], ["--no-exec"]):
        print("usage: tests/json/run.py [--no-native | --no-exec]", file=sys.stderr)
        return 2
    if args:
        MODE = args[0][2:]
        print(f"json: mode {MODE}")
    stderr_selftest()
    # The schema's AArch64 branch is what scripts/gen-a64-schema.py generates.
    c = run([sys.executable, os.path.join(ROOT, "scripts", "gen-a64-schema.py"), "--check"])
    if c.returncode != 0:
        fail(f"gen-a64-schema --check: {c.stdout.strip()} {c.stderr.strip()}")
    v = validator()
    with open(os.path.join(HERE, "cases.json")) as f:
        cases = json.load(f)
    listed = {c["file"] for c in cases}
    for d in ["valid", "invalid"]:
        for fn in sorted(os.listdir(os.path.join(HERE, d))):
            if fn.endswith(".json") and f"{d}/{fn}" not in listed:
                fail(f"{d}/{fn} has no case in cases.json")
    deep_nesting(v)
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
        na64 = aarch64_fixtures(v, tmp)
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
                    r = run(cli([p, "-o", out] + s["flags"] + EXTRA))
                    if r.returncode != 0:
                        fail(f'generated {s["name"]}: exit {r.returncode}: {r.stderr.strip()[:300]}')
                    else:
                        assemble_and_compare(f'generated {s["name"]}', p, out, s["flags"] + EXTRA, tmp, j)
            # The AArch64 program with every instruction constructor (not in index.json).
            p = os.path.join(gen, "a64-all-instrs.json")
            with open(p) as f:
                doc = load_exact(f)
            errs = sorted(v.iter_errors(doc), key=lambda e: list(e.path))
            if errs:
                fail(f'generated a64-all-instrs: schema: {errs[0].message[:200]} at {list(errs[0].path)}')
            nprobes = register_probes(v, os.path.join(gen, "a64-register-probes.json"))
            print(f"json: {len(cases)} fixture cases, {na64} AArch64 fixture cases, "
                  f"{len(index)} generated programs, {nprobes} AArch64 register probes")
    for kind, n in sorted(skipped.items()):
        print(f"json: {MODE}: left out {kind} for {n} program(s)")
    if failures:
        print(f"json: {len(failures)} failure(s)")
        return 1
    print("json: ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
