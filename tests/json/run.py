#!/usr/bin/env python3
"""JSON fixtures, schema and CLI test (CI step "JSON fixtures and CLI").

1. Validates every fixture against `schema/program.schema.json` (draft 2020-12): valid ones
   must pass; each invalid one passes or fails as `cases.json` says (some are well-formed JSON
   the schema accepts, but the Lean decoder or checker rejects: symbol resolution,
   encodability, ...).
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
   Also checks that the schema is what `scripts/gen-schema.py` generates (`--check`). A case for `--target=aarch64` that succeeds (`a64_output`) is checked here
   only for determinism, for `a64source` (the text the source starts with) and
   `a64contains` (texts it contains, e.g. a declaration after its first use), and for
   `--decls-at-use`'s exit code: x86-64 `as` cannot assemble it, and the AArch64 backend writes
   no object yet. `tests/aarch64/cli.sh` (CI step "AArch64: CLI output assembles") assembles
   those outputs with AArch64 `as`, and links and runs the cases with `a64run`.
3. Generates the sample programs (`lake exe json-gen`), validates every one against the schema,
   and runs the CLI on those that should pass `check`, assembling and comparing repeat runs
   (and the direct object, as in 2). The AArch64 program `a64-all-instrs` (every constructor of
   Kraken's AArch64 `Operation`) is validated against the schema only, and each of the register
   probes of both targets (`a64-register-probes.json`, `x86-register-probes.json`) must pass
   the schema if and only if the decoder decodes it (`register_probes`), and each document
   probe (`a64-document-probes.json`, `x86-document-probes.json`) if and only if the program
   decoder decodes it (`document_probes`); `json-gen` writes the probes only when asked
   (`--probes`), as here unless `--no-schema-probes`. Every instruction of
   `a64-all-instrs` and `all-instrs` must meet at most a binary search's number of guards on
   its `op` under `is_valid` (`dispatch_guards`). Every scalar field of both targets' programs
   (the probes' scalar positions at each width, every item, section and header) and of
   constants validated directly against `const` and `a64Const`, and the whole document,
   replaced by a deeply nested array or object, must be refused by `is_valid` without
   formatting it or validating it in depth (`container_fields`).
4. The AArch64 fixtures (`tests/json/aarch64/{valid,invalid}`, listed in
   `tests/json/aarch64/cases.json`): each is validated against the schema's `aarch64` branch, and
   passes or fails as its case says, and the CLI runs on it with `--target=aarch64`: a fixture
   that decodes exits with its case's `exit` (default 0; 4 when `check` rejects it, with
   `stderr` and `line` as in `cases.json`), one that does not exits 3 with the decoder's `error`
   (or the case's `stderr`) on stderr. (The Lean decoder's verdict on each, and its error
   message, are checked by `lake test`: `tests/A64JsonTests.lean`.) The end-to-end programs of
   `tests/aarch64/e2e/` must be valid against the schema too (`tests/aarch64/e2e.sh` runs them).
5. Deep nesting: validating a constant does a constant amount of work per level, within a
   small factor of a minimal recursive schema's (counted, not timed), for both targets, and a
   malformed array, in every way the decoder refuses one, is refused before its operands are
   validated and without formatting them before its operator is recognised, and a wide one
   (an operator, operands or a constant object of 1000 items or keys) with as much work as a
   narrow one (`deep_nesting`). Steps 3 and 5 check the schema's cost contract
   (docs/ASM.md, "The schema"): first-error validation (`is_valid`) applies a
   constant number of keywords per level and formats no non-empty array or object (but a
   constant with too few operands, once); the full error tree of a refused program is outside
   it.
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

`--no-schema-probes` (with either mode or none) leaves out the schema's probe and cost checks
(`register_probes`, `document_probes`, `dispatch_guards`, `container_fields`, `deep_nesting`, and
`json-gen`'s writing of the probes), which depend on
neither the mode nor `LXA_PEEPHOLE`: CI runs them once, in the first step that runs this script.

Numbers are read exactly (`decimal.Decimal`, not binary floats), and the schema's `integer`
accepts an integral decimal (`3.0`, `30e-1`) as the Lean decoder does.

Needs Python's `jsonschema` 4.17.3 or later (`JSONSCHEMA_MIN`, checked at start-up); tested with
4.17.3 (the last before `referencing`) and 4.26.0, on CPython
3.11, 3.12 and 3.14.

Usage: tests/json/run.py [--no-native | --no-exec] [--no-schema-probes]
  (from anywhere; needs `lake build lean-verified-asm json-gen` first)
"""
import concurrent.futures, decimal, glob, json, multiprocessing, os, re, resource, signal
import subprocess, sys, tempfile, time

import jsonschema
from importlib.metadata import version as package_version

# The oldest `jsonschema` the suite supports. Draft 2020-12 came in 4.0, but before 4.17 every
# `$ref` walks the whole schema (`RefResolver.resolve_fragment` looks for `$anchor` and `$id`
# first): 4.0.1 took 6831 s over the suite's register probes, against about 3 minutes with 4.17.3.
JSONSCHEMA_MIN = (4, 17, 3)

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
    """Validating deeply nested constant expressions does a constant amount of work per level,
    within a small factor of a minimal recursive schema's, `reference` (any integer, string or
    array of them), and a malformed array is refused without validating its operands.

    The test counts work rather than timing it, so that neither a loaded machine nor the
    Python version moves it (#94, as #91 did for the link oracle; #70, where a time ratio grew
    differently on CPython 3.12 and 3.14). `jsonschema` applies each keyword of a schema by a
    generator, and these nest once per level of the instance. CPython 3.12 runs a generator in
    time proportional to the number of generators it is nested in (so `reference` is quadratic
    too); 3.14 no longer does, but on both an exception raised inside nested generators takes
    time proportional to their number, and a failing condition (an `if` that does not hold, a
    failed alternative) closes its generators by raising one in each. `counted(cls)` is the
    validator class `cls` with every keyword counted: how many are applied, how deeply their
    generators nest and how many errors they create (on a valid program, each is a failing
    condition); and the test's expressions are `Deep` arrays, which count how often an error
    message formats one (all of it: a `oneOf`, or a failing condition on an array's length,
    doing so at every level is quadratic, and on CPython 3.11 a deep enough one raises
    `RecursionError`). For a program whose constant nests `DEPTHS` levels deep (unary and
    binary AArch64 operators, both mixed, and x86-64's `add`, in a jump's `rel` and in a data
    word), and that constant alone against
    `reference`, validated by `is_valid` (first-error validation, the case the schema's cost
    contract covers: docs/ASM.md, "The schema"):
    - the applications, the nesting and the errors grow by the same amount from each depth to
      the next (a constant per level);
    - per level, the nesting is at most `NEST` times `reference`'s, and the applications at most
      `CALLS` times;
    - no error message formats the expression, and there is at most one error per level: one
      where the operator is unary, none where it is binary (a chain of `add`s, the deep form
      real programs write, then validates in linear time on CPython 3.14).
    Counted with `jsonschema` 4.17.3 and 4.26.0 (the same on each, and on CPython 3.11,
    3.12 and 3.14), per level: `reference` applies 6 to 9 keywords and nests 2; the schema
    applies 3.9 to 4.3 times as many, nested 1.5 times as deep, with a failing condition for a
    unary operator only; the schema before #70 applied 3.8 to 5 times as many, nested twice as
    deep, which `NEST` refuses, with a failing condition for a binary operator too.

    Then every way of refusing an array is tried, with a deep expression at each position
    (below): each must be refused by `is_valid` without validating its operands, formatting no
    non-empty array or object before the operator is recognised, and at most once after (too
    few operands: `minItems`, the one exception the contract states). Last, wide forms (an
    operator, operands or an object of `WIDE` items or keys) must be refused by `is_valid` with
    as many keyword applications as when `NARROW` wide, formatting none. The full error tree
    (`iter_errors`) of a refused program is not checked: the contract makes no promise of its
    size or rendering."""
    DEPTHS, NEST, CALLS = [100, 200, 300], 1.75, 6.0
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 100000))
    reference = {"$ref": "#/$defs/e", "$defs": {"e": {
        "type": ["integer", "string", "array"], "items": {"$ref": "#/$defs/e"}}}}
    count = {}

    def counted(cls):
        def wrap(fn):
            def keyword(validator, value, instance, schema):
                count["calls"] += 1
                count["depth"] += 1
                count["nest"] = max(count["nest"], count["depth"])
                try:
                    for e in fn(validator, value, instance, schema) or ():
                        # A new error (its keyword not yet recorded by `iter_errors`).
                        if repr(e.validator) == "<unset>":
                            count["errors"] += 1
                        yield e
                finally:
                    count["depth"] -= 1
            return keyword
        return jsonschema.validators.extend(
            cls, validators={k: wrap(f) for k, f in cls.VALIDATORS.items()})
    cls = counted(type(v))
    schema_v, reference_v = cls(v.schema), cls(reference)

    class Deep(list):
        """An array of the tests' constants, counting how often an error message formats one
        (not counting those it holds, nor an empty one)."""
        def __repr__(self):
            if count["formatting"] or not self:
                return list.__repr__(self)
            count["formats"] += 1
            count["formatting"] = True
            try:
                return list.__repr__(self)
            finally:
                count["formatting"] = False

    class DeepDict(dict):
        """An object of the tests' constants, counting as `Deep` does."""
        def __repr__(self):
            if count["formatting"] or not self:
                return dict.__repr__(self)
            count["formats"] += 1
            count["formatting"] = True
            try:
                return dict.__repr__(self)
            finally:
                count["formatting"] = False

    def measure(validator, doc):
        """Whether `doc` is valid (`is_valid`, which stops at the first error: the schema's
        cost contract, docs/ASM.md, "The schema"), with the keywords applied, their nesting, the
        errors created and the arrays and objects formatted."""
        count.update(calls=0, depth=0, nest=0, errors=0, formats=0, formatting=False)
        ok = validator.is_valid(doc)
        return ok, count["calls"], count["nest"], count["errors"], count["formats"]

    def prog(target, instr):
        return {"format": "lean-verified-asm", "version": 1, "target": target,
                "sections": [{"name": ".text", "items": [{"instr": instr}]}]}

    def chain(n, f, e=0):
        for _ in range(n):
            e = f(e)
        return e

    def a64(e):
        return prog("aarch64", {"op": "B", "target": e})

    def x86(e):
        return prog("x86_64", {"op": "jmp", "size": 64, "target": {"rel": e}})

    def x86_word(e):
        return {"format": "lean-verified-asm", "version": 1, "target": "x86_64",
                "sections": [{"name": ".data", "items": [{"word": {"size": 8, "value": e}}]}]}
    rows = []
    for name, step, levels, errors, wrap in [
            ("aarch64 lo12", lambda e: Deep(["lo12", e]), 1, 1, a64),
            ("aarch64 add", lambda e: Deep(["add", e, 1]), 1, 0, a64),
            ("aarch64 mixed", lambda e: Deep(["sub", 4, Deep(["hi12", e])]), 2, 1, a64),
            ("x86_64 add", lambda e: Deep(["add", e, 1]), 1, 0, x86),
            ("x86_64 word add", lambda e: Deep(["add", e, 1]), 1, 0, x86_word)]:
        got = []
        for depth in DEPTHS:
            e = chain(depth // levels, step)
            ok, calls, nest, errs, formats = measure(schema_v, wrap(e))
            ref_ok, ref_calls, ref_nest, _, _ = measure(reference_v, e)
            if not ok or not ref_ok:
                fail(f"deep nesting ({name}, {depth} levels): "
                     f"{'the schema' if not ok else 'the reference schema'} refuses it")
                break
            if formats:
                fail(f"deep nesting ({name}, {depth} levels): {formats} error message(s) "
                     f"formatting the expression")
            got.append((calls, nest, ref_calls, ref_nest, errs))
        else:
            steps = [tuple(b - a for a, b in zip(x, y)) for x, y in zip(got, got[1:])]
            if any(st != steps[0] for st in steps):
                fail(f"deep nesting ({name}): not a constant amount of work per level: "
                     f"{got} at {DEPTHS} levels")
                continue
            calls, nest, ref_calls, ref_nest, errs = (x / (DEPTHS[1] - DEPTHS[0])
                                                      for x in steps[0])
            if nest > NEST * ref_nest or calls > CALLS * ref_calls:
                fail(f"deep nesting ({name}): per level, {calls:g} keyword applications nested "
                     f"{nest:g} deep, against the reference schema's {ref_calls:g} and "
                     f"{ref_nest:g} (limits {CALLS} and {NEST} times)")
            if errs > errors:
                fail(f"deep nesting ({name}): {errs:g} failing condition(s) per level of a valid "
                     f"expression (limit {errors})")
            rows.append(f"{name} {calls:g}/{nest:g}/{errs:g} ({ref_calls:g}/{ref_nest:g})")
    print(f"json: deep nesting, keyword applications/nesting/errors per level (the reference "
          f"schema's): {', '.join(rows)}")
    # Every way the decoder (`decConst`) refuses an array: it accepts exactly `[op, a, b]` with
    # `op` a binary operator and `[op, a]` with `op` a unary one (AArch64's), whose operands it
    # accepts. Otherwise there is no operator (`[]`); the operator is not a string (a scalar, or
    # an array or object, nested or not); it is an unknown string (on x86-64, AArch64's unary
    # operators too); it is known, with another number of operands (too few, the other class's
    # arity, too many); or the array is well formed and an operand is refused. `pre` are arrays
    # refused before their operator is recognised, `post` after (the operator known, the length
    # wrong), each with an expression `e` in turn at each operand position (and in the operator,
    # if an array or object), and `nested` puts each of them at each operand position of a
    # well-formed array (its other operand 0). With `e` nesting `DEPTHS[-1]` levels deep, each is
    # refused with as many keyword applications as with `e` 0 (no operand of a refused array is
    # validated), formatting no array holding `e` (`pre`, and `post` with too many operands), or
    # at most once (`post` with too few: `shape`'s `minItems`), and for `pre` under a recursion
    # limit too low to format `e`.
    # Last, a well-formed array with an operand that no constant is, the other operand `e`, is
    # refused without formatting.
    bad_ops = [3, -1, 1.5, True, None, {}, [], {"label": "l"}, ["lo12", 0], "frob", "ADD",
               "an operator", "before_current_instruction"]
    bad_operands = ["x", 1.5, True, None, {}, {"sym": "s"}, {"label": "l", "sym": "s"}]

    def holes(op, n):
        """`[op]` and `n` operands, `e` at each position in turn and 0 elsewhere."""
        if n == 0:
            return [lambda e: [op]]
        return [lambda e, i=i: [op] + [e if j == i else 0 for j in range(n)]
                for i in range(n)]

    def stack_depth():
        f, n = sys._getframe(), 0
        while f:
            f, n = f.f_back, n + 1
        return n
    cases = 0
    # Each target's operators, and a modifier it accepts (so that a symbol object reaches the
    # checks of its keys).
    for target, name, binary, unary, mod in [
            ("aarch64", "a64Const", ["add", "sub"], ["pg_hi21", "lo12", "hi12"], "got"),
            ("x86_64", "const", ["add", "sub"], [], "PLT")]:
        const_v = cls({"$ref": f"#/$defs/{name}", "$defs": v.schema["$defs"]})
        step = (lambda e: Deep(["lo12", e])) if unary else (lambda e: Deep(["add", e, 1]))
        e_one, e_deep = chain(1, step), chain(DEPTHS[-1], step)
        arity = {op: 2 if op in binary else 1 for op in binary + unary}
        pre = [lambda e: []] + [
            f for op in bad_ops + [u for u in ["pg_hi21", "lo12", "hi12"] if u not in unary]
            for n in range(5) for f in holes(op, n)] + [
            lambda e: [e], lambda e: [e, 0], lambda e: [e, 0, 0], lambda e: [["add", e], 0, 0],
            lambda e: [{"k": e}, 0]]
        # With its formatting budget: once for too few operands (`minItems`), none for too many.
        post = [(f, int(n < arity[op])) for op in binary + unary
                for n in ((0, 1, 3, 4) if op in binary else (0, 2, 3, 4)) for f in holes(op, n)]
        outer = [g for op in arity for g in holes(op, arity[op])]
        forms = [("refused before its operator is recognised", f, 0, True) for f in pre] + \
                [("refused after its operator is recognised", f, k, False) for f, k in post]
        forms += [(f"{what}, as an operand", lambda e, f=f, g=g: g(f(e)), formats, low)
                  for what, f, formats, low in forms for g in outer]
        for what, form, formats, low in forms:
            cases += 1
            shallow = json.dumps(form("e"))
            ok0, calls0, _, _, _ = measure(const_v, form(e_one))
            ok, calls, _, _, got = measure(const_v, form(e_deep))
            if ok0 or ok:
                fail(f"deep nesting ({target}): {shallow} passes the schema")
            elif calls != calls0:
                fail(f"deep nesting ({target}): {shallow} ({what}) is refused after "
                     f"validating its operands ({calls} keyword applications with a deep "
                     f"operand, {calls0} with one level)")
            elif got > formats:
                fail(f"deep nesting ({target}): {shallow} ({what}) formats an array "
                     f"holding its deep operand {got} time(s) (limit {formats})")
            elif low:
                limit = sys.getrecursionlimit()
                sys.setrecursionlimit(stack_depth() + DEPTHS[-1] // 2)
                try:
                    measure(const_v, form(e_deep))
                except RecursionError:
                    fail(f"deep nesting ({target}): {shallow} ({what}) recurses "
                         f"into its deep operand")
                finally:
                    sys.setrecursionlimit(limit)
        for op, n in arity.items():
            for bad in bad_operands:
                for i in range(n):
                    cases += 1
                    doc = [op] + [bad if j == i else e_deep for j in range(n)]
                    ok, _, _, _, got = measure(const_v, doc)
                    if ok or got:
                        fail(f"deep nesting ({target}): [{json.dumps(op)}, ...] with the operand "
                             f"{json.dumps(bad)} at {i + 1} is "
                             f"{'accepted' if ok else 'formatted'}")
        # Objects of no constant form, one with a deep value under an unknown key: refused by
        # their keys, formatting no value.
        for doc in [DeepDict(sym="s", modifier=mod, x=e_deep), DeepDict(label="l", x=e_deep),
                    DeepDict(x=e_deep), DeepDict(label="l", sym="s", modifier=mod),
                    DeepDict(label="l", sym="s"), DeepDict(modifier=mod), DeepDict()]:
            cases += 1
            ok, _, _, _, got = measure(const_v, doc)
            if ok or got:
                fail(f"deep nesting ({target}): the object {sorted(doc)} is "
                     f"{'accepted' if ok else 'formatted'}")
    print(f"json: deep nesting, {cases} malformed constants refused without validating or "
          f"formatting their deep operands")
    # Wide rather than deep: an operator, an operand list or a constant object `WIDE` items or
    # keys wide must be refused, in a program of each target, with as many keyword
    # applications as the same form `NARROW` wide, formatting none of its arrays and objects:
    # no keyword applies a schema per item or key before the first error.
    WIDE, NARROW = 1000, 4
    keys = lambda n, **kw: DeepDict(**kw, **{f"k{i}": 0 for i in range(n)})
    wide = lambda mod: [lambda n: Deep([keys(n), 0, 0]), lambda n: Deep([keys(n), 0]),
            lambda n: Deep([Deep([0] * n), 0, 0]), lambda n: Deep(["frob"] + [0] * n),
            lambda n: Deep([3] + [0] * n), lambda n: Deep(["add"] + [0] * n),
            lambda n: Deep(["lo12"] + [0] * n), lambda n: keys(n), lambda n: keys(n, label="l"),
            lambda n: keys(n, sym="s", modifier=mod), lambda n: Deep(["add", keys(n), 0]),
            lambda n: Deep(["sub", 0, Deep([keys(n), 0, 0])])]
    for where, wrap, validator, mod in (("a64", a64, schema_v, "got"),
                                        ("x86", x86, schema_v, "PLT")):
        for form in wide(mod):
            ok, calls, _, _, formats = measure(validator, wrap(form(WIDE)))
            ok0, calls0, _, _, _ = measure(validator, wrap(form(NARROW)))
            what = json.dumps(form(2)).replace("0, 0]", "0, ...]").replace('"k1": 0}', '...}')
            if ok or ok0:
                fail(f"wide constants ({where}): {what} passes the schema")
            elif calls != calls0 or formats:
                fail(f"wide constants ({where}): {what}, {WIDE} wide, takes {calls} "
                     f"keyword applications ({calls0} when {NARROW} wide) and is formatted "
                     f"{formats} time(s)")

# The register probes being checked (`register_probes`): the instruction schema's validator and
# the probes, for the forked workers (`wrong_probes`).
_probes = None
# The most processes `register_probes` uses, and the probes each is given at a time.
PROBE_WORKERS = 8
PROBE_CHUNK = 20000


def wrong_probes(chunk):
    """The indices, in `chunk` (a range of `_probes`), of the probes the schema and the decoder
    disagree on."""
    instr_v, probes = _probes
    return [i for i in range(*chunk)
            if instr_v.is_valid(probes[i]["instr"]) != probes[i]["decodes"]]


def register_probes(v, path, instr):
    """The schema's instructions (`instr`: `a64Instr` or x86-64's `instr`, which the target
    selects, as the fixtures and generated programs check) refuse exactly what the decoder
    refuses (issues #70 and #231): every probe of `path` (`a64-register-probes.json`,
    `A64JsonTests.registerProbes`, or `x86-register-probes.json`, `JsonTests.registerProbes`:
    an instruction of every constructor, operand form and combination of widths, with and
    without the decoder's defaults, itself or with one mutation, `JsonProbes.probesOf`: a
    register name or width changed, a key removed or added, or a scalar set to another value of
    its domain) passes the instruction's schema if and only if `decInstr` decodes it. Returns
    the number of probes."""
    global _probes
    name = os.path.basename(path)[:-len(".json")]
    with open(path) as f:
        probes = load_exact(f)
    _probes = (type(v)({"$ref": f"#/$defs/{instr}", "$defs": v.schema["$defs"]}), probes)
    # Split across processes (forked: they share the probes), `PROBE_CHUNK` probes at a time.
    chunks = [(i, min(i + PROBE_CHUNK, len(probes))) for i in range(0, len(probes), PROBE_CHUNK)]
    workers = min(os.cpu_count() or 1, PROBE_WORKERS)
    with concurrent.futures.ProcessPoolExecutor(
            workers, mp_context=multiprocessing.get_context("fork")) as pool:
        wrong = [probes[i] for w in pool.map(wrong_probes, chunks) for i in w]
    _probes = None
    if not any(p["decodes"] for p in probes) or all(p["decodes"] for p in probes):
        fail(f"{name}: {len(probes)} probes, not both verdicts among them")
    for p in wrong[:5]:
        fail(f'{name}: the schema {"refuses" if p["decodes"] else "accepts"} '
             f'{json.dumps(p["instr"], default=str)}, which the decoder '
             f'{"decodes" if p["decodes"] else "refuses"}')
    if len(wrong) > 5:
        fail(f"{name}: {len(wrong) - 5} more probes where the schema and the "
             f"decoder disagree")
    return len(probes)


def document_probes(v, path):
    """The schema refuses exactly the documents the decoder refuses, outside instructions too
    (issue #231): every probe of `path` (`a64-document-probes.json`,
    `A64JsonTests.documentProbes`, or `x86-document-probes.json`, `JsonTests.documentProbes`: a
    small document of every item kind, with each position given a value of each other JSON kind,
    each integer the bounds of the 8- to 64-bit ranges and the small numbers, each enumeration
    each of its values, each key removed, an unknown key added, and each array an item more and
    fewer, `JsonProbes.documentProbes`) passes the schema if and only if the target's program
    decoder decodes it. Returns the number of probes."""
    name = os.path.basename(path)[:-len(".json")]
    with open(path) as f:
        probes = load_exact(f)
    wrong = [p for p in probes if v.is_valid(p["doc"]) != p["decodes"]]
    if not any(p["decodes"] for p in probes) or all(p["decodes"] for p in probes):
        fail(f"{name}: {len(probes)} probes, not both verdicts among them")
    for p in wrong[:5]:
        fail(f'{name}: the schema {"refuses" if p["decodes"] else "accepts"} '
             f'{json.dumps(p["doc"], default=str)[:600]}, which the decoder '
             f'{"decodes" if p["decodes"] else "refuses"}')
    if len(wrong) > 5:
        fail(f"{name}: {len(wrong) - 5} more probes where the schema and the decoder disagree")
    return len(probes)


def container_fields(v, gen):
    """No scalar field of a program, of either target, is formatted, or validated in depth,
    when it is given a deeply nested array or object instead (issues #70 and #231): Python's
    `jsonschema` formats the instance into the message of nearly every failing keyword, and the
    schema refuses a container where a scalar goes before any such keyword (`gen-schema.py`,
    `guard`). The seeds, per target, are the decoding register probes (`a64-register-probes.json`
    and `x86-register-probes.json`, every operand form of every operation at each width:
    `A64JsonTests.missingForms`, `JsonTests.missingForms`) that hold a scalar position (its
    path, at the instruction's widths, and on AArch64 its operation) no probe before them does,
    and every item (instructions included, such as `BTI`'s `targets`, which has no register),
    section and program header (symbols included) of `a64-all-instrs.json`, the AArch64
    fixtures and the end-to-end programs, and of `all-instrs.json` (every x86-64 operation and
    operand form) and the x86-64 fixtures; constants (label, symbol and modifier objects, and
    arrays holding them) validated directly against x86-64's `const` and `a64Const`; and the
    document itself. In each, every scalar (the mnemonic, the widths, register names,
    enumeration values, numbers, names, `null`, the format, version and target), at any depth,
    is replaced in turn by an array and by an object nested `DEPTH` levels deep, and every array
    or object (a section, an item, an operand, a constant) by one of the other kind: `is_valid`
    (first-error validation, the schema's cost contract: `docs/ASM.md`, "The schema") must
    refuse the program formatting neither (each level counts its `repr`), with as many keyword
    applications as when they nest two levels, and under a recursion limit too low to format
    them. Returns the number of programs tried, per target."""
    DEPTH = 600
    count = {"calls": 0, "formats": 0, "formatting": False}

    def counting_repr(base):
        def __repr__(self):
            if count["formatting"]:
                return base.__repr__(self)
            count["formats"] += 1
            count["formatting"] = True
            try:
                return base.__repr__(self)
            finally:
                count["formatting"] = False
        return __repr__
    DeepArr = type("DeepArr", (list,), {"__repr__": counting_repr(list)})
    DeepObj = type("DeepObj", (dict,), {"__repr__": counting_repr(dict)})

    def nest(n, f):
        e = 0
        for _ in range(n):
            e = f(e)
        return e
    containers = [(nest(DEPTH, lambda e: DeepArr([e])), nest(2, lambda e: DeepArr([e]))),
                  (nest(DEPTH, lambda e: DeepObj(k=e)), nest(2, lambda e: DeepObj(k=e)))]

    def wrap(fn):
        def keyword(validator, value, instance, schema):
            count["calls"] += 1
            return fn(validator, value, instance, schema)
        return keyword
    cls = jsonschema.validators.extend(
        type(v), validators={k: wrap(f) for k, f in type(v).VALIDATORS.items()})
    counted_v = cls(v.schema)
    const_v = {n: cls({"$ref": f"#/$defs/{n}", "$defs": v.schema["$defs"]})
               for n in ("const", "a64Const")}

    def measure(doc, validator):
        count.update(calls=0, formats=0, formatting=False)
        try:
            return validator.is_valid(doc), count["calls"], count["formats"]
        except RecursionError:
            return False, count["calls"], "a RecursionError while"

    def stack_depth():
        f, n = sys._getframe(), 0
        while f:
            f, n = f.f_back, n + 1
        return n

    def shape(j, keep=()):
        """`j` with every scalar erased but the fields `keep`."""
        if isinstance(j, dict):
            return {k: x if k in keep else shape(x, keep) for k, x in sorted(j.items())}
        if isinstance(j, list):
            return [shape(x, keep) for x in j]
        return None

    def scalars(j, path=()):
        """The paths of `j`'s scalars."""
        if isinstance(j, dict):
            for k, x in sorted(j.items()):
                yield from scalars(x, path + (k,))
        elif isinstance(j, list):
            for i, x in enumerate(j):
                yield from scalars(x, path + (i,))
        else:
            yield path

    def substitutions(j, root=True):
        """`(path, rebuild, kinds)` for each position of `j` (each scalar, and each array and
        object, `j` itself too if `root`): `rebuild(x)` is `j` with `x` there, and `kinds` the
        containers to put there (both at a scalar, the other kind at a container)."""
        if isinstance(j, dict):
            if root:
                yield [], (lambda y: y), (DeepArr,)
            for k, x in j.items():
                for path, rb, kinds in substitutions(x):
                    yield [k] + path, (lambda y, k=k, rb=rb: {**j, k: rb(y)}), kinds
        elif isinstance(j, list):
            if root:
                yield [], (lambda y: y), (DeepObj,)
            for i, x in enumerate(j):
                for path, rb, kinds in substitutions(x):
                    yield [i] + path, (lambda y, i=i, rb=rb: j[:i] + [rb(y)] + j[i + 1:]), kinds
        else:
            yield [], (lambda y: y), (DeepArr, DeepObj)

    def seeds(target, probes, fixed, files):
        """A target's sections (each a section of one item, or none) and headers (above):
        `fixed` are the instruction fields a probe's scalar position is told apart by (its
        widths, and on AArch64 its operation; x86-64's 7545 probe structures would take minutes,
        and `all-instrs.json` has every operation)."""
        prog = lambda sections: {"format": "lean-verified-asm", "version": 1, "target": target,
                                 "sections": sections}
        with open(os.path.join(gen, probes)) as f:
            probes = load_exact(f)
        sections, seen = [], set()
        for p in probes:
            if not p["decodes"]:
                continue
            i = p["instr"]
            keys = {json.dumps([[i.get(k) for k in fixed], pa]) for pa in scalars(i)}
            if keys - seen:
                seen |= keys
                sections.append({"name": ".text", "items": [{"instr": i}]})
        headers = []
        for fn in files:
            with open(fn) as f:
                doc = load_exact(f)
            header = {k: x for k, x in doc.items() if k != "sections"}
            if json.dumps(shape(header)) not in seen:
                seen.add(json.dumps(shape(header)))
                headers.append(header)
            for s in doc.get("sections", []):
                for i in s.get("items", []):
                    key = json.dumps(shape(i, ("op",) + fixed))
                    if key not in seen:
                        seen.add(key)
                        sections.append({**s, "items": [i]})
                sections.append({**s, "items": []})
        return [(s, lambda x, prog=prog: prog([x]), counted_v, True) for s in sections] + \
               [(h, lambda x: {**x, "sections": [{"name": ".text"}]}, counted_v, False)
                for h in headers]
    a64 = seeds("aarch64", "a64-register-probes.json", ("op", "size"),
                [os.path.join(gen, "a64-all-instrs.json")] +
                sorted(glob.glob(os.path.join(A64, "valid", "*.json"))) +
                sorted(glob.glob(os.path.join(ROOT, "tests", "aarch64", "e2e", "*.json"))))
    x86 = seeds("x86_64", "x86-register-probes.json", ("size", "vsize", "srcSize", "dstSize"),
                [os.path.join(gen, "all-instrs.json")] +
                sorted(glob.glob(os.path.join(HERE, "valid", "*.json"))))

    def tried(cases):
        n = 0
        for s, program, validator, root in cases:
            for path, rebuild, kinds in substitutions(s, root):
                for deep, shallow in containers:
                    if type(deep) not in kinds:
                        continue
                    n += 1
                    ok, calls, formats = measure(program(rebuild(deep)), validator)
                    ok1, calls1, _ = measure(program(rebuild(shallow)), validator)
                    where = f"{json.dumps(s, default=str)[:160]} at {path}"
                    if ok or ok1:
                        fail(f"deep containers: a {type(deep).__name__} passes the schema in {where}")
                    elif formats:
                        fail(f"deep containers: a {type(deep).__name__} in {where}: {formats} "
                             f"formatting it")
                    elif calls != calls1:
                        fail(f"deep containers: a {type(deep).__name__} in {where} is validated in "
                             f"depth ({calls} keyword applications, {calls1} two levels deep)")
                    else:
                        limit = sys.getrecursionlimit()
                        sys.setrecursionlimit(stack_depth() + DEPTH * 2 // 3)
                        try:
                            low = measure(program(rebuild(deep)), validator)[2]
                        finally:
                            sys.setrecursionlimit(limit)
                        if low:
                            fail(f"deep containers: a {type(deep).__name__} in {where}: {low} "
                                 f"formatting it under a low recursion limit")
        return n

    # The document itself (a container for the whole of it), and constants, validated
    # directly against x86-64's `const` and `a64Const`.
    whole = lambda x: x
    modifier = {"const": "PLT", "a64Const": "got"}
    other = [(0, whole, counted_v, True)] + \
            [(c, whole, const_v[n], True) for n, m in modifier.items()
             for c in ({"label": "l"}, {"sym": "s", "modifier": m}, ["add", {"label": "l"}, 1],
                       ["sub", 1, {"sym": "s", "modifier": m}])] + \
            [(["lo12", {"label": "l"}], whole, const_v["a64Const"], True)]
    return tuple(tried(cases) for cases in (a64 + other, x86))


def dispatch_guards(v, gen, name, path):
    """An instruction's schema (`name`: `a64Instr`, `instr`) finds its operation's schema by a
    binary search on `op` (issues #70 and #231), not by a guard per operation: for every
    instruction of `path` (`a64-all-instrs.json`, `all-instrs.json`: every operation, every
    operand form), `is_valid` accepts it, applying to its `op` (the `enum` of the instruction
    and of each guard on the way) at most `log2` of the number of operations keywords, plus two
    (the `enum`, and the last leaf's guard). Every operation must be there. Returns the most
    guards an instruction meets and the budget."""
    count = {"op": None, "n": 0}

    def wrap(fn):
        def keyword(validator, value, instance, schema):
            if isinstance(instance, str) and instance == count["op"]:
                count["n"] += 1
            return fn(validator, value, instance, schema)
        return keyword
    cls = jsonschema.validators.extend(
        type(v), validators={k: wrap(type(v).VALIDATORS[k]) for k in ("enum", "const")})
    instr_v = cls({"$ref": f"#/$defs/{name}", "$defs": v.schema["$defs"]})

    def unguarded(s, key):
        """`s` without the guards that refuse containers before it (`gen-schema.py`)."""
        while key not in s:
            s = s["then"]
        return s
    instr = unguarded(v.schema["$defs"][name], "properties")
    ops = unguarded(instr["properties"]["op"], "enum")["enum"]
    budget = (len(ops) - 1).bit_length() + 2
    with open(os.path.join(gen, path)) as f:
        instrs = [i["instr"] for s in load_exact(f)["sections"] for i in s.get("items", [])
                  if "instr" in i]
    missing = set(ops) - {i["op"] for i in instrs}
    if missing:
        fail(f"{name}: {path} has no {', '.join(sorted(missing))}")
    most, over = 0, set()
    for i in instrs:
        count.update(op=i["op"], n=0)
        if not instr_v.is_valid(i):
            fail(f"{name}: {json.dumps(i)} is refused")
        most = max(most, count["n"])
        if count["n"] > budget and i["op"] not in over:
            over.add(i["op"])
            fail(f"{name}: {json.dumps(i)} meets {count['n']} guards on its `op` (budget "
                 f"{budget}, for a binary search of {len(ops)} operations)")
    return most, budget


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
    probes = "--no-schema-probes" not in args
    args = [a for a in args if a != "--no-schema-probes"]
    if args not in ([], ["--no-native"], ["--no-exec"]) or len(sys.argv) - 1 > len(args) + 1:
        print("usage: tests/json/run.py [--no-native | --no-exec] [--no-schema-probes]",
              file=sys.stderr)
        return 2
    if args:
        MODE = args[0][2:]
        print(f"json: mode {MODE}")
    if not probes:
        print("json: without the schema's probe and cost checks")
    have = package_version("jsonschema")
    if tuple(int(x) for x in re.findall(r"\d+", have)[:3]) < JSONSCHEMA_MIN:
        print(f"tests/json/run.py: needs jsonschema {'.'.join(map(str, JSONSCHEMA_MIN))} or "
              f"later, found {have}", file=sys.stderr)
        return 2
    stderr_selftest()
    # The schema is what scripts/gen-schema.py generates.
    c = run([sys.executable, os.path.join(ROOT, "scripts", "gen-schema.py"), "--check"])
    if c.returncode != 0:
        fail(f"gen-schema --check: {c.stdout.strip()} {c.stderr.strip()}")
    v = validator()
    with open(os.path.join(HERE, "cases.json")) as f:
        cases = json.load(f)
    listed = {c["file"] for c in cases}
    for d in ["valid", "invalid"]:
        for fn in sorted(os.listdir(os.path.join(HERE, d))):
            if fn.endswith(".json") and f"{d}/{fn}" not in listed:
                fail(f"{d}/{fn} has no case in cases.json")
    if probes:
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
        g = run([GEN, gen] + (["--probes"] if probes else []))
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
            print(f"json: {len(cases)} fixture cases, {na64} AArch64 fixture cases, "
                  f"{len(index)} generated programs")
            if probes:
                nprobes = register_probes(v, os.path.join(gen, "a64-register-probes.json"),
                                          "a64Instr")
                xprobes = register_probes(v, os.path.join(gen, "x86-register-probes.json"),
                                          "instr")
                ndocs = document_probes(v, os.path.join(gen, "a64-document-probes.json"))
                xdocs = document_probes(v, os.path.join(gen, "x86-document-probes.json"))
                guards, budget = dispatch_guards(v, gen, "a64Instr", "a64-all-instrs.json")
                xguards, xbudget = dispatch_guards(v, gen, "instr", "all-instrs.json")
                ncontainers, xcontainers = container_fields(v, gen)
                print(f"json: {nprobes} AArch64 and {xprobes} x86-64 register probes, {ndocs} "
                      f"AArch64 and {xdocs} x86-64 document probes, at most "
                      f"{guards} dispatch guards per AArch64 instruction (budget {budget}) and "
                      f"{xguards} per x86-64 one (budget {xbudget}), {ncontainers} AArch64 and "
                      f"{xcontainers} x86-64 deep containers refused unformatted")
    for kind, n in sorted(skipped.items()):
        print(f"json: {MODE}: left out {kind} for {n} program(s)")
    if failures:
        print(f"json: {len(failures)} failure(s)")
        return 1
    print("json: ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
