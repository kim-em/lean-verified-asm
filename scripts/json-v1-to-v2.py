#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""Convert JSON programs from format version 1 to version 2 (docs/ASM.md, "JSON"), in place.

    scripts/json-v1-to-v2.py FILE...
    scripts/json-v1-to-v2.py --self-test

Version 1 began `{"format": "lean-x86-64-asm", "version": 1, "arch": "x86_64", ...}`; version 2
begins `{"format": "lean-verified-asm", "version": 2, "target": "x86_64", ...}`. Nothing else
changed.

1. **Deciding.** A file is converted only if it is valid JSON as the Lean decoder reads it
   (UTF-8; no duplicate keys in any object, which Lean's parser refuses), its root is an object,
   its decoded `"format"` is `"lean-x86-64-asm"` and its decoded `"version"` is a number whose
   exact value is 1 (`1`, `1.0`, `10e-1`; not `true`, not `1.0000000000000001`), as for a file
   the version-1 decoder would read. Escapes are decoded (`"lean\\u002dx86-64-asm"`, a key
   `"\\u0061rch"`). Every other file is left alone, with the reason printed.
2. **Rewriting.** The expected result is the decoded object with `"format"` set to
   `"lean-verified-asm"`, `"version"` to `2` (written `2.0` for `1.0`, and so on) and the key `"arch"` renamed `"target"` (its value
   and every other field unchanged, in the same order). The three top-level fields are rewritten
   in the text (the value tokens of `format` and `version`, the key token of `arch`), so the
   layout, the key order and every other byte stay. That text is used only if it decodes to
   exactly the expected object; otherwise the expected object is written with `json.dumps`
   (keys in order, numbers as written), with a note that the layout was not kept.
3. **Writing.** The new text goes to a temporary file in the same directory, which is flushed,
   synced and given the original's permissions, then renamed over the original
   (`os.replace`): a failed write leaves the original as it was.

`--self-test` checks these rules on generated files. The fixtures under tests/json were
converted with this script (milestone 13.8), except six written by hand because the version-1
decoder did not read them either: `not_json.json` (not JSON), `not_utf8.json` (not UTF-8),
`no_version.json` (no version), `version_decimal.json` (version 1.0000000000000001),
`version3.json` (version 2 before) and `wrong_format.json` (another format).
Exit status: 0, or 1 if a file could not be written (it is then unchanged).
"""
import decimal, json, os, re, sys, tempfile

OLD_FORMAT, NEW_FORMAT = "lean-x86-64-asm", "lean-verified-asm"


class Obj(list):
    """A decoded JSON object: its (key, value) pairs in order (unlike a list, an array)."""


class NotConvertible(Exception):
    pass


def pairs_hook(pairs):
    keys = [k for k, _ in pairs]
    dup = next((k for i, k in enumerate(keys) if k in keys[:i]), None)
    if dup is not None:
        raise NotConvertible(f"duplicate object key {json.dumps(dup)} (the decoder refuses it)")
    return Obj(pairs)


def no_constants(name):
    raise NotConvertible(f"not valid JSON ({name} is not a JSON number)")


def decode(text):
    """The JSON value of `text`, with exact numbers (`Decimal`) and objects as `Obj`."""
    try:
        return json.loads(text, object_pairs_hook=pairs_hook, parse_float=decimal.Decimal,
                          parse_constant=no_constants)
    except json.JSONDecodeError as e:
        raise NotConvertible(f"not valid JSON ({e})")


def same(a, b):
    """Equal JSON values, telling objects from arrays and numbers from booleans."""
    if type(a) is bool or type(b) is bool:
        return type(a) is type(b) and a == b
    if isinstance(a, Obj) or isinstance(b, Obj):
        return (isinstance(a, Obj) and isinstance(b, Obj) and len(a) == len(b) and
                all(ka == kb and same(va, vb) for (ka, va), (kb, vb) in zip(a, b)))
    if isinstance(a, list) or isinstance(b, list):
        return (isinstance(a, list) and isinstance(b, list) and len(a) == len(b) and
                all(same(x, y) for x, y in zip(a, b)))
    if isinstance(a, (int, decimal.Decimal)) and isinstance(b, (int, decimal.Decimal)):
        return decimal.Decimal(a) == decimal.Decimal(b)
    return type(a) is type(b) and a == b


def expected_v2(doc):
    """The version-2 object for a decoded version-1 program, or why it is not one."""
    if not isinstance(doc, Obj):
        raise NotConvertible("the root is not a JSON object")
    fields = dict(doc)
    if fields.get("format") != OLD_FORMAT:
        raise NotConvertible("not format version 1 (its \"format\" is not \"lean-x86-64-asm\")")
    v = fields.get("version")
    if type(v) is bool or not isinstance(v, (int, decimal.Decimal)) or decimal.Decimal(v) != 1:
        raise NotConvertible("its \"version\" is not exactly 1")
    out = Obj()
    for k, val in doc:
        if k == "format":
            out.append((k, NEW_FORMAT))
        elif k == "version":
            out.append((k, 2))
        elif k == "arch":
            out.append(("target", val))
        else:
            out.append((k, val))
    return out


_ws = re.compile(r"[ \t\n\r]*")
_scan_decoder = json.JSONDecoder(object_pairs_hook=pairs_hook, parse_float=decimal.Decimal,
                                parse_constant=no_constants)


def top_level_tokens(text):
    """For each field of the root object (which `decode` has checked is one): its decoded key,
    the span of the key token and the span of the value token."""
    i = _ws.match(text, 0).end()
    assert text[i] == "{"
    i = _ws.match(text, i + 1).end()
    out = []
    if text[i] == "}":
        return out
    while True:
        key, kend = json.decoder.scanstring(text, i + 1)
        kspan = (i, kend)
        i = _ws.match(text, kend).end()
        assert text[i] == ":"
        vstart = _ws.match(text, i + 1).end()
        _, vend = _scan_decoder.raw_decode(text, vstart)
        out.append((key, kspan, (vstart, vend)))
        i = _ws.match(text, vend).end()
        if text[i] == "}":
            return out
        assert text[i] == ","
        i = _ws.match(text, i + 1).end()


def span_edit(text):
    """The three top-level fields rewritten in place in the text."""
    edits = []
    for key, kspan, vspan in top_level_tokens(text):
        if key == "format":
            edits.append((vspan, json.dumps(NEW_FORMAT)))
        elif key == "version":
            # `1`, `1.0`, `1.00`: the same spelling of 2 (a fixture tests `2.0`); else `2`.
            tok = text[vspan[0]:vspan[1]]
            edits.append((vspan, "2" + tok[1:] if re.fullmatch(r"1(\.0+)?", tok) else "2"))
        elif key == "arch":
            edits.append((kspan, '"target"'))
    out, last = [], 0
    for (s, e), new in sorted(edits):
        out += [text[last:s], new]
        last = e
    out.append(text[last:])
    return "".join(out)


def dump(v, indent=0):
    """`v` as JSON text (objects in their order, numbers as decoded), indented by 2."""
    pad, inner = " " * indent, " " * (indent + 2)
    if isinstance(v, Obj):
        if not v:
            return "{}"
        return "{\n" + ",\n".join(inner + json.dumps(k) + ": " + dump(x, indent + 2)
                                  for k, x in v) + "\n" + pad + "}"
    if isinstance(v, list):
        if not v:
            return "[]"
        return "[\n" + ",\n".join(inner + dump(x, indent + 2) for x in v) + "\n" + pad + "]"
    if isinstance(v, decimal.Decimal):
        return str(v)
    return json.dumps(v)


def convert(text):
    """(new text, whether the layout was kept) for a version-1 program; raises
    `NotConvertible` otherwise."""
    want = expected_v2(decode(text))
    try:
        new = span_edit(text)
        if same(decode(new), want):
            return new, True
    except (NotConvertible, ValueError, AssertionError, IndexError):
        pass
    new = dump(want) + "\n"
    assert same(decode(new), want)
    return new, False


def write_atomically(path, data):
    d = os.path.dirname(os.path.abspath(path))
    mode = os.stat(path).st_mode & 0o7777
    fd, tmp = tempfile.mkstemp(dir=d, prefix="." + os.path.basename(path) + ".", suffix=".tmp")
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
        os.chmod(tmp, mode)
        os.replace(tmp, path)
    except BaseException:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise


def convert_file(path):
    """Convert one file; returns 0, or 1 if it could not be written."""
    with open(path, "rb") as f:
        raw = f.read()
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        print(f"{path}: not UTF-8; left alone")
        return 0
    try:
        new, kept = convert(text)
    except NotConvertible as e:
        print(f"{path}: {e}; left alone")
        return 0
    try:
        write_atomically(path, new.encode("utf-8"))
    except OSError as e:
        print(f"{path}: cannot write ({e}); unchanged")
        return 1
    print(f"{path}: converted" + ("" if kept else " (re-serialised: the layout was not kept)"))
    return 0


def self_test():
    import resource, signal, subprocess
    fails = []
    v1 = '{"format": "lean-x86-64-asm", "version": %s, "arch": "x86_64", "sections": []}\n'
    v2 = '{"format": "lean-verified-asm", "version": 2, "target": "x86_64", "sections": []}\n'

    def outcome(text):
        try:
            return convert(text)
        except NotConvertible as e:
            return str(e)

    cases = [
        ("plain", v1 % "1", (v2, True)),
        ("1.0", v1 % "1.0", (v2.replace('"version": 2', '"version": 2.0'), True)),
        ("10e-1", v1 % "10e-1", (v2, True)),
        ("escaped format", v1.replace("x86-64", "x86\\u002d64") % "1", (v2, True)),
        ("escaped arch key", (v1 % "1").replace('"arch"', '"\\u0061rch"'), (v2, True)),
        ("layout kept",
         '{\n "format" : "lean-x86-64-asm",\n "arch":"x86_64",\n "version":1 , "files": ["a"]}',
         ('{\n "format" : "lean-verified-asm",\n "target":"x86_64",\n "version":2 , "files": ["a"]}',
          True)),
        ("nested arch untouched",
         '{"format": "lean-x86-64-asm", "version": 1, "arch": "x86_64", "x": {"arch": 1, "format": 2}}',
         ('{"format": "lean-verified-asm", "version": 2, "target": "x86_64", "x": {"arch": 1, "format": 2}}',
          True)),
    ]
    for name, text, want in cases:
        got = outcome(text)
        if got != want:
            fails.append(f"{name}: {got!r}, expected {want!r}")
    refused = [
        ("array root", "[" + (v1 % "1").strip() + "]", "the root is not a JSON object"),
        ("version 1.0000000000000001", v1 % "1.0000000000000001", "is not exactly 1"),
        ("version true", v1 % "true", "is not exactly 1"),
        ("version \"1\"", v1 % '"1"', "is not exactly 1"),
        ("version 2", v1 % "2", "is not exactly 1"),
        ("version 2 format", v2, "not format version 1"),
        ("duplicate key", (v1 % "1").replace('"sections"', '"arch"'), "duplicate object key \"arch\""),
        ("nested duplicate key", (v1 % "1").replace('[]', '[{"name": 1, "name": 2}]'),
         "duplicate object key \"name\""),
        ("not JSON", (v1 % "1")[:-3], "not valid JSON"),
        ("NaN", v1 % "NaN", "not valid JSON"),
    ]
    for name, text, want in refused:
        got = outcome(text)
        if not isinstance(got, str) or want not in got:
            fails.append(f"{name}: {got!r}, expected a refusal with {want!r}")
    # The fallback re-serialises exactly the expected object.
    doc = decode('{"format": "lean-x86-64-asm", "version": 10e-1, "arch": "x86_64", '
                 '"symbols": [{"name": "a\\u00e9", "type": "function"}], "sections": [], '
                 '"files": [], "n": 1.50}')
    want = expected_v2(doc)
    if not same(decode(dump(want)), want) or "1.50" not in dump(want):
        fails.append(f"fallback: {dump(want)!r}")
    with tempfile.TemporaryDirectory() as d:
        # A file is converted in place, keeping its permissions; a non-v1 file is left alone.
        p = os.path.join(d, "a.json")
        with open(p, "w") as f:
            f.write(v1 % "1")
        os.chmod(p, 0o640)
        q = os.path.join(d, "b.json")
        with open(q, "w") as f:
            f.write("[1]")
        r = subprocess.run([sys.executable, os.path.abspath(__file__), p, q],
                           capture_output=True, text=True, timeout=60)
        if (r.returncode != 0 or open(p).read() != v2 or open(q).read() != "[1]" or
                os.stat(p).st_mode & 0o777 != 0o640 or sorted(os.listdir(d)) != ["a.json", "b.json"]):
            fails.append(f"files: exit {r.returncode}: {r.stdout!r} {open(p).read()!r}")
        # A failed write (a file-size limit at the original's size; the v2 header is longer)
        # leaves the original unchanged and no temporary file behind.
        orig = v1 % "1"
        with open(p, "w") as f:
            f.write(orig)

        def limit():
            signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
            resource.setrlimit(resource.RLIMIT_FSIZE, (len(orig), len(orig)))
        r = subprocess.run([sys.executable, os.path.abspath(__file__), p], capture_output=True,
                           text=True, preexec_fn=limit, timeout=60)
        if (r.returncode != 1 or open(p).read() != orig or
                sorted(os.listdir(d)) != ["a.json", "b.json"]):
            fails.append(f"failed write: exit {r.returncode}: {r.stdout!r} {open(p).read()!r} "
                         f"{sorted(os.listdir(d))}")
    for f in fails:
        print("FAIL json-v1-to-v2 self-test: " + f)
    if not fails:
        print("json-v1-to-v2: self-test ok")
    return 1 if fails else 0


def main(args):
    if args == ["--self-test"]:
        return self_test()
    if not args or any(a.startswith("-") for a in args):
        print(__doc__.strip().split("\n\n")[1], file=sys.stderr)
        return 2
    status = 0
    for path in args:
        status |= convert_file(path)
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
