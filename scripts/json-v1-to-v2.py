#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""Convert JSON programs from format version 1 to version 2 (docs/ASM.md, "JSON"), in place.

    scripts/json-v1-to-v2.py FILE...

Version 1 began `{"format": "lean-x86-64-asm", "version": 1, "arch": "x86_64", ...}`; version 2
begins `{"format": "lean-verified-asm", "version": 2, "target": "x86_64", ...}`. Nothing else
changed. The three top-level fields are rewritten in the text, so the file keeps its layout,
its key order and its other bytes: `"format": "lean-x86-64-asm"` becomes
`"format": "lean-verified-asm"`, `"version": 1` (with whatever follows the digit, so
`1.0000000000000001` becomes `2.0000000000000001`) becomes `"version": 2`, and the key `"arch"`
becomes `"target"` with its value kept. Each of the three is rewritten where it occurs as a
top-level field and nowhere else (every other object of the format is nested); a field that is
missing is left missing (the test fixtures include deliberately broken files).

A file is converted only if its top-level `"format"` is `"lean-x86-64-asm"`; others are left
alone and reported. When the file is valid JSON before and after, the script checks that the
parsed result is the original with exactly those three fields changed, and stops otherwise.
The fixtures under tests/json were converted with this script (milestone 13.8).
"""
import json, re, sys

OLD_FORMAT, NEW_FORMAT = "lean-x86-64-asm", "lean-verified-asm"


def top_level_spans(text):
    """The positions in `text` of the keys of the top-level object: (key, start of the key's
    opening quote, end of the value's text). Values are skipped by bracket counting outside
    string literals; text that is not JSON gives what it gives up to the first surprise."""
    spans = []
    i, n = 0, len(text)
    while i < n and text[i] != "{":
        i += 1
    depth = 0
    in_str = esc = False
    key_start = None
    expect_key = True
    j = i
    while j < n:
        c = text[j]
        if in_str:
            if esc:
                esc = False
            elif c == "\\":
                esc = True
            elif c == '"':
                in_str = False
                if depth == 1 and expect_key and key_start is not None:
                    key = text[key_start + 1:j]
                    spans.append([key, key_start, None])
                    expect_key = False
            j += 1
            continue
        if c == '"':
            in_str = True
            if depth == 1 and expect_key:
                key_start = j
        elif c in "{[":
            depth += 1
        elif c in "}]":
            if depth == 1 and spans and spans[-1][2] is None:
                spans[-1][2] = j
            depth -= 1
            if depth == 0:
                break
        elif c == "," and depth == 1:
            if spans and spans[-1][2] is None:
                spans[-1][2] = j
            expect_key = True
            key_start = None
        j += 1
    return [(k, s, e if e is not None else n) for k, s, e in spans]


def convert(text):
    """The converted text, or None when the file is not version 1."""
    spans = top_level_spans(text)
    fmt = [(s, e) for k, s, e in spans if k == "format"]
    if len(fmt) != 1 or not re.match(r'"format"\s*:\s*"' + re.escape(OLD_FORMAT) + '"',
                                     text[fmt[0][0]:fmt[0][1]]):
        return None
    out = []
    last = 0
    for key, s, e in spans:
        field = text[s:e]
        if key == "format":
            new = field.replace('"' + OLD_FORMAT + '"', '"' + NEW_FORMAT + '"', 1)
        elif key == "version":
            new = re.sub(r'^("version"\s*:\s*)1(?![0-9])', r"\g<1>2", field)
        elif key == "arch":
            new = '"target"' + field[len('"arch"'):]
        else:
            continue
        out.append(text[last:s])
        out.append(new)
        last = e
    out.append(text[last:])
    return "".join(out)


def check(old, new, path):
    """When both texts parse, the new one is the old one with the three fields changed."""
    try:
        a = json.loads(old)
        b = json.loads(new)
    except json.JSONDecodeError:
        return
    if not isinstance(a, dict):
        return
    want = {}
    for k, v in a.items():
        if k == "format":
            want[k] = NEW_FORMAT
        elif k == "version":
            want[k] = v + 1 if isinstance(v, (int, float)) and not isinstance(v, bool) and v == 1 else v
        elif k == "arch":
            want["target"] = v
        else:
            want[k] = v
    if want != b or list(want) != list(b):
        sys.exit(f"{path}: the conversion changed more than the three fields")


def main(paths):
    if not paths:
        sys.exit(__doc__.strip().split("\n\n")[1])
    for path in paths:
        with open(path, "rb") as f:
            raw = f.read()
        # Every byte survives: invalid UTF-8 round-trips through surrogate escapes.
        text = raw.decode("utf-8", errors="surrogateescape")
        new = convert(text)
        if new is None:
            print(f"{path}: not format version 1; left alone")
            continue
        check(text, new, path)
        with open(path, "wb") as f:
            f.write(new.encode("utf-8", errors="surrogateescape"))
        print(f"{path}: converted")


if __name__ == "__main__":
    main(sys.argv[1:])
