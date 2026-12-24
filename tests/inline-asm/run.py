#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""The inline-asm corpus and its differential with GNU `as` (docs/ASM-x86_64.md, "Inline assembly").

Runs `inline-asm-gen` (`InlineAsm.parseTemplate` and `checkClobbers`) on every template of
tests/inline-asm/corpus.json and checks:

* the outcome is the entry's `expect`: `accept`, or the refusal's kind (and, where the entry
  gives them, its `line` and `column`);
* for an accepted template, `as --64 --fatal-warnings` assembles the original text and the
  printed items to the same `.text` bytes and the same relocations (offset, type, symbol,
  addend), each printed item whose size `checkClobbers` lays out (`InlineAsm.itemSize?`, the
  layout its jump targets and flag analysis use) assembles alone to that many bytes, and
  `checkClobbers` gives the entry's `clobberOk`;
* for a refused one, `as` accepts the original exactly when the entry's `gas` says so (so the
  corpus records which refusals are of valid GNU assembly: Kraken's missing instructions and
  unsupported constructs, rather than invalid text).

Usage: tests/inline-asm/run.py (from the repository root; builds `inline-asm-gen`).
"""
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))


def assemble(text, d, stem):
    """Assemble `text` in `.text`; return (bytes, relocations) or None if `as` rejects it."""
    src = os.path.join(d, stem + ".s")
    obj = os.path.join(d, stem + ".o")
    with open(src, "w") as f:
        f.write("\t.text\n" + text + "\n")
    r = subprocess.run(["as", "--64", "--fatal-warnings", "-o", obj, src],
                       capture_output=True, text=True)
    if r.returncode != 0:
        return None
    binf = os.path.join(d, stem + ".bin")
    subprocess.run(["objcopy", "-O", "binary", "--only-section=.text", obj, binf], check=True)
    with open(binf, "rb") as f:
        code = f.read()
    rel = subprocess.run(["readelf", "-rW", obj], capture_output=True, text=True, check=True).stdout
    relocs = []
    for line in rel.splitlines():
        parts = line.split()
        if len(parts) >= 4 and parts[2].startswith("R_X86_64"):
            # offset, type, symbol name and addend (the symbol value column is dropped).
            relocs.append((parts[0], parts[2], " ".join(parts[4:])))
    return code, relocs


def main():
    subprocess.run(["lake", "build", "inline-asm-gen"], cwd=ROOT, check=True,
                   stdout=subprocess.DEVNULL)
    corpus = os.path.join(HERE, "corpus.json")
    entries = json.load(open(corpus))
    failures = []
    accepted = refused = sized = 0
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, "out.json")
        subprocess.run(["lake", "exe", "inline-asm-gen", corpus, out], cwd=ROOT, check=True)
        results = {r["name"]: r for r in json.load(open(out))}
        for e in entries:
            name = e["name"]
            r = results[name]
            orig = assemble(e["template"], d, "orig")
            if e["expect"] == "accept":
                if not r["ok"]:
                    failures.append(f"{name}: refused: {r['message']}")
                    continue
                accepted += 1
                printed = "\n".join(r["printed"])
                ours = assemble(printed, d, "printed")
                if orig is None:
                    failures.append(f"{name}: `as` rejects the original template")
                elif ours is None:
                    failures.append(f"{name}: `as` rejects the printed items:\n{printed}")
                elif orig != ours:
                    failures.append(f"{name}: `as` differs: original {orig[0].hex()} {orig[1]}, "
                                    f"printed {ours[0].hex()} {ours[1]}:\n{printed}")
                # Each item's size in `checkClobbers`' layout (`itemSize?`) is `as`'s: assembled
                # alone, a fixed-size item is that long.
                for text, size in zip(r["printed"], r["sizes"]):
                    if size is None:
                        continue
                    alone = assemble(text, d, "item")
                    if alone is None:
                        failures.append(f"{name}: `as` rejects the item {text.strip()!r}")
                    elif len(alone[0]) != size:
                        failures.append(f"{name}: {text.strip()!r} is {len(alone[0])} bytes for "
                                        f"`as`, {size} in the layout (`itemSize?`)")
                    sized += 1
                want = e.get("clobberOk")
                if want is not None and (r["clobbers"] == "ok") != want:
                    failures.append(f"{name}: checkClobbers: {r['clobbers']} (expected "
                                    f"{'ok' if want else 'an issue'})")
            else:
                if r["ok"]:
                    failures.append(f"{name}: accepted, expected {e['expect']}: {r['printed']}")
                    continue
                refused += 1
                if r["kind"] != e["expect"]:
                    failures.append(f"{name}: refused as {r['kind']}, expected {e['expect']}: "
                                    f"{r['message']}")
                for k in ("line", "column"):
                    if k in e and e[k] != r[k]:
                        failures.append(f"{name}: refused at {k} {r[k]}, expected {e[k]}")
                if "gas" in e and (orig is not None) != e["gas"]:
                    failures.append(f"{name}: `as` {'accepts' if orig else 'rejects'} the "
                                    f"original, expected the opposite")
            print(f"{name}: {'accepted' if r['ok'] else r['message']}")
    print(f"inline-asm corpus: {accepted} accepted (as-identical bytes and relocations), "
          f"{refused} refused, {sized} item sizes as `as`'s, {len(failures)} failures")
    for f in failures:
        print("FAIL " + f)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
