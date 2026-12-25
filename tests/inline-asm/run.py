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
  layout its jump targets and flag analysis use) assembles alone to that many bytes, a fixed
  layout is the one `as` gives the template alone, after or before hidden definitions of the
  symbols it names in the same section, and with those symbols absolute (`.equ`); with the
  entry's own `context` (lines `before` and `after` it), its layout changes exactly when the
  entry says so (`layoutDiffers`), and is then not fixed, except for a documented counterexample
  whose context the block contract excludes (`outsideContract`: its fixed layout must
  change there); and `checkClobbers` gives the entry's `clobberOk`;
* every `as` run uses one fixed argument list (`AS`), GNU `as` with its default options, the
  assembler the check's contract is about (docs/ASM-x86_64.md, "Block contract");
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
# Every `as` run of this script: GNU `as` with its default options (`--fatal-warnings` only turns
# warnings into errors), in its default state at the start of each file.
AS = ["as", "--64", "--fatal-warnings"]
ROOT = os.path.dirname(os.path.dirname(HERE))


def assemble(text, d, stem):
    """Assemble `text` in `.text`; return (bytes, relocations) or None if `as` rejects it."""
    src = os.path.join(d, stem + ".s")
    obj = os.path.join(d, stem + ".o")
    with open(src, "w") as f:
        f.write("\t.text\n" + text + "\n")
    r = subprocess.run([*AS, "-o", obj, src],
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


def layout_in(printed, before, after, d):
    """The offset of each printed item and the end, as `as` lays the template out between the
    lines `before` and `after` (read from marker symbols); None if `as` rejects it."""
    lines = list(before)
    for k, text in enumerate(printed):
        lines += [f"__lxa_m{k}:", text]
    lines += [f"__lxa_m{len(printed)}:"] + list(after)
    src = os.path.join(d, "ctx.s")
    obj = os.path.join(d, "ctx.o")
    with open(src, "w") as f:
        f.write("\t.text\n" + "\n".join(lines) + "\n")
    r = subprocess.run([*AS, "-o", obj, src],
                       capture_output=True, text=True)
    if r.returncode != 0:
        return None
    syms = subprocess.run(["readelf", "-sW", obj], capture_output=True, text=True,
                          check=True).stdout
    at = {}
    for line in syms.splitlines():
        parts = line.split()
        if len(parts) >= 8 and parts[7].startswith("__lxa_m"):
            at[int(parts[7][len("__lxa_m"):])] = int(parts[1], 16)
    return [at[k] - at[0] for k in range(len(printed) + 1)]


def contexts(refs):
    """Code around the template that may change how `as` lays it out: none; a hidden
    definition of each symbol it names in the same section, after it or before it; and each
    symbol an absolute value (`.equ`)."""
    yield "alone", [], []
    if refs:
        defs = [line for r in refs for line in (f".globl {r}", f".hidden {r}", f"{r}:", "\tret")]
        yield "hidden definitions after", [], defs
        yield "hidden definitions before", defs, []
        yield "absolute values", [f".equ {r}, 1" for r in refs], []


def main():
    subprocess.run(["lake", "build", "inline-asm-gen"], cwd=ROOT, check=True,
                   stdout=subprocess.DEVNULL)
    corpus = os.path.join(HERE, "corpus.json")
    entries = json.load(open(corpus))
    failures = []
    accepted = refused = sized = fixed = varying = differing = outside = 0
    item_sizes = {}  # printed item -> its size assembled alone (None: refused), run once each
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
                    if text not in item_sizes:
                        code = assemble(text, d, "item")
                        item_sizes[text] = None if code is None else len(code[0])
                    alone = item_sizes[text]
                    if alone is None:
                        failures.append(f"{name}: `as` rejects the item {text.strip()!r}")
                    elif alone != size:
                        failures.append(f"{name}: {text.strip()!r} is {alone} bytes for "
                                        f"`as`, {size} in the layout (`itemSize?`)")
                    sized += 1
                # A fixed layout is `as`'s whatever surrounds the template.
                if r["offsets"] is not None:
                    for what, before, after in contexts(r["refs"]):
                        got = layout_in(r["printed"], before, after, d)
                        if got is not None and got != r["offsets"]:
                            failures.append(f"{name}: with {what}, `as` lays the items out at "
                                            f"{got}, the layout at {r['offsets']}")
                    fixed += 1
                elif r["refs"]:
                    shapes = {tuple(g) for g in (layout_in(r["printed"], b, a, d)
                                                 for _, b, a in contexts(r["refs"])) if g}
                    if len(shapes) > 1:
                        varying += 1
                # The fixture's own surrounding definitions: a layout that `as` changes there
                # (`layoutDiffers`) must be classified as not fixed.
                if "context" in e:
                    ctx = e["context"]
                    alone = layout_in(r["printed"], [], [], d)
                    there = layout_in(r["printed"], ctx.get("before", []), ctx.get("after", []), d)
                    if alone is None or there is None:
                        failures.append(f"{name}: `as` rejects the template with its context")
                    elif e.get("outsideContract", False):
                        # A documented counterexample: assembler state the contract excludes
                        # changes a layout the check takes as fixed.
                        if alone == there or r["offsets"] is None:
                            failures.append(f"{name}: expected a fixed layout that its context "
                                            f"changes, got {r['offsets']}, {alone}, {there}")
                        outside += 1
                    elif e.get("layoutDiffers", False):
                        if alone == there:
                            failures.append(f"{name}: the context does not change the layout {alone}")
                        if r["offsets"] is not None:
                            failures.append(f"{name}: classified as fixed ({r['offsets']}), but "
                                            f"`as` lays it out at {alone} alone and {there} in "
                                            f"its context")
                        differing += 1
                    elif r["offsets"] is not None and there != r["offsets"]:
                        failures.append(f"{name}: in its context `as` lays it out at {there}, "
                                        f"the layout at {r['offsets']}")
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
          f"{refused} refused, {sized} item sizes as `as`'s ({len(item_sizes)} distinct items), {fixed} fixed layouts as `as`'s in "
          f"every context ({varying} templates whose layout varies with the context, none "
          f"fixed), {differing} fixtures whose context changes the layout, all unfixed, "
          f"{outside} counterexamples outside the block contract, {len(failures)} failures")
    for f in failures:
        print("FAIL " + f)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
