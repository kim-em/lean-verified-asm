#!/usr/bin/env python3
"""Lean-aware scan of Lean sources for forbidden constructs.

Reports `sorry`, `admit`, `native_decide`, `axiom` declarations, and `extern` /
`implemented_by` attributes (in `@[...]` and `attribute [...]` form). Comments (line and
nested block comments) and string/char literals are blanked out before matching, so only
real syntax is reported. Complements `lake exe audit`, which checks declarations and
theorem dependencies semantically.

Usage: scripts/audit_source.py [DIR]
  default: the tracked and untracked, non-ignored .lean files of this repository;
  with DIR: every .lean file under DIR.
Exit status: 0 clean, 1 forbidden constructs found, 2 scan failure.
"""
import os
import re
import subprocess
import sys

PATTERNS = [
    re.compile(r"(?<![\w.'])(sorry|admit|native_decide)(?![\w'])"),
    re.compile(r"(?<![\w.'])axiom(?![\w'])"),
    re.compile(r"(@\[|(?<![\w.'])attribute\s*\[)[^\]]*(?<![\w.'])(extern|implemented_by)(?![\w'])"),
]


def blank(text: str) -> str:
    """Replace comments and string/char literals by spaces, keeping newlines."""
    out = []
    i, n = 0, len(text)
    depth = 0
    while i < n:
        c = text[i]
        two = text[i:i + 2]
        if depth > 0:
            if two == "/-":
                depth += 1; out.append("  "); i += 2
            elif two == "-/":
                depth -= 1; out.append("  "); i += 2
            else:
                out.append("\n" if c == "\n" else " "); i += 1
        elif two == "/-":
            depth = 1; out.append("  "); i += 2
        elif two == "--":
            while i < n and text[i] != "\n":
                out.append(" "); i += 1
        elif c == '"':
            out.append(" "); i += 1
            while i < n and text[i] != '"':
                if text[i] == "\\" and i + 1 < n:
                    out.append("  "); i += 2
                else:
                    out.append("\n" if text[i] == "\n" else " "); i += 1
            out.append(" "); i += 1
        elif c == "'" and re.match(r"'(\\.[^']*|[^\\'])'", text[i:i + 12]) and \
                (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'.")):
            m = re.match(r"'(\\.[^']*|[^\\'])'", text[i:i + 12])
            out.append(" " * m.end()); i += m.end()
        else:
            out.append(c); i += 1
    if depth > 0:
        raise ValueError("unterminated block comment")
    return "".join(out)


def files(args):
    if args:
        root = args[0]
        if not os.path.isdir(root):
            raise OSError(f"not a directory: {root}")
        found = []
        for dirpath, _, names in os.walk(root, onerror=lambda e: (_ for _ in ()).throw(e)):
            found += [os.path.join(dirpath, f) for f in names if f.endswith(".lean")]
        return sorted(found)
    out = subprocess.run(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard",
                          "--", "*.lean"], check=True, capture_output=True).stdout
    return sorted(p for p in out.decode().split("\0") if p)


def main(argv):
    os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
    try:
        paths = files(argv[1:])
    except (OSError, subprocess.CalledProcessError) as e:
        print(f"audit-source: cannot enumerate files: {e}", file=sys.stderr)
        return 2
    status = 0
    for p in paths:
        try:
            with open(p, encoding="utf-8") as fh:
                code = blank(fh.read())
        except (OSError, UnicodeDecodeError, ValueError) as e:
            print(f"audit-source: cannot scan {p}: {e}", file=sys.stderr)
            status = 2
            continue
        for lineno, line in enumerate(code.split("\n"), 1):
            if any(pat.search(line) for pat in PATTERNS):
                print(f"{p}:{lineno}:{line.strip()}", file=sys.stderr)
                status = max(status, 1)
    msg = {0: f"audit-source: {len(paths)} files clean",
           1: "audit-source: forbidden constructs found",
           2: "audit-source: scan failed"}[status]
    print(msg, file=sys.stderr if status else sys.stdout)
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv))
