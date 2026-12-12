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
    re.compile(r"(?<![\w.'`])(sorry|admit|native_decide)(?![\w'])"),
    re.compile(r"(?<![\w.'`])axiom(?![\w'])"),
    # `[^\]]*` spans newlines, so attributes split across lines are caught.
    re.compile(r"(@\[|(?<![\w.'`])attribute\s*\[)[^\]]*(?<![\w.'`])(extern|implemented_by)(?![\w'])"),
]

CHAR = re.compile(r"'(\\.[^']*|[^\\'])'")


def blank(text: str) -> str:
    """Replace comments, string/char literal text, quoted identifiers `«...»` and name
    literals by spaces, keeping newlines and the code inside `{...}` of interpolated strings
    (`s!"..."`, `m!"..."`, ...), so that only real syntax is matched."""
    out = []
    n = len(text)

    def sp(ch):
        return "\n" if ch == "\n" else " "

    def code(i, stop_at_brace):
        """Copy code from `i`; return the index after the closing `}` if `stop_at_brace`."""
        depth_brace = 0
        while i < n:
            c = text[i]; two = text[i:i + 2]
            if stop_at_brace and c == "}" and depth_brace == 0:
                out.append(" "); return i + 1
            if c == "{":
                depth_brace += 1
            elif c == "}":
                depth_brace -= 1
            if two == "/-":
                i = block_comment(i)
            elif two == "--":
                while i < n and text[i] != "\n":
                    out.append(" "); i += 1
            elif c == "r" and re.match(r'r#*"', text[i:i + 66]) and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'.")):
                hashes = re.match(r'r(#*)"', text[i:]).group(1)
                close = '"' + hashes
                j = text.find(close, i + 2 + len(hashes))
                if j < 0:
                    raise ValueError("unterminated raw string")
                out.extend(sp(ch) for ch in text[i:j + len(close)]); i = j + len(close)
            elif c == '"':
                interp = i > 0 and text[i - 1] == "!"
                i = string(i, interp)
            elif c == "«":
                j = text.find("»", i)
                if j < 0:
                    raise ValueError("unterminated quoted identifier")
                out.extend(sp(ch) for ch in text[i:j + 1]); i = j + 1
            elif c == "`" :
                m = re.match(r"`+[^\s()\[\]{},]*", text[i:])
                out.extend(sp(ch) for ch in m.group(0)); i += m.end()
            elif c == "'" and CHAR.match(text, i) and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'.")):
                m = CHAR.match(text, i)
                out.append(" " * (m.end() - i)); i = m.end()
            else:
                out.append(c); i += 1
        if stop_at_brace:
            raise ValueError("unterminated interpolation")
        return i

    def block_comment(i):
        depth = 0
        while i < n:
            two = text[i:i + 2]
            if two == "/-":
                depth += 1; out.append("  "); i += 2
            elif two == "-/":
                depth -= 1; out.append("  "); i += 2
                if depth == 0:
                    return i
            else:
                out.append(sp(text[i])); i += 1
        raise ValueError("unterminated block comment")

    def string(i, interp):
        out.append(" "); i += 1
        while i < n and text[i] != '"':
            if text[i] == "\\" and i + 1 < n:
                out.append(sp(text[i]) + sp(text[i + 1])); i += 2
            elif interp and text[i] == "{":
                out.append(" "); i = code(i + 1, True)
            else:
                out.append(sp(text[i])); i += 1
        if i >= n:
            raise ValueError("unterminated string")
        out.append(" ")
        return i + 1

    code(0, False)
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
    args = [os.path.abspath(a) for a in argv[1:]]   # resolve before changing directory
    os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
    try:
        paths = files(args)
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
        for pat in PATTERNS:
            for m in pat.finditer(code):
                lineno = code.count("\n", 0, m.start()) + 1
                print(f"{p}:{lineno}:{' '.join(m.group(0).split())}", file=sys.stderr)
                status = max(status, 1)
    msg = {0: f"audit-source: {len(paths)} files clean",
           1: "audit-source: forbidden constructs found",
           2: "audit-source: scan failed"}[status]
    print(msg, file=sys.stderr if status else sys.stdout)
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv))
