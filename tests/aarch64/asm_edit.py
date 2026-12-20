#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""Edits to an AArch64 assembly source by statement, as GNU `as` reads it, not by its spelling:
the AArch64 harnesses' one way to make a fixture's twin or a negative control's copy.

    asm_edit.py SRC EDIT...
    asm_edit.py --twin-of SRC TWIN [SYM]

Prints SRC with each EDIT made, in order. Every byte no EDIT names is kept. Prints why to stderr
and exits 1 when an EDIT does not apply exactly as it says (no such statement, or more than one).

With --twin-of, prints nothing and exits 0 when TWIN is SRC with its access alone made
initial-exec (the edit `ie`, or `ie=SYM`), checked statement for statement: every other
statement of SRC, a label, directive or instruction, in order and with its body's text the
same; the pair's two the three of the initial-exec sequence, read as `as` reads them; nothing
else. Otherwise prints the first difference to stderr and exits 1.

SRC is read as statements: each line, after a `//` comment is cut, split at `;` (both only
outside a string literal, `"..."` with backslash escapes), and each
segment's `label:` prefixes split off as statements of their own (so an edit never moves,
drops or duplicates a label). A statement's body is read as a mnemonic (or directive) and
comma-separated operands, each without its blanks or optional `#` (`#:tprel_hi12:S` and
`:tprel_hi12:S`, `lsl #12` and `lsl 12`, a tab or spaces); mnemonics, registers and relocation
operators in any case. Two statements are the same when they read the same.

The local-exec access (the edits ie, lo, form, moved, ret, end) is the one pair
`add x0, x0, :tprel_hi12:S` (with `lsl 12`, or without it, `as` inferring the shift) and, as
the next statement that emits bytes (labels, and the directives NOEMIT names: the symbol
declarations the printer's declsAtUse puts after a name's first use, `.loc`, `.file` and
`.cfi_*`, may come between), `add x0, x0, :tprel_lo12_nc:T`; SRC must have no other statement
naming a tprel operator outside a string literal. Any other statement between the adds, a
`.p2align` included, is refused. Its function is `lx_f`, which ends at the label `.Lend_lx_f`.
The EDITs:
    ie | ie=SYM       the pair made initial-exec: `adrp x1, :gottprel:S`,
                      `ldr x1, [x1, :gottprel_lo12:T]` and `add x0, x0, x1` (to SYM for S and T);
    lo=T              the low add's target T;
    form=F            the pair respelled, in a spelling that is not SRC's: F hash (`#` before
                      both operands and the shift), odd (a tab, blanks around a comma or none,
                      `lsl 12`, mnemonic and operator in capitals) or noshift (the high add
                      without its `lsl`); each in a second spelling if the first is SRC's;
    mrs=XN            the one `mrs xD, tpidr_el0` writing XN;
    moved             the pair moved after the next `ret` (its labels left where they are);
    ret=STMT          STMT inserted before that `ret`;
    end=STMT          STMT inserted after the label `.Lend_lx_f` (outside lx_f);
    init=LABEL=STMT   the one statement LABEL labels (on its line or after it) made STMT;
    label=OLD=NEW     the label OLD defined as NEW instead;
    before=LABEL=STMT STMT inserted before the label LABEL;
    sub=FN=OLD=NEW    inside FN (from its label to `.Lend_FN`), the one statement that reads
                      as OLD made NEW;
    rename=FN=OLD=NEW inside FN, the symbol OLD made NEW in every operand that names it (an
                      instruction's or a directive's, `.tlsdesccall` included);
    drop=STMT         every statement that reads as STMT dropped (at least one);
    after=STMT=NEW    NEW inserted after the one statement that reads as STMT;
    append=STMT       STMT added at the end.
"""
import re
import sys

# The directives that emit nothing into the section and leave its location where it is: a
# symbol's declarations, and the debug-line and call-frame notes (`.loc`, `.file`, `.cfi_*`, which
# write only their own sections). Not `.p2align` and the like, which can emit padding.
NOEMIT = {".globl", ".global", ".weak", ".local", ".hidden", ".protected", ".internal", ".type", ".size",
          ".loc", ".file"}


def noemit(p):
    return p is not None and (p[0] in NOEMIT or p[0].startswith(".cfi_"))


STRING = re.compile(r'"(?:[^"\\]|\\.)*"?')


def unquoted(text):
    """TEXT with each string literal's contents (`"..."`, backslash escapes included) blanked."""
    return STRING.sub('""', text)


def split_line(line):
    """LINE's code, cut at its `//` comment and split at `;`, each only outside a string literal
    (STRING, as unquoted reads them), and its comment (from `//`, or "")."""
    flat = STRING.sub(lambda m: "_" * len(m.group(0)), line)
    c = flat.find("//")
    code, cmt = (line, "") if c < 0 else (line[:c], line[c:])
    cuts = [k for k, ch in enumerate(flat[:len(code)]) if ch == ";"]
    return [code[a + 1:b] for a, b in zip([-1] + cuts, cuts + [len(code)])], cmt


LAB = re.compile(r"\s*([A-Za-z_.$][\w.$]*|\d+):")


def norm(body):
    """(mnemonic, operands) of a statement's body, as `as` reads it; None for an empty one."""
    m = re.fullmatch(r"\s*(\S+)\s*(.*?)\s*", body)
    if not m:
        return None
    out = []
    for o in m.group(2).split(",") if m.group(2) else []:
        o = re.sub(r"[\s#]", "", o)
        r = re.fullmatch(r":([A-Za-z0-9_]+):(.*)", o)
        out.append(f":{r.group(1).lower()}:{r.group(2)}" if r else o if m.group(1).startswith(".") else o.lower())
    return m.group(1).lower(), out


class Src:
    def __init__(self, text):
        self.lines = text.split("\n")
        # Each statement: [line, segment, its labels (names), its leading text up to the body,
        # its body]. A label-only segment is its labels' statements and an empty body.
        self.st = []
        for i, ln in enumerate(self.lines):
            for j, seg in enumerate(split_line(ln)[0]):
                labs, rest = [], seg
                while (m := LAB.match(rest)) and not rest[m.end():].startswith(":"):
                    labs.append(m.group(1)); rest = rest[m.end():]
                for lab in labs:
                    self.st.append({"i": i, "j": j, "label": lab, "body": ""})
                if rest.strip():
                    self.st.append({"i": i, "j": j, "label": None, "body": rest.strip()})
        self.new = {}      # statement number -> its new body ("" drops it)
        self.before = {}   # statement number -> text inserted before its segment
        self.after = {}    # statement number -> text inserted after its segment
        self.tail = []

    def body(self, n):
        return self.new.get(n, self.st[n]["body"])

    def insns(self):
        return [n for n, s in enumerate(self.st) if s["label"] is None]

    def labelled(self, lab):
        n = [k for k, s in enumerate(self.st) if s["label"] == lab]
        if len(n) != 1:
            die(f"{len(n)} definitions of the label {lab}")
        return n[0]

    def span(self, fn):
        a, b = self.labelled(fn), self.labelled(f".Lend_{fn}")
        return [n for n in self.insns() if a < n < b]

    def out(self):
        segs = {}
        for n, s in enumerate(self.st):
            segs.setdefault((s["i"], s["j"]), []).append(n)
        lines = list(self.lines)
        for (i, j), ns in segs.items():
            if not any(n in self.new or n in self.before or n in self.after for n in ns):
                continue
            parts, cmt = split_line(lines[i])
            seg = parts[j]
            lead = re.match(r"\s*", seg).group(0)
            pre = "".join(self.before.get(n, "") for n in ns)
            post = "".join(self.after.get(n, "") for n in ns)
            if any(n in self.new for n in ns):  # rebuilt: its labels, then its (new) bodies
                labs = [f"{self.st[n]['label']}:" for n in ns if self.st[n]["label"] is not None]
                bodies = [b for n in ns if self.st[n]["label"] is None and (b := self.body(n))]
                if bodies and not labs:
                    lead = lead or "\t"
                seg = lead + " ".join(labs + bodies) if labs or bodies else ""
            parts[j] = pre + seg + post
            lines[i] = ";".join(parts) + (" " + cmt if cmt else "")
        if self.tail:  # before the final newline, which stays the file's last byte
            end = [] if lines[-1] else [""]
            lines = (lines[:-1] if not lines[-1] else lines) + self.tail + end
        return "\n".join(lines)


def die(why):
    print(f"{SRC}: {why}", file=sys.stderr)
    sys.exit(1)


def access(s):
    """The pair's statements and targets (h, l, S, T), with the high add's shift (or None)."""
    ks = []
    for n in s.insns():
        if noemit(norm(s.st[n]["body"])):
            continue
        p, b = norm(s.st[n]["body"]), s.st[n]["body"]
        if p and p[0] == "add" and p[1][:2] == ["x0", "x0"] and len(p[1]) in (3, 4) \
                and p[1][2].startswith(":tprel_hi12:") and p[1][3:] in ([], ["lsl12"]):
            ks.append((n, "hi", p[1][2][len(":tprel_hi12:"):]))
        elif p and p[0] == "add" and len(p[1]) == 3 and p[1][:2] == ["x0", "x0"] and p[1][2].startswith(":tprel_lo12_nc:"):
            ks.append((n, "lo", p[1][2][len(":tprel_lo12_nc:"):]))
        elif re.search(r":tprel", unquoted(b), re.I):
            ks.append((n, "other", b))
        else:
            ks.append((n, None, None))
    his = [x for x, (n, k, _) in enumerate(ks) if k == "hi"]
    bad = [t for _, k, t in ks if k == "other"]
    if bad or len(his) != 1 or sum(k == "lo" for _, k, _ in ks) != 1 or his[0] + 1 >= len(ks) or ks[his[0] + 1][1] != "lo":
        die(f"no one local-exec pair (hi, then lo as the next statement), or another tprel operand: {bad[:2]}")
    return ks[his[0]][0], ks[his[0] + 1][0], ks[his[0]][2], ks[his[0] + 1][2]


def spellings(form, S, T):
    if form == "hash":
        return [(f"add x0, x0, #:tprel_hi12:{S}, lsl #12", f"add x0, x0, #:tprel_lo12_nc:{T}"),
                (f"add\tx0, x0, #:tprel_hi12:{S}, lsl #12", f"add\tx0, x0, #:tprel_lo12_nc:{T}")]
    if form == "odd":
        return [(f"ADD\tx0 , x0,:TPREL_HI12:{S},lsl 12", f"ADD\tx0 , x0,:TPREL_LO12_NC:{T}"),
                (f"ADD x0,x0 , :TPREL_HI12:{S} ,LSL 12", f"ADD x0,x0 , :TPREL_LO12_NC:{T}")]
    if form == "noshift":
        return [(f"add x0, x0, :tprel_hi12:{S}", f"add x0, x0, :tprel_lo12_nc:{T}"),
                (f"add\tx0, x0, :tprel_hi12:{S}", f"add\tx0, x0, :tprel_lo12_nc:{T}")]
    die(f"unknown form {form}")


def one_after(s, k, n0, pred):
    n = [n for n in s.insns() if n > n0 and pred(norm(s.st[n]["body"]))]
    if not n:
        die(f"no {k} after the access")
    return n[0]


def stmts(s):
    """Each statement of S as its label, or else its body's text."""
    return [("label", t["label"]) if t["label"] is not None else ("body", t["body"]) for t in s.st]


def twin_of(src, twin, sym):
    global SRC
    a = Src(open(src).read())
    h, l, S, T = access(a)
    ie = [norm(f"adrp x1, :gottprel:{sym or S}"), norm(f"ldr x1, [x1, :gottprel_lo12:{sym or T}]"), norm("add x0, x0, x1")]
    want = []
    for n, x in enumerate(stmts(a)):
        want += [("ie", ie[0])] if n == h else [("ie", ie[1]), ("ie", ie[2])] if n == l else [x]
    SRC = twin
    got = stmts(Src(open(twin).read()))
    for n in range(max(len(want), len(got))):
        w, g = want[n] if n < len(want) else None, got[n] if n < len(got) else None
        if w is None or g is None or not (g[0] == "body" and norm(g[1]) == w[1] if w[0] == "ie" else w == g):
            show = lambda x: "nothing" if x is None else " ".join([x[1][0], ", ".join(x[1][1])]) if x[0] == "ie" else x[1]
            die(f"statement {n + 1} is `{show(g)}`, not `{show(w)}`")
    return 0


def main(argv):
    global SRC
    if argv[:1] == ["--twin-of"] and len(argv) in (3, 4):
        SRC = argv[1]
        return twin_of(argv[1], argv[2], argv[3] if len(argv) == 4 else "")
    SRC = argv[0]
    s = Src(open(SRC).read())
    for e in argv[1:]:
        name, _, arg = e.partition("=")
        if name in ("ie", "lo", "form", "moved", "ret", "end"):
            h, l, S, T = access(s)
        if name == "ie":
            s.new[h] = f"adrp x1, :gottprel:{arg or S}"
            s.new[l] = f"ldr x1, [x1, :gottprel_lo12:{arg or T}]\n\tadd x0, x0, x1"
        elif name == "lo":
            s.new[l] = f"add x0, x0, :tprel_lo12_nc:{arg}"
        elif name == "form":
            cur = (s.body(h), s.body(l))
            sp = [x for x in spellings(arg, S, T) if x != cur][0]
            s.new[h], s.new[l] = sp
        elif name == "mrs":
            n = [n for n in s.insns() if (p := norm(s.st[n]["body"])) and p[0] == "mrs" and len(p[1]) == 2 and p[1][1] == "tpidr_el0"]
            if len(n) != 1:
                die(f"{len(n)} reads of tpidr_el0")
            s.new[n[0]] = f"mrs {arg}, tpidr_el0"
        elif name == "moved":
            r = one_after(s, "ret", l, lambda p: p and p[0] == "ret" and p[1] in ([], ["x30"]))
            hb, lb = s.body(h), s.body(l)
            s.new[h] = s.new[l] = ""
            s.after[r] = s.after.get(r, "") + f"\n\t{hb}\n\t{lb}"
        elif name == "ret":
            r = one_after(s, "ret", l, lambda p: p and p[0] == "ret" and p[1] in ([], ["x30"]))
            s.before[r] = s.before.get(r, "") + f"\t{arg}\n"
        elif name == "end":
            n = s.labelled(".Lend_lx_f")
            s.after[n] = s.after.get(n, "") + f"\n\t{arg}"
        elif name == "init":
            lab, _, stmt = arg.partition("=")
            a = s.labelled(lab)
            n = [n for n in s.insns() if n > a]
            if not n:
                die(f"no statement after the label {lab}")
            s.new[n[0]] = stmt
        elif name == "before":
            lab, _, stmt = arg.partition("=")
            n = s.labelled(lab)
            s.before[n] = s.before.get(n, "") + f"\t{stmt}\n"
        elif name == "label":
            old, _, new = arg.partition("=")
            n = s.labelled(old)
            s.st[n]["label"] = new
            s.new[n] = ""
        elif name == "sub":
            fn, old, new = (arg.split("=", 2) + ["", ""])[:3]
            n = [n for n in s.span(fn) if norm(s.body(n)) == norm(old)]
            if len(n) != 1:
                die(f"{len(n)} statements reading as `{old}` in {fn}")
            s.new[n[0]] = new
        elif name == "rename":
            fn, old, new = (arg.split("=", 2) + ["", ""])[:3]
            c = 0
            for n in s.span(fn):
                p = norm(s.body(n))
                if p and re.search(rf"(?<![\w.$]){re.escape(old)}(?![\w.$])", s.body(n)):
                    s.new[n] = re.sub(rf"(?<![\w.$]){re.escape(old)}(?![\w.$])", new, s.body(n)); c += 1
            if not c:
                die(f"no operand naming {old} in {fn}")
        elif name == "drop":
            n = [n for n in s.insns() if norm(s.body(n)) == norm(arg)]
            if not n:
                die(f"no statement reading as `{arg}`")
            for k in n:
                s.new[k] = ""
        elif name == "after":
            old, _, new = arg.partition("=")
            n = [n for n in s.insns() if norm(s.body(n)) == norm(old)]
            if len(n) != 1:
                die(f"{len(n)} statements reading as `{old}`")
            s.after[n[0]] = s.after.get(n[0], "") + f"\n\t{new}"
        elif name == "append":
            s.tail.append(f"\t{arg}" if not LAB.match(arg) else arg)
        else:
            die(f"unknown edit {e}")
    sys.stdout.write(s.out())
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
