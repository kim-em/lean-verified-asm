#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""The architecture parity check (milestone 17, step 17.11).

Reads the parity table `tests/parity.txt` and checks, against the built libraries, that

* every entry point it names is exported by the architecture's umbrella module, as a downstream
  `module` sees it after `public import X86Asm` or `public import AArch64Asm`, and is declared
  in the module the table gives, for both architectures (`X86Asm.NAME` and `AArch64Asm.NAME`; a
  core name must be exported by both), or for the one architecture a row marks
  architecture-specific (`only ARCH: REASON`), the other umbrella then not exporting it (a core
  name too, from a core module only ARCH's umbrella imports);
* the two printed signatures agree once the architecture namespaces are normalised away, or
  else the row lists the allowed difference (`differs: REASON`);
* the printed signature (and constructors, and a type abbreviation's definition) is the one the
  table records, so that a change to an entry point's shape changes the table.

The signatures come from `scripts/Parity.lean`, run with `lake env lean --run` once per
umbrella, which imports it at the exported level and needs the libraries built (`lake build`).
Normalisation writes Kraken's names as `Kraken.NAME` on both architectures (`Kraken.AArch64.NAME`,
and x86-64's root-namespace Kraken names, which `Parity.lean` lists), deletes the architecture
libraries' prefixes `X86Asm.` and `AArch64Asm.`, and writes `ARCH` for `x86_64` and `aarch64`. So
Kraken's directive list `Kraken.Program` stays apart from the sectioned `Program`.

Table format: `#` starts a comment line. A row starts with `== NAME`; its lines are
  x86_64 MODULE | aarch64 MODULE   the declaring module (NAME relative to the namespace)
  core MODULE                      a core entry point (NAME absolute, `VerifiedAsm.*`, of a
                                   `VerifiedAsm.*` module), shared by both, or with
                                   `only ARCH`, exported by ARCH's umbrella alone
  only ARCH: REASON                the entry point exists for ARCH alone, because REASON
  differs: REASON                  the signatures may differ, because REASON
  type SIG | ctor C SIG | value V  the normalised printed signature, each constructor, and a
                                   type abbreviation's definition, for both architectures
  type@ARCH ... (and ctor@, value@) the same for ARCH alone (in a `differs` row)
  name@ARCH NAME                   ARCH's entry point is NAME, in another namespace than the
                                   row's or by another name (in a `differs` row, whose reason
                                   says why; its signatures may then agree, if the two
                                   architectures' names differ)
Each line but `ctor` appears at most once per architecture in a row.

Usage: scripts/check-parity.py [--self-test] [TABLE]
  --self-test: also check that the check fails on injected faults (a mark removed, a type
  changed, a difference not listed, a module or name wrong, a stale mark on either
  architecture, a stale difference, also behind a `name@ARCH` that repeats the row's name or
  two that agree, a mark, a difference or a signature given twice), and
  that `scripts/Parity.lean` refuses a name with a line break, which its one-line printing
  would lose, wherever its lines would print it.
"""
import os
import re
import subprocess
import sys

ARCHS = {"x86_64": "X86Asm", "aarch64": "AArch64Asm"}
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


class Row:
    def __init__(self, name, line):
        self.name = name
        self.line = line
        self.modules = {}  # arch or "core" -> module
        self.only = None   # (arch, reason)
        self.names = {}    # arch -> its own NAME (`name@ARCH`), where it is not the row's
        self.differs = None
        self.shape = []    # (arch or None, "type"/"ctor"/"value", text)


def parse(lines):
    """The rows of the table, and the format errors."""
    rows, errs, cur = [], [], None
    for k, raw in enumerate(lines, 1):
        line = raw.rstrip("\n")
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        if line.startswith("== "):
            cur = Row(line[3:].strip(), k)
            rows.append(cur)
            continue
        if cur is None:
            errs.append(f"line {k}: outside a row: {line}")
            continue
        key, _, rest = line.partition(" ")
        rest = rest.strip()
        if key in ARCHS or key == "core":
            if key in cur.modules:
                errs.append(f"line {k}: {cur.name}: a second {key} module")
            cur.modules[key] = rest
        elif key == "only":
            m = re.match(r"^(\w+):\s*(.*)$", rest)
            if cur.only is not None:
                errs.append(f"line {k}: {cur.name}: a second `only` line")
            elif not m or m.group(1) not in ARCHS or not m.group(2).strip():
                errs.append(f"line {k}: {cur.name}: `only ARCH: REASON` with a reason")
            else:
                cur.only = (m.group(1), m.group(2).strip())
        elif key == "differs:":
            if cur.differs is not None:
                errs.append(f"line {k}: {cur.name}: a second `differs:` line")
            elif not rest:
                errs.append(f"line {k}: {cur.name}: `differs:` without a reason")
            cur.differs = cur.differs if cur.differs is not None else rest
        elif key.startswith("name@"):
            arch = key[len("name@"):]
            if arch not in ARCHS or not rest or arch in cur.names:
                errs.append(f"line {k}: {cur.name}: `name@ARCH NAME`, once per architecture")
            else:
                cur.names[arch] = rest
        else:
            kind, _, arch = key.partition("@")
            if kind not in ("type", "ctor", "value") or (arch and arch not in ARCHS):
                errs.append(f"line {k}: {cur.name}: unknown line `{key}`")
                continue
            # One signature, and at most one definition, per architecture: a `type` line covers
            # both architectures, a `type@ARCH` line its own (constructors repeat).
            if kind != "ctor" and any(
                    k2 == kind and (x is None or not arch or x == arch) for x, k2, _ in cur.shape):
                errs.append(f"line {k}: {cur.name}: a second `{kind}` line for an architecture")
                continue
            cur.shape.append((arch or None, kind, rest))
    return rows, errs


def full_names(row):
    """The declarations the row names, by architecture (or "core")."""
    if "core" in row.modules:
        return {"core": row.name}
    return {a: f"{ns}.{row.names.get(a, row.name)}" for a, ns in ARCHS.items()}


def normalise(s, kraken_roots=()):
    """`s` with Kraken's names as `Kraken.NAME` on both architectures (`Kraken.AArch64.NAME`, and
    x86-64's root-namespace `NAME` among `kraken_roots`), then the architecture libraries'
    `X86Asm.NAME` and `AArch64Asm.NAME` as `NAME`, and `x86_64`/`aarch64` as `ARCH`. The two
    families stay apart: `Kraken.Program` (a directive list) is not `Program` (`X86Asm.Program`,
    a sectioned program)."""
    s = re.sub(r"(?<![\w.'])Kraken\.(AArch64|X64)\.", "Kraken.", s)
    for n in sorted(kraken_roots, key=len, reverse=True):
        s = re.sub(r"(?<![\w.'])" + re.escape(n) + r"(?![\w'])", "Kraken." + n, s)
    s = re.sub(r"(?<![\w.'])(X86Asm|AArch64Asm)\.", "", s)
    return re.sub(r"(?<![\w.'])(x86_64|aarch64)(?![\w'])", "ARCH", s)


def query(umbrella, names):
    """`scripts/Parity.lean`'s description of each name in the environment a downstream `module`
    gets from `public import UMBRELLA`: None if missing there, else (the declaring module, the
    normalised shape lines as (kind, text))."""
    cmd = ["lake", "env", "lean", "--run", os.path.join("scripts", "Parity.lean"),
           umbrella, "--", *sorted(names)]
    p = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    if p.returncode != 0:
        sys.stderr.write(p.stdout + p.stderr)
        sys.exit("check-parity: scripts/Parity.lean failed (are the libraries built? `lake build`)")
    out, cur = {}, None
    for line in p.stdout.splitlines():
        if line.startswith("##missing "):
            out[line[len("##missing "):]] = None
            cur = None
        elif line.startswith("##decl "):
            cur = line[len("##decl "):]
            out[cur] = ["?", [], []]
        elif cur is not None:
            kind, _, text = line.partition(" ")
            if kind == "module":
                out[cur][0] = text
            elif kind == "kraken":
                out[cur][2].append(text)
            else:
                out[cur][1].append((kind, text))
    for n, d in out.items():
        if d is not None:
            out[n] = (d[0], [(k, normalise(t, d[2])) for k, t in d[1]])
    missing = [n for n in names if n not in out]
    if missing:
        sys.exit(f"check-parity: no output for {missing}")
    return out


def check(rows, decls):
    """The errors of the table `rows` against the declarations `decls`: for each architecture,
    what its umbrella exports (`query`). A core row's name must be exported by both, or with
    `only ARCH` by ARCH's alone."""
    errs = []
    seen = set()
    resolved = {}  # (arch, declaration) -> the first row that checks it
    for r in rows:
        where = f"{r.name} (line {r.line})"
        if r.name in seen:
            errs.append(f"{where}: a second row for it")
        seen.add(r.name)
        names = full_names(r)
        if r.names and ("core" in r.modules or r.only or not r.differs):
            errs.append(f"{where}: a per-architecture name (`name@ARCH`) outside a two-architecture "
                        f"`differs:` row")
        if "core" in r.modules:
            if set(r.modules) != {"core"} or r.differs:
                errs.append(f"{where}: a core row has its one module only")
                continue
            # A core row names a core declaration: an architecture's own goes through the
            # counterpart check, its name relative to the architecture's namespace.
            if not (r.modules["core"].startswith("VerifiedAsm.")
                    and r.name.startswith("VerifiedAsm.")):
                errs.append(f"{where}: a core row names a `VerifiedAsm.*` declaration of a "
                            f"`VerifiedAsm.*` module")
                continue
            names = {a: r.name for a in ARCHS}
            arches = list(ARCHS)
            if r.only:
                arch, _ = r.only
                other = [a for a in ARCHS if a != arch][0]
                arches = [arch]
                if decls[other].get(r.name) is not None:
                    errs.append(f"{where}: marked `only {arch}`, but {ARCHS[other]} exports "
                                f"{r.name}: drop the mark")
            mods = {a: r.modules["core"] for a in ARCHS}
        else:
            listed = [a for a in ARCHS if a in r.modules]
            if r.only:
                arch, _ = r.only
                if listed != [arch]:
                    errs.append(f"{where}: marked `only {arch}` but lists modules for {listed}")
                    continue
                other = [a for a in ARCHS if a != arch][0]
                if decls[other].get(names[other]) is not None:
                    errs.append(f"{where}: marked `only {arch}`, but {ARCHS[other]} exports "
                                f"{names[other]}: give its module and drop the mark")
            else:
                for a in ARCHS:
                    if a not in r.modules:
                        errs.append(f"{where}: no {a} entry point, and not marked "
                                    f"architecture-specific (`only ARCH: REASON`)")
            arches = [a for a in ARCHS if a in r.modules]
            mods = r.modules
        # Each declaration is checked by one row only: a `name@ARCH` line must not point a row
        # at another row's declaration (which would leave its own unchecked).
        for a in arches:
            first = resolved.setdefault((a, names[a]), where)
            if first != where:
                errs.append(f"{where}: {names[a]} is already checked by the row {first}")
        # Existence (in the umbrella's exports) and the declaring module.
        actual = {}
        for a in arches:
            d = decls[a].get(names[a])
            if d is None:
                errs.append(f"{where}: {names[a]} is not exported by `public import {ARCHS[a]}`")
                continue
            if d[0] != mods[a]:
                errs.append(f"{where}: {names[a]} is declared in {d[0]}, not {mods[a]}")
            actual[a] = d[1]
        # Shapes.
        per_arch = any(x is not None for x, _, _ in r.shape)
        if per_arch and not r.differs:
            errs.append(f"{where}: architecture-specific `type@`/`ctor@`/`value@` lines without "
                        f"a `differs:` reason")
        if r.differs and r.only:
            errs.append(f"{where}: `differs:` in an architecture-specific row")
        # A row whose two architectures' entry points have different names (`name@ARCH`)
        # differs by those names, so its signatures may agree. What counts is the two effective
        # names, each `name@ARCH` or else the row's: a `name@ARCH` that repeats the row's name,
        # or two that give the same name, change nothing.
        eff = [r.names.get(a, r.name) for a in ARCHS]
        renamed = eff[0] != eff[1]
        if (r.differs and not renamed and len(actual) == 2
                and actual["x86_64"] == actual["aarch64"]):
            errs.append(f"{where}: listed as differing, but the two signatures agree: drop "
                        f"`differs:` and the per-architecture lines")
        if not r.shape:
            errs.append(f"{where}: no `type` line")
        for a, got in actual.items():
            want = [(k, t) for x, k, t in r.shape if x is None or x == a]
            if got != want:
                errs.append(f"{where}: {names[a]}: the table's shape differs from the printed one")
                for k, t in want:
                    if (k, t) not in got:
                        errs.append(f"    table:   {k} {t}")
                for k, t in got:
                    if (k, t) not in want:
                        errs.append(f"    printed: {k} {t}")
                if [x for x in want if x in got] != [x for x in got if x in want]:
                    errs.append("    (and the lines are in another order)")
    return errs


def mutations(lines):
    """Faults to inject, as (description, mutated table lines). Each must make the check fail."""
    text = "".join(lines)
    out = []

    def sub(desc, pattern, repl):
        new, n = re.subn(pattern, repl, text, count=1, flags=re.M)
        if n != 1:
            sys.exit(f"check-parity --self-test: cannot inject `{desc}`: no match")
        out.append((desc, new.splitlines(keepends=True)))

    sub("an architecture-specific mark removed", r"^only aarch64: .*\n", "")
    sub("a type changed", r"^(type \(cfg : Frame\.FrameConfig\) \(name : String\)) ", r"\1 (x : Nat) ")
    sub("a constructor changed", r"^ctor mk \(cfg : Frame\.FrameConfig\) ", "ctor mk (config : Frame.FrameConfig) ")
    sub("a listed difference removed", r"^differs: .*\n", "")
    sub("a module wrong", r"^(== Frame\.function\nx86_64 +)X86Asm\.Frame\.Code", r"\1X86Asm.Frame.Spec")
    sub("an entry point missing", r"^== Frame\.function$", "== Frame.functionAt")
    sub("a stale AArch64-only mark (X86Asm exports the name)",
        r"^(== Frame\.function\n)x86_64 .*\n", r"\1only aarch64: none\n")
    sub("a stale x86-64-only mark (AArch64Asm exports the name)",
        r"^(== Frame\.function\nx86_64 .*\n)aarch64 .*\n", r"\1only x86_64: none\n")
    sub("a difference not taken up", r"^type@aarch64 ", "type@x86_64 ")
    sub("Kraken's directive list for the sectioned program",
        r"^(type \(s : Varargs\.Start\) \(o : Varargs\.StartOps\) : )Kraken\.Program$", r"\1Program")
    sub("a stale difference", r"^(== Frame\.function\n)", r"\1differs: none\n")
    sub("a stale difference behind a per-architecture name that repeats the row's",
        r"^(== Frame\.function\n)", r"\1differs: none\nname@aarch64 Frame.function\n")
    sub("a stale difference behind two per-architecture names that agree",
        r"^== Frame\.function\n",
        "== Frame.functionAlias\ndiffers: none\nname@x86_64 Frame.function\n"
        "name@aarch64 Frame.function\n")
    sub("a per-architecture name wrong", r"^name@aarch64 Terminal$", "name@aarch64 Builtin.Terminal")
    sub("a per-architecture name removed", r"^name@aarch64 Terminal\n", "")
    sub("a stale mark on a core row (X86Asm exports the name)",
        r"^(== VerifiedAsm\.Atomic\.Order\ncore .*\n)", r"\1only aarch64: none\n")
    sub("a core row's mark removed (X86Asm does not export the name)",
        r"^(== VerifiedAsm\.Writes\.performed\ncore .*\n)only aarch64: .*\n", r"\1")
    sub("a second, conflicting mark on a core row",
        r"^(== VerifiedAsm\.Writes\.performed\ncore .*\n)(only aarch64: )",
        r"\1only x86_64: stale duplicate\n\2")
    sub("an architecture's entry point as a core row",
        r"^== Frame\.function\nx86_64 .*\naarch64 .*\n",
        "== AArch64Asm.Frame.function\ncore     AArch64Asm.Frame.Code\n"
        "only aarch64: AArch64 frame implementation\n")
    sub("an architecture's module in a core row",
        r"^== Frame\.function\nx86_64 .*\naarch64 .*\n",
        "== Frame.function\ncore     AArch64Asm.Frame.Code\nonly aarch64: none\n")
    sub("a second listed difference", r"^(differs: .*\n)", r"\1differs: none\n")
    sub("a second type line", r"^(== Frame\.function\n(?:.*\n)*?)(type .*\n)", r"\1\2\2")
    sub("a per-architecture name pointing at another row's declaration",
        r"^(== Builtin\.clz\nx86_64 .*\naarch64 .*\n)", r"\1name@aarch64 Builtin.ctz\n")
    return out


# Declarations whose lines would print a name with a line break, each of which `Parity.describe`
# must refuse, then a control it must accept: appended to `scripts/Parity.lean` and run with
# `lake env lean --stdin`. Among them, from reviews: `Name.mkSimple "a»\n b"`, which prints as
# `«a»\n b»`; a field printed in structure instance notation from a constructor application
# alone (`ctorOnly`), with no mention of the structure's type; an inaccessible name with a
# trailing break (`«a✝\n»`, printed as `a✝` like its twin); and auto-parameter tactics whose
# layout matters (`tacInner` and `tacOuter` differ only in a column) or that force an alignment
# (`tacAlign`), refused, against a one-line one (`tacOneLine`), printed.
BREAKS = r"""
namespace Parity.T
opaque «a
 b» : Nat
opaque «a b» : Nat
axiom const : «a
 b» = 0
axiom univ.{«u
 v»} : Type «u
 v»
axiom binder : ∀ («x
 y» : Nat), «x
 y» = 0
structure S where
  «x
 y» : Nat
axiom field (s : S) : s.«x
 y» = 0
axiom build : (fun _ => True) (S.mk 0)
axiom P : S → Prop
axiom ctorOnly : P (S.mk 1)
axiom letBind : let «x
 y» := 0; «x
 y» = 0
abbrev value : Type := ∀ («x
 y» : Nat), Fin «x
 y»
inductive I where
  | «c
 d»
opaque «a✝
» : Nat
opaque «a✝» : Nat
axiom dagger : 0 = «a✝
»
axiom daggerTwin : 0 = «a✝»
def tacInner (x : Nat := by
  first
  | try first
        | fail "oops"
        | exact 1) : Nat := x
def tacOuter (x : Nat := by
  first
  | try first
        | fail "oops"
  | exact 1) : Nat := x
structure Pair where
  a : Nat
  b : Nat
def tacAlign (x : Pair := by
  exact {
    a := 1
    b := 2 }) : Pair := x
def tacOneLine (x : Nat := by exact 1) : Nat := x
end Parity.T

open Lean Meta in
run_meta do
  let raw := Name.mkSimple "a»\n b"
  let ax (n : Name) (lps : List Name) (t : Expr) : MetaM Unit :=
    addDecl (.axiomDecl { name := n, levelParams := lps, type := t, isUnsafe := false })
  ax raw [] (mkConst ``Nat)
  ax (.mkSimple "a» b") [] (mkConst ``Nat)
  ax `Parity.T.rawConst [] (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst raw) (mkNatLit 0))
  ax `Parity.T.rawBinder [] (.forallE raw (mkConst ``Nat) (mkConst ``Nat) .default)
  ax `Parity.T.rawUniverse [raw] (.sort (.succ (.param raw)))
  let env ← getEnv
  let refused := [raw, `Parity.T.«a
 b», `Parity.T.const, `Parity.T.univ, `Parity.T.binder,
    `Parity.T.S, `Parity.T.field, `Parity.T.build, `Parity.T.ctorOnly, `Parity.T.letBind,
    `Parity.T.value, `Parity.T.I, `Parity.T.rawConst, `Parity.T.rawBinder, `Parity.T.rawUniverse]
  -- Refused, for the reason `why` says.
  let refuses (n : Name) (why : String) : MetaM Unit := do
    let msg? ← try
        discard <| Parity.describe env n
        pure none
      catch e => some <$> e.toMessageData.toString
    let some msg := msg? |
      throwError "Parity.describe printed {repr n}, which it must refuse ({why})"
    unless (msg.splitOn why).length > 1 do
      throwError "Parity.describe refused {repr n} for another reason: {msg}"
  for n in refused ++ [`Parity.T.dagger] do refuses n "line break"
  -- An auto-parameter's tactic whose layout matters, two that differ only in it (`tacOuter`'s
  -- `exact 1` is an alternative of the outer `first`), and one with a forced alignment.
  for n in [`Parity.T.tacInner, `Parity.T.tacOuter, `Parity.T.tacAlign] do
    refuses n "does not print on one line"
  for n in [Name.mkSimple "a» b", `Parity.T.«a b», `Parity.T.daggerTwin] do
    discard <| Parity.describe env n
  let ls ← Parity.describe env `Parity.T.tacOneLine
  unless ls.contains "type (x : Nat := by exact 1) : Nat" do
    throwError "a one-line auto-parameter's tactic printed as {ls}"
  IO.println s!"parity-breaks: {refused.length + 4} refused"
"""


def breaks():
    """Run `BREAKS` after `scripts/Parity.lean`: None if every name was refused, else the fault."""
    with open(os.path.join(ROOT, "scripts", "Parity.lean")) as f:
        src = f.read()
    p = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, input=src + BREAKS,
                       capture_output=True, text=True)
    if p.returncode != 0 or "parity-breaks:" not in p.stdout:
        return (p.stdout + p.stderr).strip() or "no output"
    return None


def main(argv):
    self_test = "--self-test" in argv
    args = [a for a in argv if a != "--self-test"]
    path = args[0] if args else os.path.join(ROOT, "tests", "parity.txt")
    with open(path) as f:
        lines = f.readlines()
    variants = [("the table", lines)] + (mutations(lines) if self_test else [])
    parsed = []
    names = set()
    for desc, ls in variants:
        rows, errs = parse(ls)
        parsed.append((desc, rows, errs))
        for r in rows:
            names.update(full_names(r).values())
    decls = {a: query(ns, names) for a, ns in ARCHS.items()}
    desc, rows, errs = parsed[0]
    errs = errs + check(rows, decls)
    for e in errs:
        print(f"check-parity: {e}")
    if errs:
        print(f"check-parity: FAILED ({len(errs)} problems in {path})")
        return 1
    print(f"check-parity: {len(rows)} rows OK "
          f"({sum(1 for r in rows if r.only)} architecture-specific, "
          f"{sum(1 for r in rows if r.differs)} with a listed difference)")
    if self_test:
        bad = 0
        for desc, rows, perrs in parsed[1:]:
            e = perrs + check(rows, decls)
            print(f"check-parity --self-test: {desc}: {'caught' if e else 'NOT CAUGHT'}"
                  + (f" ({e[0].strip()})" if e else ""))
            bad += 0 if e else 1
        e = breaks()
        print("check-parity --self-test: names with a line break: "
              + ("refused" if e is None else f"NOT REFUSED ({e})"))
        bad += 0 if e is None else 1
        if bad:
            print(f"check-parity --self-test: FAILED ({bad} faults not caught)")
            return 1
        print(f"check-parity --self-test: all {len(parsed) - 1} faults caught, and names with a "
              "line break refused")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
