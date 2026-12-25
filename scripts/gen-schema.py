#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""Generate the JSON Schema of programs, both targets (docs/ASM.md, "The schema").

    scripts/gen-schema.py            rewrite schema/program.schema.json
    scripts/gen-schema.py --check    exit 1 if the committed schema differs from it

The schema has one branch per target (decision D7 (a) of milestone 15): `"target": "aarch64"`
selects `a64Section`, `a64Item`, `a64Instr` and `a64Const`, and `"x86_64"` `section`, `item`,
`instr` and `const`. This script builds all of it: each target's instruction schema from its
table of operations below (one per constructor of Kraken's x86-64 `Operation` and
`AvxOperation`, and of its AArch64 `Operation`, with the fields and register classes of
`X86Asm.Json.X86`'s and `AArch64Asm.Json.AArch64`'s decoders), each target's item and section
from one builder, and the definitions both share (`name`, `nat`, `cfi`, `flags`,
`sectionName`, `definition`, `symbol`) once. Both go through the same helpers: the operations
with the same fields share a schema, found by a binary search on `op` (`dispatch`); a register
whose width is the instruction's is checked against the width field that gives it
(`axis_chain`); every `oneOf` becomes conditions that apply one alternative (`by_flat`,
`by_key`, `no_oneof`); and every keyword that could format an array or object comes after a
guard that refuses one without formatting it (`guard`). The root's `type` is guarded, with the
target's dispatch in the guard's `then`.

The cost contract (docs/ASM.md, "The schema"), for any document of either target: the
verdict is the decoder's, wherever `jsonschema` returns one (it raises `RecursionError` past
the recursion limit on any schema, and the exception below may raise it on an operand nested
past what `repr` reaches); first-error validation (`is_valid`, the first error of
`iter_errors`) applies a constant number of keywords per level, at most a small multiple of a
minimal recursive schema's (a count, not a time), and formats no non-empty array or object,
except once an array constant with a known operator and too few operands (`const_schema`'s
`minItems`: JSON Schema has no other way to see a missing item that does not fail a condition
at every level of a valid expression); and nothing about the size or rendering of the full
error tree of a refused input (`jsonschema` renders the instance into most messages by design).
The file is written as `json.dumps(indent=2, ensure_ascii=False)` plus a newline. `--check`
(run by tests/json/run.py, in every mode) regenerates in memory and compares the text. Exit
status: 0 if up to date (or written), 1 if `--check` finds a difference or no schema, 2 on a
usage error. Without `--check`, a missing schema is created.
"""
import json, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCHEMA = os.path.join(ROOT, "schema", "program.schema.json")

# Python's `jsonschema` formats the instance (`repr`) into the message of nearly every failing
# keyword: `enum`, `type`, `minItems`, `maxItems`, `items`, a `false` schema, `oneOf`, `anyOf`,
# `not`. Only `const` (whose message shows the constant), `required`, `dependentRequired`,
# `additionalProperties` and `propertyNames` (which show keys) do not. A field that takes a
# scalar but is given a deeply nested array or object would be formatted whole, in time and
# stack proportional to its size (on CPython 3.11, a `RecursionError` past the recursion limit),
# once per failing keyword. So no keyword that can fail on an array or object is applied to one
# anywhere in the schema: the helpers below refuse a container before it, with an error that
# does not format it.
#
# `NEVER` refuses every value without formatting it: by `const`, or, for that constant itself,
# by `not` (which formats only the constant). `FLAT` holds of every value but a non-empty array
# or object, which it refuses without formatting: `propertyNames: false` refuses any key
# (formatting the key), and `NEVER` an array's first item. `NO_ARRAY` and `NO_OBJECT` are its
# halves. They are only ever applied as conditions (an `if`), which `jsonschema` stops at their
# first error: applied in full, `propertyNames` would make an error of every key.
NEVER = {"const": "a scalar", "not": {"const": "a scalar"}}
NO_OBJECT = {"propertyNames": False}
NO_ARRAY = {"prefixItems": [NEVER]}
FLAT = {**NO_OBJECT, **NO_ARRAY}


def refuse(what):
    """One error, formatting nothing but `what`."""
    return {"const": what}


def guard(s):
    """`s`, but a non-empty array or object that `s` refuses by a keyword that would format it
    (an `enum` or `const` of scalars, or a `type` without `array`, or without `object`) is
    refused first, by one error that does not format it. Holds of the same values as `s`."""
    types = s.get("type")
    types = [types] if isinstance(types, str) else types
    if "enum" in s or "const" in s or (types and not {"array", "object"} & set(types)):
        cond, what = FLAT, "no array or object"
    elif types and "array" not in types:
        cond, what = NO_ARRAY, "no array"
    elif types and "object" not in types:
        cond, what = NO_OBJECT, "no object"
    else:
        return s
    s = dict(s)
    d = {"description": s.pop("description")} if "description" in s else {}
    return {**d, "if": cond, "then": s, "else": refuse(what)}


def guard_all(s):
    """`s` with `guard` applied to it and to each of its subschemas, below first (but not to
    the guards' own conditions)."""
    if not isinstance(s, dict) or s in (FLAT, NO_ARRAY, NO_OBJECT, NEVER):
        return s
    s = dict(s)
    for k in ("properties", "patternProperties", "dependentSchemas"):
        if k in s:
            s[k] = {n: guard_all(v) for n, v in s[k].items()}
    for k in ("prefixItems", "allOf", "anyOf", "oneOf"):
        if k in s:
            s[k] = [guard_all(v) for v in s[k]]
    for k in ("items", "additionalProperties", "if", "then", "else", "not", "contains",
              "propertyNames"):
        if k in s:
            s[k] = guard_all(s[k])
    return guard(s)


def no_oneof(s, defs):
    """`s` with each `oneOf` replaced by conditions that apply one alternative (a `oneOf`'s
    error formats the whole value, and it applies every alternative to the end). The forms
    met in the schema, each holding of the same values as the `oneOf`:
    - a scalar and an object (`sectionName`, a symbol's `definition`): `by_flat`;
    - objects each with one required key no other allows (`definition`, its `size`): `by_key`,
      the last alternative the fallback;
    - objects told apart by one property's `const` (`int`'s `size`): an `if` on it per
      alternative, and last that property's `enum`, which an object of no alternative fails.
    `defs` resolves references."""
    if isinstance(s, list):
        return [no_oneof(v, defs) for v in s]
    if not isinstance(s, dict):
        return s
    s = {k: no_oneof(v, defs) for k, v in s.items()}
    if "oneOf" not in s:
        return s
    cases = s.pop("oneOf")
    deref = lambda c: deref(defs[c["$ref"].split("/")[-1]]) if "$ref" in c else c
    scalar = lambda c: "type" in deref(c) and "object" not in deref(c)["type"] or "enum" in deref(c)
    objects = [deref(c) for c in cases]
    if len(cases) == 2 and scalar(cases[0]) != scalar(cases[1]):
        a, b = cases if scalar(cases[0]) else cases[::-1]
        s.update(by_flat(a, b))
        return s
    assert all(c.get("type") == "object" and c.get("additionalProperties") is False
               for c in objects), cases
    consts = [k for k, v in objects[0]["properties"].items() if "const" in v]
    if consts:
        key = consts[0]
        assert all(key in c["required"] and "const" in c["properties"][key] for c in objects)
        values = [c["properties"][key]["const"] for c in objects]
        assert len(set(values)) == len(values)
        last = {"type": "object", "required": [key], "properties": {key: {"enum": values}}}
        for c, v in reversed(list(zip(cases, values))):
            last = {"if": {"properties": {key: {"const": v}}, "required": [key]}, "then": c,
                    "else": last}
        s.update(last)
        return s
    keys = [c["required"][0] for c in objects]
    assert all(len(c["required"]) >= 1 and sum(k in o["properties"] for o in objects) == 1
               for c, k in zip(objects, keys))
    s.update(by_key(list(zip(keys, cases))[:-1], cases[-1]))
    return s


def by_flat(scalar, container):
    """The schema of a value that is `scalar` or `container` (an object: no array passes
    either): `if` `FLAT` holds, `scalar`, `else` `container`; one alternative applied, unlike a
    `oneOf`, whose error formats the whole value."""
    return {"if": FLAT, "then": scalar, "else": container}


def by_key(cases, last):
    """The schema of an object that is one of `cases`, `(key, schema)`, each requiring its
    `key` and allowing no other case's, or else `last`: `if` the object has the first case's
    key, that case's schema, and so on. As `oneOf` holds of the same values when at most one
    case can hold, but applies one alternative and formats nothing."""
    s = last
    for key, case in reversed(cases):
        s = {"if": {"required": [key]}, "then": case, "else": s}
    return s


def const_schema(description, modifiers, self_ref, unary, name):
    """A constant-expression schema (`ConstExpr`), with the binary operators `add` and `sub`, the
    unary operators `unary` and the relocation `modifiers`; `self_ref` names it, and `name` is
    the schema of a `label` or `sym`, refusing a container without formatting it (`guard`), as
    the `modifier`'s `enum` is guarded.

    There is no `oneOf` over the forms: each form is described by keywords that apply to one JSON
    type only and ignore the others (`minimum` for integers, `pattern` for strings, `properties`,
    `minProperties` and the `dependent…` keywords for objects, `minItems`, `prefixItems` and an
    `if` for arrays), so validating an operator's array creates no failed alternative (Python's
    `jsonschema` formats the whole failing instance into each error message, which made a `oneOf`
    quadratic in the depth, and trying several recursive alternatives exponential), and each
    operand is validated once, in the `then` of that `if` (see below).

    The keywords are few, and the operands' schema is one `if` deep, because each keyword costs
    Python's `jsonschema` a generator at every level, these nest once per level of the
    instance, and CPython 3.12 runs a generator in time proportional to the number of
    generators it is nested in (so even a minimal recursive schema takes time quadratic in the
    depth there).
    `tests/json/run.py` (`deep_nesting`) counts the keywords applied and their nesting per
    level against a minimal schema's. An object is a label or a symbol with its modifier: of
    the three keys, `dependentRequired` makes each of `sym` and `modifier` need the other, and
    `label` allows no other key (an `if` in the `then` below, which every value but a malformed
    array reaches: not `maxProperties`, whose error formats the object, nor `dependentSchemas`,
    which `jsonschema` 4.0 applied to an integer, and failed on)."""
    ref = lambda n: {"$ref": f"#/$defs/{n}"}
    s = {
        "description": description + " An integer, {\"label\": l}, {\"sym\": l, \"modifier\": m}, "
            "\"before_current_instruction\" or \"after_current_instruction\", or [operator, operands...].",
        "type": ["integer", "string", "object", "array"],
        "minimum": -2**63, "maximum": 2**63 - 1,
        # `(?![\\s\\S])`, not `$`: Python's `re` (jsonschema) lets `$` match before a final newline.
        "pattern": "^(before_current_instruction|after_current_instruction)(?![\\s\\S])",
        "properties": {"label": name, "sym": name, "modifier": guard({"enum": modifiers})},
        "additionalProperties": False, "minProperties": 1,
        "dependentRequired": {"sym": ["modifier"], "modifier": ["sym"]}}
    binary = ["add", "sub"]
    # An array is checked in three steps, each only once the one before holds, so that no error
    # formats the array, or a nested operator, before its operator is recognised (`jsonschema`
    # formats the instance into the message of every failing keyword but `const` and the
    # object-key keywords: `minItems`, `maxItems`, `items`, `enum`, `type`, a `false` schema),
    # and the operands are validated only once the operator and the exact length are right:
    # 1. `if` the array is a well-formed operation (`shape`: a known operator and exactly its
    #    arity), `then` its operands are validated, the only recursion;
    # 2. otherwise, `if` the operator is known (or the array is empty), `then` the length is
    #    refused (`arity`), without formatting the array;
    # 3. otherwise the operator alone is refused (`operator`), formatting it only if it is not
    #    an array or object.
    # `jsonschema` applies every alternative of a `oneOf` (as `a64Item`'s) to the end, collecting
    # every error, so the order of keywords is not enough: each step must be in the `then` or
    # `else` of the one before. Only a condition (`if`) is applied lazily, stopping at its first
    # error: in `shape`, the operator's check precedes the length's, and in each check of the
    # operator `flat` precedes the `enum`, so a condition fails without formatting the array or
    # its operator before the operator is recognised.
    # `flat` holds of every value but a non-empty array or object, which it refuses without
    # formatting it: `propertyNames` refuses any key, formatting the key only, and `NEVER`,
    # applied to an array's first item, refuses any value, by `const` (whose error formats the
    # constant) or, for the constant itself, by `not` (formatting that constant). Only as a
    # condition, though: applied in full, `propertyNames` makes an error of every key. Step 3
    # refuses an array or object operator (one `flat` does not hold of) by one `const`, one
    # error that does not format it, and anything else by the `enum`.
    # A length is checked without formatting the array where JSON Schema allows it: too many
    # items by `never` on the item past the last (`prefixItems`), and too few, once the length
    # is known to be wrong (`arity`), by `never` on the operator. Only `shape`'s `minItems`
    # formats an array, one with a known operator and too few operands: no other keyword fails
    # on a missing item, and a condition that did (an item checked absent) would fail at every
    # level of a valid expression, which `jsonschema` takes quadratic time over (below).
    # `shape` asks `if` the operator is binary (`then` three items, `else` a unary operator and
    # two): it fails for a unary operator, and a failing condition costs `jsonschema` an
    # exception raised inside the generators it is nested in, in time proportional to their
    # number on CPython 3.12 and 3.14 alike; a chain of `add`s, the deep form real programs
    # write, raises none.
    flat = FLAT
    known = lambda names: {**flat, "enum": names}
    operator = {"if": flat, "then": {"enum": binary + unary}, "else": refuse("an operator")}
    never = lambda what: {"const": what, "not": {"const": what}}

    def exactly(names, n):
        """A condition: an operator of `names` (any, if `None`: already checked) and `n`
        items."""
        first = True if names is None else known(names)
        return {"prefixItems": [first] + [True] * (n - 1) + [never(f"{n} items")],
                "minItems": n}

    def arity(n):
        """Refuses an array whose operator takes `n` items, which it has not."""
        return {"if": {"prefixItems": [True] * (n - 1) + [NEVER]},
                "then": {"minItems": 1, "prefixItems": [never(f"{n} items")]},
                "else": {"prefixItems": [True] * n + [never(f"{n} items")]}}
    if unary:
        shape = {"if": {"prefixItems": [known(binary)]}, "then": exactly(None, 3),
                 "else": exactly(unary, 2)}
        length = {"if": {"prefixItems": [{"enum": binary}]}, "then": arity(3), "else": arity(2)}
    else:
        shape = exactly(binary, 3)
        length = arity(3)
    s.update({"if": shape,
              "then": {"prefixItems": [True, ref(self_ref), ref(self_ref)],
                       "if": {"required": ["label"]}, "then": {"propertyNames": {"const": "label"}}},
              "else": {"if": {"prefixItems": [known(binary + unary)]}, "then": length,
                       "else": {"prefixItems": [operator]}}})
    return s


def obj(props, required=(), **extra):
    """An object of exactly the fields `props`, of which `required` are required."""
    return {"type": "object", "properties": props, "required": list(required),
            "additionalProperties": False, **extra}


def ref(n):
    return {"$ref": f"#/$defs/{n}"}


def axis_chain(axis, values, fields, W):
    """The width-dependent fields `fields` (field: class) of an operation, as the decoder checks
    them: `if` the width field `axis` is the first of `values`, `then` each field has the class
    `W(class, value)` at that width, `else` the next, the last unconditionally (a missing or
    invalid `axis` already fails `required` or its `enum`)."""
    s = {"properties": {f: W(c, values[-1]) for f, c in fields.items()}}
    for v in reversed(values[:-1]):
        s = {"if": {"properties": {axis: {"const": v}}, "required": [axis]},
             "then": {"properties": {f: W(c, v) for f, c in fields.items()}}, "else": s}
    return s


def fields_schema(fs, T, W, axes):
    """The schema of an operation's object, but for `op` (which the instruction's own `enum`
    checks): its fields `fs` (`(field, type, required)`). A type is a schema, a key of `T`, or
    `(class, axis)`: the class at the width the field `axis` gives (`W`, `axes` its values),
    one `axis_chain` per axis (two under an `allOf`)."""
    props, req, chains = {"op": True}, ["op"], {}
    for f, t, r in fs:
        if isinstance(t, tuple):
            props[f] = True
            chains.setdefault(t[1], {})[f] = t[0]
        else:
            props[f] = t if isinstance(t, dict) else T[t]
        if r:
            req.append(f)
    s = obj(props, req)
    conds = [axis_chain(a, axes[a], fm, W) for a, fm in chains.items()]
    if len(conds) == 1:
        s.update(conds[0])
    elif conds:
        s["allOf"] = conds
    return s


def dispatch(leaves):
    """A binary search for an instruction's schema by its `op`: `leaves` is a list of (op names,
    schema), and each node asks `if` `op` is one of the first half's names, `then` searches
    those, `else` the rest. An instruction is checked against `log2 len(leaves)` guards, not
    every operation's (a flat `allOf` of one `if` per operation took 1.5 ms per AArch64
    instruction and 1.8 ms per x86-64 one with Python's `jsonschema`). An `op` that is not an
    operation fails the instruction's `enum`; it reaches the last leaf, which is guarded too, so
    no other error is reported for it."""
    def guard_op(names):
        return {"properties": {"op": {"enum": names}}, "required": ["op"]}

    def node(ls, last):
        if len(ls) == 1:
            names, sch = ls[0]
            return {"if": guard_op(names), "then": sch} if last else sch
        mid = len(ls) // 2
        return {"if": guard_op([n for names, _ in ls[:mid] for n in names]),
                "then": node(ls[:mid], False), "else": node(ls[mid:], last)}
    return node(leaves, True)


def instr_schema(description, ops, T, W, axes):
    """An instruction: `ops` is the table of operations, `(op, [(field, type, required)])`. The
    operations with the same fields share one schema (`fields_schema`), in the order of their
    first operation, found by `dispatch`."""
    assert len({o[0] for o in ops}) == len(ops)
    groups = {}
    for name, fs in ops:
        groups.setdefault(json.dumps(fs), (fs, []))[1].append(name)
    leaves = [(names, fields_schema(fs, T, W, axes)) for fs, names in groups.values()]
    return {"description": description, "type": "object", "required": ["op"],
            "properties": {"op": {"enum": [o[0] for o in ops]}}, **dispatch(leaves)}


def F(*fs, opt=()):
    """An operation's fields: `fs` required, `opt` optional, each `(field, type)`."""
    return [(f, t, True) for f, t in fs] + [(f, t, False) for f, t in opt]


# The definitions both targets use, as written by hand: `no_oneof` and `guard_all` then rewrite
# them (one alternative applied; containers refused before any keyword that formats them).
def shared_defs():
    nat = ref("nat")
    name = ref("name")
    d = {}
    d["nat"] = {"type": "integer", "minimum": 0}
    d["name"] = {"type": "string", "description": "A label or symbol name (any string here; the program checker rejects names GNU as cannot take)."}
    # A CFI directive (`VerifiedAsm.Json`'s `decCfi`), found by `dispatch` on its `op`.
    reg_off = F(("reg", "nat"), ("offset", "int"))
    cfi_ops = [("startproc", []), ("endproc", []), ("defCfa", reg_off),
               ("defCfaRegister", F(("reg", "nat"))), ("defCfaOffset", F(("offset", "int"))),
               ("offset", reg_off), ("restore", F(("reg", "nat"))), ("rememberState", []),
               ("restoreState", []), ("negateRaState", []), ("adjustCfaOffset", F(("offset", "int"))),
               ("relOffset", reg_off)]
    d["cfi"] = instr_schema("A call-frame directive (CfiDirective), under its constructor name.",
                            cfi_ops, {"nat": nat, "int": {"type": "integer"}}, None, {})
    d["flags"] = {"type": "object", "additionalProperties": False, "properties": {
        **{k: {"type": "boolean"} for k in ("alloc", "write", "exec", "merge", "strings", "tls", "nobits")},
        "entsize": nat}}
    d["sectionName"] = {"oneOf": [
        {"enum": [".text", ".data", ".rodata", ".rodata.str1.1", ".rodata.cst8", ".rodata.cst16", ".bss", ".tdata", ".tbss"]},
        obj({"custom": {"type": "string"}, "flags": ref("flags")}, ["custom"])]}
    d["definition"] = {"oneOf": [
        obj({"atLabel": obj({"size": {"oneOf": [obj({"bytes": nat}, ["bytes"]), obj({"untilLabel": name}, ["untilLabel"])]},
                             "log2Align": nat}, ["size"])}, ["atLabel"]),
        obj({"common": obj({"size": nat, "align": nat}, ["size", "align"])}, ["common"])]}
    d["symbol"] = {"type": "object", "additionalProperties": False, "required": ["name"], "properties": {
        "name": {"type": "string"}, "binding": {"enum": ["local", "global", "weak"]},
        "visibility": {"enum": ["default", "protected", "hidden", "internal"]},
        "type": {"enum": ["function", "object", "tls_object", "notype"]},
        "definition": {"oneOf": [{"type": "null"}, ref("definition")]}}}
    return d


def item_schema(description, instr, const):
    """A section item of a target whose instructions are `instr` and constants `const`: an
    object with exactly one field naming its kind (`by_key`, so that a refused item is not
    formatted, as a `oneOf` would). An object of no kind is refused by its keys (or, empty, by
    `minProperties`)."""
    nat = ref("nat")
    ints = [(1, -2**7, 2**8 - 1), (2, -2**15, 2**16 - 1), (4, -2**31, 2**32 - 1), (8, -2**63, 2**64 - 1)]
    kinds = [
        ("instr", ref(instr)), ("label", ref("name")),
        ("bytes", {"type": "array", "items": {"type": "integer", "minimum": 0, "maximum": 255}}),
        ("word", obj({"size": nat, "value": ref(const)}, ["size", "value"])),
        ("zero", nat), ("align", nat), ("alignAssemblerFill", nat),
        ("loc", obj({"file": nat, "line": nat, "column": nat}, ["file", "line"])),
        ("cfi", ref("cfi")),
        ("comment", {"description": "A comment, printed as an assembler comment line; the checker refuses text with a control character (a line break, among others).", "type": "string"}),
        ("comm", {"description": "The .comm directive of this common symbol (a symbol defined by \"common\"), here instead of after the sections; the checker refuses a name that is not a common symbol, and a second comm item for one.", "$ref": "#/$defs/name"}),
        ("int", {"description": "An integer of 1, 2, 4 or 8 bytes; the value fits the size as a signed or unsigned integer.",
                 "oneOf": [obj({"size": {"const": n}, "value": {"type": "integer", "minimum": lo, "maximum": hi}}, ["size", "value"]) for n, lo, hi in ints]}),
        ("float32", {"type": "integer", "minimum": 0, "maximum": 2**32 - 1}),
        ("float64", {"type": "integer", "minimum": 0, "maximum": 2**64 - 1}),
        ("string", {"type": "string"}), ("cstring", {"type": "string"})]
    return {"description": description, **by_key(
        [(k, obj({k: v}, [k])) for k, v in kinds],
        {"propertyNames": {"enum": [k for k, _ in kinds]}, "minProperties": 1})}


def section_schema(item):
    return obj({"name": ref("sectionName"), "items": {"type": "array", "items": ref(item)}}, ["name"])


# x86-64 register names (`X86Asm.JsonFmt.X64`'s `regOf`, `avxRegOf`): the low registers at each
# width, `ah` … `dh` at 8 bits, and the vector registers at each width.
R = {64: ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rsp", "rbp"] + [f"r{i}" for i in range(8, 16)],
     32: ["eax", "ebx", "ecx", "edx", "esi", "edi", "esp", "ebp"] + [f"r{i}d" for i in range(8, 16)],
     16: ["ax", "bx", "cx", "dx", "si", "di", "sp", "bp"] + [f"r{i}w" for i in range(8, 16)],
     8: ["al", "bl", "cl", "dl", "sil", "dil", "spl", "bpl"] + [f"r{i}b" for i in range(8, 16)] + ["ah", "bh", "ch", "dh"]}
V = {128: [f"xmm{i}" for i in range(32)], 256: [f"ymm{i}" for i in range(32)], 512: [f"zmm{i}" for i in range(32)]}


def x86_defs():
    """Every x86-64 definition (`X86Asm.Json.X86`'s decoder): registers, operands and the
    instruction table, one entry per constructor of Kraken's `Operation` and `AvxOperation`."""
    d = {}
    d["const"] = const_schema("A constant expression (Kraken's ConstExpr).",
                              ["GOTPCREL", "PLT", "tpoff", "gottpoff", "tlsgd", "tlsld", "dtpoff"],
                              "const", [], guard({"type": "string"}))
    d["width"] = {"description": "An operation width in bits (size, srcSize, dstSize, addrSize).", "enum": [8, 16, 32, 64]}
    d["vwidth"] = {"description": "A vector width in bits (vsize).", "enum": [128, 256, 512]}
    for w, names in R.items():
        d[f"reg{w}"] = {"description": f"A {w}-bit general-purpose register (Kraken's Reg .W{w}).", "enum": names}
    for w, names in V.items():
        d[f"vreg{w}"] = {"description": f"A {w}-bit vector register (Kraken's AvxReg .W{w}).", "enum": names}
    d["cc"] = {"description": "A condition code (Kraken's CondCode).", "enum": ["o", "no", "c", "nc", "z", "nz", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g"]}
    d["addr"] = {"description": "A memory address (Kraken's AddrExpr): base (a 64-bit register, rip or null), index (null or a 64-bit register and its scale), displacement and segment, each optional.",
                 **obj({"base": {"enum": R[64] + ["rip", None]},
                        "index": by_flat({"type": "null"}, obj({"reg": ref("reg64"), "scale": {"enum": [1, 2, 4, 8]}}, ["reg", "scale"])),
                        "disp": ref("const"), "seg": {"enum": ["fs", "gs", None]}})}
    d["mem"] = {"description": "A memory operand: {\"mem\": address}.", **obj({"mem": ref("addr")}, ["mem"])}
    d["imm"] = {"description": "An immediate operand: {\"imm\": constant}.", **obj({"imm": ref("const")}, ["imm"])}
    for w in R:
        d[f"rm{w}"] = {"description": f"A {w}-bit register or a memory operand (Kraken's RegOrMem .W{w}).", **by_flat(ref(f"reg{w}"), ref("mem"))}
        d[f"rmOrNull{w}"] = {"description": f"A {w}-bit register, a memory operand or null (an optional RegOrMem .W{w}).", **by_flat({"enum": R[w] + [None]}, ref("mem"))}
        d[f"operand{w}"] = {"description": f"A {w}-bit register, a memory operand or an immediate (Kraken's Operand .W{w}).",
                            **by_flat(ref(f"reg{w}"), by_key([("imm", ref("imm"))], ref("mem")))}
    for w in V:
        d[f"vrm{w}"] = {"description": f"A {w}-bit vector register or a memory operand (Kraken's AvxRegOrMem .W{w}).", **by_flat(ref(f"vreg{w}"), ref("mem"))}
    d["count"] = {"description": "A shift count: \"cl\" or an immediate (Kraken's ShiftCountExpr).", **by_flat({"const": "cl"}, ref("imm"))}
    d["target"] = {"description": "A branch target: a 64-bit register, a memory operand or {\"rel\": constant} (Kraken's RelRegOrMem).",
                   **by_flat(ref("reg64"), by_key([("rel", obj({"rel": ref("const")}, ["rel"]))], ref("mem")))}
    T = {"reg64": ref("reg64"), "addr": ref("addr"), "const": ref("const"), "cc": ref("cc"),
         "bool": {"type": "boolean"}, "nat": ref("nat"), "name": ref("name"), "count": ref("count"),
         "target": ref("target"), "width": ref("width"),
         "natOrNull": {"type": ["integer", "null"], "minimum": 0},
         "hint": {"enum": ["t0", "t1", "t2", "nta"]},
         "vreg128": ref("vreg128"), "vrm128": ref("vrm128"), "vrm256": ref("vrm256")}
    names = {"reg": "reg", "rm": "rm", "operand": "operand", "rmn": "rmOrNull", "vreg": "vreg", "vrm": "vrm"}
    W = lambda c, w: ref(f"{names[c]}{w}")
    axes = {"size": [64, 32, 16, 8], "srcSize": [64, 32, 16, 8], "dstSize": [64, 32, 16, 8],
            "vsize": [128, 256, 512]}
    rm, reg, operand = ("rm", "size"), ("reg", "size"), ("operand", "size")
    # Regular operations (`decOperation`): the fields of each, with their widths.
    ops = []
    def op(names, *fs, opt=()):
        for n in names.split():
            ops.append((n, F(*fs, opt=opt)))
    op("mov add adc sub sbb and or xor bts btr btc", ("dst", rm), ("src", operand))
    op("movsx movzx", ("dst", rm), ("srcSize", "width"), ("src", ("rm", "srcSize")))
    op("push", ("src", operand))
    op("pop inc dec neg not", ("dst", rm))
    op("leave cbw cwd cld std ret ud2 hlt endbr64 mfence")
    op("setcc", ("cc", "cc"), ("dst", rm))
    op("cmovcc", ("cc", "cc"), ("dst", reg), ("src", rm))
    op("movs stos", ("rep", "bool"))
    op("lea", ("dst", reg), ("addr", "addr"))
    op("adcx adox tzcnt lzcnt bsf bsr popcnt", ("dst", reg), ("src", rm))
    op("cmp test bt", ("a", rm), ("b", operand))
    op("mul imul1 div idiv", ("src", rm))
    op("mulx", ("hi", reg), ("lo", reg), ("src", rm))
    op("imul", ("src1", rm), ("src2", operand), opt=[("dst", ("rmn", "size"))])
    op("shl shr sar rol ror rcl rcr", ("dst", rm), ("count", "count"))
    op("shld shrd", ("dst", rm), ("src", reg), ("count", "count"))
    op("bswap", ("dst", reg))
    op("xchg xadd cmpxchg", ("dst", rm), ("src", reg))
    op("cmpxchg16b", ("addr", "addr"))
    op("rorx", ("dst", reg), ("src", rm), ("imm", "const"))
    op("shlx shrx sarx", ("dst", reg), ("src", rm), ("count", reg))
    op("jcc", ("cc", "cc"), ("target", "name"))
    op("jrcxz", ("target", "name"))
    op("jmp call", ("target", "target"), opt=[("notrack", "bool")])
    op("nop", ("length", "nat"))
    op("nopalign", ("alignment", "nat"), opt=[("pad", "natOrNull")])
    op("prefetch", ("hint", "hint"), ("addr", "addr"))
    nreg = len(ops)
    # Vector operations (`decAvxOperation`).
    vrm, vreg = ("vrm", "vsize"), ("vreg", "vsize")
    op("movups vmovups movaps vmovaps movapd vmovdqa subps addps andps andpd andnps andnpd orps orpd "
       "xorps xorpd movdqu movdqa paddd pand pandn por pxor pshufb vmovdqu vmovdqu32 vmovdqa32",
       ("dst", vrm), ("src", vrm))
    op("movss movsd sha256rnds2 sha256msg1 sha256msg2", ("dst", "vrm128"), ("src", "vrm128"))
    op("pshufd palignr pblendw vprord vpsrld", ("dst", vrm), ("src", vrm), ("imm", "const"))
    op("movIn vmovIn", ("srcSize", "width"), ("dst", vreg), ("src", ("rm", "srcSize")))
    op("movOut vmovOut", ("dstSize", "width"), ("dst", ("rm", "dstSize")), ("src", vreg))
    op("movq vmovq", ("dst", vreg), ("src", vreg))
    op("addss addsd subss subsd mulss mulsd divss divsd sqrtss sqrtsd minss minsd maxss maxsd "
       "cvtss2sd cvtsd2ss", ("dst", "vreg128"), ("src", "vrm128"))
    op("ucomiss ucomisd comiss comisd", ("a", "vreg128"), ("b", "vrm128"))
    op("cvtsi2ss cvtsi2sd", ("srcSize", "width"), ("dst", "vreg128"), ("src", ("rm", "srcSize")))
    op("cvttss2si cvttsd2si", ("dstSize", "width"), ("dst", ("reg", "dstSize")), ("src", "vrm128"))
    op(" ".join(f"vf{n}{o}{s}" for n in ("madd", "msub", "nmadd", "nmsub") for o in ("132", "213", "231") for s in ("ss", "sd")),
       ("dst", "vreg128"), ("src2", "vreg128"), ("src3", "vrm128"))
    op("vzeroupper")
    op("vpaddd vpshufb vpermi2q vpermi2d", ("dst", vrm), ("src1", vrm), ("src2", vrm))
    op("vpternlogd", ("dst", vrm), ("src2", vrm), ("src3", vrm), ("imm", "const"))
    op("vshufps", ("dst", vrm), ("src1", vrm), ("src2", vrm), ("imm", "const"))
    op("vinserti64x4", ("dst", vrm), ("src1", vrm), ("src2", "vrm256"), ("imm", "const"))
    assert (nreg, len(ops) - nreg) == (75, 99), (nreg, len(ops) - nreg)
    # A vector operation has `vsize` (`decInstr`): mark its fields so that the two kinds of
    # operation never share a schema.
    regular = [("size", ref("width"), True), ("addrSize", ref("width"), False), ("lock", {"type": "boolean"}, False)]
    vector = [("vsize", ref("vwidth"), True), ("addrSize", ref("width"), False)]
    reg_ops = [(n, regular + fs) for n, fs in ops[:nreg]]
    avx_ops = [(n, vector + fs) for n, fs in ops[nreg:]]
    d["instr"] = instr_schema("An x86-64 instruction: Kraken's Instr, under its Operation or AvxOperation constructor name, with \"size\" (and \"addrSize\", \"lock\") for a regular one and \"vsize\" (and \"addrSize\") for a vector one; register widths follow the size fields, as the decoder checks them.",
                              reg_ops + avx_ops, T, W, axes)
    d["item"] = item_schema("A section item of an x86-64 program: an object with exactly one field naming its kind.", "instr", "const")
    d["section"] = section_schema("item")
    return d


def a64_defs():
    """Every AArch64 definition (`AArch64Asm.Json.AArch64`'s encoder and decoder): registers,
    operands and the instruction table, one entry per constructor of Kraken's AArch64
    `Operation`, with the fields and register classes the decoder checks."""
    X = [f"x{i}" for i in range(31)]
    W = [f"w{i}" for i in range(31)]
    I64 = {"type": "integer", "minimum": -2**63, "maximum": 2**63 - 1}
    ref = lambda n: {"$ref": f"#/$defs/{n}"}
    A = {}
    A['a64Width'] = {"description": "An operation width (`size`), for the constructors that take one.", "enum": [32, 64]}
    A['a64RegZr'] = {"description": "A general-purpose register of either width where register 31 is the zero register (Kraken's RegOrZrW): an extended or index register, whose name gives its width.", "enum": X + ["xzr"] + W + ["wzr"]}
    A['a64Reg64Sp'] = {"description": "A 64-bit register or sp (Kraken's RegOrSp .W64): a memory base, or a stack-pointer position at size 64.", "enum": X + ["sp"]}
    A['a64Reg32Sp'] = {"description": "A 32-bit register or wsp (Kraken's RegOrSp .W32): a stack-pointer position at size 32.", "enum": W + ["wsp"]}
    A['a64Reg64Zr'] = {"description": "A 64-bit register or xzr (Kraken's RegOrZr .W64).", "enum": X + ["xzr"]}
    A['a64Reg32Zr'] = {"description": "A 32-bit register or wzr (Kraken's RegOrZr .W32).", "enum": W + ["wzr"]}
    A['a64Cond'] = {"description": "A condition (Kraken's CondCode).", "enum": ["eq", "ne", "cs", "cc", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le", "al", "nv"]}
    A['a64Const'] = const_schema("A constant expression (Kraken's AArch64 ConstExpr).",
                                 ["got", "gottprel", "tlsdesc", "tprel"], "a64Const",
                                 ["pg_hi21", "lo12", "hi12"], ref("name"))
    for n in (32, 64):
        A[f'a64ShiftReg{n}'] = {"description": f"A shifted {n}-bit register (Kraken's ShiftRegExpr .W{n}), or a register name alone for lsl #0.", **by_flat(
            ref(f"a64Reg{n}Zr"),
            {"type": "object", "properties": {"reg": ref(f"a64Reg{n}Zr"), "shift": {"enum": ["lsl", "lsr", "asr", "ror"]}, "amount": I64},
             "required": ["reg"], "additionalProperties": False})}
    A['a64ExtOrImm'] = {"description": "An arithmetic immediate or an extended register (Kraken's ExtOrImmReg).", **by_key([
        ("imm", {"type": "object", "properties": {"imm": ref("a64Const"), "shift": {"enum": [0, 12]}}, "required": ["imm"], "additionalProperties": False})],
        {"type": "object", "properties": {"reg": ref("a64RegZr"), "extend": {"enum": ["uxtb", "sxtb", "uxth", "sxth", "uxtw", "sxtw", "uxtx", "sxtx"]},
                                          "amount": {"enum": [0, 1, 2, 3, 4]}}, "required": ["reg", "extend"], "additionalProperties": False})}
    A['a64Addr'] = {"description": "A memory address (Kraken's AddrExpr): an immediate offset, with optional pre- or post-index writeback, or a register offset.", **by_key([
        ("reg", {"type": "object", "properties": {"base": ref("a64Reg64Sp"), "reg": ref("a64RegZr"), "extend": {"enum": ["uxtw", "sxtw", "uxtx", "sxtx"]},
                                          "amount": {"enum": [0, 1, 2, 3]}}, "required": ["base", "reg"], "additionalProperties": False})],
        {"type": "object", "properties": {"base": ref("a64Reg64Sp"), "imm": ref("a64Const"), "index": {"enum": [None, "pre", "post"]}},
         "required": ["base"], "additionalProperties": False})}
    A['a64Unscaled'] = {"description": "An unscaled address (Kraken's UnscaledAddrExpr).", "type": "object",
        "properties": {"base": ref("a64Reg64Sp"), "imm": ref("a64Const")}, "required": ["base"], "additionalProperties": False}
    A['a64Base'] = {"description": "A base-register address, [Xn|SP] (Kraken's BaseAddrExpr), of the atomic forms.", "type": "object",
        "properties": {"base": ref("a64Reg64Sp")}, "required": ["base"], "additionalProperties": False}
    A['a64AddrOrLit'] = {"description": "An address, a PC-relative literal at a label, or a literal-pool value (Kraken's AddrOrLit).", **by_key([
        ("literal", {"type": "object", "properties": {"literal": ref("name")}, "required": ["literal"], "additionalProperties": False}),
        ("pool", {"type": "object", "properties": {"pool": ref("a64Const")}, "required": ["pool"], "additionalProperties": False})],
        ref("a64Addr"))}

    T = {
     'zr64': ref("a64Reg64Zr"), 'zr32': ref("a64Reg32Zr"),
     'const': ref("a64Const"), 'nat': ref("nat"), 'cond': ref("a64Cond"), 'addr': ref("a64Addr"),
     'uaddr': ref("a64Unscaled"), 'addrOrLit': ref("a64AddrOrLit"),
     'extOrImm': ref("a64ExtOrImm"), 'movShift': {"enum": [0, 16, 32, 48]}, 'key': {"enum": ["a", "b"]},
     'prfop': {"enum": [f"p{k}l{l}{p}" for k in ("ld", "li", "st") for l in (1, 2, 3) for p in ("keep", "strm")]},
     'bti': {"enum": ["c", "j", "jc"]}, 'sysreg': {"enum": ["tpidr_el0"]}, 'name': ref("name"),
     'base': ref("a64Base"),
     'barrier': {"enum": ["oshld", "oshst", "osh", "nshld", "nshst", "nsh", "ishld", "ishst", "ish", "ld", "st", "sy"]},
     'atomicOp': {"enum": ["add", "clr", "eor", "set", "swp"]},
     'order': {"enum": ["plain", "acquire", "release", "acquire_release"]},
    }
    # The classes whose width is the instruction's `size`, as the decoder's `zr`, `sp` and
    # `decShiftReg` take it, and the move-wide shifts (`MovShift`: 32 and 48 only at size 64).
    names = {"zr": "a64Reg{}Zr", "sp": "a64Reg{}Sp", "shiftReg": "a64ShiftReg{}"}
    WC = lambda c, w: {"enum": [0, 16] + ([32, 48] if w == 64 else [])} if c == "movShift" else ref(names[c].format(w))
    sized = [("size", ref("a64Width"), True)]
    # (op, [(field, type, required)]): a field of a class of `names` (or `movShift`) has the
    # width `size` gives.
    ops = []
    def op(name, sz, *fs, opt=()):
        fs = [(f, (t, "size") if t in names or t == "movShift" else t, r) for f, t, r in F(*fs, opt=opt)]
        assert sz or not any(isinstance(t, tuple) for _, t, _ in fs), name
        ops.append((name, (sized if sz else []) + fs))
    op("LDR", True, ("dst", "zr"), ("src", "addrOrLit"))
    op("STR", True, ("src", "zr"), ("dst", "addr"))
    op("LDUR", True, ("dst", "zr"), ("src", "uaddr"))
    op("STUR", True, ("src", "zr"), ("dst", "uaddr"))
    op("LDP", True, ("dst1", "zr"), ("dst2", "zr"), ("src", "addr"))
    op("STP", True, ("src1", "zr"), ("src2", "zr"), ("dst", "addr"))
    for n in ("LDRB", "LDRH"): op(n, False, ("dst", "zr32"), ("src", "addr"))
    for n in ("LDURB", "LDURH"): op(n, False, ("dst", "zr32"), ("src", "uaddr"))
    for n in ("STRB", "STRH"): op(n, False, ("src", "zr32"), ("dst", "addr"))
    for n in ("STURB", "STURH"): op(n, False, ("src", "zr32"), ("dst", "uaddr"))
    for n in ("LDRSB", "LDRSH"): op(n, True, ("dst", "zr"), ("src", "addr"))
    for n in ("LDURSB", "LDURSH"): op(n, True, ("dst", "zr"), ("src", "uaddr"))
    op("LDRSW", False, ("dst", "zr64"), ("src", "addrOrLit"))
    op("LDURSW", False, ("dst", "zr64"), ("src", "uaddr"))
    op("LDPSW", False, ("dst1", "zr64"), ("dst2", "zr64"), ("src", "addr"))
    for n in ("ADD", "SUB"):
        op(n + "_e", True, ("dst", "sp"), ("src1", "sp"), ("src2", "extOrImm"))
        op(n + "_s", True, ("dst", "zr"), ("src1", "zr"), ("src2", "shiftReg"))
        op(n + "S_e", True, ("dst", "zr"), ("src1", "sp"), ("src2", "extOrImm"))
        op(n + "S_s", True, ("dst", "zr"), ("src1", "zr"), ("src2", "shiftReg"))
    for n in ("ADC", "ADCS", "SBC", "SBCS", "SDIV", "UDIV", "LSLV", "LSRV", "ASRV", "RORV"):
        op(n, True, ("dst", "zr"), ("src1", "zr"), ("src2", "zr"))
    for n in ("MADD", "MSUB"): op(n, True, ("dst", "zr"), ("src1", "zr"), ("src2", "zr"), ("src3", "zr"))
    for n in ("SMULH", "UMULH"): op(n, False, ("dst", "zr64"), ("src1", "zr64"), ("src2", "zr64"))
    for n in ("SMADDL", "UMADDL", "SMSUBL", "UMSUBL"):
        op(n, False, ("dst", "zr64"), ("src1", "zr32"), ("src2", "zr32"), ("src3", "zr64"))
    for n in ("AND_i", "ORR_i", "EOR_i"): op(n, True, ("dst", "sp"), ("src1", "zr"), ("imm", "const"))
    op("ANDS_i", True, ("dst", "zr"), ("src1", "zr"), ("imm", "const"))
    for n in ("AND_s", "ANDS_s", "ORR_s", "ORN_s", "EOR_s", "EON_s", "BIC_s", "BICS_s"):
        op(n, True, ("dst", "zr"), ("src1", "zr"), ("src2", "shiftReg"))
    for n in ("BFM", "SBFM", "UBFM"): op(n, True, ("dst", "zr"), ("src", "zr"), ("immr", "nat"), ("imms", "nat"))
    for n in ("CLZ", "CLS", "RBIT", "REV", "REV16"): op(n, True, ("dst", "zr"), ("src", "zr"))
    op("REV32", False, ("dst", "zr64"), ("src", "zr64"))
    op("EXTR", True, ("dst", "zr"), ("src1", "zr"), ("src2", "zr"), ("lsb", "nat"))
    for n in ("MOVZ", "MOVK", "MOVN"): op(n, True, ("dst", "zr"), ("imm", "const"), opt=[("shift", "movShift")])
    for n in ("CSEL", "CSINC", "CSINV", "CSNEG"): op(n, True, ("dst", "zr"), ("src1", "zr"), ("src2", "zr"), ("cond", "cond"))
    for n in ("CCMP", "CCMN"):
        op(n + "_reg", True, ("src1", "zr"), ("src2", "zr"), ("nzcv", "nat"), ("cond", "cond"))
        op(n + "_imm", True, ("src1", "zr"), ("imm", "nat"), ("nzcv", "nat"), ("cond", "cond"))
    for n in ("ADR", "ADRP"): op(n, False, ("dst", "zr64"), ("target", "const"))
    op("B", False, ("target", "const"))
    op("B_cond", False, ("cond", "cond"), ("target", "const"))
    op("BL", False, ("target", "const"))
    op("BLR", False, ("target", "zr64"))
    op("BLR_tlsdesc", False, ("sym", "name"), ("target", "zr64"))
    op("BR", False, ("target", "zr64"))
    op("RET", False, ("target", "zr64"))
    op("RETA", False, ("key", "key"))
    for n in ("CBZ", "CBNZ"): op(n, True, ("reg", "zr"), ("target", "const"))
    for n in ("TBZ", "TBNZ"): op(n, True, ("reg", "zr"), ("bit", "nat"), ("target", "const"))
    op("NOP", True)
    op("PRFM", False, ("prfop", "prfop"), ("addr", "addr"))
    op("BTI", False, ("targets", "bti"))
    op("PACISP", False, ("key", "key"))
    op("AUTISP", False, ("key", "key"))
    op("MRS", False, ("dst", "zr64"), ("sysreg", "sysreg"))
    op("BRK", False, ("imm", "nat"))
    op("UDF", False, ("imm", "nat"))
    op("DMB", False, ("opt", "barrier"))
    op("CLREX", False)
    for n in ("LDAR", "LDAPR", "LDXR", "LDAXR"):
        op(n, True, ("dst", "zr"), ("src", "base"))
        for x in ("B", "H"): op(n + x, False, ("dst", "zr32"), ("src", "base"))
    op("STLR", True, ("src", "zr"), ("dst", "base"))
    for n in ("STLRB", "STLRH"): op(n, False, ("src", "zr32"), ("dst", "base"))
    for n in ("LDXP", "LDAXP"): op(n, True, ("dst1", "zr"), ("dst2", "zr"), ("src", "base"))
    for n in ("STXR", "STLXR"):
        op(n, True, ("status", "zr32"), ("src", "zr"), ("dst", "base"))
        for x in ("B", "H"): op(n + x, False, ("status", "zr32"), ("src", "zr32"), ("dst", "base"))
    for n in ("STXP", "STLXP"): op(n, True, ("status", "zr32"), ("src1", "zr"), ("src2", "zr"), ("dst", "base"))
    op("ATOMIC", True, ("operation", "atomicOp"), ("order", "order"), ("src", "zr"), ("dst", "zr"), ("addr", "base"))
    for n in ("ATOMICB", "ATOMICH"):
        op(n, False, ("operation", "atomicOp"), ("order", "order"), ("src", "zr32"), ("dst", "zr32"), ("addr", "base"))
    op("CAS", True, ("order", "order"), ("cmp", "zr"), ("new", "zr"), ("addr", "base"))
    for n in ("CASB", "CASH"): op(n, False, ("order", "order"), ("cmp", "zr32"), ("new", "zr32"), ("addr", "base"))
    op("CASP", True, ("order", "order"), ("cmp1", "zr"), ("cmp2", "zr"), ("new1", "zr"), ("new2", "zr"), ("addr", "base"))
    A['a64Instr'] = instr_schema("An AArch64 instruction: Kraken's AArch64 Instr, under its Operation constructor name, with \"size\" for the constructors that take the width.",
                                 ops, T, WC, {"size": [32, 64]})
    A['a64Item'] = item_schema("A section item of an AArch64 program: an object with exactly one field naming its kind.", "a64Instr", "a64Const")
    A['a64Section'] = section_schema("a64Item")
    return A


def generate():
    """The whole schema: the definitions both targets share, x86-64's and AArch64's, with every
    `oneOf` replaced (`no_oneof`) and every keyword that could format a container behind a guard
    (`guard_all`), but in the constants, which `const_schema` builds so; and the root."""
    d = {**shared_defs(), **x86_defs(), **a64_defs()}
    d = {k: no_oneof(v, d) for k, v in d.items()}
    d = {k: v if k in ("const", "a64Const") else guard_all(v) for k, v in d.items()}
    t = json.dumps(d)
    assert "oneOf" not in t and "anyOf" not in t
    assert set(re.findall(r'"#/\$defs/(\w+)"', t)) <= set(d)
    s = {"$schema": "https://json-schema.org/draft/2020-12/schema",
         "$id": "https://github.com/kim-em/lean-verified-asm/schema/program.schema.json",
         "title": "lean-verified-asm program, format lean-verified-asm version 1, targets x86_64 and aarch64",
         "description": ("An assembly program for lean-verified-asm (see docs/ASM.md, \"JSON\"): \"target\" selects the instruction schema, "
             "x86-64's (instr; docs/ASM-x86_64.md) for \"x86_64\" and AArch64's (a64Instr; docs/ASM-aarch64.md) for \"aarch64\". "
             "The schema checks the shape, register widths included; symbol resolution and operand legality are checked by the Lean decoder and checker."),
         "additionalProperties": False, "required": ["format", "version", "target"]}
    # The header, shared by both targets, refuses a container where a scalar goes (`guard`); the
    # symbols and sections are each target's.
    s["properties"] = {k: guard_all(v) for k, v in {
        "format": {"const": "lean-verified-asm"}, "version": {"const": 1},
        "target": {"enum": ["x86_64", "aarch64"]},
        "files": {"type": "array", "items": {"type": "string"}},
        "symbols": {"type": "array", "items": ref("symbol")}, "sections": {"type": "array"}}.items()}
    # The root's `type` is guarded too (an array is refused by one `const`), with the target's
    # dispatch in the guard's `then`.
    s["if"] = NO_ARRAY
    s["then"] = {
        "type": "object",
        "if": {"properties": {"target": {"const": "aarch64"}}, "required": ["target"]},
        "then": {"properties": {"sections": {"items": ref("a64Section")}}},
        "else": {"properties": {"sections": {"items": ref("section")}}}}
    s["else"] = refuse("no array")
    s["$defs"] = d
    return s


def render(s):
    return json.dumps(s, indent=2, ensure_ascii=False) + "\n"


def main():
    args = sys.argv[1:]
    if args not in ([], ["--check"]):
        print("usage: scripts/gen-schema.py [--check]", file=sys.stderr)
        return 2
    try:
        with open(SCHEMA, encoding="utf-8") as f:
            text = f.read()
    except FileNotFoundError:
        # A missing schema is out of date: `--check` says so, and a rewrite creates it.
        text = None
    new = render(generate())
    if args == ["--check"]:
        if new != text:
            print("gen-schema: schema/program.schema.json is missing or differs from the generated "
                  "schema; run scripts/gen-schema.py", file=sys.stderr)
            return 1
        print("gen-schema: up to date")
        return 0
    if new != text:
        with open(SCHEMA, "w", encoding="utf-8") as f:
            f.write(new)
        print("gen-schema: schema/program.schema.json rewritten")
    else:
        print("gen-schema: up to date")
    return 0


if __name__ == "__main__":
    sys.exit(main())
