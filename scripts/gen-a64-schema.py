#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""Generate the AArch64 branch of the JSON Schema (docs/ASM-aarch64.md, "JSON on AArch64").

    scripts/gen-a64-schema.py            rewrite schema/program.schema.json
    scripts/gen-a64-schema.py --check    exit 1 if the committed schema differs from it

The schema has one branch per target (decision D7 (a) of milestone 15): `"target": "aarch64"`
selects `a64Section`, `a64Item`, `a64Instr` and `a64Const`, and `"x86_64"` the hand-maintained
x86-64 definitions. This script builds every `a64…` definition from the table of operations
below (one per constructor of Kraken's AArch64 `Operation`, with the fields and register classes
of `AArch64Asm.Json.AArch64`'s encoder), copies `a64Item` and `a64Section` from x86-64's `item`
and `section` with the instruction and constant references replaced, and the other shared
definitions they use (and `symbol`) as `a64…`, and sets the top-level `properties` and
`if`/`then`/`else` (the root's `type` guarded, the target's dispatch in its `then`). Every `oneOf` of the AArch64 branch becomes conditions that apply one
alternative (`by_flat`, `by_key`, `no_oneof`), and every keyword that could format an array or
object comes after a guard that refuses one without formatting it (`guard`). It also writes
x86-64's `const`, from the same `const_schema` as `a64Const`. Everything else in the file is
left as it is.

The cost contract (docs/ASM-aarch64.md, "JSON on AArch64"), for any document: the verdict is
the decoder's, wherever `jsonschema` returns one (it raises `RecursionError` past the recursion
limit on any schema, and the exception below may raise it on an operand nested past what
`repr` reaches); first-error validation (`is_valid`, the first error of `iter_errors`)
applies a constant number of keywords per level, at most a small multiple of a minimal
recursive schema's (a count, not a time), and formats no non-empty array or object, except once
an array constant with a known operator and too few operands (`const_schema`'s `minItems`: JSON
Schema has no other way to see a missing item that does not fail a condition at every level of
a valid expression); and nothing about the size or rendering of the full error tree of a
refused input (`jsonschema` renders the instance into most messages by design).
The file is written as `json.dumps(indent=2, ensure_ascii=False)` plus a newline, the format it
has. `--check` (run by tests/json/run.py, in every mode) regenerates in memory and compares the
text, so it also fails when x86-64's `item` or `section` changed and the AArch64 copies were not
regenerated. Exit status: 0 if up to date (or written), 1 if `--check` finds a difference, 2 on
a usage error.
"""
import copy, json, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCHEMA = os.path.join(ROOT, "schema", "program.schema.json")

# Python's `jsonschema` formats the instance (`repr`) into the message of nearly every failing
# keyword: `enum`, `type`, `minItems`, `maxItems`, `items`, a `false` schema, `oneOf`, `anyOf`,
# `not`. Only `const` (whose message shows the constant), `required`, `dependentRequired`,
# `additionalProperties` and `propertyNames` (which show keys) do not. A field that takes a
# scalar but is given a deeply nested array or object would be formatted whole, in time and
# stack proportional to its size (on CPython 3.11, a `RecursionError` past the recursion limit),
# once per failing keyword. So no keyword that can fail on an array or object is applied to one
# in the AArch64 branch: the helpers below refuse a container before it, with an error that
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


def a64name(n):
    """The AArch64 branch's copy of the shared definition `n`: `a64` and `n` capitalised."""
    return "a64" + n[0].upper() + n[1:]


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
    which `jsonschema` 4.0 applies to an integer, and fails on)."""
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


def fields_schema(sized, fs, mov, T, WT):
    """The schema of an operation's object, but for `op` (which `a64Instr` checks): its fields
    `fs`, with `size` if `sized`. A field whose class is in `WT` has the width `size` gives, as
    the decoder checks it: `if` `size` is 32 the 32-bit class, `else` the 64-bit one (a missing
    or invalid `size` fails `required` or `a64Width` already). The move-wide shifts 32 and 48 are
    only at size 64 (`MovShift`, `mov`)."""
    props = {"op": True}
    req = ["op"]
    if sized:
        props["size"] = {"$ref": "#/$defs/a64Width"}
        req.append("size")
    w32, w64 = {}, {}
    for f, t, r in fs:
        if t in WT:
            props[f] = True
            w32[f], w64[f] = WT[t]
        else:
            props[f] = T[t]
        if r:
            req.append(f)
    if mov:
        w32["shift"] = {"enum": [0, 16]}
    s = {"properties": props, "required": req, "additionalProperties": False}
    if w32:
        s["if"] = {"properties": {"size": {"const": 32}}, "required": ["size"]}
        s["then"] = {"properties": w32}
        s["else"] = {"properties": w64}
    return s


def dispatch(leaves):
    """A binary search for an instruction's schema by its `op`: `leaves` is a list of (op names,
    schema), and each node asks `if` `op` is one of the first half's names, `then` searches
    those, `else` the rest. An instruction is checked against `log2 len(leaves)` guards, not
    every operation's (a flat `allOf` of one `if` per operation took 1.5 ms per instruction with
    Python's `jsonschema`). An `op` that is not an operation fails `a64Instr`'s `enum`; it
    reaches the last leaf, which is guarded too, so no other error is reported for it."""
    def guard(names):
        return {"properties": {"op": {"enum": names}}, "required": ["op"]}

    def node(ls, last):
        if len(ls) == 1:
            names, sch = ls[0]
            return {"if": guard(names), "then": sch} if last else sch
        mid = len(ls) // 2
        return {"if": guard([n for names, _ in ls[:mid] for n in names]),
                "then": node(ls[:mid], False), "else": node(ls[mid:], last)}
    return node(leaves, True)


def generate(s):
    """`s` (the parsed schema) with its AArch64 branch and x86-64's `const` rebuilt, in place."""
    d = s['$defs']
    d['const'] = const_schema("A constant expression (Kraken's ConstExpr).",
                              ["GOTPCREL", "PLT", "tpoff", "gottpoff", "tlsgd", "tlsld", "dtpoff"],
                              "const", [],
                              guard({k: x for k, x in d['name'].items() if k != 'description'}))
    for k in [k for k in d if k.startswith('a64')]:
        del d[k]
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
    # `decShiftReg` take it: at size 32 and at size 64.
    WT = {'zr': (ref("a64Reg32Zr"), ref("a64Reg64Zr")), 'sp': (ref("a64Reg32Sp"), ref("a64Reg64Sp")),
          'shiftReg': (ref("a64ShiftReg32"), ref("a64ShiftReg64"))}
    # (op, sized, [(field, type, required)])
    def F(*fs): return [(f, t, True) for f, t in fs]
    ops = []
    def op(name, sized, *fs, opt=()):
        ops.append((name, sized, F(*fs) + [(f, t, False) for f, t in opt]))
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
    assert len({o[0] for o in ops}) == len(ops)
    # The operations with the same fields (names, classes, whether required) and `size` share
    # one schema (`fields_schema`), in the order of their first operation.
    groups = {}
    for name, sized, fs in ops:
        assert not any(t in WT for _, t, _ in fs) or sized, name
        groups.setdefault((sized, tuple(fs), name in ("MOVZ", "MOVK", "MOVN")), []).append(name)
    leaves = [(names, fields_schema(sized, fs, mov, T, WT)) for (sized, fs, mov), names in groups.items()]
    A['a64Instr'] = {"description": "An AArch64 instruction: Kraken's AArch64 Instr, under its Operation constructor name, with \"size\" for the constructors that take the width.",
                     "type": "object", "required": ["op"], "properties": {"op": {"enum": [o[0] for o in ops]}},
                     **dispatch(leaves)}
    item = copy.deepcopy(d['item'])
    t = json.dumps(item).replace('"#/$defs/instr"', '"#/$defs/a64Instr"').replace('"#/$defs/const"', '"#/$defs/a64Const"')
    item = json.loads(t)
    # One alternative per kind, each an object of exactly its key: `by_key`, so that a refused
    # item is not formatted (as `item`'s `oneOf` does). An object of no kind is refused by its
    # keys (or, empty, by `minProperties`).
    kinds = [(b["required"][0], no_oneof(b, d)) for b in item.pop("oneOf")]
    assert all(b["required"] == [k] and list(b["properties"]) == [k]
               and b["additionalProperties"] is False for k, b in kinds)
    item.update(by_key(kinds, {"propertyNames": {"enum": [k for k, _ in kinds]},
                               "minProperties": 1}))
    item["description"] = "A section item of an AArch64 program: as an x86-64 one (item), with AArch64 instructions and constants."
    A['a64Item'] = item
    sec = json.loads(json.dumps(d['section']).replace('"#/$defs/item"', '"#/$defs/a64Item"'))
    A['a64Section'] = sec
    A['a64Symbol'] = copy.deepcopy(d['symbol'])
    # The other definitions the AArch64 branch uses (names, natural numbers, CFI directives,
    # section names and flags, symbols), copied as `a64…`, so that `guard_all` and `no_oneof`
    # change no x86-64 one.
    shared, todo = [], [k for k in A]
    while todo:
        for r in re.findall(r'"#/\$defs/(\w+)"', json.dumps(A[todo.pop()])):
            if not r.startswith("a64") and r not in shared:
                shared.append(r)
                A[a64name(r)] = copy.deepcopy(d[r])
                todo.append(a64name(r))
    renamed = lambda m: f'"#/$defs/{a64name(m[1]) if m[1] in shared else m[1]}"'
    A = json.loads(re.sub(r'"#/\$defs/(\w+)"', renamed, json.dumps(A)))
    A = {k: no_oneof(v, A) for k, v in A.items()}
    # Every keyword that could format a container comes after `guard`'s, but in `a64Const`,
    # which `const_schema` builds so.
    for k in A:
        if k != 'a64Const':
            A[k] = guard_all(A[k])
    assert "oneOf" not in json.dumps(A) and "anyOf" not in json.dumps(A)
    d.update(A)
    # Top level: the target selects the sections' items.
    s["title"] = "lean-verified-asm program, format lean-verified-asm version 1, targets x86_64 and aarch64"
    s["description"] = ("An assembly program for lean-verified-asm (see docs/ASM.md, \"JSON\"): \"target\" selects the instruction schema, "
        "x86-64's (instr; docs/ASM-x86_64.md) for \"x86_64\" and AArch64's (a64Instr; docs/ASM-aarch64.md) for \"aarch64\". "
        "The schema checks the shape (on AArch64, register widths too); symbol resolution, x86-64 register widths and operand legality are checked by the Lean decoder and checker.")
    # The header, shared by both targets, refuses a container where a scalar goes as the AArch64
    # branch does (`guard`); the symbols and sections are each target's.
    s["properties"] = {k: guard_all(v) for k, v in {
        "format": {"const": "lean-verified-asm"}, "version": {"const": 1},
        "target": {"enum": ["x86_64", "aarch64"]},
        "files": {"type": "array", "items": {"type": "string"}},
        "symbols": {"type": "array"}, "sections": {"type": "array"}}.items()}
    # The root's `type` is guarded too (an array is refused by one `const`), with the target's
    # dispatch in the guard's `then`.
    s.pop("type", None)
    s["if"] = NO_ARRAY
    s["then"] = {
        "type": "object",
        "if": {"properties": {"target": {"const": "aarch64"}}, "required": ["target"]},
        "then": {"properties": {"symbols": {"items": ref("a64Symbol")},
                                "sections": {"items": ref("a64Section")}}},
        "else": {"properties": {"symbols": {"items": ref("symbol")},
                                "sections": {"items": ref("section")}}}}
    s["else"] = refuse("no array")
    # Key order: put if/then/else after properties, before $defs.
    defs = s.pop("$defs")
    s["$defs"] = defs
    return s


def render(s):
    return json.dumps(s, indent=2, ensure_ascii=False) + "\n"


def main():
    args = sys.argv[1:]
    if args not in ([], ["--check"]):
        print("usage: scripts/gen-a64-schema.py [--check]", file=sys.stderr)
        return 2
    with open(SCHEMA, encoding="utf-8") as f:
        text = f.read()
    new = render(generate(json.loads(text)))
    if args == ["--check"]:
        if new != text:
            print("gen-a64-schema: schema/program.schema.json differs from the generated AArch64 "
                  "branch; run scripts/gen-a64-schema.py", file=sys.stderr)
            return 1
        print("gen-a64-schema: up to date")
        return 0
    if new != text:
        with open(SCHEMA, "w", encoding="utf-8") as f:
            f.write(new)
        print("gen-a64-schema: schema/program.schema.json rewritten")
    else:
        print("gen-a64-schema: up to date")
    return 0


if __name__ == "__main__":
    sys.exit(main())
