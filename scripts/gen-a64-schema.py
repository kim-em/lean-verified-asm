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
and `section` with the instruction and constant references replaced, and sets the top-level
`target`, `sections` and `if`/`then`/`else`. It also writes x86-64's `const`, from the same
`const_schema` as `a64Const` (so both stay linear-time). Everything else in the file is left as
it is.
The file is written as `json.dumps(indent=2, ensure_ascii=False)` plus a newline, the format it
has. `--check` (run by tests/json/run.py, in every mode) regenerates in memory and compares the
text, so it also fails when x86-64's `item` or `section` changed and the AArch64 copies were not
regenerated. Exit status: 0 if up to date (or written), 1 if `--check` finds a difference, 2 on
a usage error.
"""
import copy, json, os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCHEMA = os.path.join(ROOT, "schema", "program.schema.json")


def const_schema(description, forms, extra, self_ref, unary):
    """A constant-expression schema (`ConstExpr`), with the binary operators `add` and `sub`, the
    unary operators `unary` and the object forms `forms`; `self_ref` names it.

    Each form is `(key, required, optional)`: an object with the property `key` (a name), the
    properties `required` and possibly `optional`, typed by `extra`; the first is `{"label": l}`.

    Validation time is linear in the nesting depth. There is no `oneOf` over the forms: each
    form is described by keywords that apply to one JSON type only and ignore the others
    (`minimum` for integers, `pattern` for strings, `properties` and `required` for objects,
    `prefixItems` and `minItems` for arrays), the object form is chosen by an `if`/`else` chain
    on its key, and the operands' schema by `if`/`then` on the operator. So validating an
    operator's array creates no failed alternative (Python's `jsonschema` formats the whole
    failing instance into each error message, which made a `oneOf` quadratic in the depth, and
    trying several recursive alternatives exponential), and each operand is validated once."""
    ref = lambda n: {"$ref": f"#/$defs/{n}"}
    ops = ["add", "sub"] + unary
    allof = [{"if": {"prefixItems": [{"enum": ["add", "sub"]}]},
              "then": {"prefixItems": [True, ref(self_ref), ref(self_ref)], "minItems": 3}}]
    if unary:
        allof.append({"if": {"prefixItems": [{"enum": unary}]},
                      "then": {"prefixItems": [True, ref(self_ref)], "maxItems": 2}})
    props = {k: ref("name") for k, _, _ in forms}
    for k, req, opt in forms:
        props.update({p: extra[p] for p in req + opt})
    # The object form: `if` its key, `then` its other properties, `else` the next form. A form
    # with no other properties is the key alone; the last needs no `if`, and no `propertyNames`
    # when it takes every property the earlier keys' absence leaves.
    def form(i):
        k, req, opt = forms[i]
        last = i == len(forms) - 1
        then = {}
        if last or req:
            then["required"] = ([k] if last else []) + req
        rest = set(props) - {f[0] for f in forms[:i + 1]} - set(req + opt)
        if not req and not opt:
            then["maxProperties"] = 1
        elif rest:
            then["propertyNames"] = {"enum": [k] + req + opt}
        if last:
            return then
        return {"if": {"required": [k]}, "then": then, "else": form(i + 1)}
    def show(k, req, opt):
        fs = [f'\"{k}\": l'] + [f'\"{p}\": {p[0]}' for p in req]
        fs += [f'optionally \"{p}\": {p[0]}' for p in opt]
        return "{" + ", ".join(fs) + "}"
    shown = [show(*f) for f in forms]
    return {
        "description": description + " An integer, " + ", ".join(shown) + ", "
            "\"before_current_instruction\" or \"after_current_instruction\", or [operator, operands...].",
        "type": ["integer", "string", "object", "array"],
        "minimum": -2**63, "maximum": 2**63 - 1,
        # `(?![\\s\\S])`, not `$`: Python's `re` (jsonschema) lets `$` match before a final newline.
        "pattern": "^(before_current_instruction|after_current_instruction)(?![\\s\\S])",
        "properties": props,
        "additionalProperties": False,
        **form(0),
        "prefixItems": [{"enum": ops}], "minItems": 2, "maxItems": 3,
        "allOf": allof}


def generate(s):
    """`s` (the parsed schema) with its AArch64 branch and x86-64's `const` rebuilt, in place."""
    d = s['$defs']
    d['const'] = const_schema(
        "A constant expression (Kraken's ConstExpr).",
        [("label", [], []), ("sym", ["modifier"], [])],
        {"modifier": {"enum": ["GOTPCREL", "PLT", "tpoff", "gottpoff", "tlsgd", "tlsld", "dtpoff"]}},
        "const", [])
    for k in [k for k in d if k.startswith('a64')]:
        del d[k]
    X = [f"x{i}" for i in range(31)]
    W = [f"w{i}" for i in range(31)]
    I64 = {"type": "integer", "minimum": -2**63, "maximum": 2**63 - 1}
    ref = lambda n: {"$ref": f"#/$defs/{n}"}
    A = {}
    A['a64Width'] = {"description": "An operation width (`size`), for the constructors that take one.", "enum": [32, 64]}
    A['a64RegSp'] = {"description": "A general-purpose register where register 31 is the stack pointer (Kraken's RegOrSp): x0-x30 or sp at size 64, w0-w30 or wsp at size 32 (the decoder checks the width).", "enum": X + ["sp"] + W + ["wsp"]}
    A['a64RegZr'] = {"description": "A general-purpose register where register 31 is the zero register (Kraken's RegOrZr): x0-x30 or xzr at size 64, w0-w30 or wzr at size 32 (the decoder checks the width; in an extended or index register, the name gives it).", "enum": X + ["xzr"] + W + ["wzr"]}
    A['a64Reg64Sp'] = {"description": "A 64-bit register or sp (a memory base).", "enum": X + ["sp"]}
    A['a64Reg64Zr'] = {"description": "A 64-bit register or xzr.", "enum": X + ["xzr"]}
    A['a64Reg32Zr'] = {"description": "A 32-bit register or wzr.", "enum": W + ["wzr"]}
    A['a64Cond'] = {"description": "A condition (Kraken's CondCode).", "enum": ["eq", "ne", "cs", "cc", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le", "al", "nv"]}
    entry = {"enum": ["got", "gottprel", "tlsdesc"]}
    A['a64Const'] = const_schema(
        "A constant expression (Kraken's AArch64 ConstExpr), with the relocation operators "
        "got_entry (:got:, :gottprel:, :tlsdesc:), got_entry_lo12 (:got_lo12:, ...), tprel_hi12 "
        "and tprel_lo12_nc (:tprel_hi12:, :tprel_lo12_nc:; addend 0 if absent).",
        [("label", [], []), ("got_entry", ["entry"], []), ("got_entry_lo12", ["entry"], []),
         ("tprel_hi12", [], ["addend"]), ("tprel_lo12_nc", [], ["addend"])],
        {"entry": entry, "addend": I64}, "a64Const", ["pg_hi21", "lo12"])
    A['a64ShiftReg'] = {"description": "A shifted register (Kraken's ShiftRegExpr), or a register name alone for lsl #0.", "oneOf": [
        ref("a64RegZr"),
        {"type": "object", "properties": {"reg": ref("a64RegZr"), "shift": {"enum": ["lsl", "lsr", "asr", "ror"]}, "amount": I64},
         "required": ["reg"], "additionalProperties": False}]}
    A['a64ExtOrImm'] = {"description": "An arithmetic immediate or an extended register (Kraken's ExtOrImmReg).", "oneOf": [
        {"type": "object", "properties": {"imm": ref("a64Const"), "shift": {"enum": [0, 12]}}, "required": ["imm"], "additionalProperties": False},
        {"type": "object", "properties": {"reg": ref("a64RegZr"), "extend": {"enum": ["uxtb", "sxtb", "uxth", "sxth", "uxtw", "sxtw", "uxtx", "sxtx"]},
                                          "amount": {"enum": [0, 1, 2, 3, 4]}}, "required": ["reg", "extend"], "additionalProperties": False}]}
    A['a64Addr'] = {"description": "A memory address (Kraken's AddrExpr): an immediate offset, with optional pre- or post-index writeback, or a register offset.", "oneOf": [
        {"type": "object", "properties": {"base": ref("a64Reg64Sp"), "imm": ref("a64Const"), "index": {"enum": [None, "pre", "post"]}},
         "required": ["base"], "additionalProperties": False},
        {"type": "object", "properties": {"base": ref("a64Reg64Sp"), "reg": ref("a64RegZr"), "extend": {"enum": ["uxtw", "sxtw", "uxtx", "sxtx"]},
                                          "amount": {"enum": [0, 1, 2, 3]}}, "required": ["base", "reg"], "additionalProperties": False}]}
    A['a64Unscaled'] = {"description": "An unscaled address (Kraken's UnscaledAddrExpr).", "type": "object",
        "properties": {"base": ref("a64Reg64Sp"), "imm": ref("a64Const")}, "required": ["base"], "additionalProperties": False}
    A['a64Base'] = {"description": "A base-register address, [Xn|SP] (Kraken's BaseAddrExpr), of the atomic forms.", "type": "object",
        "properties": {"base": ref("a64Reg64Sp")}, "required": ["base"], "additionalProperties": False}
    A['a64AddrOrLit'] = {"description": "An address, a PC-relative literal at a label, a literal-pool value, or a GOT entry (ldr :got:s and the like; Kraken's AddrOrLit).", "oneOf": [
        ref("a64Addr"),
        {"type": "object", "properties": {"literal": ref("name")}, "required": ["literal"], "additionalProperties": False},
        {"type": "object", "properties": {"pool": ref("a64Const")}, "required": ["pool"], "additionalProperties": False},
        {"type": "object", "properties": {"got_entry": ref("name"), "entry": entry}, "required": ["got_entry", "entry"],
         "additionalProperties": False}]}

    T = {
     'zr': ref("a64RegZr"), 'sp': ref("a64RegSp"), 'zr64': ref("a64Reg64Zr"), 'zr32': ref("a64Reg32Zr"),
     'const': ref("a64Const"), 'nat': ref("nat"), 'cond': ref("a64Cond"), 'addr': ref("a64Addr"),
     'uaddr': ref("a64Unscaled"), 'addrOrLit': ref("a64AddrOrLit"), 'shiftReg': ref("a64ShiftReg"),
     'extOrImm': ref("a64ExtOrImm"), 'movShift': {"enum": [0, 16, 32, 48]}, 'key': {"enum": ["a", "b"]},
     'prfop': {"enum": [f"p{k}l{l}{p}" for k in ("ld", "li", "st") for l in (1, 2, 3) for p in ("keep", "strm")]},
     'bti': {"enum": [None, "c", "j", "jc"]}, 'imm16': {"type": "integer", "minimum": 0, "maximum": 2**16 - 1}, 'sysreg': {"enum": ["tpidr_el0"]}, 'name': ref("name"),
     'base': ref("a64Base"),
     'barrier': {"enum": ["oshld", "oshst", "osh", "nshld", "nshst", "nsh", "ishld", "ishst", "ish", "ld", "st", "sy"]},
     'atomicOp': {"enum": ["add", "clr", "eor", "set", "swp"]},
     'order': {"enum": ["plain", "acquire", "release", "acquire_release"]},
    }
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
    op("BR", False, ("target", "zr64"))
    op("RET", False, ("target", "zr64"))
    op("RETA", False, ("key", "key"))
    for n in ("CBZ", "CBNZ"): op(n, True, ("reg", "zr"), ("target", "const"))
    for n in ("TBZ", "TBNZ"): op(n, True, ("reg", "zr"), ("bit", "nat"), ("target", "const"))
    op("NOP", True)
    op("PRFM", False, ("prfop", "prfop"), ("addr", "addr"))
    op("BTI", False, opt=[("targets", "bti")])
    op("PACISP", False, ("key", "key"))
    op("AUTISP", False, ("key", "key"))
    op("MRS", False, ("dst", "zr64"), ("sysreg", "sysreg"))
    op("BRK", False, ("imm", "imm16"))
    op("UDF", False, ("imm", "imm16"))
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
    allof = []
    for name, sized, fs in ops:
        props = {"op": {"const": name}}
        req = ["op"]
        if sized:
            props["size"] = ref("a64Width"); req.append("size")
        for f, t, r in fs:
            props[f] = T[t]
            if r: req.append(f)
        then = {"properties": props, "required": req, "additionalProperties": False}
        if name in ("MOVZ", "MOVK", "MOVN"):
            # Shifts 32 and 48 only at size 64 (`MovShift`).
            then["if"] = {"properties": {"size": {"const": 32}}, "required": ["size"]}
            then["then"] = {"properties": {"shift": {"enum": [0, 16]}}}
        allof.append({"if": {"properties": {"op": {"const": name}}, "required": ["op"]},
                      "then": then})
    A['a64Instr'] = {"description": "An AArch64 instruction: Kraken's AArch64 Instr, under its Operation constructor name, with \"size\" for the constructors that take the width.",
                     "type": "object", "required": ["op"], "properties": {"op": {"enum": [o[0] for o in ops]}}, "allOf": allof}
    item = copy.deepcopy(d['item'])
    t = json.dumps(item).replace('"#/$defs/instr"', '"#/$defs/a64Instr"').replace('"#/$defs/const"', '"#/$defs/a64Const"')
    item = json.loads(t)
    item["oneOf"].append({"type": "object", "properties": {"tlsdesccall": {
        "description": "A TLS-descriptor call marker (.tlsdesccall), immediately before the blr of a descriptor sequence: it takes no space, and the assembler writes R_AARCH64_TLSDESC_CALL against the symbol at the next instruction.",
        "$ref": "#/$defs/name"}}, "required": ["tlsdesccall"], "additionalProperties": False})
    item["description"] = "A section item of an AArch64 program: as an x86-64 one (item), with AArch64 instructions and constants, and TLS-descriptor call markers."
    A['a64Item'] = item
    sec = json.loads(json.dumps(d['section']).replace('"#/$defs/item"', '"#/$defs/a64Item"'))
    A['a64Section'] = sec
    d.update(A)
    # Top level: the target selects the sections' items.
    s["title"] = "lean-verified-asm program, format lean-verified-asm version 1, targets x86_64 and aarch64"
    s["description"] = ("An assembly program for lean-verified-asm (see docs/ASM.md, \"JSON\"): \"target\" selects the instruction schema, "
        "x86-64's (instr; docs/ASM-x86_64.md) for \"x86_64\" and AArch64's (a64Instr; docs/ASM-aarch64.md) for \"aarch64\". "
        "The schema checks the shape; symbol resolution, register widths and operand legality are checked by the Lean decoder and checker.")
    p = s["properties"]
    p["target"] = {"enum": ["x86_64", "aarch64"]}
    p["sections"] = {"type": "array"}
    s["if"] = {"properties": {"target": {"const": "aarch64"}}, "required": ["target"]}
    s["then"] = {"properties": {"sections": {"items": ref("a64Section")}}}
    s["else"] = {"properties": {"sections": {"items": ref("section")}}}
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
