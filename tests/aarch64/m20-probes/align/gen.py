#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""Generate the alignment-order probe cases (milestone 20, step 20.0, Q2).

Writes cases.S (one AArch64 function per case and base kind) and cases.h (the
table the driver iterates over) into the directory given as argv[1].

Every case function has the C type  uint64_t fn(uint8_t *addr, uint64_t *aux).
  x0  the address the probed instruction accesses;
  x1  aux: aux[0], aux[1] the compare values of CAS/CASP, aux[2] the address of
      an unrelated, aligned reservation (exploratory mismatch rows).
It returns the loaded value, the old value of an atomic, or a store-exclusive's
status. In the "sp" variant the base register of the probed instruction is sp:
the function saves sp in x9, moves the address into sp, runs the instruction
with [sp] and restores sp. Nothing else touches the stack in between.
"""
import sys, os

# Data stored by every store: distinct from the arena's fill pattern.
STORE_DATA = 0x5A5B5C5D5E5F6061
STORE_DATA2 = 0x7172737475767778

def movimm(reg, val):
    out = [f"movz {reg}, #{val & 0xffff:#x}"]
    for sh in (16, 32, 48):
        out.append(f"movk {reg}, #{(val >> sh) & 0xffff:#x}, lsl #{sh}")
    return out

# (name, family, feature, size, kind, body); {B} is the base register,
# W(n)/X(n) chosen by the width.  kind:
#   load      result = loaded value, memory must be unchanged
#   store     ordered store, memory changes on success
#   rmw       LSE read-modify-write, result = old value, memory changes
#   cas       compare-and-swap whose compare matches (aux holds the current value)
#   casfail   compare-and-swap whose compare fails
#   stx       store-exclusive after CLREX (no reservation)
#   stxmatch  load-exclusive then store-exclusive, same address and size
#   stxmis    exploratory: aligned reservation elsewhere, then the store-exclusive
#   stxnarrow exploratory: 8-byte load-exclusive at the aligned-down address,
#             then a 4-byte store-exclusive at the (misaligned) address
CASES = []

def reg(sz, n):
    return f"w{n}" if sz <= 4 else f"x{n}"

SUF = {1: "b", 2: "h", 4: "", 8: ""}

def add(name, fam, feat, size, kind, body):
    CASES.append((name, fam, feat, size, kind, body))

# Exclusives (Armv8.0)
for acq in ("", "a"):
    for sz in (1, 2, 4, 8):
        m = f"ld{acq}xr{SUF[sz]}"
        add(f"{m}_{sz}", "excl", "v80", sz, "load", [f"{m} {reg(sz,2)}, [{{B}}]", "mov x0, x2"])
    for sz in (8, 16):
        m = f"ld{acq}xp"
        r = 4 if sz == 8 else 8
        add(f"{m}_{sz}", "excl", "v80", sz, "load",
            [f"{m} {reg(r,2)}, {reg(r,3)}, [{{B}}]", "eor x0, x2, x3, ror #32"])
for rel in ("", "l"):
    for sz in (1, 2, 4, 8):
        m = f"st{rel}xr{SUF[sz]}"
        add(f"clrex_{m}_{sz}", "excl-store", "v80", sz, "stx",
            movimm("x2", STORE_DATA) + ["clrex", f"{m} w3, {reg(sz,2)}, [{{B}}]", "mov x0, x3"])
    for sz in (8, 16):
        m = f"st{rel}xp"
        r = 4 if sz == 8 else 8
        add(f"clrex_{m}_{sz}", "excl-store", "v80", sz, "stx",
            movimm("x2", STORE_DATA) + movimm("x4", STORE_DATA2) +
            ["clrex", f"{m} w3, {reg(r,2)}, {reg(r,4)}, [{{B}}]", "mov x0, x3"])
# Matching load/store-exclusive controls
for sz in (1, 2, 4, 8):
    add(f"ldxr_stxr{SUF[sz]}_{sz}", "excl-ctrl", "v80", sz, "stxmatch",
        movimm("x2", STORE_DATA) +
        [f"ldxr{SUF[sz]} {reg(sz,5)}, [{{B}}]", f"stxr{SUF[sz]} w3, {reg(sz,2)}, [{{B}}]", "mov x0, x3"])
for sz in (8, 16):
    r = 4 if sz == 8 else 8
    add(f"ldxp_stxp_{sz}", "excl-ctrl", "v80", sz, "stxmatch",
        movimm("x2", STORE_DATA) + movimm("x4", STORE_DATA2) +
        [f"ldxp {reg(r,5)}, {reg(r,6)}, [{{B}}]", f"stxp w3, {reg(r,2)}, {reg(r,4)}, [{{B}}]", "mov x0, x3"])
# Exploratory exclusive rows
for sz in (4, 8):
    add(f"mismatch_stxr_{sz}", "excl-explore", "v80", sz, "stxmis",
        movimm("x2", STORE_DATA) +
        ["ldr x7, [x1, #16]", f"ldxr {reg(sz,5)}, [x7]", f"stxr w3, {reg(sz,2)}, [{{B}}]", "mov x0, x3"])
add("narrow_ldxr8_stxr4", "excl-explore", "v80", 4, "stxnarrow",
    movimm("x2", STORE_DATA) +
    ["ldr x7, [x1, #16]", "ldxr x5, [x7]", "stxr w3, w2, [{B}]", "mov x0, x3"])

# Ordered (Armv8.0)
for sz in (1, 2, 4, 8):
    add(f"ldar{SUF[sz]}_{sz}", "ordered", "v80", sz, "load", [f"ldar{SUF[sz]} {reg(sz,2)}, [{{B}}]", "mov x0, x2"])
for sz in (1, 2, 4, 8):
    add(f"stlr{SUF[sz]}_{sz}", "ordered", "v80", sz, "store",
        movimm("x2", STORE_DATA) + [f"stlr{SUF[sz]} {reg(sz,2)}, [{{B}}]", "mov x0, #0"])
# LDAPR (FEAT_LRCPC)
for sz in (1, 2, 4, 8):
    add(f"ldapr{SUF[sz]}_{sz}", "ldapr", "rcpc", sz, "load", [f"ldapr{SUF[sz]} {reg(sz,2)}, [{{B}}]", "mov x0, x2"])
# LSE
for op in ("ldadd", "swp"):
    for sz in (1, 2, 4, 8):
        add(f"{op}{SUF[sz]}_{sz}", "lse", "lse", sz, "rmw",
            movimm("x2", STORE_DATA) + [f"{op}{SUF[sz]} {reg(sz,2)}, {reg(sz,4)}, [{{B}}]", "mov x0, x4"])
add("ldaddal_4", "lse", "lse", 4, "rmw", movimm("x2", STORE_DATA) + ["ldaddal w2, w4, [{B}]", "mov x0, x4"])
add("swpal_8", "lse", "lse", 8, "rmw", movimm("x2", STORE_DATA) + ["swpal x2, x4, [{B}]", "mov x0, x4"])
for op in ("ldclr", "ldeor", "ldset"):
    add(f"{op}_4", "lse", "lse", 4, "rmw", movimm("x2", STORE_DATA) + [f"{op} w2, w4, [{{B}}]", "mov x0, x4"])
for sz in (1, 2, 4, 8):
    add(f"cas{SUF[sz]}_{sz}", "lse", "lse", sz, "cas",
        movimm("x2", STORE_DATA) + ["ldr x4, [x1]", f"cas{SUF[sz]} {reg(sz,4)}, {reg(sz,2)}, [{{B}}]", "mov x0, x4"])
add("casal_8", "lse", "lse", 8, "cas",
    movimm("x2", STORE_DATA) + ["ldr x4, [x1]", "casal x4, x2, [{B}]", "mov x0, x4"])
for sz in (4, 8):
    add(f"casfail_{sz}", "lse", "lse", sz, "casfail",
        movimm("x2", STORE_DATA) + ["ldr x4, [x1]", f"cas {reg(sz,4)}, {reg(sz,2)}, [{{B}}]", "mov x0, x4"])
for sz in (8, 16):
    r = 4 if sz == 8 else 8
    add(f"casp_{sz}", "lse", "lse", sz, "cas",
        movimm("x2", STORE_DATA) + movimm("x3", STORE_DATA2) +
        ["ldp x4, x5, [x1]", f"casp {reg(r,4)}, {reg(r,5)}, {reg(r,2)}, {reg(r,3)}, [{{B}}]",
         "eor x0, x4, x5, ror #32"])
add("caspfail_16", "lse", "lse", 16, "casfail",
    movimm("x2", STORE_DATA) + movimm("x3", STORE_DATA2) +
    ["ldp x4, x5, [x1]", "casp x4, x5, x2, x3, [{B}]", "eor x0, x4, x5, ror #32"])
# A plain load and store through sp: the SP-check control on its own
for sz in (1, 4, 8):
    add(f"ldr_{sz}", "plain", "v80", sz, "load",
        [f"ldr{SUF[sz]} {reg(sz,2)}, [{{B}}]", "mov x0, x2"])


def emit(outdir):
    s = ['// Generated by gen.py: milestone 20 step 20.0 alignment-order probes.',
         '\t.arch armv8-a', '\t.arch_extension lse', '\t.arch_extension rcpc',
         '\t.text']
    h = ['/* Generated by gen.py. */',
         'typedef unsigned long (*case_fn)(unsigned char *, unsigned long *);',
         'struct probe_case { const char *name, *family, *feature, *kind; int size; case_fn gp, sp; };']
    for (name, fam, feat, size, kind, body) in CASES:
        for base in ("gp", "sp"):
            fn = f"probe_{name}_{base}"
            s += ['', f'\t.globl {fn}', f'\t.type {fn}, %function', '\t.p2align 2', f'{fn}:']
            if base == "sp":
                s += ['\tmov x9, sp', '\tmov sp, x0']
            for line in body:
                s.append('\t' + line.replace('{B}', 'x0' if base == 'gp' else 'sp'))
            if base == "sp":
                s += ['\tmov sp, x9']
            s += ['\tret', f'\t.size {fn}, .-{fn}']
            h.append(f'unsigned long {fn}(unsigned char *, unsigned long *);')
    s.append('\t.section .note.GNU-stack,"",%progbits')
    h.append('static const struct probe_case CASES[] = {')
    for (name, fam, feat, size, kind, body) in CASES:
        h.append(f'  {{"{name}", "{fam}", "{feat}", "{kind}", {size}, probe_{name}_gp, probe_{name}_sp}},')
    h.append('};')
    h.append(f'#define STORE_DATA {STORE_DATA:#x}UL')
    h.append(f'#define STORE_DATA2 {STORE_DATA2:#x}UL')
    with open(os.path.join(outdir, 'cases.S'), 'w') as f:
        f.write('\n'.join(s) + '\n')
    with open(os.path.join(outdir, 'cases.h'), 'w') as f:
        f.write('\n'.join(h) + '\n')

if __name__ == '__main__':
    emit(sys.argv[1])
