#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The CLI's AArch64 output assembles, links and runs: every case of tests/json/cases.json for
# `--target=aarch64` that succeeds, and every fixture of tests/json/aarch64/cases.json that
# `check` accepts (with `--target=aarch64` alone), is written by `lean-verified-asm` (the host
# build, run natively) and assembled by the AArch64 `as` on PATH with --fatal-warnings to an
# AArch64 object, and the mnemonic in the comment of each `.inst` word the output has must fail
# to assemble with the same flags (so the word is needed). A case with `a64source` must start with that text; one with `a64relocs` must
# have exactly those relocation types (`readelf -r`, as a set); one with `a64fixups` exactly those
# relocations, as `SECTION OFFSET TYPE SYMBOL+ADDEND` lines in hexadecimal (the modelled ones,
# which `lake test` checks: tests/A64LinkTests.lean, `wordFixupFailures`), or those of
# `a64fixupsFolded` (an `as` that folds local function symbols into the section symbol, as 2.42
# and 2.45.1 do; 2.46 keeps them); one with `a64run` is linked with
# `gcc` and its `link` flags (`-pie` or `-no-pie`, never the default) and run under
# `${LXA_EXEC:-}`, and must exit 0 with exactly its `stdout`; with `dso`, an assembly file built
# by `gcc -shared -nostdlib` into a shared library the program is linked against (found at run
# time by its run path); with `main`, the object is linked by its `link` flags (`-shared`, with
# `-Wl,-z,text`) into a shared library, and `main`, an assembly file, into a non-PIE executable
# against it, which is run instead. Every image a run links (executable or shared library) must
# be its kind in the loader's view (tests/aarch64/elf_view.py check: a PIE for `-pie`, a
# dynamically linked executable for `-no-pie` and for `main`, a shared library for `dso` and
# `-shared`), with no TEXTREL and a stack that is exactly RW. A run with `disasm` (regular expressions, `grep -E`) must have
# each match some line of `objdump -d -z --no-show-raw-insn --disassemble=main` of the linked
# executable (its `main`), one with
# `disasmAbsent` none; one with `disasmSeq` must have consecutive instructions of `main` matching
# its expressions in order, and one with `disasmSeqAbsent` no such run (so an order is checked,
# not only presence: Codex's round 19; a self-test checks that a gap in the addresses breaks a
# run, round 21); one with `dynRelocs` must have each of those dynamic relocation types
# (`readelf -r`), so that a run also checks what `ld` made of the code (for example, an
# initial-exec sequence kept as a GOT load or relaxed to `movz`/`movk`); one with `main` and
# `libDynRelocs` (each `TYPE SYMBOL`) must have each of those dynamic relocations, by type and
# symbol name, in the linked shared library (for example, a TLS descriptor `ld` kept, not relaxed). The CI step
# "AArch64: CLI output assembles" (docs/AARCH64-TOOLCHAIN.md: native tool names, `LXA_EXEC`).
# A run with `requires` (CPU features by their Linux HWCAP names: `atomics`, FEAT_LSE; `lrcpc`,
# FEAT_LRCPC) is linked and run only when the CPU has them, read from `getauxval(AT_HWCAP)` by a
# probe run under `${LXA_EXEC:-}` (so under QEMU, its `-cpu`); otherwise the script prints a
# "skipped execution" line for it, and still assembles, links and disassembles it. A feature
# named in LXA_A64_REQUIRE_CPU_FEATURES (separated by commas) must be present, and some case
# requiring it must have run and passed: otherwise the script fails (ci.yml's arm job, on ubuntu-24.04-arm, and so localci-arm.sh, under QEMU's default
# `max` CPU, require both: Codex's round 3 on step 20.5).
# Each program run is bounded by LXA_A64_RUN_TIMEOUT seconds (default 60), and one that does
# not finish fails, saying so.
# Further AArch64 assemblers, such as other binutils versions, can be given in
# LXA_A64_EXTRA_AS, separated by spaces, or as binutils directories in LXA_A64_EXTRA_BIN
# (separated by spaces, as for tests/aarch64/printed.sh: relative paths are taken from the
# caller's working directory, and a directory without an `as` fails); each must assemble every
# output too. `tests/json/aarch64/valid/hello.json` must be linked and run both with `-pie` and with
# `-no-pie`.
#   tests/aarch64/cli.sh                                             (arm64)
#   PATH=$CROSS/wrap:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT" tests/aarch64/cli.sh
set -euo pipefail
read -r -a extra <<< "${LXA_A64_EXTRA_AS:-}"
read -r -a extraBin <<< "${LXA_A64_EXTRA_BIN:-}"
for d in "${extraBin[@]}"; do
  [ -x "$d/as" ] || { echo "LXA_A64_EXTRA_BIN: no as in $d" >&2; exit 1; }
  extra+=("$(cd "$d" && pwd)/as")
done
cd "$(dirname "$0")/../.."
read -r -a exec_prefix <<< "${LXA_EXEC:-}"
if [ -z "${LXA_EXEC:-}" ] && [ "$(uname -m)" != aarch64 ]; then
  echo "cli: on $(uname -m), set LXA_EXEC to an AArch64 emulator (e.g. qemu-aarch64 -L SYSROOT)"
  exit 2
fi
lake build lean-verified-asm >/dev/null || { echo "cli: build failed"; exit 2; }
exe=$PWD/.lake/build/bin/lean-verified-asm

# Whether the `objdump -d` listing $1 has consecutive instructions matching the regular
# expressions of the file $2, one per line, in order (`disasmSeq`, `disasmSeqAbsent`). Each
# instruction is its text after the address, tabs made spaces (`movz x2, #0x0, lsl #16`), and
# consecutive means at successive addresses, 4 bytes apart: the listing is made with `-z`, so no
# zero words are elided as `...`, and a gap of any kind breaks a run (Codex's round 20).
disasm_seq() {
  local -a ins addrs pats
  local i j ok line
  while IFS= read -r line; do
    [[ $line =~ ^\ +([0-9a-f]+):$'\t'(.*)$ ]] || continue
    addrs+=($((16#${BASH_REMATCH[1]})))
    ins+=("${BASH_REMATCH[2]//$'\t'/ }")
  done < "$1"
  mapfile -t pats < "$2"
  for ((i = 0; i + ${#pats[@]} <= ${#ins[@]}; i++)); do
    ok=1
    for ((j = 0; j < ${#pats[@]}; j++)); do
      [ "${addrs[i + j]}" -eq $((addrs[i] + 4 * j)) ] && [[ ${ins[i + j]} =~ ${pats[j]} ]] ||
        { ok=0; break; }
    done
    [ "$ok" = 1 ] && return 0
  done
  return 1
}
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
# Every program run (the probe and each case) is bounded, natively and under LXA_EXEC, so a
# regression that makes a fixture spin (an exclusive loop that never gets a reservation, say)
# fails instead of stalling the job (Codex's round 5 on step 20.5): LXA_A64_RUN_TIMEOUT seconds,
# 60 by default (a positive integer: 0 would disable the limit), then SIGTERM, and SIGKILL 5
# seconds later. `timeout --foreground` leaves the program in the script's process group, so
# Ctrl-C reaches it too (QEMU user mode runs the guest in its own process, which the signal ends);
# a run is reported as timed out only if it exited with 124 or 137 after the limit had passed
# (Codex's round 6).
run_limit=${LXA_A64_RUN_TIMEOUT:-60}
[[ $run_limit =~ ^[1-9][0-9]*$ ]] ||
  { echo "cli: LXA_A64_RUN_TIMEOUT must be a positive number of seconds, not '$run_limit'"; exit 2; }
# The CPU features the runs may require, as the kernel (or QEMU) reports them in AT_HWCAP:
# HWCAP_ATOMICS (bit 8) and HWCAP_LRCPC (bit 15) of the arm64 ABI.
known_features=(atomics lrcpc)
cat > "$tmp/hwcap.c" <<'C'
#include <stdio.h>
#include <sys/auxv.h>
int main(void) {
  unsigned long h = getauxval(AT_HWCAP);
  if (h & (1UL << 8)) puts("atomics");
  if (h & (1UL << 15)) puts("lrcpc");
  return 0;
}
C
gcc -O1 -o "$tmp/hwcap" "$tmp/hwcap.c" || { echo "cli: cannot build the HWCAP probe"; exit 2; }
timeout --foreground -k 5 "$run_limit" "${exec_prefix[@]}" "$tmp/hwcap" > "$tmp/cpufeatures" || { echo "cli: the HWCAP probe failed"; exit 2; }
IFS=, read -r -a required_features <<< "${LXA_A64_REQUIRE_CPU_FEATURES:-}"
for f in "${required_features[@]}"; do
  printf '%s\n' "${known_features[@]}" | grep -qxF -- "$f" ||
    { echo "cli: LXA_A64_REQUIRE_CPU_FEATURES: unknown feature $f (known: ${known_features[*]})"; exit 2; }
done
echo "cli: CPU features: $(tr '\n' ' ' < "$tmp/cpufeatures")(required: ${LXA_A64_REQUIRE_CPU_FEATURES:-none})"
# A self-test of `disasm_seq`'s adjacency (Codex's round 21): the same two instructions at 0x100
# and 0x108 (no line between them: a gap the listing does not show) are no run, and at 0x100 and
# 0x104, its twin, they are.
printf '%s\n' 'mrs x1, tpidr_el0' 'add x0, x1, x0' > "$tmp/selftest.seq"
printf '0000000000000100 <main>:\n  100:\tmrs\tx1, tpidr_el0\n  %s:\tadd\tx0, x1, x0\n' 108 \
  > "$tmp/selftest.gap"
printf '0000000000000100 <main>:\n  100:\tmrs\tx1, tpidr_el0\n  %s:\tadd\tx0, x1, x0\n' 104 \
  > "$tmp/selftest.adj"
if disasm_seq "$tmp/selftest.gap" "$tmp/selftest.seq"; then
  echo "cli: self-test: disasm_seq matched instructions at 0x100 and 0x108"; exit 1
fi
disasm_seq "$tmp/selftest.adj" "$tmp/selftest.seq" ||
  { echo "cli: self-test: disasm_seq did not match instructions at 0x100 and 0x104"; exit 1; }
# The cases, one per line: NAME, the input file and the flags, tab-separated; each case's
# expectations in NAME.source, NAME.relocs, NAME.link and NAME.stdout when it has them.
python3 - "$tmp" > "$tmp/cases.tsv" <<'PY'
import json, os, sys
tmp = sys.argv[1]
def emit(name, path, flags, c):
    print("\t".join([name, path] + flags))
    if "a64source" in c:
        open(os.path.join(tmp, name + ".source"), "w").write(c["a64source"])
    if "a64relocs" in c:
        open(os.path.join(tmp, name + ".relocs"), "w").write("".join(r + "\n" for r in sorted(c["a64relocs"])))
    for k in ("a64fixups", "a64fixupsFolded"):
        if k in c and not (isinstance(c[k], list) and all(isinstance(r, str) for r in c[k])):
            sys.exit(f"{name}: {k} is not a list of strings")
    if "a64fixupsFolded" in c and "a64fixups" not in c:
        sys.exit(f"{name}: a64fixupsFolded without a64fixups")
    if "a64fixups" in c:
        open(os.path.join(tmp, name + ".fixups"), "w").write("".join(r + "\n" for r in sorted(c["a64fixups"])))
        open(os.path.join(tmp, name + ".fixups2"), "w").write("".join(r + "\n" for r in sorted(c.get("a64fixupsFolded", c["a64fixups"]))))
    if "a64run" in c:
        open(os.path.join(tmp, name + ".link"), "w").write(" ".join(c["a64run"]["link"]))
        open(os.path.join(tmp, name + ".stdout"), "w").write(c["a64run"]["stdout"])
        if "dso" in c["a64run"]:
            open(os.path.join(tmp, name + ".dso"), "w").write(c["a64run"]["dso"])
        if "main" in c["a64run"]:
            open(os.path.join(tmp, name + ".main"), "w").write(c["a64run"]["main"])
        if "requires" in c["a64run"]:
            r = c["a64run"]["requires"]
            if not (isinstance(r, list) and r and all(f in ("atomics", "lrcpc") for f in r)):
                sys.exit(f"{name}: a64run.requires is not a non-empty list of atomics and lrcpc")
            open(os.path.join(tmp, name + ".requires"), "w").write("".join(f + "\n" for f in r))
        if "libDynRelocs" in c["a64run"] and "main" not in c["a64run"]:
            sys.exit(f"{name}: a64run.libDynRelocs needs a64run.main (it checks the linked library)")
        for k in ("disasm", "disasmAbsent", "disasmSeq", "disasmSeqAbsent", "dynRelocs", "libDynRelocs"):
            v = c["a64run"].get(k)
            if v is None:
                continue
            if not (isinstance(v, list) and v and all(isinstance(r, str) and r and "\n" not in r for r in v)):
                sys.exit(f"{name}: a64run.{k} is not a non-empty list of one-line strings")
            open(os.path.join(tmp, name + "." + k), "w").write("".join(r + "\n" for r in v))
for i, c in enumerate(json.load(open("tests/json/cases.json"))):
    if "--target=aarch64" in c.get("flags", []) and c.get("exit", 0) == 0:
        emit(f"case{i}", os.path.join("tests/json", c["file"]), c["flags"], c)
for i, c in enumerate(json.load(open("tests/json/aarch64/cases.json"))):
    if c.get("decode") and c.get("exit", 0) == 0:
        emit(f"a64case{i}", os.path.join("tests/json/aarch64", c["file"]), ["--target=aarch64"], c)
PY
fail=0; ncases=0; nruns=0; nskipped=0; ran=()
while IFS=$'\t' read -r -a f; do
  name=${f[0]}; input=${f[1]}; flags=("${f[@]:2}"); s=$tmp/$name.s
  ncases=$((ncases + 1)); fail0=$fail
  if ! "$exe" "$input" -o "$s" "${flags[@]}" 2> "$tmp/err"; then
    echo "FAIL: $name: $input ${flags[*]}: the CLI refuses it:"; head -5 "$tmp/err"; fail=1; continue
  fi
  if [ -f "$tmp/$name.source" ] && [ "$(head -c "$(wc -c < "$tmp/$name.source")" "$s")" != "$(cat "$tmp/$name.source")" ]; then
    echo "FAIL: $name: the source does not start with $(cat "$tmp/$name.source")"; fail=1
  fi
  n=0
  for asm in as "${extra[@]}"; do
    o=$tmp/$name.$n.o
    if ! "$asm" --fatal-warnings -o "$o" "$s" 2> "$tmp/err"; then
      echo "FAIL: $asm rejects the output of $input ${flags[*]}:"; head -5 "$tmp/err"; fail=1; continue
    fi
    readelf -h "$o" | grep -qE 'Machine: +AArch64$' || { echo "FAIL: $name: $asm made no AArch64 object"; fail=1; }
    # The printer's stack note: one empty .note.GNU-stack with no flags.
    python3 -I tests/aarch64/elf_view.py stacknote "$o" || fail=1
    # A `.inst` word is printed only for a form `as` refuses as its mnemonic (a single
    # store-exclusive with status wzr at [sp]: Codex's round 1 on step 20.5), so the mnemonic in
    # its comment, after the output's `.arch_extension` lines, must fail under --fatal-warnings.
    while IFS= read -r txt; do
      { grep $'^\t\\.arch_extension ' "$s" || true; printf '\t%s\n' "$txt"; } > "$tmp/inst.s"
      if "$asm" --fatal-warnings -o "$tmp/inst.o" "$tmp/inst.s" 2> /dev/null; then
        echo "FAIL: $name: $asm accepts $txt, which the output has as a .inst word"; fail=1
      fi
    done < <(sed -n $'s/^\t\\.inst 0x[0-9a-f]\\{8\\}\t\\/\\/ //p' "$s")
    if [ -f "$tmp/$name.relocs" ]; then
      readelf -r -W "$o" | awk '$3 ~ /^R_AARCH64_/ { print $3 }' | sort -u > "$tmp/relocs"
      cmp -s "$tmp/relocs" "$tmp/$name.relocs" ||
        { echo "FAIL: $name: relocations $(tr '\n' ' ' < "$tmp/relocs")(expected $(tr '\n' ' ' < "$tmp/$name.relocs"))"; fail=1; }
    fi
    if [ -f "$tmp/$name.fixups" ]; then
      LC_ALL=C readelf -r -W "$o" | awk '
        /^Relocation section/ { sec = $3; gsub(/\047/, "", sec); sub(/^\.rela/, "", sec) }
        $3 ~ /^R_AARCH64_/ { off = $1; sub(/^0+/, "", off); if (off == "") off = "0"
          print sec, off, $3, $5 ($6 == "-" ? "-" : "+") ($7 == "" ? "0" : $7) }' | LC_ALL=C sort > "$tmp/fixups"
      cmp -s "$tmp/fixups" "$tmp/$name.fixups" || cmp -s "$tmp/fixups" "$tmp/$name.fixups2" ||
        { echo "FAIL: $name: $asm: relocations $(tr '\n' ';' < "$tmp/fixups") (expected $(tr '\n' ';' < "$tmp/$name.fixups"))"; fail=1; }
    fi
    n=$((n + 1))
  done
  missing=(); note=
  if [ -f "$tmp/$name.requires" ]; then
    while IFS= read -r f; do
      grep -qxF -- "$f" "$tmp/cpufeatures" || missing+=("$f")
    done < "$tmp/$name.requires"
  fi
  for f in ${missing[@]+"${missing[@]}"}; do
    if printf '%s\n' "${required_features[@]}" | grep -qxF -- "$f"; then
      echo "FAIL: $name: $input ${flags[*]}: the CPU lacks $f, which LXA_A64_REQUIRE_CPU_FEATURES requires"; fail=1
    fi
  done
  if [ -f "$tmp/$name.link" ] && [ -f "$tmp/$name.0.o" ]; then
    read -r -a link < "$tmp/$name.link" || true  # no newline at the end
    dsolink=()
    if [ -f "$tmp/$name.dso" ]; then
      dso=$(cat "$tmp/$name.dso")
      if ! gcc -shared -nostdlib -Wl,-soname,lib$name.so -o "$tmp/lib$name.so" "$dso" 2> "$tmp/err"; then
        echo "FAIL: $name: gcc cannot build the shared library $dso:"; head -5 "$tmp/err"; fail=1; continue
      fi
      dsolink=("$tmp/lib$name.so" "-Wl,-rpath,$tmp")
      python3 -I tests/aarch64/elf_view.py check "$tmp/lib$name.so" shared || fail=1
    fi
    if [ -f "$tmp/$name.main" ]; then
      main=$(cat "$tmp/$name.main")
      if ! gcc "${link[@]}" -Wl,-soname,lib$name.so -o "$tmp/lib$name.so" "$tmp/$name.0.o" 2> "$tmp/err"; then
        echo "FAIL: $name: gcc ${link[*]} cannot link it:"; head -5 "$tmp/err"; fail=1; continue
      fi
      if ! gcc -no-pie -o "$tmp/$name.exe" "$main" "$tmp/lib$name.so" "-Wl,-rpath,$tmp" 2> "$tmp/err"; then
        echo "FAIL: $name: gcc -no-pie cannot link $main against it:"; head -5 "$tmp/err"; fail=1; continue
      fi
      kinds=("$tmp/lib$name.so" shared "$tmp/$name.exe" exec)
    elif ! gcc "${link[@]}" -o "$tmp/$name.exe" "$tmp/$name.0.o" ${dsolink[@]+"${dsolink[@]}"} 2> "$tmp/err"; then
      echo "FAIL: $name: gcc ${link[*]} cannot link it:"; head -5 "$tmp/err"; fail=1; continue
    else
      case " ${link[*]} " in
        *" -pie "*) kinds=("$tmp/$name.exe" pie) ;;
        *" -no-pie "*) kinds=("$tmp/$name.exe" exec) ;;
        *) echo "FAIL: $name: link flags ${link[*]} name no kind of executable"; fail=1; kinds=() ;;
      esac
    fi
    for ((k = 0; k < ${#kinds[@]}; k += 2)); do
      python3 -I tests/aarch64/elf_view.py check "${kinds[k]}" "${kinds[k + 1]}" || fail=1
    done
    if [ -f "$tmp/$name.disasm" ] || [ -f "$tmp/$name.disasmAbsent" ] ||
       [ -f "$tmp/$name.disasmSeq" ] || [ -f "$tmp/$name.disasmSeqAbsent" ]; then
      objdump -d -z --no-show-raw-insn --disassemble=main "$tmp/$name.exe" > "$tmp/disasm"
      while IFS= read -r re; do
        grep -qE -- "$re" "$tmp/disasm" ||
          { echo "FAIL: $name: the linked executable has no instruction matching $re"; fail=1; }
      done < <(cat "$tmp/$name.disasm" 2>/dev/null || true)
      while IFS= read -r re; do
        ! grep -qE -- "$re" "$tmp/disasm" ||
          { echo "FAIL: $name: the linked executable has an instruction matching $re"; fail=1; }
      done < <(cat "$tmp/$name.disasmAbsent" 2>/dev/null || true)
      if [ -f "$tmp/$name.disasmSeq" ] && ! disasm_seq "$tmp/disasm" "$tmp/$name.disasmSeq"; then
        echo "FAIL: $name: the linked executable has no consecutive instructions matching $(tr '\n' ';' < "$tmp/$name.disasmSeq")"; fail=1
      fi
      if [ -f "$tmp/$name.disasmSeqAbsent" ] && disasm_seq "$tmp/disasm" "$tmp/$name.disasmSeqAbsent"; then
        echo "FAIL: $name: the linked executable has consecutive instructions matching $(tr '\n' ';' < "$tmp/$name.disasmSeqAbsent")"; fail=1
      fi
    fi
    if [ -f "$tmp/$name.dynRelocs" ]; then
      readelf -r -W "$tmp/$name.exe" | awk '$3 ~ /^R_AARCH64_/ { print $3 }' | sort -u > "$tmp/dynrelocs"
      while IFS= read -r r; do
        grep -qxF -- "$r" "$tmp/dynrelocs" ||
          { echo "FAIL: $name: the linked executable has no $r relocation (it has $(tr '\n' ' ' < "$tmp/dynrelocs"))"; fail=1; }
      done < "$tmp/$name.dynRelocs"
    fi
    if [ -f "$tmp/$name.libDynRelocs" ]; then
      readelf -r -W "$tmp/lib$name.so" | awk '$3 ~ /^R_AARCH64_/ { print $3, $5 }' | sort -u > "$tmp/libdynrelocs"
      while IFS= read -r r; do
        grep -qxF -- "$r" "$tmp/libdynrelocs" ||
          { echo "FAIL: $name: the linked library has no $r relocation (it has $(tr '\n' ';' < "$tmp/libdynrelocs"))"; fail=1; }
      done < "$tmp/$name.libDynRelocs"
    fi
    # Linked and disassembled whatever the CPU; executed only when it has the case's features.
    if [ ${#missing[@]} -gt 0 ]; then
      note=", skipped execution: the CPU lacks ${missing[*]}"
      nskipped=$((nskipped + 1))
    else
      st=0; t0=$SECONDS
      timeout --foreground -k 5 "$run_limit" "${exec_prefix[@]}" "$tmp/$name.exe" > "$tmp/out" || st=$?
      if { [ $st -eq 124 ] || [ $st -eq 137 ]; } && [ $((SECONDS - t0)) -ge "$run_limit" ]; then
        echo "FAIL: $name: $input ${flags[*]}, linked with ${link[*]}: did not finish within ${run_limit} s (killed; LXA_A64_RUN_TIMEOUT), stdout $(head -c 200 "$tmp/out")"; fail=1
      elif [ $st -ne 0 ] || ! cmp -s "$tmp/out" "$tmp/$name.stdout"; then
        echo "FAIL: $name: $input ${flags[*]}, linked with ${link[*]}: exit $st, stdout $(head -c 200 "$tmp/out")"; fail=1
      else
        nruns=$((nruns + 1))
        [ "$input" = tests/json/aarch64/valid/hello.json ] && ran+=("${link[@]}")
        [ -f "$tmp/$name.requires" ] && cat "$tmp/$name.requires" >> "$tmp/featuresran"
      fi
    fi
  fi
  [ $fail -eq "$fail0" ] && echo "cli: $input ${flags[*]}: ok$note"
done < "$tmp/cases.tsv"
[ "$ncases" -gt 0 ] || { echo "FAIL: no AArch64 cases"; fail=1; }
# Each required feature was exercised: some case requiring it ran and passed (Codex's round 4).
for f in "${required_features[@]}"; do
  grep -qxF -- "$f" "$tmp/featuresran" 2> /dev/null ||
    { echo "FAIL: LXA_A64_REQUIRE_CPU_FEATURES requires $f, but no case requiring it ran and passed"; fail=1; }
done
for mode in -pie -no-pie; do
  printf '%s\n' "${ran[@]}" | grep -qxF -- "$mode" ||
    { echo "FAIL: tests/json/aarch64/valid/hello.json was not linked with $mode and run"; fail=1; }
done
[ $fail -eq 0 ] && echo "cli: ok ($ncases outputs assembled with $((1 + ${#extra[@]})) assembler(s), $nruns run, $nskipped skipped)"
exit $fail
