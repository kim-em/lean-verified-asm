#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Usage: scripts/setup-aarch64-cross.sh DIR
#
# Installs an AArch64 cross toolchain and user-mode emulator into DIR, for running the AArch64
# test steps of CI (`AArch64: …` in .github/workflows/ci.yml) on an x86-64 Linux machine without
# cross packages (docs/AARCH64-TOOLCHAIN.md). On an arm64 machine use the native tools instead.
#
#   - The Arm GNU Toolchain, x86_64-hosted, for `aarch64-none-linux-gnu`, with its glibc
#     sysroot: binutils, GCC (C and C++), glibc. A prebuilt release from Arm
#     (developer.arm.com, served from armkeil.blob.core.windows.net).
#   - QEMU user mode (`qemu-aarch64`), built from its release tarball (download.qemu.org) with
#     `--target-list=aarch64-linux-user` and `--disable-download`. Needs a host C compiler,
#     make, Python 3.10+ with venv, pkg-config, flex, bison and the glib-2.0 development files;
#     ninja comes from its own release if there is none on PATH, and setuptools and wheel for
#     configure's Python from PyPI (pinned wheels, in a virtual environment DIR/pyenv).
#
# Every download is pinned by version and SHA-256 and checked before it is unpacked: the Arm
# tarball against the pin and against the `.sha256asc` file Arm publishes beside it; the QEMU
# tarball against the pin, and (with `gpgv` and `gpg`) against its `.sig` with the release key
# whose fingerprint the QEMU download page gives (fetched from keys.openpgp.org, which that page
# links to; QEMU publishes no checksum file). Each archive is unpacked into its own new, empty
# directory, and nothing in an unpacked tree is run except the toolchain's binaries and QEMU's
# own `configure` and build.
#
# Result (DIR is made absolute):
#   DIR/bin/aarch64-linux-gnu-{as,ld,gcc,g++,cpp,objdump,objcopy,readelf,nm,ar,strip},
#   DIR/bin/qemu-aarch64     prefixed names (the ones Debian/Ubuntu cross packages use)
#   DIR/wrap/{as,ld,gcc,cc,g++,cpp,objdump,objcopy,readelf,nm,ar,strip}
#                            the same under the native names: put DIR/wrap first on PATH to run
#                            a script written for an arm64 machine with the cross tools
#   DIR/env.sh               `. DIR/env.sh` sets LXA_AARCH64_CROSS, SYSROOT and
#                            LXA_EXEC="DIR/bin/qemu-aarch64 -L $SYSROOT" (PATH is left alone)
#   DIR/VERSIONS             what was installed, with the checksums
# DIR must not contain whitespace. Each component records its pins in COMPONENT/.lxa-pins; a
# rerun reuses a component only if they are this script's, and refuses one installed otherwise
# (delete it, or use a clean DIR). The smoke test runs every time.
set -euo pipefail

# The pins.
ARM_VERSION=15.2.rel1
ARM_NAME=arm-gnu-toolchain-$ARM_VERSION-x86_64-aarch64-none-linux-gnu
ARM_URL=https://developer.arm.com/-/media/Files/downloads/gnu/$ARM_VERSION/binrel/$ARM_NAME.tar.xz
ARM_SHA256=9a685b335bd709d683a8c782253c37e8c36c10e6924e59e39d4769b02132eb43
QEMU_VERSION=11.1.4
QEMU_URL=https://download.qemu.org/qemu-$QEMU_VERSION.tar.xz
QEMU_SHA256=2ec793f6eb71425797906837e05f7539df2ba580810d5bcfcbb06f2dc9b07458
# The QEMU release signing key (Michael Roth), as https://www.qemu.org/download/ gives it.
QEMU_KEY_FPR=CEACC9E15534EBABB82D3FA03353C9CEF108B584
QEMU_KEY_URL=https://keys.openpgp.org/vks/v1/by-fingerprint/$QEMU_KEY_FPR
# ninja (QEMU's build needs it), only if there is none on PATH: the official release binary,
# with the SHA-256 GitHub publishes for the release asset.
NINJA_VERSION=1.13.2
NINJA_URL=https://github.com/ninja-build/ninja/releases/download/v$NINJA_VERSION/ninja-linux.zip
NINJA_SHA256=5749cbc4e668273514150a80e387a957f933c6ed3f5f11e03fb30955e2bbead6
# QEMU's configure (run with --disable-download, so that it fetches nothing itself) needs
# setuptools and wheel in its Python: pinned wheels from PyPI, with the SHA-256 PyPI publishes,
# installed (no code from them runs at installation) into a virtual environment of their own.
SETUPTOOLS_WHL=setuptools-84.2.1-py3-none-any.whl
SETUPTOOLS_URL=https://files.pythonhosted.org/packages/ef/55/6dc6d6bb953bdfc52519a0059592c52b6e3b8ad51cf8256dffceb55b0610/$SETUPTOOLS_WHL
SETUPTOOLS_SHA256=ca140b45d5325a9478f880e351484f62fef15f336462e449ca0c03c873d589c2
WHEEL_WHL=wheel-0.48.0-py3-none-any.whl
WHEEL_URL=https://files.pythonhosted.org/packages/2e/29/69cfbb602cd91690c55d38ba9fe53e6a7e76a6fa647bf38f19c138d25449/$WHEEL_WHL
WHEEL_SHA256=3217dcc807155e45db462d7ef2431f5ddda0d7273b700d05a67b271ceb1287ab

[ $# -eq 1 ] || { echo "usage: $0 DIR" >&2; exit 1; }
[ "$(uname -s)" = Linux ] && [ "$(uname -m)" = x86_64 ] ||
  { echo "$0: for x86-64 Linux hosts (on arm64, use the native tools)" >&2; exit 1; }
log() { echo "setup-aarch64-cross: $*"; }
die() { echo "setup-aarch64-cross: $*" >&2; exit 1; }
need() { command -v "$1" >/dev/null 2>&1 || die "$1 is needed (${2:-not found on PATH})"; }
# LXA_EXEC ("DIR/bin/qemu-aarch64 -L SYSROOT") is split into words by its users, so no path in
# it may contain whitespace: refuse such a DIR before creating anything.
no_space() { [[ $2 != *[[:space:]]* ]] || die "$1 '$2' contains whitespace (LXA_EXEC is split into words)"; }
case $1 in /*) no_space DIR "$1" ;; *) no_space DIR "$PWD/$1" ;; esac
mkdir -p "$1"
DIR=$(cd "$1" && pwd)
no_space DIR "$DIR"
DL=$DIR/dl
JOBS=${JOBS:-$(n=$(nproc); [ "$n" -gt 16 ] && n=16; echo "$n")}

# Each component records the pins it was installed from in its own directory (COMPONENT/.lxa-pins)
# and is reused only when they are this script's. The pins of each:
TC=$DIR/toolchain
TC_PINS="Arm GNU Toolchain $ARM_VERSION ($ARM_NAME.tar.xz) sha256 $ARM_SHA256"
NINJA_PINS="ninja $NINJA_VERSION (ninja-linux.zip) sha256 $NINJA_SHA256"
PYENV_PINS="$SETUPTOOLS_WHL sha256 $SETUPTOOLS_SHA256; $WHEEL_WHL sha256 $WHEEL_SHA256"
QEMU=$DIR/qemu
QEMU_CONFIGURE=(--target-list=aarch64-linux-user --disable-docs --disable-werror --disable-tools
  --disable-download)
QEMU_PINS="QEMU $QEMU_VERSION (qemu-$QEMU_VERSION.tar.xz) sha256 $QEMU_SHA256; configure ${QEMU_CONFIGURE[*]}; Python: $PYENV_PINS"
# installed NAME DIR PINS EXE: 0 if DIR holds NAME installed from PINS, with its executable
# DIR/EXE; 1 if there is no DIR; refuse if DIR holds something else (another pin, an
# installation without a record, or one whose executable is missing).
installed() {
  [ -e "$2" ] || return 1
  if [ -f "$2/.lxa-pins" ] && [ "$(cat "$2/.lxa-pins")" = "$3" ]; then
    [ -f "$2/$4" ] && [ -x "$2/$4" ] ||
      die "$2 records the current pins but has no executable $4 (incomplete). Delete $2, or use a clean DIR"
    log "$1: reusing $2 (installed from the current pins)"; return 0
  fi
  die "$2 was not installed from the current pins (recorded: '$(cat "$2/.lxa-pins" 2>/dev/null || echo none)'; now: '$3'). Delete $2, or use a clean DIR"
}
# record DIR PINS: DIR was installed from PINS.
record() { printf '%s\n' "$2" > "$1/.lxa-pins"; }

# What is to be done, decided (and every requirement checked) before any download.
installed toolchain "$TC" "$TC_PINS" bin/aarch64-none-linux-gnu-gcc && want_tc=0 || want_tc=1
installed QEMU "$QEMU" "$QEMU_PINS" bin/qemu-aarch64 && want_qemu=0 || want_qemu=1
want_ninja=0
if [ $want_qemu = 1 ] && ! command -v ninja >/dev/null 2>&1; then
  installed ninja "$DIR/ninja" "$NINJA_PINS" ninja || want_ninja=1
fi
# pyenv_ok: DIR/pyenv, the Python QEMU's configure runs, records the current pins and works.
pyenv_ok() {
  [ -f "$DIR/pyenv/.lxa-pins" ] && [ "$(cat "$DIR/pyenv/.lxa-pins")" = "$PYENV_PINS" ] &&
    "$DIR/pyenv/bin/python3" -I -c 'import sys, setuptools, wheel; sys.exit(sys.version_info < (3, 10))' 2>/dev/null
}
want_pyenv=0
[ $want_qemu = 1 ] && ! pyenv_ok && want_pyenv=1
for t in curl sha256sum tar xz; do need "$t"; done
if [ $want_qemu = 1 ]; then
  for t in make pkg-config flex bison cc; do need "$t"; done
  # The host's python3 only makes DIR/pyenv; the pinned setuptools wheel requires Python 3.10.
  if [ $want_pyenv = 1 ]; then
    need python3
    python3 -I -c 'import sys; sys.exit(sys.version_info < (3, 10))' ||
      die "building QEMU needs Python 3.10 or later as python3 (found $(python3 --version 2>&1))"
    python3 -I -c 'import venv, ensurepip' 2>/dev/null ||
      die "building QEMU needs python3's venv and ensurepip modules"
  fi
  pkg-config --exists 'glib-2.0 >= 2.66' ||
    die "QEMU needs the glib-2.0 development files (2.66 or later; pkg-config finds none)"
  [ $want_ninja = 0 ] || need unzip "to unpack ninja's release (or put a ninja on PATH)"
fi
mkdir -p "$DL" "$DIR/bin" "$DIR/wrap"

# fetch URL FILE: download URL to DL/FILE (if not there already), through a partial file.
fetch() {
  [ -s "$DL/$2" ] && return 0
  log "downloading $1"
  curl -sSfL --retry 3 --proto '=https' --tlsv1.2 -o "$DL/$2.part" "$1"
  mv "$DL/$2.part" "$DL/$2"
}
# check_sha256 FILE SHA256: fail (and delete the file) unless FILE has that SHA-256.
check_sha256() {
  local got; got=$(sha256sum "$1" | cut -d' ' -f1)
  if [ "$got" != "$2" ]; then
    rm -f "$1"; die "$1: SHA-256 $got, expected $2 (deleted)"
  fi
  log "$(basename "$1"): SHA-256 $2 (pinned) OK"
}
# fresh NAME: a new, empty directory DIR/NAME.new for unpacking into (any old one is removed).
fresh() { rm -rf "$DIR/$1.new"; mkdir "$DIR/$1.new"; echo "$DIR/$1.new"; }

# 1. The Arm GNU Toolchain.
if [ $want_tc = 1 ]; then
  fetch "$ARM_URL" "$ARM_NAME.tar.xz"
  fetch "$ARM_URL.sha256asc" "$ARM_NAME.tar.xz.sha256asc"
  # Arm's file: "<sha256>  <name>". It must name this tarball and agree with the pin.
  read -r published name < "$DL/$ARM_NAME.tar.xz.sha256asc" || true
  [ "$name" = "$ARM_NAME.tar.xz" ] && [ "$published" = "$ARM_SHA256" ] ||
    die "Arm's checksum file says '$published $name', the pin is '$ARM_SHA256 $ARM_NAME.tar.xz'"
  log "Arm's published checksum agrees with the pin"
  check_sha256 "$DL/$ARM_NAME.tar.xz" "$ARM_SHA256"
  x=$(fresh toolchain)
  tar -xJf "$DL/$ARM_NAME.tar.xz" -C "$x" --no-same-owner
  [ -x "$x/$ARM_NAME/bin/aarch64-none-linux-gnu-gcc" ] || die "unexpected layout in $ARM_NAME.tar.xz"
  record "$x/$ARM_NAME" "$TC_PINS"
  mv "$x/$ARM_NAME" "$TC"; rmdir "$x"
fi
SYSROOT=$("$TC/bin/aarch64-none-linux-gnu-gcc" -print-sysroot)
SYSROOT=$(cd "$SYSROOT" && pwd)
no_space "the toolchain's sysroot" "$SYSROOT"
[ -e "$SYSROOT/lib/ld-linux-aarch64.so.1" ] || [ -e "$SYSROOT/lib64/ld-linux-aarch64.so.1" ] ||
  die "no ld-linux-aarch64.so.1 in the toolchain's sysroot $SYSROOT"
log "toolchain: $("$TC/bin/aarch64-none-linux-gnu-gcc" --version | head -1); sysroot $SYSROOT"

# 2. ninja, for QEMU's build, if the host has none.
NINJA_DIR=
if [ $want_qemu = 1 ] && ! command -v ninja >/dev/null 2>&1; then
  if [ $want_ninja = 1 ]; then
    fetch "$NINJA_URL" "ninja-linux-$NINJA_VERSION.zip"
    check_sha256 "$DL/ninja-linux-$NINJA_VERSION.zip" "$NINJA_SHA256"
    x=$(fresh ninja)
    unzip -q "$DL/ninja-linux-$NINJA_VERSION.zip" -d "$x"
    [ -f "$x/ninja" ] || die "no ninja in ninja-linux.zip"
    chmod 755 "$x/ninja"; record "$x" "$NINJA_PINS"; mv "$x" "$DIR/ninja"
  fi
  NINJA_DIR=$DIR/ninja
fi

# 3. QEMU user mode, built from source.
if [ $want_qemu = 1 ]; then
  fetch "$QEMU_URL" "qemu-$QEMU_VERSION.tar.xz"
  fetch "$QEMU_URL.sig" "qemu-$QEMU_VERSION.tar.xz.sig"
  check_sha256 "$DL/qemu-$QEMU_VERSION.tar.xz" "$QEMU_SHA256"
  if command -v gpg >/dev/null 2>&1 && command -v gpgv >/dev/null 2>&1; then
    fetch "$QEMU_KEY_URL" "qemu-release-key.asc"
    gh=$(mktemp -d); trap 'rm -rf "$gh"' EXIT
    gpg --homedir "$gh" --batch --quiet --import "$DL/qemu-release-key.asc" 2>/dev/null
    gpg --homedir "$gh" --batch --with-colons --fingerprint | grep -q "^fpr:*$QEMU_KEY_FPR:" ||
      die "the key from $QEMU_KEY_URL is not $QEMU_KEY_FPR"
    gpg --homedir "$gh" --batch --export "$QEMU_KEY_FPR" > "$gh/keyring.gpg"
    gpgv --keyring "$gh/keyring.gpg" "$DL/qemu-$QEMU_VERSION.tar.xz.sig" \
      "$DL/qemu-$QEMU_VERSION.tar.xz" 2>&1 | sed 's/^/  /' ||
      die "qemu-$QEMU_VERSION.tar.xz: bad signature"
    log "qemu-$QEMU_VERSION.tar.xz: signature by $QEMU_KEY_FPR OK"
  else
    log "no gpg/gpgv: QEMU checked against the pinned SHA-256 only"
  fi
  # The Python for QEMU's configure: the host's, in a virtual environment with setuptools and
  # wheel (made again unless it records the current pins).
  PY=$DIR/pyenv/bin/python3
  if [ $want_pyenv = 1 ]; then
    fetch "$SETUPTOOLS_URL" "$SETUPTOOLS_WHL"; check_sha256 "$DL/$SETUPTOOLS_WHL" "$SETUPTOOLS_SHA256"
    fetch "$WHEEL_URL" "$WHEEL_WHL"; check_sha256 "$DL/$WHEEL_WHL" "$WHEEL_SHA256"
    rm -rf "$DIR/pyenv"
    (cd "$DIR" && python3 -I -m venv pyenv) || die "python3 -m venv failed (QEMU's configure needs venv and ensurepip)"
    (cd "$DIR" && "$PY" -I -m pip install -q --no-index --no-deps --disable-pip-version-check \
      "$DL/$SETUPTOOLS_WHL" "$DL/$WHEEL_WHL") </dev/null || die "installing setuptools and wheel failed"
    record "$DIR/pyenv" "$PYENV_PINS"
  fi
  src=$(fresh qemu-src)
  tar -xJf "$DL/qemu-$QEMU_VERSION.tar.xz" -C "$src" --no-same-owner
  [ -x "$src/qemu-$QEMU_VERSION/configure" ] || die "unexpected layout in qemu-$QEMU_VERSION.tar.xz"
  build=$DIR/qemu-build; rm -rf "$build"; mkdir "$build"
  log "building QEMU $QEMU_VERSION (aarch64-linux-user, $JOBS jobs; log $build/build.log)"
  if ! (cd "$build" && PATH=${NINJA_DIR:+$NINJA_DIR:}$PATH &&
        "$src/qemu-$QEMU_VERSION/configure" --prefix="$QEMU" --python="$PY" "${QEMU_CONFIGURE[@]}" &&
        PATH=${NINJA_DIR:+$NINJA_DIR:}$PATH make -j"$JOBS" &&
        PATH=${NINJA_DIR:+$NINJA_DIR:}$PATH make install) > "$build/build.log" 2>&1 </dev/null; then
    tail -n 30 "$build/build.log" >&2; die "the QEMU build failed (see $build/build.log)"
  fi
  rm -rf "$src"
  [ -x "$QEMU/bin/qemu-aarch64" ] || { rm -rf "$QEMU"; die "the QEMU build installed no qemu-aarch64"; }
  # The ninja this build used (provenance only, not a pin: VERSIONS reports it).
  if [ -n "$NINJA_DIR" ]; then used="$(cat "$NINJA_DIR/.lxa-pins") at $NINJA_DIR"
  else used="the host's $(command -v ninja) ($(ninja --version))"; fi
  printf 'ninja: %s\n' "$used" > "$QEMU/.lxa-build"
  record "$QEMU" "$QEMU_PINS"
fi
log "qemu: $("$QEMU/bin/qemu-aarch64" --version | head -1)"

# 4. The wrappers.
# wrapper FILE TARGET: a script running TARGET with the arguments (a script, not a symlink, so
# that GCC finds its own installation from its real path).
wrapper() { printf '#!/bin/sh\nexec %q "$@"\n' "$2" > "$1.tmp"; chmod 755 "$1.tmp"; mv "$1.tmp" "$1"; }
for t in as ld gcc g++ cpp objdump objcopy readelf nm ar strip; do
  wrapper "$DIR/bin/aarch64-linux-gnu-$t" "$TC/bin/aarch64-none-linux-gnu-$t"
  wrapper "$DIR/wrap/$t" "$TC/bin/aarch64-none-linux-gnu-$t"
done
wrapper "$DIR/wrap/cc" "$TC/bin/aarch64-none-linux-gnu-gcc"
wrapper "$DIR/bin/qemu-aarch64" "$QEMU/bin/qemu-aarch64"
cat > "$DIR/env.sh.tmp" <<EOF
# Generated by scripts/setup-aarch64-cross.sh. Source it; then put \$LXA_AARCH64_CROSS/wrap first
# on PATH to run the tools under their native names.
export LXA_AARCH64_CROSS=$(printf %q "$DIR")
export SYSROOT=$(printf %q "$SYSROOT")
export LXA_EXEC="\$LXA_AARCH64_CROSS/bin/qemu-aarch64 -L \$SYSROOT"
EOF
mv "$DIR/env.sh.tmp" "$DIR/env.sh"

# 5. A check: a static and a dynamic C program, built and run under QEMU.
t=$(mktemp -d); trap 'rm -rf "$t" ${gh:+"$gh"}' EXIT
printf '#include <stdio.h>\nint main(void) { puts("aarch64 ok"); return 7; }\n' > "$t/m.c"
for mode in -static ""; do
  "$DIR/wrap/gcc" $mode -o "$t/m" "$t/m.c"
  st=0; out=$("$DIR/bin/qemu-aarch64" -L "$SYSROOT" "$t/m") || st=$?
  [ "$st" = 7 ] && [ "$out" = "aarch64 ok" ] ||
    die "the ${mode:-dynamic} test program under QEMU: exit $st, output '$out'"
done
log "a static and a dynamic C program run under QEMU"

# VERSIONS: from the components' own records (so it never names a pin an installation lacks).
{
  echo "Checked by scripts/setup-aarch64-cross.sh on $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "toolchain: $(cat "$TC/.lxa-pins")"
  echo "  $("$TC/bin/aarch64-none-linux-gnu-gcc" --version | head -1)"
  echo "  $("$TC/bin/aarch64-none-linux-gnu-as" --version | head -1)"
  echo "  sysroot $SYSROOT"
  echo "qemu: $(cat "$QEMU/.lxa-pins")"
  echo "  signature key $QEMU_KEY_FPR; $("$QEMU/bin/qemu-aarch64" --version | head -1)"
  if [ -f "$QEMU/.lxa-build" ]; then echo "  built with $(cat "$QEMU/.lxa-build")"; fi
} > "$DIR/VERSIONS"
log "done: . $DIR/env.sh; PATH=$DIR/wrap:\$PATH"
