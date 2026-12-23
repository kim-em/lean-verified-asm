#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The theorem-dependency audit of every library, executable and test module (`lake exe audit`;
# see scripts/Audit.lean), as CI runs it on both architectures.
set -euo pipefail
cd "$(dirname "$0")/.."
# Everything audited below, built here, so the script needs no earlier build step: the CLI
# (for Main), the tools, the test libraries and every harness executable.
lake build VerifiedAsm AArch64Asm lean-verified-asm audit statements tests Encoding ModuleUse ParityShape AtomicNames A64AtomicNames ProgramTests A64ProgramTests ToyArch toy-elf A64EncodeTests A64DecodeTests \
  LinkTests ChainTests JumpTests JsonTests ElfTests ElfOut ElfOutChecked CallTests \
  BuiltinTests BlockTests HardeningTests BlockInvariantsTests A64BlockInvariantsTests A64StepTests A64CallAlignedTests A64TlsTests A64LibAtomicTests A64AtomicTests A64AtomicLoopTests A64AtomicRouteTests A64AtomicWideTests A64AtomicEffectsTests PeepholeTests InlineAsmTests \
  ProgressingTests A64ProgressingTests A64FrameTraceTests A64FrameStateTests A64AtomicStepTests A64Directed A64AtomicSpecTests A64AtomicBytesTests A64FunctionProgressingTests A64PacRecursionTests A64PacCheckTests A64AtomicCheckedTests \
  DataOracleCore data-oracle link-oracle calls-harness frames-gen a64-frames-gen a64-dynstack-gen a64-jump-harness a64-blocks-gen a64-builtins-gen a64-calls-harness a64-pic-harness pic-harness builtins-gen blocks-gen \
  jump-harness json-gen atomics-gen tls-gen dynstack-gen hardening-gen disp-sweep encoding-oracle a64-encoding-oracle a64-data-oracle \
  inline-asm-gen inline-asm-kraken-diff att-roundtrip \
  CommentProbe comment-probe a64-printed A64LayoutTests a64-layout A64LinkTests A64FrameTests A64DynamicTests A64DynRecursionTests A64DynPacRecursionTests A64ProtectorTests A64InterfaceTests A64BlockTests A64BuiltinTests A64JumpTests CfiRows A64AgreeParts \
  A64LinkSample A64TlsLinkSample a64-link-oracle a64-tls-gen A64AbiTsvTests A64CallTests A64VarargsTests
# The libraries' modules as Lake's globs build them (`Lib.lean` and every `.lean` file under
# `Lib/`), passed as paths, NUL-separated, so that every file name survives (audit names a
# module from its path's components).
lib_files() {
  for lib in "$@"; do
    if [ -f "$lib.lean" ]; then printf '%s\0' "$lib.lean"; fi
    if [ -d "$lib" ]; then find "$lib" -name '*.lean' -print0; fi
  done | sort -z
}
mapfile -d '' libs < <(lib_files VerifiedAsm X86Asm AArch64Asm)
lake exe audit "${libs[@]}" Main
lake exe audit --theorems-only Tests CallTests BuiltinTests BlockTests HardeningTests BlockInvariantsTests PeepholeTests \
  InlineAsmTests
lake exe audit InlineAsmGen
lake exe audit AttRoundTrip
# The differential test against Kraken's run-time parser (`@[implemented_by]`): theorems only.
lake exe audit --theorems-only InlineAsmKrakenDiff
mapfile -d '' enc < <(cd tests && find Encoding -name '*.lean' -print0 | sort -z)
lake exe audit --theorems-only "${enc[@]}"
lake exe audit ModuleUse SseStepUse
lake exe audit ParityShape
lake exe audit AtomicNames A64AtomicNames
lake exe audit ProgramTests
lake exe audit A64ProgramTests A64Printed
lake exe audit ToyArch ToyElf
lake exe audit A64EncodeTests
lake exe audit A64DecodeTests
lake exe audit A64LayoutTests A64Layout
lake exe audit A64LinkTests
lake exe audit A64TlsTests
lake exe audit A64LibAtomicTests A64AtomicTests A64AtomicLoopTests A64AtomicRouteTests A64AtomicWideTests
lake exe audit A64AtomicEffectsTests
lake exe audit A64FrameTests CfiRows A64AgreeParts A64BlockInvariantsTests A64StepTests
lake exe audit A64CallAlignedTests
lake exe audit ProgressingTests A64ProgressingTests
lake exe audit A64FrameTraceTests
lake exe audit A64FrameStateTests
lake exe audit A64FunctionProgressingTests
lake exe audit A64PacRecursionTests
lake exe audit A64PacCheckTests
lake exe audit A64AtomicStepTests A64Directed A64AtomicSpecTests
lake exe audit A64AtomicBytesTests A64AtomicCheckedTests
lake exe audit A64BlockTests
lake exe audit A64DynamicTests
lake exe audit A64DynRecursionTests
lake exe audit A64DynPacRecursionTests
lake exe audit A64ProtectorTests
lake exe audit A64InterfaceTests
lake exe audit A64BuiltinTests
lake exe audit A64JumpSample A64JumpTests
lake exe audit A64AbiTsvTests A64CallTests A64VarargsTests
lake exe audit A64LinkSample A64TlsLinkSample A64LinkOracle
lake exe audit LinkSample LinkTests ChainTests LinkOracle
lake exe audit PicHarness
lake exe audit DataOracleCore DataOracle
lake exe audit A64DataOracle
lake exe audit EncodingOracle
lake exe audit A64EncodingOracle
lake exe audit CallsHarness
lake exe audit FramesGen
lake exe audit A64FramesGen
lake exe audit A64DynStackGen
lake exe audit A64JumpHarness
lake exe audit A64BuiltinsGen
lake exe audit A64BlockGen
lake exe audit A64CallsHarness
lake exe audit A64PicHarness
lake exe audit A64TlsGen
lake exe audit BuiltinsGen
lake exe audit BlockGen
lake exe audit JumpSample JumpTests JumpHarness
lake exe audit JsonTests
lake exe audit JsonGen
lake exe audit AtomicsGen
lake exe audit TlsGen
lake exe audit DynStackGen
lake exe audit HardeningGen
lake exe audit ElfTests ElfOut ElfOutChecked
lake exe audit DispSweep
lake exe audit CommentProbe CommentProbeMain
lake exe audit Audit
lake exe audit Statements
