#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Layering check of the architecture-neutral core (PLAN.md, milestone 13). A stub until the
# core library `VerifiedAsm` exists; later steps of milestone 13 turn the rules on:
# * no module of `VerifiedAsm` imports `Kraken.X64`, `Kraken.AArch64`, `KrakenAArch64` or the
#   root module `Kraken` (which re-exports X64);
# * `X86Asm` and `AArch64Asm` don't import each other;
# * no declaration under `X86Asm/` or `AArch64Asm/` is in namespace `VerifiedAsm`.
set -euo pipefail
cd "$(dirname "$0")/.."
echo "check-layering: no rules yet (the core library does not exist yet)"
