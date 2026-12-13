# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Milestone 13's rename of the module prefix and the CLI. Apply to an open branch with
#   git mv LeanX86Asm X86Asm && git mv LeanX86Asm.lean X86Asm.lean
#   git grep -lI -e LeanX86Asm -e lean-x86asm -- ':!PLAN.md' ':!scripts/m13-rename.sed' | xargs sed -i -f scripts/m13-rename.sed
# The JSON format name `lean-x86-64-asm` is not renamed here (milestone 13.8 does that).
s/LeanX86Asm/X86Asm/g
s/lean-x86asm/lean-verified-asm/g
