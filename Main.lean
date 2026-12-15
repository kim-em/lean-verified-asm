/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm

/-!
# `lean-verified-asm`

```
lean-verified-asm input.json -o out.s --target=x86_64|aarch64 [--pic|--pie] [--features=...]
            [--cet] [--stack-protector] [--assume-copy-relocs] [--assume-canonical-plt]
            [--peephole] [--emit=asm|obj] [--decls-at-use]
lean-verified-asm inline-asm --target=x86_64 [--clobbers cc,memory,...] [--output REG]...
            [--features=...] TEMPLATE
```

The core driver (`VerifiedAsm.Driver`: options, input, the JSON program's format, version and
target, output and exit codes) over the backends this tool has: x86-64 (`X86Asm.backend`).
`aarch64` is reserved: `--target=aarch64`, or a program whose target is `aarch64`, is not yet
supported (exit code 2) until the AArch64 backend exists.
-/

def main (args : List String) : IO UInt32 :=
  VerifiedAsm.Driver.main [X86Asm.backend] ["aarch64"] args
