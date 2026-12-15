/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm
import AArch64Asm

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
target, output and exit codes) over the backends this tool has: x86-64 (`X86Asm.backend`) and
AArch64 (`AArch64Asm.backend`). `--cet` is x86-64's own option. For `aarch64`, `--emit=obj`,
`--peephole`, `--stack-protector`, `--assume-copy-relocs`, `--assume-canonical-plt` and
`inline-asm` are not yet supported (exit code 2).
-/

def main (args : List String) : IO UInt32 :=
  VerifiedAsm.Driver.main [X86Asm.backend, AArch64Asm.backend] [] args
