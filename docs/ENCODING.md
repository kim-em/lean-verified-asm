# x86-64 instruction encoding

**Status: milestone 3 complete.** Every family of `PLAN.md` is covered, including
`bt`/`bts`/`btr`, `notrack` and the GOT, PLT and TLS relocation modifiers, the legacy SSE packed
bitwise operations, the scalar SSE/SSE2 arithmetic, comparisons and conversions, ADX (`adcx`,
`adox`), the general-purpose BMI2 forms (`mulx`, `rorx`, `shlx`, `sarx`, `shrx`,
VEX-encoded) and the FMA3 scalar forms (`vfmadd`, `vfmsub`, `vfnmadd`, `vfnmsub` in the `132`,
`213`, `231` orders, `ss` and `sd`, VEX-encoded). The full
encode–resolve–decode inverse is proved for every family (milestone 8; see *The inverse
theorem*).

This document describes the x86-64 encoder (`X86Asm.Encode`), the decoder
(`X86Asm.Decode`), the checker (`X86Asm.Check`) and how they are tested. Everything here
is written from the Intel® 64 and IA-32 Architectures SDM, Vol. 2 (instruction format, ModRM/SIB
tables, opcode tables and appendix A), Kraken, and the GNU `as` manual. GNU `as`, `objdump`,
`readelf` and `nm` are used only as black boxes in the encoding oracle.

## Pipeline

```
Kraken Instr ──lower──▶ NormInstr Value ──encodeNorm bs──▶ Encoding ──serialize──▶ Fragment
                                                                         │ resolve L pc
                                                                         ▼
 normalise L pc i ═══════════════════ decodeList ◀───────────────── List UInt8
```

* `encode i bs = lower i >>= encodeNorm bs >>= serialize`. `bs : BranchSize` (`short` = rel8,
  `near` = rel32, default `near`) selects the form of `jmp`/`jcc` to a label or relative target.
  A layout fixpoint can call `encode` per branch with the size it has chosen; `call` is always
  near and `jrcxz` always short.
* **`Value`**: a field is a constant (signed 64-bit, as Kraken's `ConstExpr` arithmetic is) or
  `sym + k`, optionally minus the start or end of the instruction (`Anchor`), optionally with a
  relocation modifier (`sym@m + k`, Kraken's `ConstExpr.sym m sym`). `Value.ofConstExpr` takes
  the linear form of the `ConstExpr` and accepts exactly these shapes; anything else (label
  differences, `2*sym`, `. - 5`, a PC-relative modifier not measured from the end of the
  instruction, `@tpoff`/`@dtpoff` measured from anywhere) is `unsupportedExpr`.
* **`Encoding`** (`Encode/Format.lean`): the structured form: `Prefixes` (segment or `notrack`,
  `0x67`, `0x66`, `lock`, `F2`/`F3`), optional `Rex` (W, R, X, B), opcode bytes, optional `ModRM`, optional `Sib`,
  displacement `Field`, immediate `Field`. A VEX-encoded instruction has no `Rex`, and its
  opcode bytes start with the three-byte VEX prefix (`vexC4`; see *VEX* below). A `Field` is absent, a constant of 1/2/4/8 bytes, or a
  symbolic reference with its `RelocKind`.
* **`Fragment`** = bytes (`List UInt8`, zero placeholders) + `Fixup`s `(offset, kind, symbol,
  addend)`. The width is `kind.bytes`. For PC-relative kinds the addend already accounts for the
  bytes after the field: `sym - end` at field offset `o` of an `n`-byte instruction has addend
  `-(n - o)` (so `call sym` gets `PC32 sym-4`, `movl $5, sym(%rip)` gets `PC32 sym-8`), and
  `sym - start` has addend `+o`. After this adjustment the addend is reduced to the signed 64-bit
  range of an ELF64 RELA addend, as GNU `as` does (`call f@PLT-0x8000000000000000` gets
  `PLT32 f+0x7ffffffffffffffc`).
* `Fragment.resolve L pc f R` applies the fixups like a static linker (labels at `L`; for the
  GOT, PLT and TLS kinds, the value `R m sym` of the kind's modifier in place of `S`: the GOT
  slot, PLT entry or TLS offset, as Kraken's `SymbolResolver` supplies it), with overflow checks
  (`abs8` `[-2^8,2^8)`, `abs16` and `pc16` `[-2^16,2^16)` (GNU `ld`'s bit-field rule, observed
  as a black box: the low bits of any signed or unsigned value of the width), `abs32`
  `[0,2^32)`, `abs32s`/`pc32` signed 32, `pc8` signed 8 (also as `ld` checks them), 64-bit kinds
  wrap; the GOT, PLT and TLS 32-bit kinds signed 32). As the linker computes modulo 2^64, `abs32` checks the
  unsigned 64-bit bit pattern of the value and every other kind the signed one: an address
  spelled `0xffffffff80000000` or `-2^31` fits `R_X86_64_32S` either way, `0xffffffffffffffff`
  fits `R_X86_64_8` as `-1` does, and a PC-relative displacement wraps around the address space
  (a near jump at `0xfffffffffffffff0` to `0x10` gets displacement 27).

### Relocation kinds

`RelocKind` = `abs8 | abs16 | abs32 | abs32s | abs64 | pc8 | pc16 | pc32 | pc64`, named after the
ELF types. Which one a field gets is decided in one place, `RelocKind.ofField bytes pcrel signedExt`:
imm8 → `abs8`/`pc8`; imm16 → `abs16`; imm32 of a 32-bit operation → `abs32`; imm32 sign-extended
by a 64-bit operation → `abs32s`; disp32 at a 64-bit address size → `abs32s` (but `abs32` for a 16-
or 32-bit `lea`, as GNU `as` does), at a 32-bit address size → `abs32`; `%rip`-relative and branch
displacements → `pc32`/`pc8`. A branch displacement given as an unanchored `sym + k` (Kraken's
`.rel e` means the target is the instruction's end plus `e`, so `sym` is then the displacement
itself, not the target) gets `abs32s` in the near form; the short form rejects it as
unsupported, since `R_X86_64_8` doesn't check the signed 8-bit range.

**GOT, PLT and TLS** (System V AMD64 psABI and its TLS supplement). A symbol with a
modifier gets the kind its field would have without one, mapped by `RelocKind.withModifier`:

| Reference | Field | Kind |
|---|---|---|
| `sym@GOTPCREL(%rip)` | `%rip` disp32 | `R_X86_64_GOTPCREL`, or the relaxable `R_X86_64_GOTPCRELX` / `R_X86_64_REX_GOTPCRELX` (below) |
| `call`/`jmp sym@PLT`, `sym@PLT(%rip)` | rel32, `%rip` disp32 | `R_X86_64_PLT32` |
| `movq`/`addq sym@gottpoff(%rip), %r64` | `%rip` disp32 | `R_X86_64_GOTTPOFF` |
| `leaq sym@tlsgd(%rip), %rdi`, `leaq sym@tlsld(%rip), %rdi` | `%rip` disp32 | `R_X86_64_TLSGD`, `R_X86_64_TLSLD` |
| `$sym@tpoff`, `sym@tpoff(...)` | sign-extended imm32/disp32 | `R_X86_64_TPOFF32` |
| `movabs $sym@tpoff`, `movabs sym@tpoff, %rax` | imm64, `moffs64` | `R_X86_64_TPOFF64` |
| `$sym@dtpoff`, `sym@dtpoff(...)` | sign-extended imm32/disp32; imm64, `moffs64` | `R_X86_64_DTPOFF32`; `R_X86_64_DTPOFF64` |

The addend follows the same `-(n - o)` rule as `PC32` for the PC-relative kinds
(`movq sym@GOTPCREL(%rip), %rax` gets `REX_GOTPCRELX sym-4`, `addq $1, sym@GOTPCREL(%rip)`
`GOTPCREL sym-5`). The PC-relative modifiers (`@GOTPCREL`, `@PLT`, `@gottpoff`, `@tlsgd`,
`@tlsld`) are supported only in a `%rip`-relative displacement, where Kraken's parser admits
them (elsewhere `unsupported`, but the TLS ones `modifierField`: see *The TLS forms*), and a
direct branch target takes only `@PLT`: GNU `as` rejects
`jmp`/`jcc sym@GOTPCREL` (unencodable, `modifierField`; the GOT-indirect branch is
`jmp *sym@GOTPCREL(%rip)`), and `call sym@GOTPCREL` (which `as` accepts and which branches into
data) is `unsupported`; any modifier, anchored or not, in a rel8 branch field (`jrcxz`, a short
`jmp` or `jcc`), and `@tpoff` or `@dtpoff` in a zero-extended 32-bit field (an imm32 of a 32-bit
operation, a disp32 at a 32-bit address size or of a 16- or 32-bit `lea`), an 8- or 16-bit field
or a `%rip`-relative one are unencodable (`modifierField`); GNU `as` rejects each of them too.

**The TLS forms.** The PC-relative TLS modifiers are encodable only in the code sequences of the
psABI TLS supplement, which the linker's TLS relaxations rewrite (`tlsForm`):

* `@gottpoff` (initial exec): `movq` or `addq sym@gottpoff+k(%rip), %r64`, into any 64-bit
  register, with any addend;
* `@tlsgd` and `@tlsld` (general and local dynamic): `leaq sym@tlsgd+k(%rip), %rdi` (the
  general-dynamic sequence's `data16` padding is emitted as bytes, `Emit.gdPrefix`).

Every other use is unencodable (`modifierField`): 8-, 16- and 32-bit forms, stores, other
mnemonics (`lea` with `@gottpoff`, `cmp`, `adcx`, `push`, indirect branches, ...), SSE and VEX
instructions, `(%eip)`, other destinations of the `lea`, direct branches to them, and every use
outside a `%rip`-relative displacement (immediates, other bases, absolute addresses; `lower`
refuses these itself, in `cexpr` and `noPcModifier`, with the same error). GNU `as`
2.46, the runner's assembler, rejects exactly these ("@GOTTPOFF operator cannot be used with
`lea'", "requires 64-bit dest register", "requires `%rdi' as dest register", "requires `%rip' as
base register"; observed as a black box). 2.41 rejected only `@gottpoff` and `@tlsld` in SSE and
VEX instructions and accepted the rest; no form is accepted by 2.46 alone, so refusing what
either version rejects is 2.46's rule. A `@gottpoff` load with an `%fs:`/`%gs:` override, which
both accept, is `unsupported`: the linker's initial-exec relaxation rewrites the load to an
immediate move, where the override means nothing. The rule is part of `encodeChecks`
(`modifierCheck`), so it holds for a `NormInstr` built directly (with a TLS immediate, branch
target, base or index that `lower` doesn't produce) as well as for one from `lower`. The 64-bit kinds are reachable from instructions through `movabs`; as data
(`.quad sym@tpoff`) they wait for the data-directive encoder of the program layer.

**Relaxable GOT relocations.** GNU `as` (2.41 and 2.46, default `-mrelax-relocations=yes`; observed as a
black box) emits `R_X86_64_GOTPCRELX` (no REX prefix) or `R_X86_64_REX_GOTPCRELX` (with one) for
`@GOTPCREL` in the instructions a linker may rewrite (as the psABI allows): a 32- or 64-bit `mov` load
(`8B`), the ALU loads (`03 0B 13 1B 23 2B 33 3B`), `test` (`85`), and indirect `call`/`jmp`
(`FF /2`, `FF /4`); plain `R_X86_64_GOTPCREL` everywhere else (`lea`, stores, 8- and 16-bit
operands, a 16-bit `push`, `pop`, `imul`, extensions, SSE, ALU with an immediate,
`adcx`/`adox`, and the VEX forms). We emit the same (`gotRelaxable` in `withModRM`), so that our
objects match `as`'s byte for byte and a linker may relax them. The two versions differ on one
form: a 64-bit `push` of a GOT slot (`pushq sym@GOTPCREL(%rip)`, `FF /6`) gets
`R_X86_64_GOTPCREL` from 2.41 and `R_X86_64_GOTPCRELX` from 2.46 (same bytes and addend). It is
`unsupported` (`NormInstr.pushGot`, in `encodeChecks`); no emitter produces it.

**No `@GOTPCREL` with a segment override.** A `@GOTPCREL` displacement with an `%fs:` or `%gs:`
override is `unsupported` (`encodeMem`), on every instruction, at every width and with every
addend, although `as` accepts it. GNU `ld` may relax a GOT reference into one that uses the
symbol's address directly, depending on the instruction and the addend (and not only for the
relaxable relocation kinds: observed as a black box, `ld` 2.41 rewrites `movq
%fs:v@GOTPCREL(%rip), %rax` for a locally bound `v` to `fs mov $v, %rax`, and a 16-bit load with
plain `R_X86_64_GOTPCREL` to a `lea`), and the segment-relative access would then be lost. Rather
than model those rules, we refuse the combination entirely; this deliberately over-rejects some
forms the linker leaves alone (such as `movq %gs:v@GOTPCREL+8(%rip), %rax`, or a store), and
compiler output does not need any of them. `Fragment.resolve` applies these relocations as written (the
GOT slot's address), which is what an unrelaxed link produces; a relaxed link may instead rewrite
the instruction into an equivalent one that uses the symbol's address directly when the symbol binds
locally, which `resolve` does not model.

## Normalised instructions

`NormInstr V` (`Encode/NormInstr.lean`): `mnem : Mnem`, `size`, `addr`, `lock`, `rep`,
`notrack`, and
`args : List (Arg V)` in Intel order (destination first), with `Arg = reg RegW | xmm n | mem
(Mem V) | imm V`. The encoder takes `NormInstr Value`, the decoder returns `NormInstr Int`.
Canonical conventions:

* `size` is `W64` for instructions without an operand size (branches, `ret`, `nop`, SSE
  moves/arithmetic, `cmpxchg16b`); for `movd`/`movq` it is the GPR width; `movsx`/`movzx` carry the
  source width in the mnemonic.
* The register `VEX.vvvv` names is an ordinary operand, in Intel order: `mulx hi, lo, src`
  (`lo` in `vvvv`, Kraken's `.mulx hi lo src`, AT&T `mulx src, lo, hi`), `shlx d, src, count`
  (`count` in `vvvv`); `rorx d, src, imm` has none (`vvvv = 1111`).
* `addr` is `W32` only when `0x67` is emitted (a memory operand, a string instruction or `jecxz`
  at a 32-bit address size), otherwise `W64`.
* Where only the low 32 bits of the address count (a 32-bit address size, or a `lea` into a
  16- or 32-bit register), `lower` accepts a constant displacement (after evaluating the
  expression) of magnitude below `2^32` and reduces it to signed 32 bits, as GNU `as` does
  (`lea 0xffffffff(%rax), %ecx` is `lea -1(%rax), %ecx`, `-2147483649(%eax)` is
  `0x7fffffff(%eax)`); otherwise displacements must be signed 32-bit.
* Immediates of the operand size are signed values of that width: a `w`-bit immediate (`w <
  64`) may be written as any value of magnitude below `2^w`, whose low `w` bits are meant
  (`$255` and `$-1` are the same 8-bit immediate, and `$-129` is `$127`; `$-256` is rejected, as
  GNU `as` warns about it); 8-bit counts (shifts,
  `shld`/`shrd`, the bit offsets of `bt`/`bts`/`btr`/`btc $i`) are unsigned `0..255`, and the `pshufd` selector is `-128..255`, kept
  unsigned; displacements are signed 32-bit (64-bit for `moffs64`); branch targets are the displacement from the end of
  the instruction (Kraken's `.rel` convention).
* Aliases merged by `lower`: `imul $i, r` = `imul $i, r, r`; `test r, m` = `test m, r`;
  `xchg acc, r` = `xchg r, acc` (16/32/64 bits, `r` ≠ accumulator).

`normalise L pc i bs` = `lower i`, with every value evaluated (labels via `L`, modifiers via
`R`, start = `pc`, end = `pc` + encoded length) and made canonical. The encoder/decoder agreement
is

```
encode i bs = .ok f → f.resolve L pc R = .ok bytes → decodeList bytes = .ok (normalise L pc i bs (R := R), f.size)
```

`encodeNorm` accepts only canonical instructions (it rejects, e.g., `ret` with size `W16`, `rep
add`, `xchg %eax, %ebx` with the accumulator first) so that `decode ∘ encodeNorm = id` can hold
on every instruction it accepts.

## Covered forms

All integer instruction forms of `PLAN.md`, the legacy SSE moves, and the packed and scalar SSE operations
Kraken has:

| Family | Forms |
|---|---|
| `add or adc sbb and sub xor cmp` | `rm, r` (`00`+…), `r, m` (`02`+…), `al/ax/eax/rax, imm` (`04`/`05`+…), `rm, imm8` (`83`), `rm, imm` (`80`/`81`) |
| `test` | `rm, r` (`84`/`85`), `acc, imm` (`A8`/`A9`), `rm, imm` (`F6`/`F7 /0`) |
| `mov` | `rm, r` (`88`/`89`), `r, m` (`8A`/`8B`), `r, imm` (`B0`/`B8`+r, `REX.W C7 /0`, `REX.W B8`+r imm64 = `movabs`), `m, imm` (`C6`/`C7`), accumulator to/from an absolute address (`A0`–`A3` `moffs64`; `67 A0`–`A3` `moffs32` at a 32-bit address size) |
| `movsx movzx movslq` | `0F BE/BF`, `0F B6/B7`, `REX.W 63` |
| `lea` | `8D` (16/32/64) |
| `xchg xadd cmpxchg cmpxchg16b` | `86`/`87`, `90`+r, `0F C0/C1`, `0F B0/B1`, `REX.W 0F C7 /1` |
| `inc dec not neg mul imul div idiv` | `FE`/`FF /0 /1`, `F6`/`F7 /2–/7` |
| `imul` 2/3 operands | `0F AF`, `6B`, `69` |
| `rol ror rcl rcr shl shr sar` | by 1 (`D0`/`D1`), by `%cl` (`D2`/`D3`), by imm8 (`C0`/`C1`) |
| `shld shrd` | `0F A4/A5`, `0F AC/AD` |
| `bt bts btr btc` | `0F A3`/`AB`/`B3`/`BB` (`rm, r`), `0F BA /4`–`/7 ib` (`rm, imm8`); `lock` on `bts`/`btr`/`btc` with a memory destination |
| `bsf bsr popcnt lzcnt tzcnt bswap` | `0F BC/BD`, `F3 0F B8/BD/BC`, `0F C8`+r |
| `adcx adox` (ADX) | `66 0F 38 F6 /r`, `F3 0F 38 F6 /r` (`REX.W` for 64 bits; 32 and 64 bits only) |
| `mulx rorx shlx sarx shrx` (BMI2) | `VEX.LZ.F2.0F38 F6 /r`, `VEX.LZ.F2.0F3A F0 /r ib`, `VEX.LZ.{66,F3,F2}.0F38 F7 /r` (`W1` for 64 bits; 32 and 64 bits only) |
| `vfmadd vfmsub vfnmadd vfnmsub` `132 213 231` `ss sd` (FMA3) | `VEX.LIG.66.0F38.W0` (`ss`) or `W1` (`sd`) `99`/`A9`/`B9` (`vfmadd`), `9B`/`AB`/`BB` (`vfmsub`), `9D`/`AD`/`BD` (`vfnmadd`), `9F`/`AF`/`BF` (`vfnmsub`) for `132`/`213`/`231` `/r`, `L = 0`; `xmm, xmm, xmm/m32` (`ss`) or `xmm/m64` (`sd`), Intel `dst, src2, src3` with `dst` in ModRM.reg, `src2` in `VEX.vvvv` and `src3` in ModRM.rm (`%xmm0`–`%xmm15`; no alignment requirement) |
| `cmovcc setcc` | `0F 40`+cc, `0F 90`+cc `/0` |
| `jcc jmp call jrcxz ret` | `70`+cc / `0F 80`+cc, `EB`/`E9`, `E8`, `FF /4`, `FF /2`, `E3`, `C3`; `notrack` (`3E`) on `FF /2`, `FF /4` |
| `push pop leave` | `50`/`58`+r, `6A`, `68`, `FF /6`, `8F /0` (64 and 16 bits), `C9`/`66 C9` |
| `cbtw cwtl cltq cwtd cltd cqto` | `98`, `99` with `66`/`REX.W` |
| `movs stos` (`rep`, `addr32`) | `A4`/`A5`, `AA`/`AB`, `F3` |
| `nop` (1–11 bytes), `ud2 hlt endbr64 mfence cld std prefetch{t0,t1,t2,nta}` | SDM's multi-byte NOP table (1–9); `66 2E 0F 1F 84 00…` and `66 66 2E 0F 1F 84 00…` (10, 11: GNU `as`'s longest single padding `nop`s, observed as a black box); `0F 0B`, `F4`, `F3 0F 1E FA`, `0F AE F0`, `FC`, `FD`, `0F 18 /0–/3` |
| SSE moves | `movups movaps movapd movdqa movdqu movss movsd` (load `0F 10/28/6F`, store `0F 11/29/7F`), `movd/movq` (`66 [REX.W] 0F 6E/7E`, `F3 0F 7E`, `66 0F D6`) |
| SSE arithmetic | `addps subps paddd pshufd` |
| SSE bitwise | `andps andnps orps xorps` (`0F 54`–`57`), `andpd andnpd orpd xorpd` (`66 0F 54`–`57`), `pand pandn por pxor` (`66 0F DB/DF/EB/EF`); a memory source must be 16-byte aligned (`#GP` otherwise, as Kraken checks), which the encoder does not check |
| SSE scalar arithmetic | `addss/sd subss/sd mulss/sd divss/sd sqrtss/sd minss/sd maxss/sd` (`F3`/`F2 0F 58/5C/59/5E/51/5D/5F`), `cvtss2sd cvtsd2ss` (`F3`/`F2 0F 5A`); `xmm, xmm/m32` (`ss`) or `xmm/m64` (`sd`) |
| SSE scalar comparisons | `ucomiss ucomisd comiss comisd` (`[66] 0F 2E/2F`); `xmm, xmm/m32` or `xmm/m64`; they write ZF, PF and CF and clear OF, SF and AF |
| SSE scalar conversions | `cvtsi2ss cvtsi2sd` (`F3`/`F2 [REX.W] 0F 2A`: `xmm, r/m32` or `r/m64`), `cvttss2si cvttsd2si` (`F3`/`F2 [REX.W] 0F 2C`: `r32`/`r64, xmm/m32` or `xmm/m64`); `REX.W` exactly for a 64-bit integer |
| Prefixes | `lock` on the SDM's lockable forms with a memory destination, `%fs:`/`%gs:` on any memory operand except `lea`, `0x67` for a 32-bit address size, `notrack` on indirect branches without a segment override |
| Relocation modifiers | `@GOTPCREL`, `@PLT`, `@gottpoff`, `@tlsgd`, `@tlsld`, `@tpoff`, `@dtpoff` (see *Relocation kinds*) |

Legacy SSE encodings name only `%xmm0`–`%xmm15`, so an SSE operand among `%xmm16`–`%xmm31` is
unencodable, as for the moves. The scalar conversions take a 32- or 64-bit integer only; Kraken
also has 8- and 16-bit forms, which have no encoding, and the encoder rejects them
(`invalidOperands`). The mandatory prefix comes after a segment override and `67`, before `REX`
(`64 67 F2 0F 58 …`, `64 F2 4D 0F 2A …`), as GNU `as` writes them. They take no TLS modifier
(*The TLS forms*); `@GOTPCREL` gets plain `R_X86_64_GOTPCREL` (no relaxable form). The scalar semantics
(lean-hardware-float, default floating-point environment) are described in `docs/ASM-x86_64.md`, "Floating point".

## Canonical choices and alternatives

The canonical encoding is GNU `as`'s default choice wherever there is one, so the oracle can
compare bytes exactly. Alternatives (which the decoder also accepts):

* register-to-register `mov`/ALU: `89 /r` (and `01 /r`, …) with the destination in r/m, not
  `8B /r` (`03 /r`, …);
* displacement: none for a constant 0 (except base `%rbp`/`%r13`, which need `disp8 0`), `disp8`
  for `[-128, 127]`, `disp32` otherwise and for every symbol;
* `%rsp`/`%r12` base: SIB with no index (`24`); absolute addresses: SIB with no base and no index
  (`04 25 disp32`) when the address fits a signed 32-bit displacement, and otherwise (constant
  addresses only, at a 64-bit address size) the `moffs64` forms `A0`–`A3` for a move between the
  accumulator and memory, as GNU `as` does (`movabs`); any other operand at such an address is
  unencodable. At a 32-bit address size a move between the accumulator and an absolute address
  always takes `moffs32` (`67 A0`–`A3`, `Encode.moffs32`), byte for byte as GNU `as` writes it
  (issue #57): `addr32 movl sym, %eax` is `67 A1 disp32` with `R_X86_64_32` at offset 2, where
  the ModRM form `67 8B 04 25 disp32` would put it at 4. Its field is the one the ModRM form
  would get (a signed 32-bit constant, `R_X86_64_32` for a symbol, `R_X86_64_PC32` for
  `sym - .`, with the field's offset as addend, modifiers refused as there), and the inverse
  theorem covers it (`Decode.mov_moffs`). `Program.check` refuses a `sym - .` absolute memory
  operand (`operandShape`), so only the encoder (`encode`, `checkInstr`) produces that one;
* immediates: the sign-extended `imm8` form (`83`, `6B`, `6A`) when a constant fits, else the
  accumulator short form (`04`/`05`+op, `A8`/`A9`) for `al/ax/eax/rax`, else the full form;
  symbols always get the full-width field. `mov $imm, %r32` uses `B8`+r; a 64-bit `mov` uses
  `REX.W C7 /0` for constants in the signed 32-bit range and for symbols (`R_X86_64_32S`, the
  small code model), and `REX.W B8`+r imm64 (`movabs`) for other constants. A caller can ask for
  `movabs` explicitly (`encode i bs (movabs := true)`, likewise `encodeNorm`, `normalise` and
  `checkInstr`): every 64-bit `mov` of an immediate to a register then takes `REX.W B8`+r imm64,
  with `R_X86_64_64` for a symbol (GNU `as`'s `movabsq $sym, %r`), and every `mov` between the
  accumulator and an absolute address at a 64-bit address size takes `moffs64` (`A0`–`A3`), with `R_X86_64_64` for a
  symbol (`movabsq sym, %rax`; `normalise` keeps its address at 64 bits);
* GNU `as` picks a field's width from the value as written, so for a negated spelling it may
  use a wider field than the canonical value needs (`addw $-65535, %ax`, which is `$1`: `as`
  uses `imm16`). Operand-size immediates must therefore be signed or unsigned values of the
  operand width, `[-2^(w-1), 2^w)` (`Encode.fitsImm`); the negated ones `(-2^w, -2^(w-1))`,
  which `as` accepts silently, are refused (`immOutOfRange`), so our lengths are `as`'s. A
  negated 32-bit displacement (`-4294967295(%rax)` for a 32-bit `lea`: `as` uses `disp32`, we
  use `disp8`) is still accepted, and the oracle checks it as a decoded-equal alternative; the
  direct object writer refuses it (`Elf.asLengthDiffers`);
* shifts by the constant 1 use `D0`/`D1`;
* **VEX** (SDM Vol. 2A, §2.3.5): the BMI2 and FMA3 forms always take the three-byte prefix `C4 [R̄ X̄ B̄
  m-mmmm] [W v̄v̄v̄v̄ L pp]` (`vexC4`), with the inverted `R̄`, `X̄`, `B̄` of the ModRM `reg`, the
  SIB index and the ModRM `rm`/SIB base, map `0F 38` (`mulx`, `shlx`, `sarx`, `shrx`) or `0F 3A`
  (`rorx`), `W` for 64 bits (for `sd` in FMA3), `vvvv` (inverted; `1111` for `rorx`; `src2`, an
  xmm register, in FMA3), `L = 0` and `pp` the implied prefix (`66` = 1, `F3` = 2, `F2` = 3;
  always `66` for FMA3). The FMA3 scalar forms are `LIG` (the processor ignores `L`); GNU `as`
  writes `L = 0` (its default `-mavxscalar=128`, observed as a black box), and so does the
  encoder, and the decoder reads only `L = 0`. The two-byte form `C5 [R̄ v̄v̄v̄v̄ L pp]` implies map
  `0F`, `W = 0` and no `X`/`B`, so it can express none of these. GNU `as` 2.41 (black box)
  writes `C4` for all of them, with and without extended registers, and also under its
  `{vex2}` pseudo-prefix, which it then ignores (2.46 writes `C4` for the FMA3 forms too, which
  `C5` cannot express either: they are in map `0F 38`). The decoder accepts `C4` only without a
  preceding REX, `66`, `F2`, `F3` or `lock` prefix (the SDM makes those `#UD`), only with
  `L = 0`, and `rorx` only with `vvvv = 1111`; it rejects `C5`, which no supported instruction
  uses;
* the `rorx` count is an 8-bit selector, `[-128, 255]` as GNU `as` accepts it (observed as a
  black box: it rejects `$-129` and `$256`), kept unsigned like the `pshufd` selector;
* `xchg` with the accumulator uses `90`+r; **except** that `xchg` of the accumulator with itself
  uses `87 /r` (`87 c0`, `66 87 c0`, `48 87 c0`), because `90` is `nop` (and as `xchg %eax,%eax`
  it wouldn't clear the upper half of `%rax`). GNU `as` emits `66 90` for `xchg %ax,%ax` and `90`
  for `xchg %rax,%rax`; the oracle lists these as documented alternatives;
* `movq m64, %xmm` is `F3 0F 7E` (not `66 REX.W 0F 6E`), `movq %xmm, m64` is `66 0F D6` (not
  `66 REX.W 0F 7E`), `movq %xmm, %xmm` is `F3 0F 7E` (not `66 0F D6`, which the decoder also
  reads as `movq`); register-to-register SSE moves use the load form;
* the decoder reads at most 15 bytes (an instruction that would need more is invalid, SDM Vol. 2A
  chapter 2), and accepts a CS prefix and repeated `66` prefixes on `nop` only (so GNU `as`'s
  padding `nop`s decode, in either prefix order);
* the decoder reads `nop` (`90`) with a redundant REX prefix as a `nop` of the length consumed,
  `0F 1F /0` with a register operand (`nopl %eax`) as a `nop` too, `FF /6` and `8F /0` with a
  register operand as `push`/`pop` of that register, and rejects a 16-bit `bswap` (undefined in
  the SDM), as the encoder does;
* the decoder reads `87 /r` with the accumulator in r/m as `xchg r, acc` too, so every
  register-to-register `xchg` decodes to the canonical operand order;
* legacy prefixes are emitted in the order segment or `notrack` (`3E`, which GNU `as` also puts
  first, before `67`), `67`, `66`, `F0`, `F2`/`F3`; the decoder accepts any order. It reads `3E`
  only as `notrack` on an indirect `jmp`/`call` without a segment override (the encoder never
  emits a DS override), and rejects `lock bt` and `0F BA /0`–`/3`;
* branches to undefined symbols without a modifier: we emit `R_X86_64_PC32`, GNU `as` emits
  `R_X86_64_PLT32` for `call`/`jmp`/`jcc` (equivalent for a non-preemptible target); `sym@PLT`
  gets `R_X86_64_PLT32` from both.

## Rejection rules

`EncodeError` and the checker's three classes (`InstrCheckError`):

* **unsupported** (`EncodeError.unsupported`, `unsupportedExpr`): AVX (`v*`, `vzeroupper`),
  AVX-512 (including an FMA3 form with an operand among `%xmm16`–`%xmm31`, which GNU `as`
  encodes with EVEX), SHA, SSSE3 (`pshufb`, `palignr`), SSE4.1 (`pblendw`), `.align` padding (`nopalign`, a layout directive),
  short branches with an absolute symbolic displacement (see above), a near branch displacement
  with `@tpoff`/`@dtpoff`, a PC-relative modifier other than a TLS one outside a `%rip`-relative
  displacement or a branch
  target, a direct branch to a modifier other than `@PLT` (except `jmp`/`jcc @GOTPCREL`,
  unencodable), a `@GOTPCREL` displacement with an `%fs:`/`%gs:` override, a 64-bit `push` of a
  GOT slot, a `@gottpoff` load with an `%fs:`/`%gs:` override, `movsx`/`movzx`
  between operands of the same width (a discouraged alias of `mov` that GNU `as` accepts), and
  expressions that are not a single relocation, such as a label difference as an immediate
  (`btq $.Lb-.La, %rax`, whose value depends on the layout). GNU `as` accepts all of these.
* **featureDisabled**: `popcnt` (POPCNT), `lzcnt` (LZCNT/ABM), `tzcnt` (BMI1), `cmpxchg16b` (CX16),
  `adcx`/`adox` (ADX), `mulx`/`rorx`/`shlx`/`sarx`/`shrx` (BMI2), the FMA3 forms (`fma`).
* **unencodable** (every other error): `%ah`/`%bh`/`%ch`/`%dh` in an instruction needing REX
  (64-bit size, `r8`–`r15`, `spl`/`bpl`/`sil`/`dil`) (`%sil`… are fine and force a REX prefix);
  `%rsp` as an index; `%rip` with an index; 16/8-bit address sizes; two memory operands; 8-bit
  `lea`, `cmov`, `imul` (2/3 operands), `bsf`/`bsr`/`popcnt`/`lzcnt`/`tzcnt`, `shld`/`shrd`,
  `bt`/`bts`/`btr`/`btc`; 8- and 16-bit `adcx`/`adox`/`mulx`/`rorx`/`shlx`/`sarx`/`shrx`;
  8-bit `cbw`/`cwd`; 16-bit `bswap`; 32-bit `push`/`pop`/`leave`; `setcc` of non-byte size; `movzx` from 32 bits, other
  invalid extension widths; three-operand `imul` without an immediate (GNU 2.41 accepts it as an
  APX encoding); `lock` on a non-lockable instruction or a register destination (the decoder
  rejects these too); segment override
  on `lea`; immediates out of range (operand-size immediates of magnitude `2^w` or more, 64-bit operations
  other than `mov reg` signed 32-bit, `movabs` signed 64-bit, counts `[0, 255]`, the `pshufd` and `rorx` selectors `[-128, 255]`); displacements out of the signed 32-bit
  range (of magnitude `2^32` or more where only the low 32 bits count), except `moffs64` accumulator moves; constant branch displacements out of the
  chosen form's range; `nop` lengths outside 1–11; `ymm`/`zmm`/`xmm16`–`xmm31` and memory
  destinations in legacy SSE instructions; `notrack` on anything but an indirect `jmp`/`call`,
  or with a segment override (`notrackNotAllowed`); relocation modifiers in fields no relocation
  of theirs fills (a rel8 branch field takes none), `@gottpoff`, `@tlsgd` and `@tlsld` outside
  their psABI forms, and `jmp`/`jcc` to `sym@GOTPCREL` (`modifierField`, see *Relocation
  kinds*).

`checkInstr_ok_iff`: `checkInstr fs i bs movabs = .ok f ↔ encode i bs movabs = .ok f ∧ ∀ f ∈ features i, f ∈ fs`.
Each rejection class is exact too: `checkInstr_unsupported_iff` (`.unsupported e` iff `encode`
fails with `e` and `e.isUnsupported`), `checkInstr_unencodable_iff` (iff `encode` fails with `e`
and `!e.isUnsupported`) and `checkInstr_featureDisabled_iff` (iff `encode` succeeds and `f` is
the first feature of `features i` not in `fs`).

## The inverse theorem

`X86Asm.Decode.encode_resolve_decode` (`X86Asm/Decode/Inverse/Main.lean`):

```
encode i bs movabs = .ok f → f.resolve L pc R = .ok bytes →
  ∃ n', normalise L pc i bs movabs R = .ok n' ∧ decodeList bytes = .ok (n', bytes.length)
```

for every Kraken instruction `i`, branch size, `movabs` choice, layout `L`, address `pc` and
modifier resolution `R`; `checkInstr_resolve_decode` is the same for the checker. It depends only
on `propext`, `Classical.choice` and `Quot.sound`. The proof is in layers:

* `encodeNorm_resolve_decode`, the same statement after `lower`, from `encodeNorm_inverse`:
  every encoding `encodeNorm` produces satisfies `Inverse` (it decodes back from any contents of
  its relocated fields, with each constant displacement and immediate keeping its encoded value
  (the `Field.Holds` hypotheses), `Decodes`; every symbolic displacement and immediate is in a relocated field that
  measures it as `Value.eval` does and is wide enough for its canonical value, `FieldsOK`; and it
  is at most 15 bytes);
* `resolve_decode` (`Inverse/Resolve.lean`): from `Inverse` to resolution and decoding, through
  `Fragment.resolve`, each relocation kind's value and range, and `NormInstr.resolve`;
* the shared parts: prefixes, REX, ModRM, SIB, the six memory-operand shapes and their
  displacements (`Inverse/Parse.lean`, `Inverse/Operand.lean`), the instruction-wide checks and
  `done` (`Inverse/Frame.lean`), the immediates (`immZ`, `imm8s`, `immU8`, `relField`;
  `Inverse/Imm.lean`) and frames for ModRM, `plain` and register-in-opcode encodings
  (`Inverse/Arm.lean`);
* one theorem per accepting arm of `encodeBody` (`encodeBody_inverse` splits on all 70 arms; 69 use a per-form theorem, and the last, which always returns an error, is closed by contradiction):
  `Inverse/Alu.lean` (ALU, all forms), `Mov.lean` (`test`, `mov` with `moffs`, `movabs`, `B0`/`B8`,
  `C6`/`C7`), `Mov2.lean` (`movsx`/`movzx`/`movslq`, `lea`, `xchg`, `xadd`), `Group.lean`
  (`cmpxchg`, `cmpxchg16b`, group 3, `inc`/`dec`, `imul`, shifts, `shld`/`shrd`, bit tests, bit
  scans and counts, `bswap`, `cmov`, `set`), `Branch.lean` (relative and indirect branches,
  `ret`, `leave`, `push`/`pop`, `cbw`/`cwd`, `movs`/`stos` with `rep`, the operandless forms,
  every `nop` length, `prefetch`), `Sse.lean` (the legacy SSE moves, the packed and scalar
  operations with their `66`/`F3`/`F2` prefix (`sse_opP`), `pshufd`, `movd`/`movq`, and the
  conversions `cvtsi2ss`/`cvtsi2sd` (`inv_cvtsi2s`) and `cvttss2si`/`cvttsd2si`
  (`inv_cvtts2si`)) and `Bmi2.lean` (`adcx`/`adox`; and `mulx`, `rorx`, `shlx`/`sarx`/`shrx`
  through `inv_vex`, the frame for VEX encodings: `decode1_C4` reads the two VEX bytes into a
  decoding context whose REX bits are VEX's `W`, `R`, `X`, `B` (`vex_p1`, `vex_p2`), so the
  ModRM operand lemmas apply unchanged, and `regOfNum_vvvv` reads the `vvvv` register) and
  `Fma.lean` (the 24 FMA3 forms, `inv_fma`, through the same `inv_vex`: `vex_dec_fma` decodes
  the opcode `fmaOpcode op ord` back to `op` and `ord` (`fmaOfOpcode_fmaOpcode`), `W` to `ss` or
  `sd`, and `vvvv` to the xmm register `src2`).

No family is left unproved. What the theorem does not cover: `lower` is a part of `normalise`,
so the theorem says nothing about whether `normalise` is the intended reading of a Kraken
instruction. The round-trip test only checks consistency: it compares decoded bytes with
`normalise`, and both go through `lower`, so a wrong mnemonic or operand order in `lower` would
pass it. The intended reading is checked, on sampled inputs, by the encoding oracle's comparison
with GNU `as` and `objdump`. Resolution's faithfulness to the linker (each relocation's formula
and overflow range) is the specification in `Encode/Resolve.lean`. Neither the inverse theorem
nor the encoding oracle validates it systematically against a linker: the oracle applies
`Fragment.resolve` to both our fixups and `as`'s relocation records, so it checks the relocation
metadata (symbol, type, addend, offset) and agreement with `normalise`, not the linker's
arithmetic. The overflow ranges have spot checks only: GNU `ld` probes recorded in
`Encode/Resolve.lean`, and the PC16/PC8 boundary tests in `tests/Encoding/Unit.lean`.

## Tests

* `lake test`: exact bytes for ~170 representative forms (`tests/Encoding/Unit.lean`, including
  the bit tests, ADX and BMI2, scalar SSE and the conversions, FMA3, `notrack` and each relocation modifier with `as`'s bytes and relocations);
  decoder, resolver and range edge cases; the three-way classification of every rejection
  sample; and the round trip above on all generated instances (quick mode, ~28k), with two
  symbol layouts and values for every modifier.
* The instances (`tests/Encoding/Cases.lean`) are generated without consulting the encoder: the
  only invalid candidates the generator produces are high-byte/REX conflicts, which
  `highByteConflict` decides from the instruction's AT&T spelling (SDM Vol. 2A, §2.2.1.2), and
  every other instance must encode, or the round trip and the oracle fail. In quick mode,
  operand pairs walk the second list with a stride coprime to its length, so every boundary and
  random value occurs. Random values take 64 bits from the generator (two draws of its high
  32 bits), so they cover ranges up to 2^64 wide, such as `movabs` immediates and `moffs`
  addresses.
* `tests/encoding-oracle.sh [quick|large] [SEED]` (`tests/EncodingOracle.lean`) prints every
  instance with Kraken's AT&T printer (which spells the SDM's multi-byte `nop`s, `leavew`,
  `addr32`, `%eip`, `.`-relative branch targets and `sym@MOD`), or with an explicit GNU `as`
  spelling where Kraken's doesn't say which encoding is meant (`movabsq` for the `movabs`
  request; the 10- and 11-byte `nop`s as `{disp32} cs nopw 0(%rax,%rax,1)`, with a `.byte 0x66`
  before it for 11, which `as` emits with the prefixes in another order, so they are checked as
  alternatives), assembles with `as --fatal-warnings`, and checks each instance:
  - **bytes**: ours (local labels resolved at `as`'s addresses) equal `as`'s, or are a documented
    alternative (`knownAlt`, the self-`xchg` above: exactly the listed bytes on both sides), or
    else both decode with our decoder to the same instruction, with branch displacements and
    `%rip`-relative operands that name a symbol compared by their targets (a constant `%rip`
    displacement is relative to each encoding's own end, so it is compared as written) (so a near `jcc` to a local label, which `as`
    relaxes to the short form, is checked too, as would be two SSE move forms of different
    lengths with a `%rip`-relative operand). The ADX and BMI2 forms, the legacy SSE operations
    (packed and scalar) and conversions, and the FMA3 forms have no such fallback (`exactRequired`): their bytes must equal `as`'s, unless the object writer refuses the
    instance as a documented length difference (`asLengthDiffers`);
  - **relocations** (`readelf -rW`): same symbol, type and addend (measured from the field's
    end), at the same offsets when the bytes are identical; and, fully resolved with the
    external symbols placed at addresses the fields can hold and values for the modifiers (GOT
    slots and PLT entries near the instance, TLS offsets), our bytes with our fixups and
    `as`'s bytes with its relocations both decode to `normalise` (branch and `%rip` targets),
    which checks every fixup's and relocation's offset against the field it fills in its own
    encoding;
  - **text path** (`objdump -drz`): our bytes and fixups are written out as `.byte` and `.reloc`
    and assembled. `objdump` must show each instance of both objects as exactly one instruction,
    and that instruction must match the original instance (`tests/Encoding/Objdump.lean`, which
    parses `objdump`'s AT&T text: the mnemonic up to its size suffix, `lock`/`rep`/`notrack`, every
    register by name and width, immediates, memory operands with segment, displacement, base,
    index and scale at the address size, branch targets as addresses, and for operands from an
    undefined symbol a relocation against it); `as`'s object is exempt only for the documented
    alternatives, whose `as` bytes are a different instruction (`nop`). The two disassemblies
    must agree in text and relocations, with relocation offsets compared only where the bytes
    are identical (the documented alternatives in their listed texts).
  `as` must reject every unencodable sample (including every generated high-byte/REX conflict)
  and accept the feature-gated and unsupported ones. Quick mode (CI) has ~28k instances, large
  mode (nightly, seed = run number) ~1.40M, with every register combination in each family. The
  FMA3 forms are ~4.6k of the quick instances (~110k in large mode; 192 per form in quick mode:
  every xmm register in each position, the eight low/high combinations of the three positions,
  every memory sample at both address sizes, and the `@GOTPCREL`/`@PLT` roles of `memUses`), all
  byte-identical to `as`.
* The modifier families put `@GOTPCREL` in every role (so all three GOT kinds occur; a 16-bit
  `push` in place of the unsupported 64-bit one), and `@PLT` in the same roles, at both address
  sizes (no `@GOTPCREL` with a segment override); `@gottpoff`, `@tlsgd` and `@tlsld` in their
  psABI forms, with and without an addend, into several registers (`memUses`); `@GOTPCREL` of a symbol the file defines (`i_0`) and
  `@PLT` of one nearby (the instance's own label `SELF`, renamed `i_k`, which is nonzero and
  differs between the two layouts, and which a `jmp` reaches in rel8, so that `as` emits `EB`;
  and the label `PREV` of the instance before, renamed `i_{k-1}`, so that a resolution that
  used the instruction's own address instead of the label's fails):
  `as` keeps the GOT relocation but resolves `i_k@PLT` (same section) with none, so
  `compare` resolves the plain and `@PLT` references to defined labels itself, with `i_k@PLT`
  at `i_k`, and the text check expects a relocation for every other modifier (and, as for any
  `%rip` operand naming a local label, checks each object's displacement against the instance
  in its own layout rather than the two texts against each other);
  two modifier fixups in one instruction (`movq $tls@tpoff, slot@GOTPCREL(%rip)`, whose second
  relocation `objdump -w` prints on a continuation line, which `parseObjdump` attributes to the
  instruction before it); `@PLT` branch targets with addends, including `far@PLT-2^63` (addend
  `2^63-4` after wrapping, with `far@PLT` placed `2^63` bytes away so the field reaches); and
  `@tpoff`/`@dtpoff` in absolute, based and index-only displacements, sign-extended immediates
  and `movabs`. The unencodable samples include `jmp sym@GOTPCREL` and the TLS modifiers in SSE
  and VEX instructions, and the unsupported ones (which `as` must accept) `%fs:`/`%gs:` GOT
  loads (64- and 16-bit, with an addend), stores and indirect calls, 64-bit pushes of a GOT slot
  and `%fs:`/`%gs:` `@gottpoff` loads. `unencodable246` holds the TLS forms only `as` 2.46
  rejects (2.41 accepts them: `adcx`, `lea` with `@gottpoff`, 32-bit loads, stores, `(%eip)`,
  `leaq sym@tlsgd(%rip), %rax`, SSE, VEX and FMA3 forms with `@tlsgd`, branches, ...); the oracle
  checks that the checker refuses every unencodable sample, and that `as` rejects those of
  `unencodable246` when it is 2.46 or later (with 2.41 it reports them unchecked).
* The text check keeps the address size
  of an absolute address: at 32 bits `objdump` must show `disp(,%eiz,1)` or (for `as`'s
  `moffs32`) `addr32`, with a 32-bit address; at 64 bits neither, with the 64-bit address.
  Only branches whose `.rel` displacement is an unanchored symbol are round-tripped but not
  given to `as` (Kraken prints `jmp .+5+sym`, which `as` rejects); constant `.rel`
  displacements are checked (`jmp .+k`, short where it fits as `as` chooses).
* Branch distances: `jmp`/`call SELF+k` for `k` at and around the rel8 limits (`-126…-129`,
  `128…131`), small values, and random forward and backward distances up to `2^20`, with
  `jmp`'s form the one GNU `as` picks; `objdump`'s target address must be the instance's. (`jcc`
  takes only a label in Kraken, so it is checked at its own label, short and near; it shares the
  displacement code with `jmp`.)
* `X86Asm/Decode/Proofs.lean` proves `Inverts` (`encodeNorm` accepts the normalised
  instruction, emits no fixups, and `decodeList` of its bytes gives back the instruction and its
  length) for `jcc`, `jmp` and `call` to every in-range constant displacement in both branch
  forms, for the instructions without operands (including `nop` of every length), and for
  `push`/`pop` of every register at both operand sizes. The full inverse, for every family and
  through `lower` and resolution, is `encode_resolve_decode` (*The inverse theorem*); the
  round-trip test and the oracle keep checking it, and `normalise` itself, on generated
  instances.
