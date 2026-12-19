/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.X64.OmniSemantics
public import X86Asm.Feasibility.Float

/-!
# Stepping scalar SSE, with register and memory sources

Read-after-write lemmas for the vector register file and one stepping lemma per scalar SSE form a
compiler selects, for a client doing symbolic execution. This module imports only Kraken and
`X86Asm.Feasibility.Float` (and through it `X86Asm.Feasibility.ConstPool` and lean-hardware-float), not
the builtins: `X86Asm.Step` and `X86Asm.Builtin.SseStep` import it and re-export its lemmas.

Each stepping lemma steps the instruction at index `k` of any program `p`, with symbolic
registers, as `X86Asm.Step` does: from the continuation's `Eventually` at the state after the
instruction (`p.toExecutable.addrOf (k + 1)`) it concludes `Eventually` at index `k`. The state
after the step is written with `RegZmms.set512`, `Reg64s.set64`, a record update of `status` or
`dmem`, `legacyLow` (a legacy scalar write: the low `n` bits of `%zmm{d}` replaced, bits 511:n
kept), `BitVec.replaceLow` (bits 127:0 replaced, 511:128 kept), and the lean-hardware-float function
Kraken uses (`X86Float.F32.add`, `X86Float.F64.cvtt64`, …) on the lanes read with
`F32`/`F64.ofBits` and written back with `toBits` (`toBitVec` for an integer), in the default environment:
exceptions masked, the arithmetic, `cvtsd2ss` and `cvtsi2s*` rounding to nearest even, and
`cvttss2si`/`cvttsd2si` truncating toward zero whatever the rounding mode (`1.75` converts to
`1`), and giving the integer indefinite value (`0x80000000`, or `0x8000000000000000` for a
64-bit destination) for a NaN, an infinity or a result out of range; Kraken does not model MXCSR. A scalar lane is read as
`lane s.zmms r n`.

Every memory form is at 64-bit address size (`sseI`, `.avx .W64 .W128`): the address-size
prefixed forms (`.avx .W32 .W128`, e.g. `addsd 16(%eax), %xmm0`, whose address Kraken truncates
to 32 bits before zero-extending it) are not covered. Each rule steps `p.toExecutable`, which
resolves no symbol; `X_linked R` steps the executable linked against `R`
(`p.toExecutable.withResolver R`, as `LRuns` does), its memory operands at `eaL R p k s a`
(`eaAt` under `R`) rather than `ea p k s a`.

Each form also has an effect equation `…_interp`: `Directive.interp` of the instruction, for any
`Labels` and `SymbolResolver` instances, span `q` and continuations, as an effect tree that keeps
Kraken's access checks: `require_exec_access q`, then for a memory operand
`Kraken.require_access .require_read_access (eaAt q s a) n.bytes` (a load) or
`.require_write_access` (a store), then `next` of the state after the step. A memory form also
has `…_interp_raw`, which holds whatever the memory: after the access check comes Kraken's
lookup (`loadCont`/`storeCont`, ending in `nonmem_load`/`nonmem_store` if the bytes are not
mapped), so a refused access is seen to fault without knowing the memory; `…_interp` is derived
from it with the bytes mapped. A client whose predicate on effect trees tells permission faults
from successful steps uses these, with `step_instr` (`Executable.step` at an instruction of a
program is its `Directive.interp`) or `step_instr_withResolver` (the same for
`p.toExecutable.withResolver R`, a linked executable, interpreting with `R`); the `Eventually`
lemmas are derived from them.

A memory operand `.mem a` is at `eaAt q s a`, or `ea p k s a` for the directive at index `k`
(its linear address; `eaAt_baseDisp`/`ea_baseDisp` evaluate `disp(%r)`, e.g. `disp(%rsp)`). The
access is `n.bytes` bytes from there. Kraken's `require_access` checks the span
`[addr, addr + n.bytes)` as one effect when it ends at or below 2^64 (`require_access_of_le`), and
otherwise as two, `[addr, 2^64)` then `[0, addr + n.bytes - 2^64)` (`require_access_of_lt`), for
loads and stores alike. The hypothesis `Mem.loadInt s.dmem (ea p k s a) n.bytes = some i` says the
bytes are mapped and hold `i`; the value read is `BitVec.ofInt n.bits i`. From a separating
conjunct `s.dmem =⋆ Eq (bs.At (ea p k s a)) ⋆ F`, `bs.length = n.bytes` and `n.bytes ≤ 2 ^ 64`
(its premise on the span's size for 64-bit memory; `by decide` for the SSE widths),
`Mem.loadInt_sep` gives it with `i = Int.ofBytes bs`. A store needs the span mapped (`Mem.loadInt … = some j`) and
leaves `Mem.storeInt s.dmem (ea p k s a) n.bytes v.toInt`. Under `Effects.All` (the `Eventually`
lemmas) the access checks pass straight through (`Kraken.Effects.All_require_read_access`).

Every form leaves the flags unchanged except `ucomis*`, which sets them.
-/

open Kraken (WellFormedLayout Labels label!)
open X86Asm.Feasibility.Float (legacyLow take_get_xmm setLegacyLow)

@[expose] public section

namespace X86Asm

/-- The low `n` bits of `%zmm{r}`: the scalar lane of a `float` (`n = 32`) or `double` (64). -/
abbrev lane (z : RegZmms) (r : RegMm) (n : Nat) : BitVec n := (z.get512 r).extractLsb' 0 n

/-! ## Registers -/

namespace Regs

theorem get64_set64_self (r : Reg64s) (x : Reg64) (v : BitVec 64) :
    (r.set64 x v).get64 x = v := by
  cases x <;> rfl

theorem get64_set64_ne (r : Reg64s) {x y : Reg64} (v : BitVec 64) (h : y ≠ x) :
    (r.set64 x v).get64 y = r.get64 y := by
  cases x <;> cases y <;> first | exact absurd rfl h | rfl

theorem get64_set64 (r : Reg64s) (x y : Reg64) (v : BitVec 64) :
    (r.set64 x v).get64 y = if y = x then v else r.get64 y := by
  split
  · subst_vars; exact get64_set64_self ..
  · exact get64_set64_ne _ _ ‹_›

theorem get512_set512_self (z : RegZmms) (r : RegMm) (v : BitVec 512) :
    (z.set512 r v).get512 r = v := by
  cases r <;> rfl

theorem get512_set512_ne (z : RegZmms) {r r' : RegMm} (v : BitVec 512) (h : r' ≠ r) :
    (z.set512 r v).get512 r' = z.get512 r' := by
  cases r <;> cases r' <;> first | exact absurd rfl h | rfl

theorem get512_set512 (z : RegZmms) (r r' : RegMm) (v : BitVec 512) :
    (z.set512 r v).get512 r' = if r' = r then v else z.get512 r' := by
  split
  · subst_vars; exact get512_set512_self ..
  · exact get512_set512_ne _ _ ‹_›

/-- A legacy-SSE write of `v` to `%xmm{r}` (`RegZmms.setLegacy`): bits 127:0 of `%zmm{r}`
become `v`, bits 511:128 are kept. -/
theorem setLegacy_xmm (z : RegZmms) (r : RegMm) (v : BitVec 128) :
    z.setLegacy (.xmm r) v = z.set512 r ((z.get512 r).replaceLow v) := rfl

theorem get512_setLegacy_self (z : RegZmms) (r : RegMm) (v : BitVec 128) :
    (z.setLegacy (.xmm r) v).get512 r = (z.get512 r).replaceLow v :=
  get512_set512_self ..

theorem get512_setLegacy_ne (z : RegZmms) {r r' : RegMm} (v : BitVec 128) (h : r' ≠ r) :
    (z.setLegacy (.xmm r) v).get512 r' = z.get512 r' :=
  get512_set512_ne _ _ h

/-- `MachineData.setAvxLegacyReg` on `%xmm{r}`: only `%zmm{r}` changes. -/
theorem setAvxLegacyReg_xmm (s : MachineData) (r : RegMm) (v : BitVec 128) :
    s.setAvxLegacyReg (.xmm r) v =
      { s with zmms := s.zmms.set512 r ((s.zmms.get512 r).replaceLow v) } := rfl

theorem get512_setAvxLegacyReg_self (s : MachineData) (r : RegMm) (v : BitVec 128) :
    (s.setAvxLegacyReg (.xmm r) v).zmms.get512 r = (s.zmms.get512 r).replaceLow v :=
  get512_set512_self ..

theorem get512_setAvxLegacyReg_ne (s : MachineData) {r r' : RegMm} (v : BitVec 128)
    (h : r' ≠ r) : (s.setAvxLegacyReg (.xmm r) v).zmms.get512 r' = s.zmms.get512 r' :=
  get512_set512_ne _ _ h

/-- Bits 127:0 after a legacy write are the value written. -/
theorem replaceLow_lo128 (o : BitVec 512) (v : BitVec 128) :
    (o.replaceLow v).extractLsb' 0 128 = v := by
  rw [Feasibility.ConstPool.replaceLow_512 _ _ rfl]
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_setWidth, Nat.zero_add]
  rw [BitVec.getLsbD_append]
  simp [hi, show i < 512 by omega]

/-- Bits 511:128 after a legacy write are kept. -/
theorem replaceLow_hi128 (o : BitVec 512) (v : BitVec 128) :
    (o.replaceLow v).extractLsb' 128 384 = o.extractLsb' 128 384 :=
  Feasibility.ConstPool.replaceLow_hi o v

/-- The lane of a register just written by a scalar operation (`legacyLow`). -/
theorem lane_set512_legacyLow (z : RegZmms) (r : RegMm) (o : BitVec 512) {n : Nat}
    (v : BitVec n) (hn : n ≤ 128) : lane (z.set512 r (legacyLow o v)) r n = v := by
  rw [lane, get512_set512_self]
  exact Feasibility.Float.legacyLow_lo o v hn

/-- The lane of a register just loaded (`movss`/`movsd` from memory, `movd`/`movq`): bits
127:0 replaced by `v` zero-extended. -/
theorem lane_set512_replaceLow (z : RegZmms) (r : RegMm) (o : BitVec 512) {n : Nat}
    (v : BitVec n) (hn : n ≤ 128) :
    lane (z.set512 r (o.replaceLow (v.zeroExtend 128))) r n = v := by
  rw [lane, get512_set512_self, Feasibility.ConstPool.replaceLow_512 _ _ rfl]
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_setWidth, Nat.zero_add]
  rw [BitVec.getLsbD_append]
  simp [hi, show i < 128 by omega, show i < 512 by omega]

/-- Another register's lane is unchanged. -/
theorem lane_set512_ne (z : RegZmms) {r r' : RegMm} (v : BitVec 512) (n : Nat) (h : r' ≠ r) :
    lane (z.set512 r v) r' n = lane z r' n := by
  rw [lane, lane, get512_set512_ne _ _ h]

/-- A read of the low `w` bits of a register. -/
theorem get_low (r : Reg64s) (x : Reg64) (w : Width) :
    r.get (.low x w) = (r.get64 x).setWidth w.bits := by
  simp only [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop]
  ext i hi
  simp

/-- A 32-bit register write zero-extends. -/
theorem set_low32 (r : Reg64s) (x : Reg64) (v : BitVec 32) :
    r.set (.low x .W32) v = r.set64 x (v.zeroExtend 64) := rfl

/-- A 64-bit register write replaces the register. -/
theorem set_low64 (r : Reg64s) (x : Reg64) (v : BitVec 64) :
    r.set (.low x .W64) v = r.set64 x v := rfl

end Regs

open Regs

/-! ## Memory operands -/

namespace Step

/-- The linear address that the memory operand `a` of the directive at index `k` of `p` names
in state `s` (64-bit address size; a `%rip`-relative operand is relative to the end of the
directive). -/
abbrev ea (p : _root_.Program) [Kraken.Layout p] (k : Nat) (s : MachineData) (a : AddrExpr) : BitVec 64 :=
  @MachineData.linear ⟨.W64⟩ s a.seg
    (@AddrExpr.interp p.toExecutable.labels _ ⟨.W64⟩ a s.regs
      ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩)

/-- The operand `d(%r)`: base register `r`, no index, displacement `d`, no segment. With
`r = .rsp` it is a stack slot `d(%rsp)`. -/
abbrev baseDisp (r : Reg64) (d : Int64) : AddrExpr :=
  { base := some (.reg r), idx := none, disp := .int64 d, seg := none }

/-- The address of `d(%r)` is `%r + d` (mod 2^64). -/
theorem ea_baseDisp (p : _root_.Program) [Kraken.Layout p] (k : Nat) (s : MachineData) (r : Reg64) (d : Int64) :
    ea p k s (baseDisp r d) = s.regs.get64 r + d.toBitVec := by
  simp only [ea, AddrExpr.interp, MachineData.linear, ConstExpr.interp!,
    BitVec.toAddressSize, BitVec.take, Width.bits, BitVec.signed]
  rw [Int.add_zero, BitVec.ofInt_add, BitVec.ofInt_toInt, show d.toInt = d.toBitVec.toInt from rfl, BitVec.ofInt_toInt]
  have e : (s.regs.get64 r).extractLsb' 0 64 = s.regs.get64 r := by ext i hi; simp
  rw [e]
  simp

/-! ## Access checks

Kraken checks a `n`-byte access at `addr` with `Kraken.require_access`: one
`require_read_access`/`require_write_access` effect for the span `[addr, addr + n)` when it ends
at or below 2^64 (`require_access_of_le`), and otherwise two, `[addr, 2^64)` and then
`[0, addr + n - 2^64)` (`require_access_of_lt`), for loads and stores alike. The `_interp`
equations below keep `Kraken.require_access` as Kraken produces it. -/

/-- An access whose span ends at or below 2^64 is one check of `[addr, addr + bytes)`. -/
theorem require_access_of_le {access : Std.Rco Kraken.AddressBound → (Unit → Effects) → Effects}
    {addr : BitVec 64} {bytes : UInt64} {ok : Unit → Effects}
    (h : addr.toNat + bytes.toNat ≤ 2 ^ 64) :
    Kraken.require_access access addr bytes ok =
      access ⟨⟨addr.toNat, by unfold UInt64.size; omega⟩,
        ⟨addr.toNat + bytes.toNat, by unfold UInt64.size; omega⟩⟩ ok := by
  unfold Kraken.require_access
  rw [dite_eq_left_of_eq_true (eq_true (by unfold UInt64.size; exact h))]
  rfl

/-- An access whose span crosses 2^64 is two checks, of `[addr, 2^64)` and then of
`[0, addr + bytes - 2^64)`. -/
theorem require_access_of_lt {access : Std.Rco Kraken.AddressBound → (Unit → Effects) → Effects}
    {addr : BitVec 64} {bytes : UInt64} {ok : Unit → Effects}
    (h : 2 ^ 64 < addr.toNat + bytes.toNat) :
    Kraken.require_access access addr bytes ok =
      access ⟨⟨addr.toNat, by unfold UInt64.size; omega⟩, ⟨2 ^ 64, by unfold UInt64.size; omega⟩⟩
        fun _ => access ⟨⟨0, by unfold UInt64.size; omega⟩,
          ⟨addr.toNat + bytes.toNat - 2 ^ 64,
            by have := bytes.toNat_lt_size; have := addr.isLt; unfold UInt64.size at *; omega⟩⟩
          ok := by
  unfold Kraken.require_access
  rw [dite_eq_right_of_eq_false (eq_false (by
    show ¬ (addr.toNat + bytes.toNat ≤ UInt64.size); unfold UInt64.size; omega))]
  rfl

/-- What Kraken does for a `w`-bit load at `addr` once read permission is granted: the value
`BitVec.ofInt w.bits i` if memory there is mapped and holds `i`, otherwise `nonmem_load`. -/
def loadCont (s : MachineData) (addr : BitVec 64) (w : Width)
    (ret : BitVec w.bits → MachineData → Effects) : Effects :=
  match Mem.loadInt s.dmem addr w.bytes with
  | some i => ret (BitVec.ofInt w.bits i) s
  | none => .nonmem_load s.dmem addr w.bits fun v dmem => ret v { s with dmem }

/-- What Kraken does for a `w`-bit store of `v` at `addr` once write permission is granted: the
store if memory there is mapped, otherwise `nonmem_store`. -/
def storeCont (s : MachineData) (addr : BitVec 64) (w : Width) (v : BitVec w.bits)
    (ret : MachineData → Effects) : Effects :=
  match Mem.loadInt s.dmem addr w.bytes with
  | some _ => ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }
  | none => .nonmem_store s.dmem addr v fun dmem => ret { s with dmem := dmem }

/-- A load: the read access check of its span, whatever the memory, then `loadCont`. -/
theorem load_raw (s : MachineData) (addr : BitVec 64) (w : Width)
    (ret : w.type → MachineData → Effects) :
    s.load addr w ret =
      Kraken.require_access .require_read_access addr (UInt64.ofNat w.bytes)
        (fun _ => loadCont s addr w ret) := rfl

/-- A store: the write access check of its span, whatever the memory, then `storeCont`. -/
theorem store_raw (s : MachineData) (addr : BitVec 64) (w : Width) (v : w.type)
    (ret : MachineData → Effects) :
    s.store addr v ret =
      Kraken.require_access .require_write_access addr (UInt64.ofNat w.bytes)
        (fun _ => storeCont s addr w v ret) := rfl

theorem loadCont_of {s : MachineData} {addr : BitVec 64} {w : Width} {i : Int}
    {ret : BitVec w.bits → MachineData → Effects} (hm : Mem.loadInt s.dmem addr w.bytes = some i) :
    loadCont s addr w ret = ret (BitVec.ofInt w.bits i) s := by
  simp only [loadCont, hm]

theorem storeCont_of {s : MachineData} {addr : BitVec 64} {w : Width} {v : BitVec w.bits}
    {j : Int} {ret : MachineData → Effects} (hm : Mem.loadInt s.dmem addr w.bytes = some j) :
    storeCont s addr w v ret = ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt } := by
  simp only [storeCont, hm]

/-- A load of `w` bits from mapped memory holding `i`: the read access check of its span, then
the value `BitVec.ofInt w.bits i`. -/
theorem load_eq {s : MachineData} {addr : BitVec 64} {w : Width} {i : Int}
    {ret : w.type → MachineData → Effects} (hm : Mem.loadInt s.dmem addr w.bytes = some i) :
    s.load addr w ret =
      Kraken.require_access .require_read_access addr (UInt64.ofNat w.bytes)
        (fun _ => ret (BitVec.ofInt w.bits i) s) := by
  rw [load_raw, loadCont_of hm]

/-- A store of `w` bits to mapped memory: the write access check of its span, then the store. -/
theorem store_eq {s : MachineData} {addr : BitVec 64} {w : Width} {v : w.type} {j : Int}
    {ret : MachineData → Effects} (hm : Mem.loadInt s.dmem addr w.bytes = some j) :
    s.store addr v ret =
      Kraken.require_access .require_write_access addr (UInt64.ofNat w.bytes)
        (fun _ => ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }) := by
  rw [store_raw, storeCont_of hm]

/-- The low 32 bits of `%xmm{r}` are its `float` lane. -/
theorem take_get_xmm32 (z : RegZmms) (r : RegMm) : (z.get (AvxReg.xmm r)).take 32 = lane z r 32 :=
  take_get_xmm z r 32 (by decide)

/-- The low 64 bits of `%xmm{r}` are its `double` lane. -/
theorem take_get_xmm64 (z : RegZmms) (r : RegMm) : (z.get (AvxReg.xmm r)).take 64 = lane z r 64 :=
  take_get_xmm z r 64 (by decide)

/-- A load of `w` bits from mapped memory holding `i`. -/
theorem all_load {s : MachineData} {addr : BitVec 64} {w : Width} {i : Int}
    {ret : w.type → MachineData → Effects} {post : MachineState → Prop}
    (hm : Mem.loadInt s.dmem addr w.bytes = some i)
    (h : (ret (BitVec.ofInt w.bits i) s).All post) :
    (s.load addr w ret).All post := by
  rw [load_eq hm, Kraken.Effects.All_require_read_access]
  exact h

/-- A store of `w` bits to mapped memory. -/
theorem all_store {s : MachineData} {addr : BitVec 64} {w : Width} {v : w.type} {j : Int}
    {ret : MachineData → Effects} {post : MachineState → Prop}
    (hm : Mem.loadInt s.dmem addr w.bytes = some j)
    (h : (ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }).All post) :
    (s.store addr v ret).All post := by
  rw [store_eq hm, Kraken.Effects.All_require_write_access]
  exact h

/-- A legacy SSE instruction at 64-bit address size. -/
abbrev sseI (o : AvxOperation .W128) : _root_.Directive := .instr (.avx .W64 .W128 o)

/-! ## Effect equations

For any `Labels` and `SymbolResolver` instances (those of any executable, e.g.
`I.exe.labels`/`I.exe.resolver`), any span `q` of the directive and any continuations, each
`_interp` lemma gives `Directive.interp` of one form as an effect tree: Kraken's
`require_exec_access q`, then, for a memory operand, `Kraken.require_access` with the
operand's span, then `next` of the state after the instruction. For a memory operand there are
two: `X_interp_raw` holds whatever the memory, with Kraken's lookup (`loadCont`/`storeCont`,
which can end in `nonmem_load`/`nonmem_store`) after the access check, and `X_interp`, derived
from it, assumes the operand's bytes are mapped (`hm`). `step_instr` (and
`step_instr_withResolver`, for a linked executable) turns
`Executable.step` at an instruction of a program into its `Directive.interp`. These are the
equations for a client whose predicate on effect trees distinguishes access faults from
successful steps; the `Eventually` lemmas below are derived from them. -/

/-- The linear address of the memory operand `a` in a directive spanning `q` (64-bit address
size). `ea p k s a` is this address for the directive at index `k` of `p`. -/
abbrev eaAt [Labels] [SymbolResolver] (q : Std.Rco Int64) (s : MachineData) (a : AddrExpr) :
    BitVec 64 :=
  @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs q)

/-- The address of `d(%r)` is `%r + d` (mod 2^64), in any directive. -/
theorem eaAt_baseDisp [Labels] [SymbolResolver] (q : Std.Rco Int64) (s : MachineData) (r : Reg64)
    (d : Int64) : eaAt q s (baseDisp r d) = s.regs.get64 r + d.toBitVec := by
  simp only [eaAt, AddrExpr.interp, MachineData.linear, ConstExpr.interp!,
    BitVec.toAddressSize, BitVec.take, Width.bits, BitVec.signed]
  rw [Int.add_zero, BitVec.ofInt_add, BitVec.ofInt_toInt, show d.toInt = d.toBitVec.toInt from rfl,
    BitVec.ofInt_toInt]
  have e : (s.regs.get64 r).extractLsb' 0 64 = s.regs.get64 r := by ext i hi; simp
  rw [e]
  simp

/-- One step of `Executable.step` at the `k`-th directive of `p`, an instruction `i`: its
`Directive.interp`, spanning `[addrOf k, addrOf (k + 1))`, continuing at `addrOf (k + 1)`. -/
theorem step_instr {p : _root_.Program} [l : WellFormedLayout p] {k : Nat} {i : Instr}
    (hk : p[k]? = some (.instr i)) (s : MachineData) (ret : MachineState → Effects) :
    Executable.step p.toExecutable ⟨s, p.toExecutable.addrOf k⟩ ret =
      (letI := p.toExecutable.labels; letI := p.toExecutable.resolver
       Directive.interp (.instr i) s ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
         (fun s' => ret ⟨s', p.toExecutable.addrOf (k + 1)⟩) (fun a s' => ret ⟨s', a⟩)) := by
  have hz : 0 < l.size k := by
    simp only [Kraken.Layout.size, hk]
    exact l.instrSize_pos k
  have hc : p.toExecutable.program[k]? = some {directive := .instr i, size := l.size k} := by
    simp [Kraken.Layout.apply_getElem?, hk]
  have hsucc : p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k + Int64.ofNat (l.size k) :=
    p.toExecutable.addrOf_succ hc
  unfold Executable.step
  dsimp only
  erw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
    (Kraken.Program.directivesAtAddress_addrOf p hk hz)]
  rw [hsucc]
  rfl

/-- `step_instr` for the executable linked against `R` (`p.toExecutable.withResolver R`, the
layout unchanged): the directive is interpreted with `R`'s symbol values, so a relocated operand
has its linked address. -/
theorem step_instr_withResolver (R : SymbolResolver) {p : _root_.Program} [l : WellFormedLayout p]
    {k : Nat} {i : Instr} (hk : p[k]? = some (.instr i)) (s : MachineData)
    (ret : MachineState → Effects) :
    Executable.step (p.toExecutable.withResolver R) ⟨s, p.toExecutable.addrOf k⟩ ret =
      (letI := p.toExecutable.labels; letI := R
       Directive.interp (.instr i) s ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
         (fun s' => ret ⟨s', p.toExecutable.addrOf (k + 1)⟩) (fun a s' => ret ⟨s', a⟩)) := by
  have hz : 0 < l.size k := by
    simp only [Kraken.Layout.size, hk]
    exact l.instrSize_pos k
  have hc : p.toExecutable.program[k]? = some {directive := .instr i, size := l.size k} := by
    simp [Kraken.Layout.apply_getElem?, hk]
  have hsucc : p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k + Int64.ofNat (l.size k) :=
    p.toExecutable.addrOf_succ hc
  unfold Executable.step
  dsimp only
  rw [Kraken.Executable.labels_withResolver, Kraken.Executable.directivesAtAddress_withResolver,
    Kraken.Executable.resolver_withResolver]
  erw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
    (Kraken.Program.directivesAtAddress_addrOf p hk hz)]
  rw [hsucc]
  rfl

section Interp

variable {_L : Labels} {_R : SymbolResolver} {s : MachineData} {q : Std.Rco Int64}
  {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}

/-- The effects of a scalar SSE operation `o` on registers (`ho`, as in `scalarNM`). -/
theorem scalarNM_interp {n m : Width} {o : AvxOperation .W128} {d x : RegMm}
    (f : BitVec m.bits → BitVec n.bits → BitVec m.bits)
    (ho : ∀ [Labels] [SymbolResolver] (q : Std.Rco Int64) (st : MachineData)
        (next : MachineData → _root_.Effects),
      @AvxOperation.interp _ _ ⟨.W64⟩ .W128 o q st next =
        @MachineData.sseScalar _ _ ⟨.W64⟩ st n m (.xmm d) (.avx (.xmm x)) f q next) :
    Directive.interp (sseI o) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (f (lane s.zmms d m.bits) (lane s.zmms x n.bits))) } := by
  simp only [Directive.interp, Instr.interp, ho, MachineData.sseScalar, AvxRegOrMem.interpScalar,
    MachineData.setAvxLegacyReg, setLegacyLow]
  have hb : n.bits ≤ 128 := by cases n <;> decide
  have hb' : m.bits ≤ 128 := by cases m <;> decide
  rw [take_get_xmm _ _ _ hb, take_get_xmm _ _ _ hb']

/-- The effects of a scalar SSE operation `o` with a memory source, whatever the memory: the
read access check of its span, then Kraken's lookup (`loadCont`). -/
theorem scalarMem_interp_raw {n m : Width} {o : AvxOperation .W128} {d : RegMm} {a : AddrExpr}
    (f : BitVec m.bits → BitVec n.bits → BitVec m.bits)
    (ho : ∀ [Labels] [SymbolResolver] (q : Std.Rco Int64) (st : MachineData)
        (next : MachineData → _root_.Effects),
      @AvxOperation.interp _ _ ⟨.W64⟩ .W128 o q st next =
        @MachineData.sseScalar _ _ ⟨.W64⟩ st n m (.xmm d) (.mem a) f q next) :
    Directive.interp (sseI o) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) (UInt64.ofNat n.bytes) fun _ =>
          loadCont s (eaAt q s a) n fun v s' =>
            next { s' with
              zmms := s'.zmms.set512 d (legacyLow (s'.zmms.get512 d)
                (f (lane s'.zmms d m.bits) v)) } := by
  have hb' : m.bits ≤ 128 := by cases m <;> decide
  simp only [Directive.interp, Instr.interp, ho, MachineData.sseScalar, AvxRegOrMem.interpScalar,
    RegOrMem.interp, load_raw, MachineData.setAvxLegacyReg, setLegacyLow, take_get_xmm _ _ _ hb']

/-- The effects of a scalar SSE operation `o` with a memory source holding `i` (`hm`): the read
access check of its span, then the step. -/
theorem scalarMem_interp {n m : Width} {o : AvxOperation .W128} {d : RegMm} {a : AddrExpr}
    {i : Int} (f : BitVec m.bits → BitVec n.bits → BitVec m.bits)
    (ho : ∀ [Labels] [SymbolResolver] (q : Std.Rco Int64) (st : MachineData)
        (next : MachineData → _root_.Effects),
      @AvxOperation.interp _ _ ⟨.W64⟩ .W128 o q st next =
        @MachineData.sseScalar _ _ ⟨.W64⟩ st n m (.xmm d) (.mem a) f q next)
    (hm : Mem.loadInt s.dmem (eaAt q s a) n.bytes = some i) :
    Directive.interp (sseI o) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) (UInt64.ofNat n.bytes) fun _ =>
          next { s with
            zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
              (f (lane s.zmms d m.bits) (BitVec.ofInt n.bits i))) } := by
  rw [scalarMem_interp_raw f ho, loadCont_of hm]

/-- The effects of `movss`/`movsd` between registers (`ho`, as in `movScalar`). -/
theorem movScalar_interp {n : Width} {o : AvxOperation .W128} {d x : RegMm}
    (ho : ∀ [Labels] [SymbolResolver] (q : Std.Rco Int64) (st : MachineData)
        (next : MachineData → _root_.Effects),
      @AvxOperation.interp _ _ ⟨.W64⟩ .W128 o q st next =
        @MachineData.movScalar _ _ ⟨.W64⟩ st n (.avx (.xmm d)) (.avx (.xmm x)) q next) :
    Directive.interp (sseI o) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d) (lane s.zmms x n.bits)) } := by
  simp only [Directive.interp, Instr.interp, ho, MachineData.movScalar,
    MachineData.setAvxLegacyReg, setLegacyLow]
  have hb : n.bits ≤ 128 := by cases n <;> decide
  rw [take_get_xmm _ _ _ hb]

/-- The effects of a `movss`/`movsd` load, whatever the memory: the read access check of its
span, then Kraken's lookup (`loadCont`). -/
theorem movScalarLoad_interp_raw {n : Width} {o : AvxOperation .W128} {d : RegMm} {a : AddrExpr}
    (ho : ∀ [Labels] [SymbolResolver] (q : Std.Rco Int64) (st : MachineData)
        (next : MachineData → _root_.Effects),
      @AvxOperation.interp _ _ ⟨.W64⟩ .W128 o q st next =
        @MachineData.movScalar _ _ ⟨.W64⟩ st n (.avx (.xmm d)) (.mem a) q next) :
    Directive.interp (sseI o) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) (UInt64.ofNat n.bytes) fun _ =>
          loadCont s (eaAt q s a) n fun v s' =>
            next { s' with zmms := s'.zmms.set512 d ((s'.zmms.get512 d).replaceLow
              (v.zeroExtend 128)) } := by
  simp only [Directive.interp, Instr.interp, ho, MachineData.movScalar, RegOrMem.interp, load_raw]
  rfl

/-- The effects of a `movss`/`movsd` load from memory holding `i` (`hm`): the read access check
of its span, then the load. -/
theorem movScalarLoad_interp {n : Width} {o : AvxOperation .W128} {d : RegMm} {a : AddrExpr}
    {i : Int}
    (ho : ∀ [Labels] [SymbolResolver] (q : Std.Rco Int64) (st : MachineData)
        (next : MachineData → _root_.Effects),
      @AvxOperation.interp _ _ ⟨.W64⟩ .W128 o q st next =
        @MachineData.movScalar _ _ ⟨.W64⟩ st n (.avx (.xmm d)) (.mem a) q next)
    (hm : Mem.loadInt s.dmem (eaAt q s a) n.bytes = some i) :
    Directive.interp (sseI o) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) (UInt64.ofNat n.bytes) fun _ =>
          next { s with zmms := s.zmms.set512 d ((s.zmms.get512 d).replaceLow
            ((BitVec.ofInt n.bits i).zeroExtend 128)) } := by
  rw [movScalarLoad_interp_raw ho, loadCont_of hm]

/-- The effects of a `movss`/`movsd` store, whatever the memory: the write access check of its
span, then Kraken's lookup (`storeCont`). -/
theorem movScalarStore_interp_raw {n : Width} {o : AvxOperation .W128} {x : RegMm}
    {a : AddrExpr}
    (ho : ∀ [Labels] [SymbolResolver] (q : Std.Rco Int64) (st : MachineData)
        (next : MachineData → _root_.Effects),
      @AvxOperation.interp _ _ ⟨.W64⟩ .W128 o q st next =
        @MachineData.movScalar _ _ ⟨.W64⟩ st n (.mem a) (.avx (.xmm x)) q next) :
    Directive.interp (sseI o) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_write_access (eaAt q s a) (UInt64.ofNat n.bytes) fun _ =>
          storeCont s (eaAt q s a) n (lane s.zmms x n.bits) next := by
  have hb : n.bits ≤ 128 := by cases n <;> decide
  simp only [Directive.interp, Instr.interp, ho, MachineData.movScalar, MachineData.set, store_raw,
    take_get_xmm _ _ _ hb]

/-- The effects of a `movss`/`movsd` store to mapped memory (`hm`): the write access check of
its span, then the store. -/
theorem movScalarStore_interp {n : Width} {o : AvxOperation .W128} {x : RegMm} {a : AddrExpr}
    {j : Int}
    (ho : ∀ [Labels] [SymbolResolver] (q : Std.Rco Int64) (st : MachineData)
        (next : MachineData → _root_.Effects),
      @AvxOperation.interp _ _ ⟨.W64⟩ .W128 o q st next =
        @MachineData.movScalar _ _ ⟨.W64⟩ st n (.mem a) (.avx (.xmm x)) q next)
    (hm : Mem.loadInt s.dmem (eaAt q s a) n.bytes = some j) :
    Directive.interp (sseI o) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_write_access (eaAt q s a) (UInt64.ofNat n.bytes) fun _ =>
          next { s with
            dmem := Mem.storeInt s.dmem (eaAt q s a) n.bytes (lane s.zmms x n.bits).toInt } := by
  rw [movScalarStore_interp_raw ho, storeCont_of hm]

/-- The effects of `addss a, %xmm{d}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem addssMem_interp_raw {d : RegMm} {a : AddrExpr} :
    Directive.interp (sseI (.addss (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          loadCont s (eaAt q s a) .W32 fun v s' =>
            next { s' with
              zmms := s'.zmms.set512 d (legacyLow (s'.zmms.get512 d)
            (X86Float.F32.add (.ofBits (lane s'.zmms d 32)) (.ofBits v)).toBits) } :=
  scalarMem_interp_raw (n := .W32) (m := .W32) (fun a b => (X86Float.F32.add (.ofBits a) (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `addsd a, %xmm{d}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem addsdMem_interp_raw {d : RegMm} {a : AddrExpr} :
    Directive.interp (sseI (.addsd (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          loadCont s (eaAt q s a) .W64 fun v s' =>
            next { s' with
              zmms := s'.zmms.set512 d (legacyLow (s'.zmms.get512 d)
            (X86Float.F64.add (.ofBits (lane s'.zmms d 64)) (.ofBits v)).toBits) } :=
  scalarMem_interp_raw (n := .W64) (m := .W64) (fun a b => (X86Float.F64.add (.ofBits a) (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `subss a, %xmm{d}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem subssMem_interp_raw {d : RegMm} {a : AddrExpr} :
    Directive.interp (sseI (.subss (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          loadCont s (eaAt q s a) .W32 fun v s' =>
            next { s' with
              zmms := s'.zmms.set512 d (legacyLow (s'.zmms.get512 d)
            (X86Float.F32.sub (.ofBits (lane s'.zmms d 32)) (.ofBits v)).toBits) } :=
  scalarMem_interp_raw (n := .W32) (m := .W32) (fun a b => (X86Float.F32.sub (.ofBits a) (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `subsd a, %xmm{d}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem subsdMem_interp_raw {d : RegMm} {a : AddrExpr} :
    Directive.interp (sseI (.subsd (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          loadCont s (eaAt q s a) .W64 fun v s' =>
            next { s' with
              zmms := s'.zmms.set512 d (legacyLow (s'.zmms.get512 d)
            (X86Float.F64.sub (.ofBits (lane s'.zmms d 64)) (.ofBits v)).toBits) } :=
  scalarMem_interp_raw (n := .W64) (m := .W64) (fun a b => (X86Float.F64.sub (.ofBits a) (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `mulss a, %xmm{d}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem mulssMem_interp_raw {d : RegMm} {a : AddrExpr} :
    Directive.interp (sseI (.mulss (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          loadCont s (eaAt q s a) .W32 fun v s' =>
            next { s' with
              zmms := s'.zmms.set512 d (legacyLow (s'.zmms.get512 d)
            (X86Float.F32.mul (.ofBits (lane s'.zmms d 32)) (.ofBits v)).toBits) } :=
  scalarMem_interp_raw (n := .W32) (m := .W32) (fun a b => (X86Float.F32.mul (.ofBits a) (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `mulsd a, %xmm{d}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem mulsdMem_interp_raw {d : RegMm} {a : AddrExpr} :
    Directive.interp (sseI (.mulsd (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          loadCont s (eaAt q s a) .W64 fun v s' =>
            next { s' with
              zmms := s'.zmms.set512 d (legacyLow (s'.zmms.get512 d)
            (X86Float.F64.mul (.ofBits (lane s'.zmms d 64)) (.ofBits v)).toBits) } :=
  scalarMem_interp_raw (n := .W64) (m := .W64) (fun a b => (X86Float.F64.mul (.ofBits a) (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `divss a, %xmm{d}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem divssMem_interp_raw {d : RegMm} {a : AddrExpr} :
    Directive.interp (sseI (.divss (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          loadCont s (eaAt q s a) .W32 fun v s' =>
            next { s' with
              zmms := s'.zmms.set512 d (legacyLow (s'.zmms.get512 d)
            (X86Float.F32.div (.ofBits (lane s'.zmms d 32)) (.ofBits v)).toBits) } :=
  scalarMem_interp_raw (n := .W32) (m := .W32) (fun a b => (X86Float.F32.div (.ofBits a) (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `divsd a, %xmm{d}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem divsdMem_interp_raw {d : RegMm} {a : AddrExpr} :
    Directive.interp (sseI (.divsd (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          loadCont s (eaAt q s a) .W64 fun v s' =>
            next { s' with
              zmms := s'.zmms.set512 d (legacyLow (s'.zmms.get512 d)
            (X86Float.F64.div (.ofBits (lane s'.zmms d 64)) (.ofBits v)).toBits) } :=
  scalarMem_interp_raw (n := .W64) (m := .W64) (fun a b => (X86Float.F64.div (.ofBits a) (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `sqrtss a, %xmm{d}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem sqrtssMem_interp_raw {d : RegMm} {a : AddrExpr} :
    Directive.interp (sseI (.sqrtss (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          loadCont s (eaAt q s a) .W32 fun v s' =>
            next { s' with
              zmms := s'.zmms.set512 d (legacyLow (s'.zmms.get512 d)
            (X86Float.F32.sqrt (.ofBits v)).toBits) } :=
  scalarMem_interp_raw (n := .W32) (m := .W32) (fun _ b => (X86Float.F32.sqrt (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `sqrtsd a, %xmm{d}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem sqrtsdMem_interp_raw {d : RegMm} {a : AddrExpr} :
    Directive.interp (sseI (.sqrtsd (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          loadCont s (eaAt q s a) .W64 fun v s' =>
            next { s' with
              zmms := s'.zmms.set512 d (legacyLow (s'.zmms.get512 d)
            (X86Float.F64.sqrt (.ofBits v)).toBits) } :=
  scalarMem_interp_raw (n := .W64) (m := .W64) (fun _ b => (X86Float.F64.sqrt (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `cvtss2sd a, %xmm{d}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem cvtss2sdMem_interp_raw {d : RegMm} {a : AddrExpr} :
    Directive.interp (sseI (.cvtss2sd (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          loadCont s (eaAt q s a) .W32 fun v s' =>
            next { s' with
              zmms := s'.zmms.set512 d (legacyLow (s'.zmms.get512 d)
            (X86Float.F32.toF64 (.ofBits v)).toBits) } :=
  scalarMem_interp_raw (n := .W32) (m := .W64) (fun _ b => (X86Float.F32.toF64 (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `cvtsd2ss a, %xmm{d}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem cvtsd2ssMem_interp_raw {d : RegMm} {a : AddrExpr} :
    Directive.interp (sseI (.cvtsd2ss (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          loadCont s (eaAt q s a) .W64 fun v s' =>
            next { s' with
              zmms := s'.zmms.set512 d (legacyLow (s'.zmms.get512 d)
            (X86Float.F64.toF32 (.ofBits v)).toBits) } :=
  scalarMem_interp_raw (n := .W64) (m := .W32) (fun _ b => (X86Float.F64.toF32 (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `ucomiss b, %xmm{a}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem ucomissMem_interp_raw {a : RegMm} {b : AddrExpr} :
    Directive.interp (sseI (.ucomiss (.xmm a) (.mem b))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s b) 4 fun _ =>
          loadCont s (eaAt q s b) .W32 fun v s' =>
            next { s' with
              status := .ofRflags (X86Float.F32.cmpRflags (.ofBits (lane s'.zmms a 32)) (.ofBits v)).toBitVec } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp,
    AvxRegOrMem.interpScalar, RegOrMem.interp, load_raw, take_get_xmm32]
  all_goals rfl

/-- The effects of `ucomisd b, %xmm{a}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem ucomisdMem_interp_raw {a : RegMm} {b : AddrExpr} :
    Directive.interp (sseI (.ucomisd (.xmm a) (.mem b))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s b) 8 fun _ =>
          loadCont s (eaAt q s b) .W64 fun v s' =>
            next { s' with
              status := .ofRflags (X86Float.F64.cmpRflags (.ofBits (lane s'.zmms a 64)) (.ofBits v)).toBitVec } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp,
    AvxRegOrMem.interpScalar, RegOrMem.interp, load_raw, take_get_xmm64]
  all_goals rfl

/-- The effects of `cvtsi2ssq a, %xmm{d}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem cvtsi2ssqMem_interp_raw {d : RegMm} {a : AddrExpr} :
    Directive.interp (sseI (.cvtsi2ss .W64 (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          loadCont s (eaAt q s a) .W64 fun v s' =>
            next { s' with
              zmms := s'.zmms.set512 d (legacyLow (s'.zmms.get512 d)
            (X86Float.F32.ofInt64 (.ofBitVec v)).toBits) } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp,
    RegOrMem.interp, load_raw, MachineData.setAvxLegacyReg, setLegacyLow, Width.cvtsi2ss]
  all_goals rfl

/-- The effects of `cvtsi2ssl a, %xmm{d}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem cvtsi2sslMem_interp_raw {d : RegMm} {a : AddrExpr} :
    Directive.interp (sseI (.cvtsi2ss .W32 (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          loadCont s (eaAt q s a) .W32 fun v s' =>
            next { s' with
              zmms := s'.zmms.set512 d (legacyLow (s'.zmms.get512 d)
            (X86Float.F32.ofInt32 (.ofBitVec v)).toBits) } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp,
    RegOrMem.interp, load_raw, MachineData.setAvxLegacyReg, setLegacyLow, Width.cvtsi2ss]
  all_goals rfl

/-- The effects of `cvtsi2sdq a, %xmm{d}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem cvtsi2sdqMem_interp_raw {d : RegMm} {a : AddrExpr} :
    Directive.interp (sseI (.cvtsi2sd .W64 (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          loadCont s (eaAt q s a) .W64 fun v s' =>
            next { s' with
              zmms := s'.zmms.set512 d (legacyLow (s'.zmms.get512 d)
            (X86Float.F64.ofInt64 (.ofBitVec v)).toBits) } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp,
    RegOrMem.interp, load_raw, MachineData.setAvxLegacyReg, setLegacyLow, Width.cvtsi2sd]
  all_goals rfl

/-- The effects of `cvtsi2sdl a, %xmm{d}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem cvtsi2sdlMem_interp_raw {d : RegMm} {a : AddrExpr} :
    Directive.interp (sseI (.cvtsi2sd .W32 (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          loadCont s (eaAt q s a) .W32 fun v s' =>
            next { s' with
              zmms := s'.zmms.set512 d (legacyLow (s'.zmms.get512 d)
            (X86Float.F64.ofInt32 (.ofBitVec v)).toBits) } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp,
    RegOrMem.interp, load_raw, MachineData.setAvxLegacyReg, setLegacyLow, Width.cvtsi2sd]
  all_goals rfl

/-- The effects of `cvttss2si a, %dst`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem cvttss2siqMem_interp_raw {dst : Reg64} {a : AddrExpr} :
    Directive.interp (sseI (.cvttss2si .W64 (.low dst .W64) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          loadCont s (eaAt q s a) .W32 fun v s' =>
            next { s' with
              regs := s'.regs.set64 dst (X86Float.F32.cvtt64 (.ofBits v)).toBitVec } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp,
    AvxRegOrMem.interpScalar, RegOrMem.interp, load_raw, MachineData.setReg, set_low64, Width.cvttss2si]
  all_goals rfl

/-- The effects of `cvttss2si a, %dst`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem cvttss2silMem_interp_raw {dst : Reg64} {a : AddrExpr} :
    Directive.interp (sseI (.cvttss2si .W32 (.low dst .W32) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          loadCont s (eaAt q s a) .W32 fun v s' =>
            next { s' with
              regs := s'.regs.set64 dst ((X86Float.F32.cvtt32 (.ofBits v)).toBitVec.zeroExtend 64) } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp,
    AvxRegOrMem.interpScalar, RegOrMem.interp, load_raw, MachineData.setReg, set_low32, Width.cvttss2si]
  all_goals rfl

/-- The effects of `cvttsd2si a, %dst`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem cvttsd2siqMem_interp_raw {dst : Reg64} {a : AddrExpr} :
    Directive.interp (sseI (.cvttsd2si .W64 (.low dst .W64) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          loadCont s (eaAt q s a) .W64 fun v s' =>
            next { s' with
              regs := s'.regs.set64 dst (X86Float.F64.cvtt64 (.ofBits v)).toBitVec } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp,
    AvxRegOrMem.interpScalar, RegOrMem.interp, load_raw, MachineData.setReg, set_low64, Width.cvttsd2si]
  all_goals rfl

/-- The effects of `cvttsd2si a, %dst`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem cvttsd2silMem_interp_raw {dst : Reg64} {a : AddrExpr} :
    Directive.interp (sseI (.cvttsd2si .W32 (.low dst .W32) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          loadCont s (eaAt q s a) .W64 fun v s' =>
            next { s' with
              regs := s'.regs.set64 dst ((X86Float.F64.cvtt32 (.ofBits v)).toBitVec.zeroExtend 64) } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp,
    AvxRegOrMem.interpScalar, RegOrMem.interp, load_raw, MachineData.setReg, set_low32, Width.cvttsd2si]
  all_goals rfl

/-- The effects of `movss a, %xmm{d}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem movssLoad_interp_raw {d : RegMm} {a : AddrExpr} :
    Directive.interp (sseI (.movss (.avx (.xmm d)) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          loadCont s (eaAt q s a) .W32 fun v s' =>
            next { s' with
              zmms := s'.zmms.set512 d ((s'.zmms.get512 d).replaceLow
          ((v).zeroExtend 128)) } :=
  movScalarLoad_interp_raw (n := .W32) (fun _ _ _ => rfl)

/-- The effects of `movss %xmm{x}, a`, whether or not the operand's bytes are mapped: the
write access check of its span, then Kraken's memory lookup (`storeCont`). -/
theorem movssStore_interp_raw {x : RegMm} {a : AddrExpr} :
    Directive.interp (sseI (.movss (.mem a) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_write_access (eaAt q s a) 4 fun _ =>
          storeCont s (eaAt q s a) .W32 (lane s.zmms x 32) next :=
  movScalarStore_interp_raw (n := .W32) (fun _ _ _ => rfl)

/-- The effects of `movsd a, %xmm{d}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem movsdLoad_interp_raw {d : RegMm} {a : AddrExpr} :
    Directive.interp (sseI (.movsd (.avx (.xmm d)) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          loadCont s (eaAt q s a) .W64 fun v s' =>
            next { s' with
              zmms := s'.zmms.set512 d ((s'.zmms.get512 d).replaceLow
          ((v).zeroExtend 128)) } :=
  movScalarLoad_interp_raw (n := .W64) (fun _ _ _ => rfl)

/-- The effects of `movsd %xmm{x}, a`, whether or not the operand's bytes are mapped: the
write access check of its span, then Kraken's memory lookup (`storeCont`). -/
theorem movsdStore_interp_raw {x : RegMm} {a : AddrExpr} :
    Directive.interp (sseI (.movsd (.mem a) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_write_access (eaAt q s a) 8 fun _ =>
          storeCont s (eaAt q s a) .W64 (lane s.zmms x 64) next :=
  movScalarStore_interp_raw (n := .W64) (fun _ _ _ => rfl)

/-- The effects of `movd a, %xmm{dst}`, whether or not the operand's bytes are mapped: the
read access check of its span, then Kraken's memory lookup (`loadCont`). -/
theorem movInMem_interp_raw {n : Width} {dst : RegMm} {a : AddrExpr} :
    Directive.interp (.instr (.avx .W64 .W128 (.movIn n (.xmm dst) (.mem a)))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) (UInt64.ofNat n.bytes) fun _ =>
          loadCont s (eaAt q s a) n fun v s' =>
            next { s' with
              zmms := s'.zmms.set512 dst ((s'.zmms.get512 dst).replaceLow
            ((v).zeroExtend 128)) } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp,
    RegOrMem.interp, load_raw]
  all_goals rfl

/-- The effects of `movd %xmm{src}, a`, whether or not the operand's bytes are mapped: the
write access check of its span, then Kraken's memory lookup (`storeCont`). -/
theorem movOutMem_interp_raw {n : Width} {src : RegMm} {a : AddrExpr} :
    Directive.interp (.instr (.avx .W64 .W128 (.movOut n (.mem a) (.xmm src)))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_write_access (eaAt q s a) (UInt64.ofNat n.bytes) fun _ =>
          storeCont s (eaAt q s a) n (lane s.zmms src n.bits) next := by
  have hb : n.bits ≤ 128 := by cases n <;> decide
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, MachineData.set, store_raw,
    take_get_xmm _ _ _ hb]

/-- The effects of `addss %xmm{x}, %xmm{d}`. -/
theorem addss_interp {d x : RegMm} :
    Directive.interp (sseI (.addss (.xmm d) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.add (.ofBits (lane s.zmms d 32)) (.ofBits (lane s.zmms x 32))).toBits) } :=
  scalarNM_interp (n := .W32) (m := .W32) (fun a b => (X86Float.F32.add (.ofBits a) (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `addss a, %xmm{d}`: the read access check of the source's span, then the step. -/
theorem addssMem_interp {d : RegMm} {a : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 4 = some i) :
    Directive.interp (sseI (.addss (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          next { s with
            zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.add (.ofBits (lane s.zmms d 32)) (.ofBits (BitVec.ofInt 32 i))).toBits) } := by
  rw [addssMem_interp_raw, loadCont_of hm]

/-- The effects of `addsd %xmm{x}, %xmm{d}`. -/
theorem addsd_interp {d x : RegMm} :
    Directive.interp (sseI (.addsd (.xmm d) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.add (.ofBits (lane s.zmms d 64)) (.ofBits (lane s.zmms x 64))).toBits) } :=
  scalarNM_interp (n := .W64) (m := .W64) (fun a b => (X86Float.F64.add (.ofBits a) (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `addsd a, %xmm{d}`: the read access check of the source's span, then the step. -/
theorem addsdMem_interp {d : RegMm} {a : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 8 = some i) :
    Directive.interp (sseI (.addsd (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          next { s with
            zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.add (.ofBits (lane s.zmms d 64)) (.ofBits (BitVec.ofInt 64 i))).toBits) } := by
  rw [addsdMem_interp_raw, loadCont_of hm]

/-- The effects of `subss %xmm{x}, %xmm{d}`. -/
theorem subss_interp {d x : RegMm} :
    Directive.interp (sseI (.subss (.xmm d) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.sub (.ofBits (lane s.zmms d 32)) (.ofBits (lane s.zmms x 32))).toBits) } :=
  scalarNM_interp (n := .W32) (m := .W32) (fun a b => (X86Float.F32.sub (.ofBits a) (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `subss a, %xmm{d}`: the read access check of the source's span, then the step. -/
theorem subssMem_interp {d : RegMm} {a : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 4 = some i) :
    Directive.interp (sseI (.subss (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          next { s with
            zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.sub (.ofBits (lane s.zmms d 32)) (.ofBits (BitVec.ofInt 32 i))).toBits) } := by
  rw [subssMem_interp_raw, loadCont_of hm]

/-- The effects of `subsd %xmm{x}, %xmm{d}`. -/
theorem subsd_interp {d x : RegMm} :
    Directive.interp (sseI (.subsd (.xmm d) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.sub (.ofBits (lane s.zmms d 64)) (.ofBits (lane s.zmms x 64))).toBits) } :=
  scalarNM_interp (n := .W64) (m := .W64) (fun a b => (X86Float.F64.sub (.ofBits a) (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `subsd a, %xmm{d}`: the read access check of the source's span, then the step. -/
theorem subsdMem_interp {d : RegMm} {a : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 8 = some i) :
    Directive.interp (sseI (.subsd (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          next { s with
            zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.sub (.ofBits (lane s.zmms d 64)) (.ofBits (BitVec.ofInt 64 i))).toBits) } := by
  rw [subsdMem_interp_raw, loadCont_of hm]

/-- The effects of `mulss %xmm{x}, %xmm{d}`. -/
theorem mulss_interp {d x : RegMm} :
    Directive.interp (sseI (.mulss (.xmm d) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.mul (.ofBits (lane s.zmms d 32)) (.ofBits (lane s.zmms x 32))).toBits) } :=
  scalarNM_interp (n := .W32) (m := .W32) (fun a b => (X86Float.F32.mul (.ofBits a) (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `mulss a, %xmm{d}`: the read access check of the source's span, then the step. -/
theorem mulssMem_interp {d : RegMm} {a : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 4 = some i) :
    Directive.interp (sseI (.mulss (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          next { s with
            zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.mul (.ofBits (lane s.zmms d 32)) (.ofBits (BitVec.ofInt 32 i))).toBits) } := by
  rw [mulssMem_interp_raw, loadCont_of hm]

/-- The effects of `mulsd %xmm{x}, %xmm{d}`. -/
theorem mulsd_interp {d x : RegMm} :
    Directive.interp (sseI (.mulsd (.xmm d) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.mul (.ofBits (lane s.zmms d 64)) (.ofBits (lane s.zmms x 64))).toBits) } :=
  scalarNM_interp (n := .W64) (m := .W64) (fun a b => (X86Float.F64.mul (.ofBits a) (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `mulsd a, %xmm{d}`: the read access check of the source's span, then the step. -/
theorem mulsdMem_interp {d : RegMm} {a : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 8 = some i) :
    Directive.interp (sseI (.mulsd (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          next { s with
            zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.mul (.ofBits (lane s.zmms d 64)) (.ofBits (BitVec.ofInt 64 i))).toBits) } := by
  rw [mulsdMem_interp_raw, loadCont_of hm]

/-- The effects of `divss %xmm{x}, %xmm{d}`. -/
theorem divss_interp {d x : RegMm} :
    Directive.interp (sseI (.divss (.xmm d) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.div (.ofBits (lane s.zmms d 32)) (.ofBits (lane s.zmms x 32))).toBits) } :=
  scalarNM_interp (n := .W32) (m := .W32) (fun a b => (X86Float.F32.div (.ofBits a) (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `divss a, %xmm{d}`: the read access check of the source's span, then the step. -/
theorem divssMem_interp {d : RegMm} {a : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 4 = some i) :
    Directive.interp (sseI (.divss (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          next { s with
            zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.div (.ofBits (lane s.zmms d 32)) (.ofBits (BitVec.ofInt 32 i))).toBits) } := by
  rw [divssMem_interp_raw, loadCont_of hm]

/-- The effects of `divsd %xmm{x}, %xmm{d}`. -/
theorem divsd_interp {d x : RegMm} :
    Directive.interp (sseI (.divsd (.xmm d) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.div (.ofBits (lane s.zmms d 64)) (.ofBits (lane s.zmms x 64))).toBits) } :=
  scalarNM_interp (n := .W64) (m := .W64) (fun a b => (X86Float.F64.div (.ofBits a) (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `divsd a, %xmm{d}`: the read access check of the source's span, then the step. -/
theorem divsdMem_interp {d : RegMm} {a : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 8 = some i) :
    Directive.interp (sseI (.divsd (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          next { s with
            zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.div (.ofBits (lane s.zmms d 64)) (.ofBits (BitVec.ofInt 64 i))).toBits) } := by
  rw [divsdMem_interp_raw, loadCont_of hm]

/-- The effects of `sqrtss %xmm{x}, %xmm{d}`. -/
theorem sqrtss_interp {d x : RegMm} :
    Directive.interp (sseI (.sqrtss (.xmm d) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.sqrt (.ofBits (lane s.zmms x 32))).toBits) } :=
  scalarNM_interp (n := .W32) (m := .W32) (fun _ b => (X86Float.F32.sqrt (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `sqrtss a, %xmm{d}`: the read access check of the source's span, then the step.
-/
theorem sqrtssMem_interp {d : RegMm} {a : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 4 = some i) :
    Directive.interp (sseI (.sqrtss (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          next { s with
            zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.sqrt (.ofBits (BitVec.ofInt 32 i))).toBits) } := by
  rw [sqrtssMem_interp_raw, loadCont_of hm]

/-- The effects of `sqrtsd %xmm{x}, %xmm{d}`. -/
theorem sqrtsd_interp {d x : RegMm} :
    Directive.interp (sseI (.sqrtsd (.xmm d) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.sqrt (.ofBits (lane s.zmms x 64))).toBits) } :=
  scalarNM_interp (n := .W64) (m := .W64) (fun _ b => (X86Float.F64.sqrt (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `sqrtsd a, %xmm{d}`: the read access check of the source's span, then the step.
-/
theorem sqrtsdMem_interp {d : RegMm} {a : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 8 = some i) :
    Directive.interp (sseI (.sqrtsd (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          next { s with
            zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.sqrt (.ofBits (BitVec.ofInt 64 i))).toBits) } := by
  rw [sqrtsdMem_interp_raw, loadCont_of hm]

/-- The effects of `cvtss2sd %xmm{x}, %xmm{d}`. -/
theorem cvtss2sd_interp {d x : RegMm} :
    Directive.interp (sseI (.cvtss2sd (.xmm d) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.toF64 (.ofBits (lane s.zmms x 32))).toBits) } :=
  scalarNM_interp (n := .W32) (m := .W64) (fun _ b => (X86Float.F32.toF64 (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `cvtss2sd a, %xmm{d}`: the read access check of the source's span, then the step.
-/
theorem cvtss2sdMem_interp {d : RegMm} {a : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 4 = some i) :
    Directive.interp (sseI (.cvtss2sd (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          next { s with
            zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.toF64 (.ofBits (BitVec.ofInt 32 i))).toBits) } := by
  rw [cvtss2sdMem_interp_raw, loadCont_of hm]

/-- The effects of `cvtsd2ss %xmm{x}, %xmm{d}`. -/
theorem cvtsd2ss_interp {d x : RegMm} :
    Directive.interp (sseI (.cvtsd2ss (.xmm d) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.toF32 (.ofBits (lane s.zmms x 64))).toBits) } :=
  scalarNM_interp (n := .W64) (m := .W32) (fun _ b => (X86Float.F64.toF32 (.ofBits b)).toBits) (fun _ _ _ => rfl)

/-- The effects of `cvtsd2ss a, %xmm{d}`: the read access check of the source's span, then the step.
-/
theorem cvtsd2ssMem_interp {d : RegMm} {a : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 8 = some i) :
    Directive.interp (sseI (.cvtsd2ss (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          next { s with
            zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.toF32 (.ofBits (BitVec.ofInt 64 i))).toBits) } := by
  rw [cvtsd2ssMem_interp_raw, loadCont_of hm]

/-- The effects of `ucomiss %xmm{b}, %xmm{a}`. -/
theorem ucomiss_interp {a b : RegMm} :
    Directive.interp (sseI (.ucomiss (.xmm a) (.avx (.xmm b)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          status := .ofRflags (X86Float.F32.cmpRflags (.ofBits (lane s.zmms a 32)) (.ofBits (lane s.zmms b 32))).toBitVec } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpScalar]
  rw [take_get_xmm _ _ _ (by decide), take_get_xmm _ _ _ (by decide)]
  all_goals rfl

/-- The effects of `ucomiss b, %xmm{a}`: the read access check of the source's span, then the step.
-/
theorem ucomissMem_interp {a : RegMm} {b : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s b) 4 = some i) :
    Directive.interp (sseI (.ucomiss (.xmm a) (.mem b))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s b) 4 fun _ =>
          next { s with
            status := .ofRflags (X86Float.F32.cmpRflags (.ofBits (lane s.zmms a 32)) (.ofBits (BitVec.ofInt 32 i))).toBitVec } := by
  rw [ucomissMem_interp_raw, loadCont_of hm]

/-- The effects of `ucomisd %xmm{b}, %xmm{a}`. -/
theorem ucomisd_interp {a b : RegMm} :
    Directive.interp (sseI (.ucomisd (.xmm a) (.avx (.xmm b)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          status := .ofRflags (X86Float.F64.cmpRflags (.ofBits (lane s.zmms a 64)) (.ofBits (lane s.zmms b 64))).toBitVec } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpScalar]
  rw [take_get_xmm _ _ _ (by decide), take_get_xmm _ _ _ (by decide)]
  all_goals rfl

/-- The effects of `ucomisd b, %xmm{a}`: the read access check of the source's span, then the step.
-/
theorem ucomisdMem_interp {a : RegMm} {b : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s b) 8 = some i) :
    Directive.interp (sseI (.ucomisd (.xmm a) (.mem b))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s b) 8 fun _ =>
          next { s with
            status := .ofRflags (X86Float.F64.cmpRflags (.ofBits (lane s.zmms a 64)) (.ofBits (BitVec.ofInt 64 i))).toBitVec } := by
  rw [ucomisdMem_interp_raw, loadCont_of hm]

/-- The effects of `cvtsi2ssq %src, %xmm{d}`. -/
theorem cvtsi2ssq_interp {d : RegMm} {src : Reg64} :
    Directive.interp (sseI (.cvtsi2ss .W64 (.xmm d) (.reg (.low src .W64)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.ofInt64 (.ofBitVec (s.regs.get64 src))).toBits) } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, RegOrMem.interp,
    MachineData.setAvxLegacyReg, setLegacyLow, get_low, Width.cvtsi2ss]
  try simp only [BitVec.setWidth_eq]
  all_goals rfl

/-- The effects of `cvtsi2ssq a, %xmm{d}`: the read access check of the source's span, then the
step. -/
theorem cvtsi2ssqMem_interp {d : RegMm} {a : AddrExpr} {j : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 8 = some j) :
    Directive.interp (sseI (.cvtsi2ss .W64 (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          next { s with
            zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.ofInt64 (.ofBitVec (BitVec.ofInt 64 j))).toBits) } := by
  rw [cvtsi2ssqMem_interp_raw, loadCont_of hm]

/-- The effects of `cvtsi2ssl %src, %xmm{d}`. -/
theorem cvtsi2ssl_interp {d : RegMm} {src : Reg64} :
    Directive.interp (sseI (.cvtsi2ss .W32 (.xmm d) (.reg (.low src .W32)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.ofInt32 (.ofBitVec ((s.regs.get64 src).setWidth 32))).toBits) } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, RegOrMem.interp,
    MachineData.setAvxLegacyReg, setLegacyLow, get_low, Width.cvtsi2ss]
  try simp only [BitVec.setWidth_eq]
  all_goals rfl

/-- The effects of `cvtsi2ssl a, %xmm{d}`: the read access check of the source's span, then the
step. -/
theorem cvtsi2sslMem_interp {d : RegMm} {a : AddrExpr} {j : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 4 = some j) :
    Directive.interp (sseI (.cvtsi2ss .W32 (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          next { s with
            zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.ofInt32 (.ofBitVec (BitVec.ofInt 32 j))).toBits) } := by
  rw [cvtsi2sslMem_interp_raw, loadCont_of hm]

/-- The effects of `cvtsi2sdq %src, %xmm{d}`. -/
theorem cvtsi2sdq_interp {d : RegMm} {src : Reg64} :
    Directive.interp (sseI (.cvtsi2sd .W64 (.xmm d) (.reg (.low src .W64)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.ofInt64 (.ofBitVec (s.regs.get64 src))).toBits) } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, RegOrMem.interp,
    MachineData.setAvxLegacyReg, setLegacyLow, get_low, Width.cvtsi2sd]
  try simp only [BitVec.setWidth_eq]
  all_goals rfl

/-- The effects of `cvtsi2sdq a, %xmm{d}`: the read access check of the source's span, then the
step. -/
theorem cvtsi2sdqMem_interp {d : RegMm} {a : AddrExpr} {j : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 8 = some j) :
    Directive.interp (sseI (.cvtsi2sd .W64 (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          next { s with
            zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.ofInt64 (.ofBitVec (BitVec.ofInt 64 j))).toBits) } := by
  rw [cvtsi2sdqMem_interp_raw, loadCont_of hm]

/-- The effects of `cvtsi2sdl %src, %xmm{d}`. -/
theorem cvtsi2sdl_interp {d : RegMm} {src : Reg64} :
    Directive.interp (sseI (.cvtsi2sd .W32 (.xmm d) (.reg (.low src .W32)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.ofInt32 (.ofBitVec ((s.regs.get64 src).setWidth 32))).toBits) } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, RegOrMem.interp,
    MachineData.setAvxLegacyReg, setLegacyLow, get_low, Width.cvtsi2sd]
  try simp only [BitVec.setWidth_eq]
  all_goals rfl

/-- The effects of `cvtsi2sdl a, %xmm{d}`: the read access check of the source's span, then the
step. -/
theorem cvtsi2sdlMem_interp {d : RegMm} {a : AddrExpr} {j : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 4 = some j) :
    Directive.interp (sseI (.cvtsi2sd .W32 (.xmm d) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          next { s with
            zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.ofInt32 (.ofBitVec (BitVec.ofInt 32 j))).toBits) } := by
  rw [cvtsi2sdlMem_interp_raw, loadCont_of hm]

/-- The effects of `cvttss2si %xmm{x}, %dst`. -/
theorem cvttss2siq_interp {dst : Reg64} {x : RegMm} :
    Directive.interp (sseI (.cvttss2si .W64 (.low dst .W64) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          regs := s.regs.set64 dst (X86Float.F32.cvtt64 (.ofBits (lane s.zmms x 32))).toBitVec } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpScalar,
    MachineData.setReg, set_low64, Width.cvttss2si]
  rw [take_get_xmm _ _ _ (by decide)]
  all_goals rfl

/-- The effects of `cvttss2si a, %dst`: the read access check of the source's span, then the step.
-/
theorem cvttss2siqMem_interp {dst : Reg64} {a : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 4 = some i) :
    Directive.interp (sseI (.cvttss2si .W64 (.low dst .W64) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          next { s with
            regs := s.regs.set64 dst (X86Float.F32.cvtt64 (.ofBits (BitVec.ofInt 32 i))).toBitVec } := by
  rw [cvttss2siqMem_interp_raw, loadCont_of hm]

/-- The effects of `cvttss2si %xmm{x}, %dst`. -/
theorem cvttss2sil_interp {dst : Reg64} {x : RegMm} :
    Directive.interp (sseI (.cvttss2si .W32 (.low dst .W32) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          regs := s.regs.set64 dst ((X86Float.F32.cvtt32 (.ofBits (lane s.zmms x 32))).toBitVec.zeroExtend 64) } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpScalar,
    MachineData.setReg, set_low32, Width.cvttss2si]
  rw [take_get_xmm _ _ _ (by decide)]
  all_goals rfl

/-- The effects of `cvttss2si a, %dst`: the read access check of the source's span, then the step.
-/
theorem cvttss2silMem_interp {dst : Reg64} {a : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 4 = some i) :
    Directive.interp (sseI (.cvttss2si .W32 (.low dst .W32) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          next { s with
            regs := s.regs.set64 dst ((X86Float.F32.cvtt32 (.ofBits (BitVec.ofInt 32 i))).toBitVec.zeroExtend 64) } := by
  rw [cvttss2silMem_interp_raw, loadCont_of hm]

/-- The effects of `cvttsd2si %xmm{x}, %dst`. -/
theorem cvttsd2siq_interp {dst : Reg64} {x : RegMm} :
    Directive.interp (sseI (.cvttsd2si .W64 (.low dst .W64) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          regs := s.regs.set64 dst (X86Float.F64.cvtt64 (.ofBits (lane s.zmms x 64))).toBitVec } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpScalar,
    MachineData.setReg, set_low64, Width.cvttsd2si]
  rw [take_get_xmm _ _ _ (by decide)]
  all_goals rfl

/-- The effects of `cvttsd2si a, %dst`: the read access check of the source's span, then the step.
-/
theorem cvttsd2siqMem_interp {dst : Reg64} {a : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 8 = some i) :
    Directive.interp (sseI (.cvttsd2si .W64 (.low dst .W64) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          next { s with
            regs := s.regs.set64 dst (X86Float.F64.cvtt64 (.ofBits (BitVec.ofInt 64 i))).toBitVec } := by
  rw [cvttsd2siqMem_interp_raw, loadCont_of hm]

/-- The effects of `cvttsd2si %xmm{x}, %dst`. -/
theorem cvttsd2sil_interp {dst : Reg64} {x : RegMm} :
    Directive.interp (sseI (.cvttsd2si .W32 (.low dst .W32) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          regs := s.regs.set64 dst ((X86Float.F64.cvtt32 (.ofBits (lane s.zmms x 64))).toBitVec.zeroExtend 64) } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpScalar,
    MachineData.setReg, set_low32, Width.cvttsd2si]
  rw [take_get_xmm _ _ _ (by decide)]
  all_goals rfl

/-- The effects of `cvttsd2si a, %dst`: the read access check of the source's span, then the step.
-/
theorem cvttsd2silMem_interp {dst : Reg64} {a : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 8 = some i) :
    Directive.interp (sseI (.cvttsd2si .W32 (.low dst .W32) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          next { s with
            regs := s.regs.set64 dst ((X86Float.F64.cvtt32 (.ofBits (BitVec.ofInt 64 i))).toBitVec.zeroExtend 64) } := by
  rw [cvttsd2silMem_interp_raw, loadCont_of hm]

/-- The effects of `movss %xmm{x}, %xmm{d}`. -/
theorem movss_interp {d x : RegMm} :
    Directive.interp (sseI (.movss (.avx (.xmm d)) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d) (lane s.zmms x 32)) } :=
  movScalar_interp (n := .W32) (fun _ _ _ => rfl)

/-- The effects of `movss a, %xmm{d}`: the read access check of the source's span, then the step. -/
theorem movssLoad_interp {d : RegMm} {a : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 4 = some i) :
    Directive.interp (sseI (.movss (.avx (.xmm d)) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 4 fun _ =>
          next { s with
            zmms := s.zmms.set512 d ((s.zmms.get512 d).replaceLow
          ((BitVec.ofInt 32 i).zeroExtend 128)) } := by
  rw [movssLoad_interp_raw, loadCont_of hm]

/-- The effects of `movss %xmm{x}, a`: the write access check of the destination's span, then the
store. -/
theorem movssStore_interp {x : RegMm} {a : AddrExpr} {j : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 4 = some j) :
    Directive.interp (sseI (.movss (.mem a) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_write_access (eaAt q s a) 4 fun _ =>
          next { s with
            dmem := Mem.storeInt s.dmem (eaAt q s a) 4 (lane s.zmms x 32).toInt } := by
  rw [movssStore_interp_raw, storeCont_of hm]

/-- The effects of `movsd %xmm{x}, %xmm{d}`. -/
theorem movsd_interp {d x : RegMm} :
    Directive.interp (sseI (.movsd (.avx (.xmm d)) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d) (lane s.zmms x 64)) } :=
  movScalar_interp (n := .W64) (fun _ _ _ => rfl)

/-- The effects of `movsd a, %xmm{d}`: the read access check of the source's span, then the step. -/
theorem movsdLoad_interp {d : RegMm} {a : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 8 = some i) :
    Directive.interp (sseI (.movsd (.avx (.xmm d)) (.mem a))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) 8 fun _ =>
          next { s with
            zmms := s.zmms.set512 d ((s.zmms.get512 d).replaceLow
          ((BitVec.ofInt 64 i).zeroExtend 128)) } := by
  rw [movsdLoad_interp_raw, loadCont_of hm]

/-- The effects of `movsd %xmm{x}, a`: the write access check of the destination's span, then the
store. -/
theorem movsdStore_interp {x : RegMm} {a : AddrExpr} {j : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) 8 = some j) :
    Directive.interp (sseI (.movsd (.mem a) (.avx (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_write_access (eaAt q s a) 8 fun _ =>
          next { s with
            dmem := Mem.storeInt s.dmem (eaAt q s a) 8 (lane s.zmms x 64).toInt } := by
  rw [movsdStore_interp_raw, storeCont_of hm]

/-- The effects of `movd %src32, %xmm{dst}`. -/
theorem movIn_interp {n : Width} {dst : RegMm} {src : Reg64} :
    Directive.interp (.instr (.avx .W64 .W128 (.movIn n (.xmm dst) (.reg (.low src n))))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 dst ((s.zmms.get512 dst).replaceLow
            (((s.regs.get64 src).setWidth n.bits).zeroExtend 128)) } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, RegOrMem.interp,
    MachineData.setAvxLegacyReg, RegZmms.setLegacy, get_low]
  all_goals rfl

/-- The effects of `movd a, %xmm{dst}`: the read access check of the source's span, then the step.
-/
theorem movInMem_interp {n : Width} {dst : RegMm} {a : AddrExpr} {i : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) n.bytes = some i) :
    Directive.interp (.instr (.avx .W64 .W128 (.movIn n (.xmm dst) (.mem a)))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_read_access (eaAt q s a) (UInt64.ofNat n.bytes) fun _ =>
          next { s with
            zmms := s.zmms.set512 dst ((s.zmms.get512 dst).replaceLow
            ((BitVec.ofInt n.bits i).zeroExtend 128)) } := by
  rw [movInMem_interp_raw, loadCont_of hm]

/-- The effects of `movd %xmm{src}, %dst32`. -/
theorem movOut32_interp {dst : Reg64} {src : RegMm} :
    Directive.interp (.instr (.avx .W64 .W128 (.movOut .W32 (.reg (.low dst .W32)) (.xmm src)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          regs := s.regs.set64 dst ((lane s.zmms src 32).zeroExtend 64) } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, MachineData.set,
    MachineData.setReg, set_low32]
  rw [take_get_xmm _ _ _ (by decide)]
  all_goals rfl

/-- The effects of `movq %xmm{src}, %dst`. -/
theorem movOut64_interp {dst : Reg64} {src : RegMm} :
    Directive.interp (.instr (.avx .W64 .W128 (.movOut .W64 (.reg (.low dst .W64)) (.xmm src)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          regs := s.regs.set64 dst (lane s.zmms src 64) } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, MachineData.set,
    MachineData.setReg, set_low64]
  rw [take_get_xmm _ _ _ (by decide)]
  all_goals rfl

/-- The effects of `movd %xmm{src}, a`: the write access check of the destination's span, then the
store. -/
theorem movOutMem_interp {n : Width} {src : RegMm} {a : AddrExpr} {j : Int}
    (hm : Mem.loadInt s.dmem (eaAt q s a) n.bytes = some j) :
    Directive.interp (.instr (.avx .W64 .W128 (.movOut n (.mem a) (.xmm src)))) s q next jmp =
      .require_exec_access q fun _ =>
        Kraken.require_access .require_write_access (eaAt q s a) (UInt64.ofNat n.bytes) fun _ =>
          next { s with
            dmem := Mem.storeInt s.dmem (eaAt q s a) n.bytes (lane s.zmms src n.bits).toInt } := by
  rw [movOutMem_interp_raw, storeCont_of hm]

/-- The effects of `movq %xmm{x}, %xmm{d}`. -/
theorem movqXmm_interp {d x : RegMm} :
    Directive.interp (.instr (.avx .W64 .W128 (.movq (.xmm d) (.xmm x)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 d ((s.zmms.get512 d).replaceLow
            ((lane s.zmms x 64).zeroExtend 128)) } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, MachineData.setAvxLegacyReg,
    RegZmms.setLegacy, take_get_xmm64]
  all_goals rfl

/-- The effects of `xorps`. -/
theorem xorps_interp {dst src : RegMm} :
    Directive.interp (.instr (.avx .W64 .W128 (.xorps (.avx (.xmm dst)) (.avx (.xmm src))))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 dst ((s.zmms.get512 dst).replaceLow
            ((s.zmms.get512 dst).setWidth 128 ^^^ (s.zmms.get512 src).setWidth 128)) } := by
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, MachineData.setAvxLegacyReg, RegZmms.setLegacy, RegZmms.get,
    AvxReg.base, BitVec.take]
  rfl

/-- The effects of `xorps %xmm{r}, %xmm{r}`. -/
theorem xorpsSelf_interp {r : RegMm} :
    Directive.interp (sseI (.xorps (.avx (.xmm r)) (.avx (.xmm r)))) s q next jmp =
      .require_exec_access q fun _ =>
        next { s with
          zmms := s.zmms.set512 r ((s.zmms.get512 r).replaceLow (0#128)) } := by
  rw [xorps_interp, BitVec.xor_self]
  all_goals rfl

end Interp

/-! ## Instruction steps -/

variable {p : _root_.Program} [WellFormedLayout p] {k : Nat} {post : MachineState → Prop}
  {s : MachineData}

/-! ### Generic scalar operations -/

/-- A scalar SSE operation `o` on registers whose `m`-bit result lane is `f` of the `m`-bit
destination lane and the `n`-bit source lane (`ho`; `adds*`, …, `cvtss2sd`, `cvtsd2ss`): the low
`m` bits of `%xmm{d}` become `f` of the two lanes; bits 511:m of `%zmm{d}` are unchanged. -/
theorem scalarNM {n m : Width} {o : AvxOperation .W128} {d x : RegMm}
    (f : BitVec m.bits → BitVec n.bits → BitVec m.bits)
    (hk : p[k]? = some (sseI o))
    (ho : ∀ [Labels] [SymbolResolver] (q : Std.Rco Int64) (st : MachineData)
        (next : MachineData → _root_.Effects),
      @AvxOperation.interp _ _ ⟨.W64⟩ .W128 o q st next =
        @MachineData.sseScalar _ _ ⟨.W64⟩ st n m (.xmm d) (.avx (.xmm x)) f q next)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (f (lane s.zmms d m.bits) (lane s.zmms x n.bits))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [scalarNM_interp f ho, Kraken.Effects.All]
  exact h

/-- A scalar SSE operation `o` on registers (`mins*`, `maxs*`, `adds*`, `subs*`, …), given as
the `n`-bit function `f` Kraken applies (`ho`): the low `n` bits of `%xmm{d}` become `f` of
the two lanes; bits 511:n of `%zmm{d}` are unchanged. The flags are unchanged. -/
theorem scalar {n : Width} {o : AvxOperation .W128} {d x : RegMm}
    (f : BitVec n.bits → BitVec n.bits → BitVec n.bits)
    (hk : p[k]? = some (sseI o))
    (ho : ∀ [Labels] [SymbolResolver] (q : Std.Rco Int64) (st : MachineData)
        (next : MachineData → _root_.Effects),
      @AvxOperation.interp _ _ ⟨.W64⟩ .W128 o q st next =
        @MachineData.sseScalar _ _ ⟨.W64⟩ st n n (.xmm d) (.avx (.xmm x)) f q next)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (f (lane s.zmms d n.bits) (lane s.zmms x n.bits))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalarNM f hk ho h

/-- `scalarNM` with a memory source `a`: the `n`-bit source is read from `ea p k s a`, where
memory holds `i` (`hm`). -/
theorem scalarMem {n m : Width} {o : AvxOperation .W128} {d : RegMm} {a : AddrExpr} {i : Int}
    (f : BitVec m.bits → BitVec n.bits → BitVec m.bits)
    (hk : p[k]? = some (sseI o))
    (ho : ∀ [Labels] [SymbolResolver] (q : Std.Rco Int64) (st : MachineData)
        (next : MachineData → _root_.Effects),
      @AvxOperation.interp _ _ ⟨.W64⟩ .W128 o q st next =
        @MachineData.sseScalar _ _ ⟨.W64⟩ st n m (.xmm d) (.mem a) f q next)
    (hm : Mem.loadInt s.dmem (ea p k s a) n.bytes = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (f (lane s.zmms d m.bits) (BitVec.ofInt n.bits i))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [scalarMem_interp f ho hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `movss %xmm{x}, %xmm{d}` (`n = W32`) or `movsd` (`n = W64`) between registers: the low `n`
bits of `%xmm{d}` become those of `%xmm{x}`; bits 511:n of `%zmm{d}` are unchanged. -/
theorem movScalar {n : Width} {o : AvxOperation .W128} {d x : RegMm}
    (hk : p[k]? = some (sseI o))
    (ho : ∀ [Labels] [SymbolResolver] (q : Std.Rco Int64) (st : MachineData)
        (next : MachineData → _root_.Effects),
      @AvxOperation.interp _ _ ⟨.W64⟩ .W128 o q st next =
        @MachineData.movScalar _ _ ⟨.W64⟩ st n (.avx (.xmm d)) (.avx (.xmm x)) q next)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d) (lane s.zmms x n.bits)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [movScalar_interp ho, Kraken.Effects.All]
  exact h

/-- `movss a, %xmm{d}` (`n = W32`) or `movsd` (`n = W64`), a load from memory holding `i`
(`hm`): bits 127:0 of `%xmm{d}` become `BitVec.ofInt n.bits i`, zero-extended; bits 511:128
of `%zmm{d}` are unchanged. -/
theorem movScalarLoad {n : Width} {o : AvxOperation .W128} {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI o))
    (ho : ∀ [Labels] [SymbolResolver] (q : Std.Rco Int64) (st : MachineData)
        (next : MachineData → _root_.Effects),
      @AvxOperation.interp _ _ ⟨.W64⟩ .W128 o q st next =
        @MachineData.movScalar _ _ ⟨.W64⟩ st n (.avx (.xmm d)) (.mem a) q next)
    (hm : Mem.loadInt s.dmem (ea p k s a) n.bytes = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with zmms := s.zmms.set512 d ((s.zmms.get512 d).replaceLow
          ((BitVec.ofInt n.bits i).zeroExtend 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [movScalarLoad_interp ho hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `movss %xmm{x}, a` (`n = W32`) or `movsd` (`n = W64`), a store to mapped memory (`hm`):
the `n`-bit lane of `%xmm{x}` is written at `ea p k s a`. -/
theorem movScalarStore {n : Width} {o : AvxOperation .W128} {x : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (sseI o))
    (ho : ∀ [Labels] [SymbolResolver] (q : Std.Rco Int64) (st : MachineData)
        (next : MachineData → _root_.Effects),
      @AvxOperation.interp _ _ ⟨.W64⟩ .W128 o q st next =
        @MachineData.movScalar _ _ ⟨.W64⟩ st n (.mem a) (.avx (.xmm x)) q next)
    (hm : Mem.loadInt s.dmem (ea p k s a) n.bytes = some j)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with dmem := Mem.storeInt s.dmem (ea p k s a) n.bytes (lane s.zmms x n.bits).toInt },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [movScalarStore_interp ho hm, Kraken.Effects.All,
    Kraken.Effects.All_require_write_access]
  exact h

/-! ### Each form -/

/-- `addss %xmm{x}, %xmm{d}`: the `float` lane of `%xmm{d}` becomes the sum
(`X86Float.F32.add`) of the two lanes; bits 511:32 of `%zmm{d}` are unchanged. -/
theorem addss {d x : RegMm}
    (hk : p[k]? = some (sseI (.addss (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.add (.ofBits (lane s.zmms d 32)) (.ofBits (lane s.zmms x 32))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [addss_interp, Kraken.Effects.All]
  exact h

/-- `addss a, %xmm{d}` with a memory source holding `i` (`hm`): the `float` lane of `%xmm{d}`
becomes `X86Float.F32.add` of it and `BitVec.ofInt 32 i`. -/
theorem addssMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.addss (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.add (.ofBits (lane s.zmms d 32)) (.ofBits (BitVec.ofInt 32 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [addssMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `addsd %xmm{x}, %xmm{d}`: the `double` lane of `%xmm{d}` becomes the sum
(`X86Float.F64.add`) of the two lanes; bits 511:64 of `%zmm{d}` are unchanged. -/
theorem addsd {d x : RegMm}
    (hk : p[k]? = some (sseI (.addsd (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.add (.ofBits (lane s.zmms d 64)) (.ofBits (lane s.zmms x 64))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [addsd_interp, Kraken.Effects.All]
  exact h

/-- `addsd a, %xmm{d}` with a memory source holding `i` (`hm`): the `double` lane of `%xmm{d}`
becomes `X86Float.F64.add` of it and `BitVec.ofInt 64 i`. -/
theorem addsdMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.addsd (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.add (.ofBits (lane s.zmms d 64)) (.ofBits (BitVec.ofInt 64 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [addsdMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `subss %xmm{x}, %xmm{d}`: the `float` lane of `%xmm{d}` becomes the difference
(`X86Float.F32.sub`) of the two lanes; bits 511:32 of `%zmm{d}` are unchanged. -/
theorem subss {d x : RegMm}
    (hk : p[k]? = some (sseI (.subss (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.sub (.ofBits (lane s.zmms d 32)) (.ofBits (lane s.zmms x 32))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [subss_interp, Kraken.Effects.All]
  exact h

/-- `subss a, %xmm{d}` with a memory source holding `i` (`hm`): the `float` lane of `%xmm{d}`
becomes `X86Float.F32.sub` of it and `BitVec.ofInt 32 i`. -/
theorem subssMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.subss (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.sub (.ofBits (lane s.zmms d 32)) (.ofBits (BitVec.ofInt 32 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [subssMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `subsd %xmm{x}, %xmm{d}`: the `double` lane of `%xmm{d}` becomes the difference
(`X86Float.F64.sub`) of the two lanes; bits 511:64 of `%zmm{d}` are unchanged. -/
theorem subsd {d x : RegMm}
    (hk : p[k]? = some (sseI (.subsd (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.sub (.ofBits (lane s.zmms d 64)) (.ofBits (lane s.zmms x 64))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [subsd_interp, Kraken.Effects.All]
  exact h

/-- `subsd a, %xmm{d}` with a memory source holding `i` (`hm`): the `double` lane of `%xmm{d}`
becomes `X86Float.F64.sub` of it and `BitVec.ofInt 64 i`. -/
theorem subsdMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.subsd (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.sub (.ofBits (lane s.zmms d 64)) (.ofBits (BitVec.ofInt 64 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [subsdMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `mulss %xmm{x}, %xmm{d}`: the `float` lane of `%xmm{d}` becomes the product
(`X86Float.F32.mul`) of the two lanes; bits 511:32 of `%zmm{d}` are unchanged. -/
theorem mulss {d x : RegMm}
    (hk : p[k]? = some (sseI (.mulss (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.mul (.ofBits (lane s.zmms d 32)) (.ofBits (lane s.zmms x 32))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [mulss_interp, Kraken.Effects.All]
  exact h

/-- `mulss a, %xmm{d}` with a memory source holding `i` (`hm`): the `float` lane of `%xmm{d}`
becomes `X86Float.F32.mul` of it and `BitVec.ofInt 32 i`. -/
theorem mulssMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.mulss (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.mul (.ofBits (lane s.zmms d 32)) (.ofBits (BitVec.ofInt 32 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [mulssMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `mulsd %xmm{x}, %xmm{d}`: the `double` lane of `%xmm{d}` becomes the product
(`X86Float.F64.mul`) of the two lanes; bits 511:64 of `%zmm{d}` are unchanged. -/
theorem mulsd {d x : RegMm}
    (hk : p[k]? = some (sseI (.mulsd (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.mul (.ofBits (lane s.zmms d 64)) (.ofBits (lane s.zmms x 64))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [mulsd_interp, Kraken.Effects.All]
  exact h

/-- `mulsd a, %xmm{d}` with a memory source holding `i` (`hm`): the `double` lane of `%xmm{d}`
becomes `X86Float.F64.mul` of it and `BitVec.ofInt 64 i`. -/
theorem mulsdMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.mulsd (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.mul (.ofBits (lane s.zmms d 64)) (.ofBits (BitVec.ofInt 64 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [mulsdMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `divss %xmm{x}, %xmm{d}`: the `float` lane of `%xmm{d}` becomes the quotient
(`X86Float.F32.div`) of the two lanes; bits 511:32 of `%zmm{d}` are unchanged. -/
theorem divss {d x : RegMm}
    (hk : p[k]? = some (sseI (.divss (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.div (.ofBits (lane s.zmms d 32)) (.ofBits (lane s.zmms x 32))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [divss_interp, Kraken.Effects.All]
  exact h

/-- `divss a, %xmm{d}` with a memory source holding `i` (`hm`): the `float` lane of `%xmm{d}`
becomes `X86Float.F32.div` of it and `BitVec.ofInt 32 i`. -/
theorem divssMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.divss (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.div (.ofBits (lane s.zmms d 32)) (.ofBits (BitVec.ofInt 32 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [divssMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `divsd %xmm{x}, %xmm{d}`: the `double` lane of `%xmm{d}` becomes the quotient
(`X86Float.F64.div`) of the two lanes; bits 511:64 of `%zmm{d}` are unchanged. -/
theorem divsd {d x : RegMm}
    (hk : p[k]? = some (sseI (.divsd (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.div (.ofBits (lane s.zmms d 64)) (.ofBits (lane s.zmms x 64))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [divsd_interp, Kraken.Effects.All]
  exact h

/-- `divsd a, %xmm{d}` with a memory source holding `i` (`hm`): the `double` lane of `%xmm{d}`
becomes `X86Float.F64.div` of it and `BitVec.ofInt 64 i`. -/
theorem divsdMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.divsd (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.div (.ofBits (lane s.zmms d 64)) (.ofBits (BitVec.ofInt 64 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [divsdMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `sqrtss %xmm{x}, %xmm{d}`: the `float` lane of `%xmm{d}` becomes the square root
(`X86Float.F32.sqrt`) of that of `%xmm{x}`; bits 511:32 of `%zmm{d}` are unchanged. -/
theorem sqrtss {d x : RegMm}
    (hk : p[k]? = some (sseI (.sqrtss (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.sqrt (.ofBits (lane s.zmms x 32))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [sqrtss_interp, Kraken.Effects.All]
  exact h

/-- `sqrtss a, %xmm{d}` with a memory source holding `i` (`hm`). -/
theorem sqrtssMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.sqrtss (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.sqrt (.ofBits (BitVec.ofInt 32 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [sqrtssMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `sqrtsd %xmm{x}, %xmm{d}`: the `double` lane of `%xmm{d}` becomes the square root
(`X86Float.F64.sqrt`) of that of `%xmm{x}`; bits 511:64 of `%zmm{d}` are unchanged. -/
theorem sqrtsd {d x : RegMm}
    (hk : p[k]? = some (sseI (.sqrtsd (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.sqrt (.ofBits (lane s.zmms x 64))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [sqrtsd_interp, Kraken.Effects.All]
  exact h

/-- `sqrtsd a, %xmm{d}` with a memory source holding `i` (`hm`). -/
theorem sqrtsdMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.sqrtsd (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.sqrt (.ofBits (BitVec.ofInt 64 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [sqrtsdMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `cvtss2sd %xmm{x}, %xmm{d}`: the low 64 bits of `%xmm{d}` become the `double` value of the `float` lane
of `%xmm{x}` (`X86Float.F32.toF64`); bits 511:64 of `%zmm{d}` are unchanged. -/
theorem cvtss2sd {d x : RegMm}
    (hk : p[k]? = some (sseI (.cvtss2sd (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.toF64 (.ofBits (lane s.zmms x 32))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [cvtss2sd_interp, Kraken.Effects.All]
  exact h

/-- `cvtss2sd a, %xmm{d}` with a memory source holding `i` (`hm`, 4 bytes). -/
theorem cvtss2sdMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.cvtss2sd (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.toF64 (.ofBits (BitVec.ofInt 32 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [cvtss2sdMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `cvtsd2ss %xmm{x}, %xmm{d}`: the low 32 bits of `%xmm{d}` become the `float` nearest the `double` lane
of `%xmm{x}` (`X86Float.F64.toF32`); bits 511:32 of `%zmm{d}` are unchanged. -/
theorem cvtsd2ss {d x : RegMm}
    (hk : p[k]? = some (sseI (.cvtsd2ss (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.toF32 (.ofBits (lane s.zmms x 64))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [cvtsd2ss_interp, Kraken.Effects.All]
  exact h

/-- `cvtsd2ss a, %xmm{d}` with a memory source holding `i` (`hm`, 8 bytes). -/
theorem cvtsd2ssMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.cvtsd2ss (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.toF32 (.ofBits (BitVec.ofInt 64 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [cvtsd2ssMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `ucomiss %xmm{b}, %xmm{a}`: the status flags of the comparison of the two `float` lanes
(lean-hardware-float's `cmpRflags`: ZF, PF, CF; OF, SF, AF clear). -/
theorem ucomiss {a b : RegMm}
    (hk : p[k]? = some (sseI (.ucomiss (.xmm a) (.avx (.xmm b)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          status := .ofRflags (X86Float.F32.cmpRflags (.ofBits (lane s.zmms a 32)) (.ofBits (lane s.zmms b 32))).toBitVec },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [ucomiss_interp, Kraken.Effects.All]
  exact h

/-- `ucomiss b, %xmm{a}` with a memory operand holding `i` (`hm`). -/
theorem ucomissMem {a : RegMm} {b : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.ucomiss (.xmm a) (.mem b))))
    (hm : Mem.loadInt s.dmem (ea p k s b) 4 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          status := .ofRflags (X86Float.F32.cmpRflags (.ofBits (lane s.zmms a 32)) (.ofBits (BitVec.ofInt 32 i))).toBitVec },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [ucomissMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `ucomisd %xmm{b}, %xmm{a}`: the status flags of the comparison of the two `double` lanes
(lean-hardware-float's `cmpRflags`: ZF, PF, CF; OF, SF, AF clear). -/
theorem ucomisd {a b : RegMm}
    (hk : p[k]? = some (sseI (.ucomisd (.xmm a) (.avx (.xmm b)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          status := .ofRflags (X86Float.F64.cmpRflags (.ofBits (lane s.zmms a 64)) (.ofBits (lane s.zmms b 64))).toBitVec },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [ucomisd_interp, Kraken.Effects.All]
  exact h

/-- `ucomisd b, %xmm{a}` with a memory operand holding `i` (`hm`). -/
theorem ucomisdMem {a : RegMm} {b : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.ucomisd (.xmm a) (.mem b))))
    (hm : Mem.loadInt s.dmem (ea p k s b) 8 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          status := .ofRflags (X86Float.F64.cmpRflags (.ofBits (lane s.zmms a 64)) (.ofBits (BitVec.ofInt 64 i))).toBitVec },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [ucomisdMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `cvtsi2ssq %src, %xmm{d}`: the low 32 bits of `%xmm{d}` become the `float` nearest the
signed 64-bit value of `src`; bits 511:32 are unchanged. The flags are unchanged. -/
theorem cvtsi2ssq {d : RegMm} {src : Reg64}
    (hk : p[k]? = some (sseI (.cvtsi2ss .W64 (.xmm d) (.reg (.low src .W64)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.ofInt64 (.ofBitVec (s.regs.get64 src))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [cvtsi2ssq_interp, Kraken.Effects.All]
  exact h

/-- `cvtsi2ssq a, %xmm{d}` with a 64-bit memory source holding `j` (`hm`). -/
theorem cvtsi2ssqMem {d : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (sseI (.cvtsi2ss .W64 (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some j)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.ofInt64 (.ofBitVec (BitVec.ofInt 64 j))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [cvtsi2ssqMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `cvtsi2ssl %src, %xmm{d}`: the low 32 bits of `%xmm{d}` become the `float` nearest the
signed 32-bit value of `src` (its low 32 bits); bits 511:32 are unchanged. The flags are unchanged. -/
theorem cvtsi2ssl {d : RegMm} {src : Reg64}
    (hk : p[k]? = some (sseI (.cvtsi2ss .W32 (.xmm d) (.reg (.low src .W32)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.ofInt32 (.ofBitVec ((s.regs.get64 src).setWidth 32))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [cvtsi2ssl_interp, Kraken.Effects.All]
  exact h

/-- `cvtsi2ssl a, %xmm{d}` with a 32-bit memory source holding `j` (`hm`). -/
theorem cvtsi2sslMem {d : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (sseI (.cvtsi2ss .W32 (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some j)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.ofInt32 (.ofBitVec (BitVec.ofInt 32 j))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [cvtsi2sslMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `cvtsi2sdq %src, %xmm{d}`: the low 64 bits of `%xmm{d}` become the `double` nearest the
signed 64-bit value of `src`; bits 511:64 are unchanged. The flags are unchanged. -/
theorem cvtsi2sdq {d : RegMm} {src : Reg64}
    (hk : p[k]? = some (sseI (.cvtsi2sd .W64 (.xmm d) (.reg (.low src .W64)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.ofInt64 (.ofBitVec (s.regs.get64 src))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [cvtsi2sdq_interp, Kraken.Effects.All]
  exact h

/-- `cvtsi2sdq a, %xmm{d}` with a 64-bit memory source holding `j` (`hm`). -/
theorem cvtsi2sdqMem {d : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (sseI (.cvtsi2sd .W64 (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some j)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.ofInt64 (.ofBitVec (BitVec.ofInt 64 j))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [cvtsi2sdqMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `cvtsi2sdl %src, %xmm{d}`: the low 64 bits of `%xmm{d}` become the `double` nearest the
signed 32-bit value of `src` (its low 32 bits); bits 511:64 are unchanged. The flags are unchanged. -/
theorem cvtsi2sdl {d : RegMm} {src : Reg64}
    (hk : p[k]? = some (sseI (.cvtsi2sd .W32 (.xmm d) (.reg (.low src .W32)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.ofInt32 (.ofBitVec ((s.regs.get64 src).setWidth 32))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [cvtsi2sdl_interp, Kraken.Effects.All]
  exact h

/-- `cvtsi2sdl a, %xmm{d}` with a 32-bit memory source holding `j` (`hm`). -/
theorem cvtsi2sdlMem {d : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (sseI (.cvtsi2sd .W32 (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some j)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.ofInt32 (.ofBitVec (BitVec.ofInt 32 j))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [cvtsi2sdlMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `cvttss2si %xmm{x}, %dst` (64-bit): `dst` gets lean-hardware-float's `F32.cvtt64` of the `float`
lane. The flags are unchanged. -/
theorem cvttss2siq {dst : Reg64} {x : RegMm}
    (hk : p[k]? = some (sseI (.cvttss2si .W64 (.low dst .W64) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 dst (X86Float.F32.cvtt64 (.ofBits (lane s.zmms x 32))).toBitVec },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [cvttss2siq_interp, Kraken.Effects.All]
  exact h

/-- `cvttss2si a, %dst` (64-bit) with a memory source holding `i` (`hm`, 4 bytes). -/
theorem cvttss2siqMem {dst : Reg64} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.cvttss2si .W64 (.low dst .W64) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 dst (X86Float.F32.cvtt64 (.ofBits (BitVec.ofInt 32 i))).toBitVec },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [cvttss2siqMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `cvttss2si %xmm{x}, %dst` (32-bit): `dst` gets lean-hardware-float's `F32.cvtt32` of the `float`
lane (bits 63:32 cleared). The flags are unchanged. -/
theorem cvttss2sil {dst : Reg64} {x : RegMm}
    (hk : p[k]? = some (sseI (.cvttss2si .W32 (.low dst .W32) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 dst ((X86Float.F32.cvtt32 (.ofBits (lane s.zmms x 32))).toBitVec.zeroExtend 64) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [cvttss2sil_interp, Kraken.Effects.All]
  exact h

/-- `cvttss2si a, %dst` (32-bit) with a memory source holding `i` (`hm`, 4 bytes). -/
theorem cvttss2silMem {dst : Reg64} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.cvttss2si .W32 (.low dst .W32) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 dst ((X86Float.F32.cvtt32 (.ofBits (BitVec.ofInt 32 i))).toBitVec.zeroExtend 64) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [cvttss2silMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `cvttsd2si %xmm{x}, %dst` (64-bit): `dst` gets lean-hardware-float's `F64.cvtt64` of the `double`
lane. The flags are unchanged. -/
theorem cvttsd2siq {dst : Reg64} {x : RegMm}
    (hk : p[k]? = some (sseI (.cvttsd2si .W64 (.low dst .W64) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 dst (X86Float.F64.cvtt64 (.ofBits (lane s.zmms x 64))).toBitVec },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [cvttsd2siq_interp, Kraken.Effects.All]
  exact h

/-- `cvttsd2si a, %dst` (64-bit) with a memory source holding `i` (`hm`, 8 bytes). -/
theorem cvttsd2siqMem {dst : Reg64} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.cvttsd2si .W64 (.low dst .W64) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 dst (X86Float.F64.cvtt64 (.ofBits (BitVec.ofInt 64 i))).toBitVec },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [cvttsd2siqMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `cvttsd2si %xmm{x}, %dst` (32-bit): `dst` gets lean-hardware-float's `F64.cvtt32` of the `double`
lane (bits 63:32 cleared). The flags are unchanged. -/
theorem cvttsd2sil {dst : Reg64} {x : RegMm}
    (hk : p[k]? = some (sseI (.cvttsd2si .W32 (.low dst .W32) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 dst ((X86Float.F64.cvtt32 (.ofBits (lane s.zmms x 64))).toBitVec.zeroExtend 64) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [cvttsd2sil_interp, Kraken.Effects.All]
  exact h

/-- `cvttsd2si a, %dst` (32-bit) with a memory source holding `i` (`hm`, 8 bytes). -/
theorem cvttsd2silMem {dst : Reg64} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.cvttsd2si .W32 (.low dst .W32) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 dst ((X86Float.F64.cvtt32 (.ofBits (BitVec.ofInt 64 i))).toBitVec.zeroExtend 64) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [cvttsd2silMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `movss %xmm{x}, %xmm{d}`: the `float` lane of `%xmm{d}` becomes that of `%xmm{x}`; bits
511:32 of `%zmm{d}` are unchanged. -/
theorem movss {d x : RegMm}
    (hk : p[k]? = some (sseI (.movss (.avx (.xmm d)) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d) (lane s.zmms x 32)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [movss_interp, Kraken.Effects.All]
  exact h

/-- `movss a, %xmm{d}`, from 4 bytes holding `i` (`hm`): bits 31:0 of `%xmm{d}` become
`BitVec.ofInt 32 i`, bits 127:32 are cleared, bits 511:128 of `%zmm{d}` are unchanged. -/
theorem movssLoad {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.movss (.avx (.xmm d)) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d ((s.zmms.get512 d).replaceLow
          ((BitVec.ofInt 32 i).zeroExtend 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [movssLoad_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `movss %xmm{x}, a`: the `float` lane of `%xmm{x}` is stored in the 4 mapped bytes at
the operand's address (`hm`). -/
theorem movssStore {x : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (sseI (.movss (.mem a) (.avx (.xmm x)))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some j)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          dmem := Mem.storeInt s.dmem (ea p k s a) 4 (lane s.zmms x 32).toInt },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [movssStore_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_write_access]
  exact h

/-- `movsd %xmm{x}, %xmm{d}`: the `double` lane of `%xmm{d}` becomes that of `%xmm{x}`; bits
511:64 of `%zmm{d}` are unchanged. -/
theorem movsd {d x : RegMm}
    (hk : p[k]? = some (sseI (.movsd (.avx (.xmm d)) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d) (lane s.zmms x 64)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [movsd_interp, Kraken.Effects.All]
  exact h

/-- `movsd a, %xmm{d}`, from 8 bytes holding `i` (`hm`): bits 63:0 of `%xmm{d}` become
`BitVec.ofInt 64 i`, bits 127:64 are cleared, bits 511:128 of `%zmm{d}` are unchanged. -/
theorem movsdLoad {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.movsd (.avx (.xmm d)) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d ((s.zmms.get512 d).replaceLow
          ((BitVec.ofInt 64 i).zeroExtend 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [movsdLoad_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `movsd %xmm{x}, a`: the `double` lane of `%xmm{x}` is stored in the 8 mapped bytes at
the operand's address (`hm`). -/
theorem movsdStore {x : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (sseI (.movsd (.mem a) (.avx (.xmm x)))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some j)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          dmem := Mem.storeInt s.dmem (ea p k s a) 8 (lane s.zmms x 64).toInt },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [movsdStore_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_write_access]
  exact h

/-- `movd %src32, %xmm{dst}` (`n = W32`) or `movq %src, %xmm{dst}` (`n = W64`): bits 127:0 of
`%xmm{dst}` get the low `n` bits of `src`, zero-extended; bits 511:128 are unchanged (legacy
SSE). The flags are unchanged. -/
theorem movIn {n : Width} {dst : RegMm} {src : Reg64}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.movIn n (.xmm dst) (.reg (.low src n))))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 dst ((s.zmms.get512 dst).replaceLow
            (((s.regs.get64 src).setWidth n.bits).zeroExtend 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [movIn_interp, Kraken.Effects.All]
  exact h

/-- `movd a, %xmm{dst}` (`n = W32`) or `movq a, %xmm{dst}` (`n = W64`) from memory holding `i`
(`hm`): bits 127:0 of `%xmm{dst}` get `BitVec.ofInt n.bits i`, zero-extended; bits 511:128 are
unchanged. -/
theorem movInMem {n : Width} {dst : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.movIn n (.xmm dst) (.mem a)))))
    (hm : Mem.loadInt s.dmem (ea p k s a) n.bytes = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 dst ((s.zmms.get512 dst).replaceLow
            ((BitVec.ofInt n.bits i).zeroExtend 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [movInMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- `movd %xmm{src}, %dst32`: `dst` gets the low 32 bits of `%xmm{src}`, zero-extended. -/
theorem movOut32 {dst : Reg64} {src : RegMm}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.movOut .W32 (.reg (.low dst .W32)) (.xmm src)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 dst ((lane s.zmms src 32).zeroExtend 64) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [movOut32_interp, Kraken.Effects.All]
  exact h

/-- `movq %xmm{src}, %dst`: `dst` gets the low 64 bits of `%xmm{src}`. -/
theorem movOut64 {dst : Reg64} {src : RegMm}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.movOut .W64 (.reg (.low dst .W64)) (.xmm src)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 dst (lane s.zmms src 64) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [movOut64_interp, Kraken.Effects.All]
  exact h

/-- `movd %xmm{src}, a` (`n = W32`) or `movq %xmm{src}, a` (`n = W64`): the low `n` bits of
`%xmm{src}` are stored in the mapped bytes at the operand's address (`hm`). -/
theorem movOutMem {n : Width} {src : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.movOut n (.mem a) (.xmm src)))))
    (hm : Mem.loadInt s.dmem (ea p k s a) n.bytes = some j)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          dmem := Mem.storeInt s.dmem (ea p k s a) n.bytes (lane s.zmms src n.bits).toInt },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [movOutMem_interp hm, Kraken.Effects.All, Kraken.Effects.All_require_write_access]
  exact h

/-- `movq %xmm{x}, %xmm{d}`: bits 63:0 of `%xmm{d}` get the `double` lane of `%xmm{x}`, bits
127:64 are cleared, bits 511:128 of `%zmm{d}` are unchanged (legacy SSE). The flags are
unchanged. -/
theorem movqXmm {d x : RegMm}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.movq (.xmm d) (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d ((s.zmms.get512 d).replaceLow
            ((lane s.zmms x 64).zeroExtend 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [movqXmm_interp, Kraken.Effects.All]
  exact h

/-- `xorps` `%xmm{src}, %xmm{dst}`: bits 127:0 of `%xmm{dst}` become their bitwise
XOR with those of `%xmm{src}`; bits 511:128 are unchanged (legacy SSE). The flags are
unchanged. -/
theorem xorps {dst src : RegMm}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.xorps (.avx (.xmm dst)) (.avx (.xmm src))))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 dst ((s.zmms.get512 dst).replaceLow
            ((s.zmms.get512 dst).setWidth 128 ^^^ (s.zmms.get512 src).setWidth 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [xorps_interp, Kraken.Effects.All]
  exact h

/-- `xorps %xmm{r}, %xmm{r}`: bits 127:0 of `%xmm{r}` are cleared (so both lanes are `+0.0`);
bits 511:128 are unchanged. The flags are unchanged. -/
theorem xorpsSelf {r : RegMm}
    (hk : p[k]? = some (sseI (.xorps (.avx (.xmm r)) (.avx (.xmm r)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 r ((s.zmms.get512 r).replaceLow (0#128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [xorpsSelf_interp, Kraken.Effects.All]
  exact h

/-! ### Linked executables

The rules above step `p.toExecutable`, which resolves no symbol (its memory operands are at
`ea p k s a`). A linked run (`LRuns`) steps `p.toExecutable.withResolver R`, whose relocated
operands are at `eaL R p k s a`, `eaAt` under `R`. Every form `X` has `X_linked R`, from its
effect equation through one of three adapters: `linked` (no data access), `linkedRead`,
`linkedWrite`. -/

/-- The linear address of the memory operand `a` of the `k`-th directive of `p` in the
executable linked against `R`: `eaAt` with `p`'s labels, `R`'s symbol values and the
directive's span. Without a symbol in `a` it is `ea p k s a` (`eaL_baseDisp`). -/
abbrev eaL (R : SymbolResolver) (p : _root_.Program) [Kraken.Layout p] (k : Nat) (s : MachineData)
    (a : AddrExpr) : BitVec 64 :=
  @eaAt p.toExecutable.labels R ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩ s a

/-- The address of `d(%r)` is `%r + d` (mod 2^64), linked or not. -/
theorem eaL_baseDisp (R : SymbolResolver) (p : _root_.Program) [Kraken.Layout p] (k : Nat)
    (s : MachineData) (r : Reg64) (d : Int64) :
    eaL R p k s (baseDisp r d) = s.regs.get64 r + d.toBitVec :=
  @eaAt_baseDisp p.toExecutable.labels R _ s r d

/-- A linked step whose effects are the execute check and then `next s'`. -/
theorem linked (R : SymbolResolver) {d : _root_.Directive} {s' : MachineData}
    (hk : p[k]? = some d)
    (he : ∀ (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects),
      @Directive.interp p.toExecutable.labels R d s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩ next jmp =
      .require_exec_access ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩ fun _ =>
        next s')
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨s', p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at_withResolver R hk ?_
  rw [he]
  exact h

/-- A linked step whose effects are the execute check, a read check, then `next s'`. -/
theorem linkedRead (R : SymbolResolver) {d : _root_.Directive} {s' : MachineData}
    {addr : BitVec 64} {n : UInt64} (hk : p[k]? = some d)
    (he : ∀ (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects),
      @Directive.interp p.toExecutable.labels R d s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩ next jmp =
      .require_exec_access ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩ fun _ =>
        Kraken.require_access .require_read_access addr n fun _ => next s')
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨s', p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at_withResolver R hk ?_
  rw [he, Kraken.Effects.All, Kraken.Effects.All_require_read_access]
  exact h

/-- A linked step whose effects are the execute check, a write check, then `next s'`. -/
theorem linkedWrite (R : SymbolResolver) {d : _root_.Directive} {s' : MachineData}
    {addr : BitVec 64} {n : UInt64} (hk : p[k]? = some d)
    (he : ∀ (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects),
      @Directive.interp p.toExecutable.labels R d s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩ next jmp =
      .require_exec_access ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩ fun _ =>
        Kraken.require_access .require_write_access addr n fun _ => next s')
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨s', p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at_withResolver R hk ?_
  rw [he, Kraken.Effects.All, Kraken.Effects.All_require_write_access]
  exact h

/-- `addss` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem addss_linked (R : SymbolResolver) {d x : RegMm}
    (hk : p[k]? = some (sseI (.addss (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.add (.ofBits (lane s.zmms d 32)) (.ofBits (lane s.zmms x 32))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => addss_interp) h

/-- `addssMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem addssMem_linked (R : SymbolResolver) {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.addss (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 4 = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.add (.ofBits (lane s.zmms d 32)) (.ofBits (BitVec.ofInt 32 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => addssMem_interp hm) h

/-- `addsd` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem addsd_linked (R : SymbolResolver) {d x : RegMm}
    (hk : p[k]? = some (sseI (.addsd (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.add (.ofBits (lane s.zmms d 64)) (.ofBits (lane s.zmms x 64))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => addsd_interp) h

/-- `addsdMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem addsdMem_linked (R : SymbolResolver) {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.addsd (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 8 = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.add (.ofBits (lane s.zmms d 64)) (.ofBits (BitVec.ofInt 64 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => addsdMem_interp hm) h

/-- `subss` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem subss_linked (R : SymbolResolver) {d x : RegMm}
    (hk : p[k]? = some (sseI (.subss (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.sub (.ofBits (lane s.zmms d 32)) (.ofBits (lane s.zmms x 32))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => subss_interp) h

/-- `subssMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem subssMem_linked (R : SymbolResolver) {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.subss (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 4 = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.sub (.ofBits (lane s.zmms d 32)) (.ofBits (BitVec.ofInt 32 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => subssMem_interp hm) h

/-- `subsd` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem subsd_linked (R : SymbolResolver) {d x : RegMm}
    (hk : p[k]? = some (sseI (.subsd (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.sub (.ofBits (lane s.zmms d 64)) (.ofBits (lane s.zmms x 64))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => subsd_interp) h

/-- `subsdMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem subsdMem_linked (R : SymbolResolver) {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.subsd (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 8 = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.sub (.ofBits (lane s.zmms d 64)) (.ofBits (BitVec.ofInt 64 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => subsdMem_interp hm) h

/-- `mulss` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem mulss_linked (R : SymbolResolver) {d x : RegMm}
    (hk : p[k]? = some (sseI (.mulss (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.mul (.ofBits (lane s.zmms d 32)) (.ofBits (lane s.zmms x 32))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => mulss_interp) h

/-- `mulssMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem mulssMem_linked (R : SymbolResolver) {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.mulss (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 4 = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.mul (.ofBits (lane s.zmms d 32)) (.ofBits (BitVec.ofInt 32 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => mulssMem_interp hm) h

/-- `mulsd` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem mulsd_linked (R : SymbolResolver) {d x : RegMm}
    (hk : p[k]? = some (sseI (.mulsd (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.mul (.ofBits (lane s.zmms d 64)) (.ofBits (lane s.zmms x 64))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => mulsd_interp) h

/-- `mulsdMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem mulsdMem_linked (R : SymbolResolver) {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.mulsd (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 8 = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.mul (.ofBits (lane s.zmms d 64)) (.ofBits (BitVec.ofInt 64 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => mulsdMem_interp hm) h

/-- `divss` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem divss_linked (R : SymbolResolver) {d x : RegMm}
    (hk : p[k]? = some (sseI (.divss (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.div (.ofBits (lane s.zmms d 32)) (.ofBits (lane s.zmms x 32))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => divss_interp) h

/-- `divssMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem divssMem_linked (R : SymbolResolver) {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.divss (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 4 = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.div (.ofBits (lane s.zmms d 32)) (.ofBits (BitVec.ofInt 32 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => divssMem_interp hm) h

/-- `divsd` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem divsd_linked (R : SymbolResolver) {d x : RegMm}
    (hk : p[k]? = some (sseI (.divsd (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.div (.ofBits (lane s.zmms d 64)) (.ofBits (lane s.zmms x 64))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => divsd_interp) h

/-- `divsdMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem divsdMem_linked (R : SymbolResolver) {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.divsd (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 8 = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.div (.ofBits (lane s.zmms d 64)) (.ofBits (BitVec.ofInt 64 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => divsdMem_interp hm) h

/-- `sqrtss` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem sqrtss_linked (R : SymbolResolver) {d x : RegMm}
    (hk : p[k]? = some (sseI (.sqrtss (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.sqrt (.ofBits (lane s.zmms x 32))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => sqrtss_interp) h

/-- `sqrtssMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem sqrtssMem_linked (R : SymbolResolver) {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.sqrtss (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 4 = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.sqrt (.ofBits (BitVec.ofInt 32 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => sqrtssMem_interp hm) h

/-- `sqrtsd` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem sqrtsd_linked (R : SymbolResolver) {d x : RegMm}
    (hk : p[k]? = some (sseI (.sqrtsd (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.sqrt (.ofBits (lane s.zmms x 64))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => sqrtsd_interp) h

/-- `sqrtsdMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem sqrtsdMem_linked (R : SymbolResolver) {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.sqrtsd (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 8 = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.sqrt (.ofBits (BitVec.ofInt 64 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => sqrtsdMem_interp hm) h

/-- `cvtss2sd` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem cvtss2sd_linked (R : SymbolResolver) {d x : RegMm}
    (hk : p[k]? = some (sseI (.cvtss2sd (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.toF64 (.ofBits (lane s.zmms x 32))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => cvtss2sd_interp) h

/-- `cvtss2sdMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem cvtss2sdMem_linked (R : SymbolResolver) {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.cvtss2sd (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 4 = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.toF64 (.ofBits (BitVec.ofInt 32 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => cvtss2sdMem_interp hm) h

/-- `cvtsd2ss` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem cvtsd2ss_linked (R : SymbolResolver) {d x : RegMm}
    (hk : p[k]? = some (sseI (.cvtsd2ss (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.toF32 (.ofBits (lane s.zmms x 64))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => cvtsd2ss_interp) h

/-- `cvtsd2ssMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem cvtsd2ssMem_linked (R : SymbolResolver) {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.cvtsd2ss (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 8 = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.toF32 (.ofBits (BitVec.ofInt 64 i))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => cvtsd2ssMem_interp hm) h

/-- `ucomiss` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem ucomiss_linked (R : SymbolResolver) {a b : RegMm}
    (hk : p[k]? = some (sseI (.ucomiss (.xmm a) (.avx (.xmm b)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          status := .ofRflags (X86Float.F32.cmpRflags (.ofBits (lane s.zmms a 32)) (.ofBits (lane s.zmms b 32))).toBitVec },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => ucomiss_interp) h

/-- `ucomissMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem ucomissMem_linked (R : SymbolResolver) {a : RegMm} {b : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.ucomiss (.xmm a) (.mem b))))
    (hm : Mem.loadInt s.dmem (eaL R p k s b) 4 = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          status := .ofRflags (X86Float.F32.cmpRflags (.ofBits (lane s.zmms a 32)) (.ofBits (BitVec.ofInt 32 i))).toBitVec },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => ucomissMem_interp hm) h

/-- `ucomisd` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem ucomisd_linked (R : SymbolResolver) {a b : RegMm}
    (hk : p[k]? = some (sseI (.ucomisd (.xmm a) (.avx (.xmm b)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          status := .ofRflags (X86Float.F64.cmpRflags (.ofBits (lane s.zmms a 64)) (.ofBits (lane s.zmms b 64))).toBitVec },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => ucomisd_interp) h

/-- `ucomisdMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem ucomisdMem_linked (R : SymbolResolver) {a : RegMm} {b : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.ucomisd (.xmm a) (.mem b))))
    (hm : Mem.loadInt s.dmem (eaL R p k s b) 8 = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          status := .ofRflags (X86Float.F64.cmpRflags (.ofBits (lane s.zmms a 64)) (.ofBits (BitVec.ofInt 64 i))).toBitVec },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => ucomisdMem_interp hm) h

/-- `cvtsi2ssq` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem cvtsi2ssq_linked (R : SymbolResolver) {d : RegMm} {src : Reg64}
    (hk : p[k]? = some (sseI (.cvtsi2ss .W64 (.xmm d) (.reg (.low src .W64)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.ofInt64 (.ofBitVec (s.regs.get64 src))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => cvtsi2ssq_interp) h

/-- `cvtsi2ssqMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem cvtsi2ssqMem_linked (R : SymbolResolver) {d : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (sseI (.cvtsi2ss .W64 (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 8 = some j)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.ofInt64 (.ofBitVec (BitVec.ofInt 64 j))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => cvtsi2ssqMem_interp hm) h

/-- `cvtsi2ssl` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem cvtsi2ssl_linked (R : SymbolResolver) {d : RegMm} {src : Reg64}
    (hk : p[k]? = some (sseI (.cvtsi2ss .W32 (.xmm d) (.reg (.low src .W32)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.ofInt32 (.ofBitVec ((s.regs.get64 src).setWidth 32))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => cvtsi2ssl_interp) h

/-- `cvtsi2sslMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem cvtsi2sslMem_linked (R : SymbolResolver) {d : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (sseI (.cvtsi2ss .W32 (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 4 = some j)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.ofInt32 (.ofBitVec (BitVec.ofInt 32 j))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => cvtsi2sslMem_interp hm) h

/-- `cvtsi2sdq` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem cvtsi2sdq_linked (R : SymbolResolver) {d : RegMm} {src : Reg64}
    (hk : p[k]? = some (sseI (.cvtsi2sd .W64 (.xmm d) (.reg (.low src .W64)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.ofInt64 (.ofBitVec (s.regs.get64 src))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => cvtsi2sdq_interp) h

/-- `cvtsi2sdqMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem cvtsi2sdqMem_linked (R : SymbolResolver) {d : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (sseI (.cvtsi2sd .W64 (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 8 = some j)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.ofInt64 (.ofBitVec (BitVec.ofInt 64 j))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => cvtsi2sdqMem_interp hm) h

/-- `cvtsi2sdl` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem cvtsi2sdl_linked (R : SymbolResolver) {d : RegMm} {src : Reg64}
    (hk : p[k]? = some (sseI (.cvtsi2sd .W32 (.xmm d) (.reg (.low src .W32)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.ofInt32 (.ofBitVec ((s.regs.get64 src).setWidth 32))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => cvtsi2sdl_interp) h

/-- `cvtsi2sdlMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem cvtsi2sdlMem_linked (R : SymbolResolver) {d : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (sseI (.cvtsi2sd .W32 (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 4 = some j)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.ofInt32 (.ofBitVec (BitVec.ofInt 32 j))).toBits) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => cvtsi2sdlMem_interp hm) h

/-- `cvttss2siq` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem cvttss2siq_linked (R : SymbolResolver) {dst : Reg64} {x : RegMm}
    (hk : p[k]? = some (sseI (.cvttss2si .W64 (.low dst .W64) (.avx (.xmm x)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          regs := s.regs.set64 dst (X86Float.F32.cvtt64 (.ofBits (lane s.zmms x 32))).toBitVec },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => cvttss2siq_interp) h

/-- `cvttss2siqMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem cvttss2siqMem_linked (R : SymbolResolver) {dst : Reg64} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.cvttss2si .W64 (.low dst .W64) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 4 = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          regs := s.regs.set64 dst (X86Float.F32.cvtt64 (.ofBits (BitVec.ofInt 32 i))).toBitVec },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => cvttss2siqMem_interp hm) h

/-- `cvttss2sil` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem cvttss2sil_linked (R : SymbolResolver) {dst : Reg64} {x : RegMm}
    (hk : p[k]? = some (sseI (.cvttss2si .W32 (.low dst .W32) (.avx (.xmm x)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          regs := s.regs.set64 dst ((X86Float.F32.cvtt32 (.ofBits (lane s.zmms x 32))).toBitVec.zeroExtend 64) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => cvttss2sil_interp) h

/-- `cvttss2silMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem cvttss2silMem_linked (R : SymbolResolver) {dst : Reg64} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.cvttss2si .W32 (.low dst .W32) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 4 = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          regs := s.regs.set64 dst ((X86Float.F32.cvtt32 (.ofBits (BitVec.ofInt 32 i))).toBitVec.zeroExtend 64) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => cvttss2silMem_interp hm) h

/-- `cvttsd2siq` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem cvttsd2siq_linked (R : SymbolResolver) {dst : Reg64} {x : RegMm}
    (hk : p[k]? = some (sseI (.cvttsd2si .W64 (.low dst .W64) (.avx (.xmm x)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          regs := s.regs.set64 dst (X86Float.F64.cvtt64 (.ofBits (lane s.zmms x 64))).toBitVec },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => cvttsd2siq_interp) h

/-- `cvttsd2siqMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem cvttsd2siqMem_linked (R : SymbolResolver) {dst : Reg64} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.cvttsd2si .W64 (.low dst .W64) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 8 = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          regs := s.regs.set64 dst (X86Float.F64.cvtt64 (.ofBits (BitVec.ofInt 64 i))).toBitVec },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => cvttsd2siqMem_interp hm) h

/-- `cvttsd2sil` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem cvttsd2sil_linked (R : SymbolResolver) {dst : Reg64} {x : RegMm}
    (hk : p[k]? = some (sseI (.cvttsd2si .W32 (.low dst .W32) (.avx (.xmm x)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          regs := s.regs.set64 dst ((X86Float.F64.cvtt32 (.ofBits (lane s.zmms x 64))).toBitVec.zeroExtend 64) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => cvttsd2sil_interp) h

/-- `cvttsd2silMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem cvttsd2silMem_linked (R : SymbolResolver) {dst : Reg64} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.cvttsd2si .W32 (.low dst .W32) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 8 = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          regs := s.regs.set64 dst ((X86Float.F64.cvtt32 (.ofBits (BitVec.ofInt 64 i))).toBitVec.zeroExtend 64) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => cvttsd2silMem_interp hm) h

/-- `movss` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem movss_linked (R : SymbolResolver) {d x : RegMm}
    (hk : p[k]? = some (sseI (.movss (.avx (.xmm d)) (.avx (.xmm x)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d) (lane s.zmms x 32)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => movss_interp) h

/-- `movssLoad` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem movssLoad_linked (R : SymbolResolver) {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.movss (.avx (.xmm d)) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 4 = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d ((s.zmms.get512 d).replaceLow
          ((BitVec.ofInt 32 i).zeroExtend 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => movssLoad_interp hm) h

/-- `movssStore` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem movssStore_linked (R : SymbolResolver) {x : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (sseI (.movss (.mem a) (.avx (.xmm x)))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 4 = some j)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          dmem := Mem.storeInt s.dmem (eaL R p k s a) 4 (lane s.zmms x 32).toInt },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedWrite R hk (fun _ _ => movssStore_interp hm) h

/-- `movsd` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem movsd_linked (R : SymbolResolver) {d x : RegMm}
    (hk : p[k]? = some (sseI (.movsd (.avx (.xmm d)) (.avx (.xmm x)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d) (lane s.zmms x 64)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => movsd_interp) h

/-- `movsdLoad` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem movsdLoad_linked (R : SymbolResolver) {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.movsd (.avx (.xmm d)) (.mem a))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 8 = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d ((s.zmms.get512 d).replaceLow
          ((BitVec.ofInt 64 i).zeroExtend 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => movsdLoad_interp hm) h

/-- `movsdStore` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem movsdStore_linked (R : SymbolResolver) {x : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (sseI (.movsd (.mem a) (.avx (.xmm x)))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) 8 = some j)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          dmem := Mem.storeInt s.dmem (eaL R p k s a) 8 (lane s.zmms x 64).toInt },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedWrite R hk (fun _ _ => movsdStore_interp hm) h

/-- `movIn` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem movIn_linked (R : SymbolResolver) {n : Width} {dst : RegMm} {src : Reg64}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.movIn n (.xmm dst) (.reg (.low src n))))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 dst ((s.zmms.get512 dst).replaceLow
            (((s.regs.get64 src).setWidth n.bits).zeroExtend 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => movIn_interp) h

/-- `movInMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem movInMem_linked (R : SymbolResolver) {n : Width} {dst : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.movIn n (.xmm dst) (.mem a)))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) n.bytes = some i)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 dst ((s.zmms.get512 dst).replaceLow
            ((BitVec.ofInt n.bits i).zeroExtend 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedRead R hk (fun _ _ => movInMem_interp hm) h

/-- `movOut32` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem movOut32_linked (R : SymbolResolver) {dst : Reg64} {src : RegMm}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.movOut .W32 (.reg (.low dst .W32)) (.xmm src)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          regs := s.regs.set64 dst ((lane s.zmms src 32).zeroExtend 64) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => movOut32_interp) h

/-- `movOut64` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem movOut64_linked (R : SymbolResolver) {dst : Reg64} {src : RegMm}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.movOut .W64 (.reg (.low dst .W64)) (.xmm src)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          regs := s.regs.set64 dst (lane s.zmms src 64) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => movOut64_interp) h

/-- `movOutMem` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem movOutMem_linked (R : SymbolResolver) {n : Width} {src : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.movOut n (.mem a) (.xmm src)))))
    (hm : Mem.loadInt s.dmem (eaL R p k s a) n.bytes = some j)
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          dmem := Mem.storeInt s.dmem (eaL R p k s a) n.bytes (lane s.zmms src n.bits).toInt },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linkedWrite R hk (fun _ _ => movOutMem_interp hm) h

/-- `movqXmm` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem movqXmm_linked (R : SymbolResolver) {d x : RegMm}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.movq (.xmm d) (.xmm x)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 d ((s.zmms.get512 d).replaceLow
            ((lane s.zmms x 64).zeroExtend 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => movqXmm_interp) h

/-- `xorps` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem xorps_linked (R : SymbolResolver) {dst src : RegMm}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.xorps (.avx (.xmm dst)) (.avx (.xmm src))))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 dst ((s.zmms.get512 dst).replaceLow
            ((s.zmms.get512 dst).setWidth 128 ^^^ (s.zmms.get512 src).setWidth 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => xorps_interp) h

/-- `xorpsSelf` in the executable linked against `R` (`p.toExecutable.withResolver R`). -/
theorem xorpsSelf_linked (R : SymbolResolver) {r : RegMm}
    (hk : p[k]? = some (sseI (.xorps (.avx (.xmm r)) (.avx (.xmm r)))))
    (h : Eventually (step1 (p.toExecutable.withResolver R)) post
      ⟨{ s with
          zmms := s.zmms.set512 r ((s.zmms.get512 r).replaceLow (0#128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 (p.toExecutable.withResolver R)) post ⟨s, p.toExecutable.addrOf k⟩ :=
  linked R hk (fun _ _ => xorpsSelf_interp) h

end Step

end X86Asm
