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
`X86Asm.Feasibility.Float` (and through it `X86Asm.Feasibility.ConstPool` and lean-x86-float), not
the builtins: `X86Asm.Step` and `X86Asm.Builtin.SseStep` import it and re-export its lemmas.

Each stepping lemma steps the instruction at index `k` of any program `p`, with symbolic
registers, as `X86Asm.Step` does: from the continuation's `Eventually` at the state after the
instruction (`p.toExecutable.addrOf (k + 1)`) it concludes `Eventually` at index `k`. The state
after the step is written with `RegZmms.set512`, `Reg64s.set64`, a record update of `status` or
`dmem`, `legacyLow` (a legacy scalar write: the low `n` bits of `%zmm{d}` replaced, bits 511:n
kept), `BitVec.replaceLow` (bits 127:0 replaced, 511:128 kept), and the lean-x86-float function
Kraken uses (`X86Float.F32.add`, `X86Float.F64.cvtt64`, …: round to nearest even, exceptions
masked; Kraken does not model MXCSR). A scalar lane is read as `lane s.zmms r n`.

A memory source `.mem a` is read at `ea p k s a` (the linear address of `a` in the directive at
index `k`: `ea_baseDisp` evaluates `disp(%r)`, e.g. `disp(%rsp)`). The read is `n.bytes` bytes
from there, Kraken's `require_read_access` span `[ea p k s a, ea p k s a + n.bytes)`. The
lemma's hypothesis `Mem.loadInt s.dmem (ea p k s a) n.bytes = some i` says those bytes are
mapped and hold `i`; the value read is `BitVec.ofInt n.bits i`. From a separating conjunct
`s.dmem =⋆ Eq (bs.At (ea p k s a)) ⋆ F` with `bs.length = n.bytes`, `Mem.loadInt_sep` gives it
with `i = Int.ofBytes bs`. A store (`movss`/`movsd`/`movd`/`movq` to memory) writes the same
span, which must be mapped (`Mem.loadInt … = some j`), and leaves
`Mem.storeInt s.dmem (ea p k s a) n.bytes v.toInt`. Under `Effects.All` the access requirements
pass straight through (`Kraken.Effects.All_require_read_access`), so the span is fixed by the
load or store alone.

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

/-- A load of `w` bits from mapped memory holding `i`. -/
theorem all_load {s : MachineData} {addr : BitVec 64} {w : Width} {i : Int}
    {ret : w.type → MachineData → Effects} {post : MachineState → Prop}
    (hm : Mem.loadInt s.dmem addr w.bytes = some i)
    (h : (ret (BitVec.ofInt w.bits i) s).All post) :
    (s.load addr w ret).All post := by
  unfold MachineData.load
  rw [Kraken.Effects.All_require_read_access]
  simp only [hm]
  exact h

/-- A store of `w` bits to mapped memory. -/
theorem all_store {s : MachineData} {addr : BitVec 64} {w : Width} {v : w.type} {j : Int}
    {ret : MachineData → Effects} {post : MachineState → Prop}
    (hm : Mem.loadInt s.dmem addr w.bytes = some j)
    (h : (ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }).All post) :
    (s.store addr v ret).All post := by
  unfold MachineData.store
  rw [Kraken.Effects.All_require_write_access]
  simp only [hm]
  exact h

/-! ## Instruction steps -/

variable {p : _root_.Program} [WellFormedLayout p] {k : Nat} {post : MachineState → Prop}
  {s : MachineData}

/-- A legacy SSE instruction at 64-bit address size. -/
abbrev sseI (o : AvxOperation .W128) : _root_.Directive := .instr (.avx .W64 .W128 o)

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
  simp only [Directive.interp, Instr.interp, ho, MachineData.sseScalar, AvxRegOrMem.interpScalar,
    MachineData.setAvxLegacyReg, setLegacyLow, Kraken.Effects.All]
  have hb : n.bits ≤ 128 := by cases n <;> decide
  have hb' : m.bits ≤ 128 := by cases m <;> decide
  rw [take_get_xmm _ _ _ hb, take_get_xmm _ _ _ hb']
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
  simp only [Directive.interp, Instr.interp, ho, MachineData.sseScalar, AvxRegOrMem.interpScalar,
    RegOrMem.interp, Kraken.Effects.All]
  refine all_load hm ?_
  simp only [MachineData.setAvxLegacyReg, setLegacyLow]
  have hb' : m.bits ≤ 128 := by cases m <;> decide
  rw [take_get_xmm _ _ _ hb']
  exact h

/-! ### Arithmetic, comparison and conversion -/

/-- `addss %xmm{x}, %xmm{d}`: the `float` lane of `%xmm{d}` becomes the sum
(`X86Float.F32.add`) of the two lanes; bits 511:32 of `%zmm{d}` are unchanged. -/
theorem addss {d x : RegMm}
    (hk : p[k]? = some (sseI (.addss (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.add (lane s.zmms d 32) (lane s.zmms x 32))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalar (n := .W32) X86Float.F32.add hk (fun _ _ _ => rfl) h

/-- `addss a, %xmm{d}` with a memory source holding `i` (`hm`): the `float` lane of `%xmm{d}`
becomes `X86Float.F32.add` of it and `BitVec.ofInt 32 i`. -/
theorem addssMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.addss (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.add (lane s.zmms d 32) (BitVec.ofInt 32 i))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalarMem (n := .W32) (m := .W32) X86Float.F32.add hk (fun _ _ _ => rfl) hm h

/-- `addsd %xmm{x}, %xmm{d}`: the `double` lane of `%xmm{d}` becomes the sum
(`X86Float.F64.add`) of the two lanes; bits 511:64 of `%zmm{d}` are unchanged. -/
theorem addsd {d x : RegMm}
    (hk : p[k]? = some (sseI (.addsd (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.add (lane s.zmms d 64) (lane s.zmms x 64))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalar (n := .W64) X86Float.F64.add hk (fun _ _ _ => rfl) h

/-- `addsd a, %xmm{d}` with a memory source holding `i` (`hm`): the `double` lane of `%xmm{d}`
becomes `X86Float.F64.add` of it and `BitVec.ofInt 64 i`. -/
theorem addsdMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.addsd (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.add (lane s.zmms d 64) (BitVec.ofInt 64 i))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalarMem (n := .W64) (m := .W64) X86Float.F64.add hk (fun _ _ _ => rfl) hm h

/-- `subss %xmm{x}, %xmm{d}`: the `float` lane of `%xmm{d}` becomes the difference
(`X86Float.F32.sub`) of the two lanes; bits 511:32 of `%zmm{d}` are unchanged. -/
theorem subss {d x : RegMm}
    (hk : p[k]? = some (sseI (.subss (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.sub (lane s.zmms d 32) (lane s.zmms x 32))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalar (n := .W32) X86Float.F32.sub hk (fun _ _ _ => rfl) h

/-- `subss a, %xmm{d}` with a memory source holding `i` (`hm`): the `float` lane of `%xmm{d}`
becomes `X86Float.F32.sub` of it and `BitVec.ofInt 32 i`. -/
theorem subssMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.subss (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.sub (lane s.zmms d 32) (BitVec.ofInt 32 i))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalarMem (n := .W32) (m := .W32) X86Float.F32.sub hk (fun _ _ _ => rfl) hm h

/-- `subsd %xmm{x}, %xmm{d}`: the `double` lane of `%xmm{d}` becomes the difference
(`X86Float.F64.sub`) of the two lanes; bits 511:64 of `%zmm{d}` are unchanged. -/
theorem subsd {d x : RegMm}
    (hk : p[k]? = some (sseI (.subsd (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.sub (lane s.zmms d 64) (lane s.zmms x 64))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalar (n := .W64) X86Float.F64.sub hk (fun _ _ _ => rfl) h

/-- `subsd a, %xmm{d}` with a memory source holding `i` (`hm`): the `double` lane of `%xmm{d}`
becomes `X86Float.F64.sub` of it and `BitVec.ofInt 64 i`. -/
theorem subsdMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.subsd (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.sub (lane s.zmms d 64) (BitVec.ofInt 64 i))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalarMem (n := .W64) (m := .W64) X86Float.F64.sub hk (fun _ _ _ => rfl) hm h

/-- `mulss %xmm{x}, %xmm{d}`: the `float` lane of `%xmm{d}` becomes the product
(`X86Float.F32.mul`) of the two lanes; bits 511:32 of `%zmm{d}` are unchanged. -/
theorem mulss {d x : RegMm}
    (hk : p[k]? = some (sseI (.mulss (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.mul (lane s.zmms d 32) (lane s.zmms x 32))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalar (n := .W32) X86Float.F32.mul hk (fun _ _ _ => rfl) h

/-- `mulss a, %xmm{d}` with a memory source holding `i` (`hm`): the `float` lane of `%xmm{d}`
becomes `X86Float.F32.mul` of it and `BitVec.ofInt 32 i`. -/
theorem mulssMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.mulss (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.mul (lane s.zmms d 32) (BitVec.ofInt 32 i))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalarMem (n := .W32) (m := .W32) X86Float.F32.mul hk (fun _ _ _ => rfl) hm h

/-- `mulsd %xmm{x}, %xmm{d}`: the `double` lane of `%xmm{d}` becomes the product
(`X86Float.F64.mul`) of the two lanes; bits 511:64 of `%zmm{d}` are unchanged. -/
theorem mulsd {d x : RegMm}
    (hk : p[k]? = some (sseI (.mulsd (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.mul (lane s.zmms d 64) (lane s.zmms x 64))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalar (n := .W64) X86Float.F64.mul hk (fun _ _ _ => rfl) h

/-- `mulsd a, %xmm{d}` with a memory source holding `i` (`hm`): the `double` lane of `%xmm{d}`
becomes `X86Float.F64.mul` of it and `BitVec.ofInt 64 i`. -/
theorem mulsdMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.mulsd (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.mul (lane s.zmms d 64) (BitVec.ofInt 64 i))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalarMem (n := .W64) (m := .W64) X86Float.F64.mul hk (fun _ _ _ => rfl) hm h

/-- `divss %xmm{x}, %xmm{d}`: the `float` lane of `%xmm{d}` becomes the quotient
(`X86Float.F32.div`) of the two lanes; bits 511:32 of `%zmm{d}` are unchanged. -/
theorem divss {d x : RegMm}
    (hk : p[k]? = some (sseI (.divss (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.div (lane s.zmms d 32) (lane s.zmms x 32))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalar (n := .W32) X86Float.F32.div hk (fun _ _ _ => rfl) h

/-- `divss a, %xmm{d}` with a memory source holding `i` (`hm`): the `float` lane of `%xmm{d}`
becomes `X86Float.F32.div` of it and `BitVec.ofInt 32 i`. -/
theorem divssMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.divss (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.div (lane s.zmms d 32) (BitVec.ofInt 32 i))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalarMem (n := .W32) (m := .W32) X86Float.F32.div hk (fun _ _ _ => rfl) hm h

/-- `divsd %xmm{x}, %xmm{d}`: the `double` lane of `%xmm{d}` becomes the quotient
(`X86Float.F64.div`) of the two lanes; bits 511:64 of `%zmm{d}` are unchanged. -/
theorem divsd {d x : RegMm}
    (hk : p[k]? = some (sseI (.divsd (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.div (lane s.zmms d 64) (lane s.zmms x 64))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalar (n := .W64) X86Float.F64.div hk (fun _ _ _ => rfl) h

/-- `divsd a, %xmm{d}` with a memory source holding `i` (`hm`): the `double` lane of `%xmm{d}`
becomes `X86Float.F64.div` of it and `BitVec.ofInt 64 i`. -/
theorem divsdMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.divsd (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.div (lane s.zmms d 64) (BitVec.ofInt 64 i))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalarMem (n := .W64) (m := .W64) X86Float.F64.div hk (fun _ _ _ => rfl) hm h

/-- `sqrtss %xmm{x}, %xmm{d}`: the `float` lane of `%xmm{d}` becomes the square root
(`X86Float.F32.sqrt`) of that of `%xmm{x}`; bits 511:32 of `%zmm{d}` are unchanged. -/
theorem sqrtss {d x : RegMm}
    (hk : p[k]? = some (sseI (.sqrtss (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.sqrt (lane s.zmms x 32))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalar (n := .W32) (fun _ b => X86Float.F32.sqrt b) hk (fun _ _ _ => rfl) h

/-- `sqrtss a, %xmm{d}` with a memory source holding `i` (`hm`). -/
theorem sqrtssMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.sqrtss (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.sqrt (BitVec.ofInt 32 i))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalarMem (n := .W32) (m := .W32) (fun _ b => X86Float.F32.sqrt b) hk (fun _ _ _ => rfl) hm h

/-- `sqrtsd %xmm{x}, %xmm{d}`: the `double` lane of `%xmm{d}` becomes the square root
(`X86Float.F64.sqrt`) of that of `%xmm{x}`; bits 511:64 of `%zmm{d}` are unchanged. -/
theorem sqrtsd {d x : RegMm}
    (hk : p[k]? = some (sseI (.sqrtsd (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.sqrt (lane s.zmms x 64))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalar (n := .W64) (fun _ b => X86Float.F64.sqrt b) hk (fun _ _ _ => rfl) h

/-- `sqrtsd a, %xmm{d}` with a memory source holding `i` (`hm`). -/
theorem sqrtsdMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.sqrtsd (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.sqrt (BitVec.ofInt 64 i))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalarMem (n := .W64) (m := .W64) (fun _ b => X86Float.F64.sqrt b) hk (fun _ _ _ => rfl) hm h

/-- `cvtss2sd %xmm{x}, %xmm{d}`: the low 64 bits of `%xmm{d}` become the `double` value of the `float` lane
of `%xmm{x}` (`X86Float.F32.toF64`); bits 511:64 of `%zmm{d}` are unchanged. -/
theorem cvtss2sd {d x : RegMm}
    (hk : p[k]? = some (sseI (.cvtss2sd (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.toF64 (lane s.zmms x 32))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalarNM (n := .W32) (m := .W64) (fun _ b => X86Float.F32.toF64 b) hk (fun _ _ _ => rfl) h

/-- `cvtss2sd a, %xmm{d}` with a memory source holding `i` (`hm`, 4 bytes). -/
theorem cvtss2sdMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.cvtss2sd (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.toF64 (BitVec.ofInt 32 i))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalarMem (n := .W32) (m := .W64) (fun _ b => X86Float.F32.toF64 b) hk (fun _ _ _ => rfl) hm h

/-- `cvtsd2ss %xmm{x}, %xmm{d}`: the low 32 bits of `%xmm{d}` become the `float` nearest the `double` lane
of `%xmm{x}` (`X86Float.F64.toF32`); bits 511:32 of `%zmm{d}` are unchanged. -/
theorem cvtsd2ss {d x : RegMm}
    (hk : p[k]? = some (sseI (.cvtsd2ss (.xmm d) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.toF32 (lane s.zmms x 64))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalarNM (n := .W64) (m := .W32) (fun _ b => X86Float.F64.toF32 b) hk (fun _ _ _ => rfl) h

/-- `cvtsd2ss a, %xmm{d}` with a memory source holding `i` (`hm`, 8 bytes). -/
theorem cvtsd2ssMem {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.cvtsd2ss (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.toF32 (BitVec.ofInt 64 i))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  scalarMem (n := .W64) (m := .W32) (fun _ b => X86Float.F64.toF32 b) hk (fun _ _ _ => rfl) hm h

/-- `ucomiss %xmm{b}, %xmm{a}`: the status flags of the comparison of the two `float` lanes
(lean-x86-float's `cmpRflags`: ZF, PF, CF; OF, SF, AF clear). -/
theorem ucomiss {a b : RegMm}
    (hk : p[k]? = some (sseI (.ucomiss (.xmm a) (.avx (.xmm b)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with status := .ofRflags (X86Float.F32.cmpRflags (lane s.zmms a 32) (lane s.zmms b 32)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpScalar,
    Kraken.Effects.All]
  rw [take_get_xmm _ _ _ (by decide), take_get_xmm _ _ _ (by decide)]
  exact h

/-- `ucomiss b, %xmm{a}` with a memory operand holding `i` (`hm`). -/
theorem ucomissMem {a : RegMm} {b : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.ucomiss (.xmm a) (.mem b))))
    (hm : Mem.loadInt s.dmem (ea p k s b) 4 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with status := .ofRflags (X86Float.F32.cmpRflags (lane s.zmms a 32) (BitVec.ofInt 32 i)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpScalar,
    RegOrMem.interp, Kraken.Effects.All]
  refine all_load (w := .W32) hm ?_
  simp only [Kraken.Effects.All]
  rw [take_get_xmm _ _ _ (by decide)]
  exact h

/-- `ucomisd %xmm{b}, %xmm{a}`: the status flags of the comparison of the two `double` lanes
(lean-x86-float's `cmpRflags`: ZF, PF, CF; OF, SF, AF clear). -/
theorem ucomisd {a b : RegMm}
    (hk : p[k]? = some (sseI (.ucomisd (.xmm a) (.avx (.xmm b)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with status := .ofRflags (X86Float.F64.cmpRflags (lane s.zmms a 64) (lane s.zmms b 64)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpScalar,
    Kraken.Effects.All]
  rw [take_get_xmm _ _ _ (by decide), take_get_xmm _ _ _ (by decide)]
  exact h

/-- `ucomisd b, %xmm{a}` with a memory operand holding `i` (`hm`). -/
theorem ucomisdMem {a : RegMm} {b : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.ucomisd (.xmm a) (.mem b))))
    (hm : Mem.loadInt s.dmem (ea p k s b) 8 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with status := .ofRflags (X86Float.F64.cmpRflags (lane s.zmms a 64) (BitVec.ofInt 64 i)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpScalar,
    RegOrMem.interp, Kraken.Effects.All]
  refine all_load (w := .W64) hm ?_
  simp only [Kraken.Effects.All]
  rw [take_get_xmm _ _ _ (by decide)]
  exact h

/-- `cvtsi2ssq %src, %xmm{d}`: the low 32 bits of `%xmm{d}` become the `float` nearest the
signed 64-bit value of `src`; bits 511:32 are unchanged. The flags are unchanged. -/
theorem cvtsi2ssq {d : RegMm} {src : Reg64}
    (hk : p[k]? = some (sseI (.cvtsi2ss .W64 (.xmm d) (.reg (.low src .W64)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.ofInt64 (s.regs.get64 src))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, RegOrMem.interp,
    MachineData.setAvxLegacyReg, setLegacyLow, get_low, Width.cvtsi2ss, Kraken.Effects.All]
  refine cast (congrArg _ ?_) h
  simp

/-- `cvtsi2ssq a, %xmm{d}` with a 64-bit memory source holding `j` (`hm`). -/
theorem cvtsi2ssqMem {d : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (sseI (.cvtsi2ss .W64 (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some j)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.ofInt64 (BitVec.ofInt 64 j))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, RegOrMem.interp,
    Kraken.Effects.All]
  refine all_load (w := .W64) hm ?_
  simp only [MachineData.setAvxLegacyReg, setLegacyLow, Width.cvtsi2ss, Kraken.Effects.All]
  exact h

/-- `cvtsi2ssl %src, %xmm{d}`: the low 32 bits of `%xmm{d}` become the `float` nearest the
signed 32-bit value of `src` (its low 32 bits); bits 511:32 are unchanged. The flags are unchanged. -/
theorem cvtsi2ssl {d : RegMm} {src : Reg64}
    (hk : p[k]? = some (sseI (.cvtsi2ss .W32 (.xmm d) (.reg (.low src .W32)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.ofInt32 ((s.regs.get64 src).setWidth 32))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, RegOrMem.interp,
    MachineData.setAvxLegacyReg, setLegacyLow, get_low, Width.cvtsi2ss, Kraken.Effects.All]
  refine cast (congrArg _ ?_) h
  simp

/-- `cvtsi2ssl a, %xmm{d}` with a 32-bit memory source holding `j` (`hm`). -/
theorem cvtsi2sslMem {d : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (sseI (.cvtsi2ss .W32 (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some j)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F32.ofInt32 (BitVec.ofInt 32 j))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, RegOrMem.interp,
    Kraken.Effects.All]
  refine all_load (w := .W32) hm ?_
  simp only [MachineData.setAvxLegacyReg, setLegacyLow, Width.cvtsi2ss, Kraken.Effects.All]
  exact h

/-- `cvtsi2sdq %src, %xmm{d}`: the low 64 bits of `%xmm{d}` become the `double` nearest the
signed 64-bit value of `src`; bits 511:64 are unchanged. The flags are unchanged. -/
theorem cvtsi2sdq {d : RegMm} {src : Reg64}
    (hk : p[k]? = some (sseI (.cvtsi2sd .W64 (.xmm d) (.reg (.low src .W64)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.ofInt64 (s.regs.get64 src))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, RegOrMem.interp,
    MachineData.setAvxLegacyReg, setLegacyLow, get_low, Width.cvtsi2sd, Kraken.Effects.All]
  refine cast (congrArg _ ?_) h
  simp

/-- `cvtsi2sdq a, %xmm{d}` with a 64-bit memory source holding `j` (`hm`). -/
theorem cvtsi2sdqMem {d : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (sseI (.cvtsi2sd .W64 (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some j)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.ofInt64 (BitVec.ofInt 64 j))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, RegOrMem.interp,
    Kraken.Effects.All]
  refine all_load (w := .W64) hm ?_
  simp only [MachineData.setAvxLegacyReg, setLegacyLow, Width.cvtsi2sd, Kraken.Effects.All]
  exact h

/-- `cvtsi2sdl %src, %xmm{d}`: the low 64 bits of `%xmm{d}` become the `double` nearest the
signed 32-bit value of `src` (its low 32 bits); bits 511:64 are unchanged. The flags are unchanged. -/
theorem cvtsi2sdl {d : RegMm} {src : Reg64}
    (hk : p[k]? = some (sseI (.cvtsi2sd .W32 (.xmm d) (.reg (.low src .W32)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.ofInt32 ((s.regs.get64 src).setWidth 32))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, RegOrMem.interp,
    MachineData.setAvxLegacyReg, setLegacyLow, get_low, Width.cvtsi2sd, Kraken.Effects.All]
  refine cast (congrArg _ ?_) h
  simp

/-- `cvtsi2sdl a, %xmm{d}` with a 32-bit memory source holding `j` (`hm`). -/
theorem cvtsi2sdlMem {d : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (sseI (.cvtsi2sd .W32 (.xmm d) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some j)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (X86Float.F64.ofInt32 (BitVec.ofInt 32 j))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, RegOrMem.interp,
    Kraken.Effects.All]
  refine all_load (w := .W32) hm ?_
  simp only [MachineData.setAvxLegacyReg, setLegacyLow, Width.cvtsi2sd, Kraken.Effects.All]
  exact h

/-- `cvttss2si %xmm{x}, %dst` (64-bit): `dst` gets lean-x86-float's `F32.cvtt64` of the `float`
lane. The flags are unchanged. -/
theorem cvttss2siq {dst : Reg64} {x : RegMm}
    (hk : p[k]? = some (sseI (.cvttss2si .W64 (.low dst .W64) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst (X86Float.F32.cvtt64 (lane s.zmms x 32)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpScalar,
    MachineData.setReg, set_low64, Width.cvttss2si, Kraken.Effects.All]
  rw [take_get_xmm _ _ _ (by decide)]
  exact h

/-- `cvttss2si a, %dst` (64-bit) with a memory source holding `i` (`hm`, 4 bytes). -/
theorem cvttss2siqMem {dst : Reg64} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.cvttss2si .W64 (.low dst .W64) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst (X86Float.F32.cvtt64 (BitVec.ofInt 32 i)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpScalar,
    RegOrMem.interp, Kraken.Effects.All]
  refine all_load (w := .W32) hm ?_
  simp only [MachineData.setReg, set_low64, Width.cvttss2si, Kraken.Effects.All]
  exact h

/-- `cvttss2si %xmm{x}, %dst` (32-bit): `dst` gets lean-x86-float's `F32.cvtt32` of the `float`
lane (bits 63:32 cleared). The flags are unchanged. -/
theorem cvttss2sil {dst : Reg64} {x : RegMm}
    (hk : p[k]? = some (sseI (.cvttss2si .W32 (.low dst .W32) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst ((X86Float.F32.cvtt32 (lane s.zmms x 32)).zeroExtend 64) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpScalar,
    MachineData.setReg, set_low32, Width.cvttss2si, Kraken.Effects.All]
  rw [take_get_xmm _ _ _ (by decide)]
  exact h

/-- `cvttss2si a, %dst` (32-bit) with a memory source holding `i` (`hm`, 4 bytes). -/
theorem cvttss2silMem {dst : Reg64} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.cvttss2si .W32 (.low dst .W32) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst ((X86Float.F32.cvtt32 (BitVec.ofInt 32 i)).zeroExtend 64) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpScalar,
    RegOrMem.interp, Kraken.Effects.All]
  refine all_load (w := .W32) hm ?_
  simp only [MachineData.setReg, set_low32, Width.cvttss2si, Kraken.Effects.All]
  exact h

/-- `cvttsd2si %xmm{x}, %dst` (64-bit): `dst` gets lean-x86-float's `F64.cvtt64` of the `double`
lane. The flags are unchanged. -/
theorem cvttsd2siq {dst : Reg64} {x : RegMm}
    (hk : p[k]? = some (sseI (.cvttsd2si .W64 (.low dst .W64) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst (X86Float.F64.cvtt64 (lane s.zmms x 64)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpScalar,
    MachineData.setReg, set_low64, Width.cvttsd2si, Kraken.Effects.All]
  rw [take_get_xmm _ _ _ (by decide)]
  exact h

/-- `cvttsd2si a, %dst` (64-bit) with a memory source holding `i` (`hm`, 8 bytes). -/
theorem cvttsd2siqMem {dst : Reg64} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.cvttsd2si .W64 (.low dst .W64) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst (X86Float.F64.cvtt64 (BitVec.ofInt 64 i)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpScalar,
    RegOrMem.interp, Kraken.Effects.All]
  refine all_load (w := .W64) hm ?_
  simp only [MachineData.setReg, set_low64, Width.cvttsd2si, Kraken.Effects.All]
  exact h

/-- `cvttsd2si %xmm{x}, %dst` (32-bit): `dst` gets lean-x86-float's `F64.cvtt32` of the `double`
lane (bits 63:32 cleared). The flags are unchanged. -/
theorem cvttsd2sil {dst : Reg64} {x : RegMm}
    (hk : p[k]? = some (sseI (.cvttsd2si .W32 (.low dst .W32) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst ((X86Float.F64.cvtt32 (lane s.zmms x 64)).zeroExtend 64) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpScalar,
    MachineData.setReg, set_low32, Width.cvttsd2si, Kraken.Effects.All]
  rw [take_get_xmm _ _ _ (by decide)]
  exact h

/-- `cvttsd2si a, %dst` (32-bit) with a memory source holding `i` (`hm`, 8 bytes). -/
theorem cvttsd2silMem {dst : Reg64} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.cvttsd2si .W32 (.low dst .W32) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst ((X86Float.F64.cvtt32 (BitVec.ofInt 64 i)).zeroExtend 64) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpScalar,
    RegOrMem.interp, Kraken.Effects.All]
  refine all_load (w := .W64) hm ?_
  simp only [MachineData.setReg, set_low32, Width.cvttsd2si, Kraken.Effects.All]
  exact h

/-! ### Scalar moves -/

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
  simp only [Directive.interp, Instr.interp, ho, MachineData.movScalar,
    MachineData.setAvxLegacyReg, setLegacyLow, Kraken.Effects.All]
  have hb : n.bits ≤ 128 := by cases n <;> decide
  rw [take_get_xmm _ _ _ hb]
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
  simp only [Directive.interp, Instr.interp, ho, MachineData.movScalar, RegOrMem.interp,
    Kraken.Effects.All]
  exact all_load hm h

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
  simp only [Directive.interp, Instr.interp, ho, MachineData.movScalar, MachineData.set,
    Kraken.Effects.All]
  have hb : n.bits ≤ 128 := by cases n <;> decide
  rw [take_get_xmm _ _ _ hb]
  exact all_store hm h

/-- `movss %xmm{x}, %xmm{d}`: the `float` lane of `%xmm{d}` becomes that of `%xmm{x}`; bits
511:32 of `%zmm{d}` are unchanged. -/
theorem movss {d x : RegMm}
    (hk : p[k]? = some (sseI (.movss (.avx (.xmm d)) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d) (lane s.zmms x 32)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  movScalar (n := .W32) hk (fun _ _ _ => rfl) h

/-- `movsd %xmm{x}, %xmm{d}`: the `double` lane of `%xmm{d}` becomes that of `%xmm{x}`; bits
511:64 of `%zmm{d}` are unchanged. -/
theorem movsd {d x : RegMm}
    (hk : p[k]? = some (sseI (.movsd (.avx (.xmm d)) (.avx (.xmm x)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d) (lane s.zmms x 64)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  movScalar (n := .W64) hk (fun _ _ _ => rfl) h

/-- `movss a, %xmm{d}`, from 4 bytes holding `i` (`hm`): bits 31:0 of `%xmm{d}` become
`BitVec.ofInt 32 i`, bits 127:32 are cleared, bits 511:128 of `%zmm{d}` are unchanged. -/
theorem movssLoad {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.movss (.avx (.xmm d)) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with zmms := s.zmms.set512 d ((s.zmms.get512 d).replaceLow
          ((BitVec.ofInt 32 i).zeroExtend 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  movScalarLoad (n := .W32) hk (fun _ _ _ => rfl) hm h

/-- `movsd a, %xmm{d}`, from 8 bytes holding `i` (`hm`): bits 63:0 of `%xmm{d}` become
`BitVec.ofInt 64 i`, bits 127:64 are cleared, bits 511:128 of `%zmm{d}` are unchanged. -/
theorem movsdLoad {d : RegMm} {a : AddrExpr} {i : Int}
    (hk : p[k]? = some (sseI (.movsd (.avx (.xmm d)) (.mem a))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some i)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with zmms := s.zmms.set512 d ((s.zmms.get512 d).replaceLow
          ((BitVec.ofInt 64 i).zeroExtend 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  movScalarLoad (n := .W64) hk (fun _ _ _ => rfl) hm h

/-- `movss %xmm{x}, a`: the `float` lane of `%xmm{x}` is stored in the 4 mapped bytes at
`ea p k s a` (`hm`). -/
theorem movssStore {x : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (sseI (.movss (.mem a) (.avx (.xmm x)))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 4 = some j)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with dmem := Mem.storeInt s.dmem (ea p k s a) 4 (lane s.zmms x 32).toInt },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  movScalarStore (n := .W32) hk (fun _ _ _ => rfl) hm h

/-- `movsd %xmm{x}, a`: the `double` lane of `%xmm{x}` is stored in the 8 mapped bytes at
`ea p k s a` (`hm`). -/
theorem movsdStore {x : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (sseI (.movsd (.mem a) (.avx (.xmm x)))))
    (hm : Mem.loadInt s.dmem (ea p k s a) 8 = some j)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with dmem := Mem.storeInt s.dmem (ea p k s a) 8 (lane s.zmms x 64).toInt },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  movScalarStore (n := .W64) hk (fun _ _ _ => rfl) hm h

/-! ### `movd`/`movq` between general-purpose and vector registers -/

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
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, RegOrMem.interp,
    MachineData.setAvxLegacyReg, RegZmms.setLegacy, get_low, Kraken.Effects.All]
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
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, RegOrMem.interp,
    Kraken.Effects.All]
  exact all_load hm h

/-- `movd %xmm{src}, %dst32`: `dst` gets the low 32 bits of `%xmm{src}`, zero-extended. -/
theorem movOut32 {dst : Reg64} {src : RegMm}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.movOut .W32 (.reg (.low dst .W32)) (.xmm src)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst ((lane s.zmms src 32).zeroExtend 64) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, MachineData.set,
    MachineData.setReg, set_low32, Kraken.Effects.All]
  rw [take_get_xmm _ _ _ (by decide)]
  exact h

/-- `movq %xmm{src}, %dst`: `dst` gets the low 64 bits of `%xmm{src}`. -/
theorem movOut64 {dst : Reg64} {src : RegMm}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.movOut .W64 (.reg (.low dst .W64)) (.xmm src)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst (lane s.zmms src 64) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, MachineData.set,
    MachineData.setReg, set_low64, Kraken.Effects.All]
  rw [take_get_xmm _ _ _ (by decide)]
  exact h

/-- `movd %xmm{src}, a` (`n = W32`) or `movq %xmm{src}, a` (`n = W64`): the low `n` bits of
`%xmm{src}` are stored in the mapped bytes at `ea p k s a` (`hm`). -/
theorem movOutMem {n : Width} {src : RegMm} {a : AddrExpr} {j : Int}
    (hk : p[k]? = some (.instr (.avx .W64 .W128 (.movOut n (.mem a) (.xmm src)))))
    (hm : Mem.loadInt s.dmem (ea p k s a) n.bytes = some j)
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with dmem := Mem.storeInt s.dmem (ea p k s a) n.bytes (lane s.zmms src n.bits).toInt },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, MachineData.set,
    Kraken.Effects.All]
  have hb : n.bits ≤ 128 := by cases n <;> decide
  rw [take_get_xmm _ _ _ hb]
  exact all_store hm h

/-! ### `xorps` -/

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
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, MachineData.setAvxLegacyReg, RegZmms.setLegacy, RegZmms.get,
    AvxReg.base, BitVec.take, Kraken.Effects.All]
  refine cast (congrArg _ ?_) h
  congr

/-- `xorps %xmm{r}, %xmm{r}`: bits 127:0 of `%xmm{r}` are cleared (so both lanes are `+0.0`);
bits 511:128 are unchanged. The flags are unchanged. -/
theorem xorpsSelf {r : RegMm}
    (hk : p[k]? = some (sseI (.xorps (.avx (.xmm r)) (.avx (.xmm r)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with zmms := s.zmms.set512 r ((s.zmms.get512 r).replaceLow (0#128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  xorps hk (by simpa only [BitVec.xor_self] using h)

end Step

end X86Asm
