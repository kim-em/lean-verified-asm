/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import ElfOut
import Std.Data.HashMap

/-!
# The displacement and `moffs` sweep

Every memory operand form whose length `as` might pick differently from the encoder: loads,
stores, `lea` into 16-, 32- and 64-bit registers, an immediate after the displacement,
accumulator moves (the `moffs` forms), the ADX and VEX-encoded BMI2 forms (`adcx`, `rorx`
with its immediate, `shlx`, `mulx`), scalar SSE (`addsd`, `ucomiss`, `cvtsi2sdq`,
`cvttss2si`) and FMA3 (`vfmadd231sd`, `vfnmsub132ss`), at 64- and 32-bit address sizes, with every base (none
with and without an index, `%rax`, `%rsp`, `%rbp`, `%r12`, `%r13`, `%rip`), every displacement
at the boundaries of the `disp8`, `disp32` and narrowing ranges (written signed and unsigned),
and symbolic displacements, with and without a `%fs:` override. (64-bit mode has no 16-bit
address size: `as` rejects `addr16` operands, and the encoder refuses them.)

Each instruction, followed by `ret`, is one program; those `Program.check` accepts (the
writer's precondition: it rejects, for instance, a `%rip`-relative symbol not written relative
to the instruction's end) are written by the object writer
(`Program.encodeObject`), which either accepts or refuses each. Writes to OUTDIR:

* `accepted.s` and `accepted.lxa.o`: every accepted instruction in one program, which the
  writer must accept too; `tests/elf/dispsweep.sh` checks that its `.text` is byte-identical
  to `as`'s and compares the objects (`tests/elf/compare.py --pairs`);
* `refused/N.s` and `refused/N.len`, for each refused one: its source and the length of the
  encoder's encoding (`-` when it cannot encode it); the script checks that `as` rejects the
  source or encodes the instruction with another length, so that the writer refuses only
  instructions whose length `as` would change.

So that the sweep cannot pass after losing its cases (to a `check` or fixture regression), it
fails unless representative cases at both address sizes pass `check` and get the expected
answer from the writer (`representatives`), and unless, for each address size and form, at
least `minChecked` cases pass `check` and the writer accepts at least `minAccepted`.

Usage: `disp-sweep OUTDIR`.
-/

open X86Asm Kraken.X64

namespace DispSweep

def ins (aw w : Width) (op : Operation w) : Item x86_64 := .instr (.regular aw w op false)

def sse (aw : Width) (op : AvxOperation .W128) : Item x86_64 := .instr (.avx aw .W128 op)

def solo (it : Item x86_64) : Program x86_64 where
  sections := [{ name := .text, items := [it, ins .W64 .W64 .ret] },
    { name := .data, items := [.label ".Ldat", .zero 8] }]
  symbols := []

/-- The constant displacements: around 0, the `disp8` and signed 32-bit bounds, and the
unsigned and negative spellings that narrow to them. -/
def values : List Int64 :=
  [0, 1, -1, 127, 128, -128, -129, 2147483647, -2147483648, 2147483648, -2147483649,
   4294967295, 4294967168, 4294967167, -4294967295, -4294967168, -4294967169, -4294967289]

def disps : List ConstExpr :=
  values.map .int64 ++ [.label ".Ldat", .add (.label ".Ldat") (.int64 4),
    -- the `%rip`-relative form of a symbol (`Program.check` rejects a bare one)
    .sub (.label ".Ldat") .after_current_instruction,
    .sub (.add (.label ".Ldat") (.int64 4)) .after_current_instruction]

def bases : List (Option RegOrRip × Option AddrIndex) :=
  [(none, none), (none, some ⟨.rcx, .W16⟩), (some (.reg .rax), none), (some (.reg .rsp), none),
   (some (.reg .rbp), none), (some (.reg .r12), none), (some (.reg .r13), none),
   (some (.reg .rax), some ⟨.rcx, .W64⟩), (some .rip, none)]

def r (x : Reg64) (w : Width) : Reg w := .low x w

/-- The instruction forms of a memory operand `a` at address size `aw`. -/
def forms (aw : Width) (a : AddrExpr) : List (Item x86_64) :=
  [ins aw .W32 (.mov (.reg (r .rcx .W32)) (.regOrMem (.mem a))),
   ins aw .W32 (.mov (.mem a) (.regOrMem (.reg (r .rcx .W32)))),
   ins aw .W32 (.lea (r .rcx .W32) a), ins aw .W16 (.lea (r .rcx .W16) a),
   ins aw .W64 (.lea (r .rcx .W64) a),
   ins aw .W32 (.add (.mem a) (.imm (.int64 1000))),
   ins aw .W32 (.mov (.reg (r .rax .W32)) (.regOrMem (.mem a))),
   ins aw .W32 (.mov (.mem a) (.regOrMem (.reg (r .rax .W32)))),
   ins aw .W8 (.mov (.reg (r .rax .W8)) (.regOrMem (.mem a))),
   ins aw .W16 (.mov (.mem a) (.regOrMem (.reg (r .rax .W16)))),
   ins aw .W64 (.mov (.reg (r .rax .W64)) (.regOrMem (.mem a))),
   -- ADX (`0F 38` opcode, mandatory `66`) and the VEX-encoded BMI2 forms, one with an
   -- immediate after the displacement.
   ins aw .W64 (.adcx (r .r9 .W64) (.mem a)),
   ins aw .W32 (.rorx (r .rcx .W32) (.mem a) (.int64 3)),
   ins aw .W64 (.shlx (r .rdx .W64) (.mem a) (r .r10 .W64)),
   ins aw .W32 (.mulx (r .rax .W32) (r .rcx .W32) (.mem a)),
   -- Scalar SSE (mandatory `F2`/`F3`/`66`, after a segment and `addr32` prefix), with and
   -- without `REX.W`.
   sse aw (.addsd (.xmm .mm9) (.mem a)), sse aw (.ucomiss (.xmm .mm1) (.mem a)),
   sse aw (.cvtsi2sd .W64 (.xmm .mm2) (.mem a)), sse aw (.cvttss2si .W32 (r .r10 .W32) (.mem a)),
   -- FMA3 scalar (VEX, `W0` and `W1`), the third source in memory.
   sse aw (.vfmadd231sd (.xmm .mm9) (.xmm .mm1) (.mem a)),
   sse aw (.vfnmsub132ss (.xmm .mm2) (.xmm .mm14) (.mem a))]

/-- Every case: its address size, its form (an index into `forms`) and the instruction. -/
def cases : List (Width × Nat × Item x86_64) := Id.run do
  let mut out := []
  for aw in [Width.W64, .W32] do
    for (base, idx) in bases do
      for d in disps do
        for seg in [none, some Segment.fs] do
          -- The override only on absolute and symbolic operands, to keep the sweep small.
          if seg.isSome && !(base.isNone || d matches .label _) then continue
          out := out ++ (forms aw { base, idx, disp := d, seg }).zipIdx.map fun (it, k) => (aw, k, it)
  return out

def lea32 (aw : Width) (base : RegOrRip) (d : Int64) : Item x86_64 :=
  ins aw .W32 (.lea (r .rcx .W32) { base := some base, idx := none, disp := .int64 d })

def absEax (aw : Width) (d : Int64) : Item x86_64 :=
  ins aw .W32 (.mov (.reg (r .rax .W32))
    (.regOrMem (.mem { base := none, idx := none, disp := .int64 d })))

/-- Representative cases and whether the writer must accept them (each must pass `check`):
plain and narrowed displacements, and `moffs` forms, at both address sizes, and ADX and VEX
forms. -/
def representatives : List (String × Item x86_64 × Bool) :=
  [("movl 8(%rax), %ecx", ins .W64 .W32 (.mov (.reg (r .rcx .W32))
      (.regOrMem (.mem { base := some (.reg .rax), idx := none, disp := .int64 8 }))), true),
   ("lea 4294967295(%rax), %ecx", lea32 .W64 (.reg .rax) 4294967295, true),
   ("lea -4294967295(%rax), %ecx", lea32 .W64 (.reg .rax) (-4294967295), false),
   ("lea -4294967168(%rax), %ecx", lea32 .W64 (.reg .rax) (-4294967168), true),
   ("movl 15, %eax", absEax .W64 15, true),
   ("addr32 lea 4294967295(%eax), %ecx", lea32 .W32 (.reg .rax) 4294967295, true),
   ("addr32 lea -4294967295(%eax), %ecx", lea32 .W32 (.reg .rax) (-4294967295), false),
   ("addr32 lea -7(%eip), %ecx", lea32 .W32 .rip (-7), true),
   ("addr32 movl 15, %eax", absEax .W32 15, false),
   ("adcx 128(%rax), %r9", ins .W64 .W64 (.adcx (r .r9 .W64)
      (.mem { base := some (.reg .rax), idx := none, disp := .int64 128 })), true),
   ("addr32 rorx $3, 4294967295(%eax), %ecx", ins .W32 .W32 (.rorx (r .rcx .W32)
      (.mem { base := some (.reg .rax), idx := none, disp := .int64 4294967295 }) (.int64 3)), true),
   ("addr32 shlx %r10, -4294967295(%eax), %rdx", ins .W32 .W64 (.shlx (r .rdx .W64)
      (.mem { base := some (.reg .rax), idx := none, disp := .int64 (-4294967295) }) (r .r10 .W64)), false),
   ("addsd -128(%rbp), %xmm9", sse .W64 (.addsd (.xmm .mm9)
      (.mem { base := some (.reg .rbp), idx := none, disp := .int64 (-128) })), true),
   ("addr32 cvtsi2sdq %fs:4294967168, %xmm2", sse .W32 (.cvtsi2sd .W64 (.xmm .mm2)
      (.mem { base := none, idx := none, disp := .int64 4294967168, seg := some .fs })), true),
   ("vfmadd231sd 128(%rbp), %xmm1, %xmm9", sse .W64 (.vfmadd231sd (.xmm .mm9) (.xmm .mm1)
      (.mem { base := some (.reg .rbp), idx := none, disp := .int64 128 })), true),
   ("addr32 vfmsub213ss %fs:4294967168, %xmm3, %xmm2", sse .W32 (.vfmsub213ss (.xmm .mm2) (.xmm .mm3)
      (.mem { base := none, idx := none, disp := .int64 4294967168, seg := some .fs })), true)]

/-- The least number of cases of each address size and form that must pass `check`, and of
those the writer must accept, so that the sweep cannot pass after losing its cases. -/
def minChecked : Nat := 150
def minAccepted : Nat := 80

def main (args : List String) : IO UInt32 := do
  let some dir := args.head? | IO.eprintln "usage: disp-sweep OUTDIR"; return 2
  IO.FS.createDirAll (dir ++ "/refused")
  for (txt, it, ok) in representatives do
    let p := solo it
    unless p.check == [] do
      IO.eprintln s!"disp-sweep: FAIL: `check` rejects the representative `{txt}`"
      return 1
    unless (p.encodeObject {} matches .ok _) == ok do
      IO.eprintln s!"disp-sweep: FAIL: the writer {if ok then "refuses" else "accepts"} `{txt}`"
      return 1
  let mut acc : Array (Item x86_64) := #[]
  let mut nref := 0
  let mut unchecked := 0
  -- Per address size and form: cases that pass `check`, and that the writer accepts.
  let mut counts : Std.HashMap (Bool × Nat) (Nat × Nat) := {}
  for (aw, k, it) in cases do
    -- Only programs `Program.check` accepts (the writer's precondition).
    if (solo it).check != [] then
      unchecked := unchecked + 1
      continue
    let key := (aw == .W32, k)
    let (c, a) := counts.getD key (0, 0)
    match (solo it).encodeObject {} with
    | .ok _ =>
      acc := acc.push it
      counts := counts.insert key (c + 1, a + 1)
    | .error e =>
      counts := counts.insert key (c + 1, a)
      unless (e.splitOn "use the `as` path").length > 1 do
        IO.eprintln s!"disp-sweep: the writer failed without naming the `as` path: {e}"
        return 1
      let len := match it with
        | .instr i => match Elf.encodeAs i .near with
          | .ok f => toString f.bytes.length
          | .error _ => "-"
        | _ => "-"
      let base := s!"{dir}/refused/{nref}"
      IO.FS.writeFile (base ++ ".s") ((solo it).print {})
      IO.FS.writeFile (base ++ ".len") (len ++ "\n")
      nref := nref + 1
  let mut least := (cases.length, cases.length)
  for a32 in [false, true] do
    for k in [0:(forms .W64 {base := none, idx := none}).length] do
      let (c, a) := counts.getD (a32, k) (0, 0)
      least := (min least.1 c, min least.2 a)
      if c < minChecked || a < minAccepted then
        IO.eprintln s!"disp-sweep: FAIL: form {k} at a {if a32 then 32 else 64}-bit address \
          size: {c} cases pass `check` (at least {minChecked} must), {a} accepted (at least \
          {minAccepted} must)"
        return 1
  let p := solo (.label ".Lstart")
  let p := { p with sections := p.sections.map fun s =>
    if s.name == .text then { s with items := acc.toList ++ s.items } else s }
  ElfOut.writeProgram s!"{dir}/accepted" p
  IO.println s!"disp-sweep: {cases.length} instructions, {unchecked} rejected by `check`, \
    {acc.size} accepted, {nref} refused; per address size and form at least {least.1} pass \
    `check` and {least.2} are accepted; {representatives.length} representatives as expected"
  return 0

end DispSweep

def main (args : List String) : IO UInt32 := DispSweep.main args
